/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
public import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Tests.CliNonvacuity.Witness
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Trace-Randomness Invariant and Memo Byte-Length Exclusion

Proves `traceEntriesRand_of_reachable`: on any reachable composed trace `tr`, every
`DY.Random.Random` memo entry `(u, sh, v) ∈ (gamma' i S g b).memo` of any attacker-known term,
network message, stored state, or logged event corresponds to a `DY.Random.ExecEntryT` of matching
size on `tr`, and excludes non-`Random` memo entries of byte length `9`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux

open DY
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (KeyComponent TREvent setRecvChain)
open DY.ALaCarte.Container (PartialFunDep)
open DY.Libsignal.PQXDH
  (KeyKind PQXDHEvent BundleHandles BobKeyHandles PreKeyMsgHandles HandshakeKeys AliceHandshakeOut
   BobHandshakeOut serializedIk agree pqxdhIkm pqxdhKdf aliceAgreement bobAgreement extractDhSecretKey)
open DY.Libsignal.Composed (ComposedEvent reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Refinement (sha256CompressFunction)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (myInterp length_hmacWith_32 length_myInterp_dhPk length_myInterp_dh le_length_myInterp_aesEnc
   length_myInterp_kyberEncap_take length_myInterp_kyberEncap_drop)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost ConcretizedTerm node opaqueNode
   concretizeRandom concretizeLit concretizeConcat concretizeDhPk concretizeDh
   concretizeKdf concretizeSym concretizeTrunc concretizeVariant
   concretizeKemPk concretizeKemEncap concretizeKemSS concretizeKemRej concretizeVk concretizeSign
   concretizeSpqrInit concretizeSpqrSendState concretizeSpqrSendKey concretizeSpqrSendMsg
   concretizeSpqrRecvState concretizeSpqrRecvKey concretizeSpqrChainKey concretizeTrWire
   concretizeAll gamma' gamma randTerm assumedInjective)

section Core
variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}
attribute [local instance] termRandAt_compat
open TRand (pure failure bind guardP guardTrace requireTracePredicate traceLength
  getEntry_tr receiveMessage getLocalState getKey lookupIdentity genRand
  sendMessage storeLocalState storePQLocalState logEvent logPQEvent logCEvent
  receiveSignalMsg ensureReceiverChain verifyMacAndDecrypt logSkippedKeys logMessageKeyAndStore)

local notation "TRA" => TermRandAt i S g T
local notation "trLit" => termRandAt_literalToBytes i S g T _
local notation "TRnd" => TRand (i := i) (S := S) (g := g) (T := T)
local infixr:55 " >>=ᵀ " => TRand.bind

private theorem TRand.if_jp2 {b : Bool} {x y : Traceful Unit} {α : Type} {P : α → Prop}
    {jp : Unit → Traceful α} (hx : TRnd (fun _ => True) x) (hy : TRnd (fun _ => True) y)
    (hjp : ∀ u, TRnd P (jp u)) :
    TRnd P (if b = true then (do x; let r ← y; jp r) else jp ()) := by
  cases b <;> [exact hjp (); exact hx >>=ᵀ fun _ _ => hy >>=ᵀ fun u _ => hjp u]

private theorem TRand.messageEncrypt (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
    TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine getLocalState me stateIdx >>=ᵀ fun st hst => guardP _ >>=ᵀ fun _ _ =>
    genRand 32 >>=ᵀ fun m hm => genRand coinsLen >>=ᵀ fun coins hcoins => ?_
  have hspqr := termRandAt_spqrSend hst.2.2.2.2.2.2.1 hcoins
  refine sendMessage hspqr.2.1 >>=ᵀ fun _ _ => receiveMessage pqIdx >>=ᵀ fun pqSalt hpqSalt =>
    logEvent trivial >>=ᵀ fun _ _ => ?_
  have hck := termRandAt_kdfCk hst.2.2.2.2.1
  have hkeys := termRandAt_trMsgKeys hpqSalt hck.2
  have hwire := termRandAt_trHonestWireMsg (termRandAt_dhPk hst.2.2.2.1) st.ns st.pn
    (termRandAt_symEnc hkeys.1 hkeys.2.2 hm) hspqr.2.2
  exact logMessageKeyAndStore me _ .sender _ _ _ _ _
      ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hck.1, hst.2.2.2.2.2.1, hspqr.1, hst.2.2.2.2.2.2.2⟩ >>=ᵀ
    fun _ _ => sendMessage (termRandAt_concat hwire (termRandAt_computeMac hkeys.2.1 hst.1 hst.2.1 hwire))

private theorem TRand.messageEncryptAbort (me : Participant) (stateIdx : Nat) :
    TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx) :=
  getLocalState me stateIdx >>=ᵀ fun _ _ => genRand 32 >>=ᵀ fun _ _ => failure

private theorem TRand.messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine getLocalState me stateIdx >>=ᵀ fun st₀ hst₀ => receiveSignalMsg msgIdx >>=ᵀ fun msg hmsg =>
    ensureReceiverChain hst₀ hmsg.2.2.1 >>=ᵀ fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
  dsimp only; split
  · next seed c' hcm =>
    obtain ⟨_, hc'⟩ := termRandAt_consumeMessageKey hc hcm; split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termRandAt_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      refine sendMessage hkey >>=ᵀ fun _ _ => receiveMessage pqIdx >>=ᵀ fun _ _ =>
        verifyMacAndDecrypt hmsg >>=ᵀ fun _ hm =>
        TRand.if_jp2 (logEvent trivial) (logEvent trivial) fun _ =>
          logSkippedKeys _ _ _ _ hmsg.2.2.1 _ _ _ hc.2 >>=ᵀ fun _ _ => logEvent hm >>=ᵀ fun _ _ =>
          logMessageKeyAndStore me _ .receiver _ _ _ _ _ (stateRandAt_setRecvChain hst hc' hspqr')
    · exact failure
  · exact failure

private theorem TRand.messageDecryptSkipped (me : Participant)
    (stateIdx msgIdx skippedKeyEventIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TRnd (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine getLocalState me stateIdx >>=ᵀ fun st hst => receiveSignalMsg msgIdx >>=ᵀ fun msg hmsg =>
    getEntry_tr skippedKeyEventIdx >>=ᵀ fun _ _ => ?_
  split
  · refine guardP _ >>=ᵀ fun _ _ => guardTrace _ >>=ᵀ fun _ _ => ?_; split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termRandAt_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      exact sendMessage hkey >>=ᵀ fun _ _ => receiveMessage pqIdx >>=ᵀ fun _ _ =>
        verifyMacAndDecrypt hmsg >>=ᵀ fun _ hm => logEvent trivial >>=ᵀ fun _ _ =>
        logEvent hm >>=ᵀ fun _ _ => logMessageKeyAndStore me _ .receiver _ _ _ _ _
          ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hspqr', hst.2.2.2.2.2.2.2⟩
    · exact failure
  · exact failure

private theorem TRand.exposeKey (me : Participant) (stateIdx : Nat) (k : KeyComponent) :
    TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.exposeKey me stateIdx k) := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  refine getLocalState me stateIdx >>=ᵀ fun _ hst => ?_
  cases k with
  | rk => exact logEvent trivial >>=ᵀ fun _ _ => sendMessage hst.2.2.1
  | dhs => exact logEvent trivial >>=ᵀ fun _ _ => sendMessage hst.2.2.2.1
  | cks => exact logEvent trivial >>=ᵀ fun _ _ => sendMessage hst.2.2.2.2.1
  | ckr _ =>
    dsimp only; split
    · next c hf => exact logEvent trivial >>=ᵀ fun _ _ => sendMessage (termRandAt_findRecvChain hst hf).2
    · exact failure

private theorem TRand.exposeSpqr (me : Participant) (stateIdx : Nat) :
    TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx) :=
  getLocalState me stateIdx >>=ᵀ fun _ hst =>
    logEvent hst.2.2.2.2.2.2.1 >>=ᵀ fun _ _ => sendMessage hst.2.2.2.2.2.2.1

private theorem TRand.exposeSkipped (skippedKeyEventIdx : Nat) :
    TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.exposeSkipped skippedKeyEventIdx) := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  refine getEntry_tr skippedKeyEventIdx >>=ᵀ fun _ he => ?_; split
  · next s pk n seed rIdx src heq =>
    rw [heq] at he; have he' : TRA seed ∧ TRA pk := he
    exact guardTrace _ >>=ᵀ fun _ _ => logEvent he'.1 >>=ᵀ fun _ _ => sendMessage he'.1
  · exact failure

private theorem TRand.registerIdentity (p : Participant) :
    TRnd (fun _ => True) (DY.Libsignal.PQXDH.registerIdentity p) :=
  requireTracePredicate _ >>=ᵀ fun _ _ => genRand 32 >>=ᵀ fun _ hik =>
    logPQEvent ⟨termRandAt_dhPk hik, termRandAt_vk hik⟩ >>=ᵀ fun _ _ =>
    sendMessage (termRandAt_dhPk hik) >>=ᵀ fun _ _ =>
    sendMessage (termRandAt_vk hik) >>=ᵀ fun _ _ => storePQLocalState p hik

private theorem TRand.registerCorruptIdentity (p : Participant) (skIdx : Nat) :
    TRnd (fun _ => True) (DY.Libsignal.PQXDH.registerCorruptIdentity p skIdx) :=
  requireTracePredicate _ >>=ᵀ fun _ _ => receiveMessage skIdx >>=ᵀ fun _ hik =>
    logPQEvent ⟨termRandAt_dhPk hik, termRandAt_vk hik⟩ >>=ᵀ fun _ _ => logPQEvent trivial

private theorem TRand.genSignedPrekey (b : Participant) (idStateIdx : Nat) :
    TRnd (fun _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b idStateIdx) :=
  getKey b idStateIdx .identity >>=ᵀ fun _ hik => genRand 32 >>=ᵀ fun _ hspk =>
    genRand 64 >>=ᵀ fun _ hn => logPQEvent trivial >>=ᵀ fun _ _ => storePQLocalState b hspk >>=ᵀ fun _ _ =>
    sendMessage (termRandAt_dhPk hspk) >>=ᵀ fun _ _ =>
    sendMessage (termRandAt_sign hik hn (termRandAt_concat trLit (termRandAt_dhPk hspk))) >>=ᵀ fun _ _ => pure trivial

private theorem TRand.genPQPrekey (b : Participant) (idStateIdx : Nat) :
    TRnd (fun _ => True) (DY.Libsignal.PQXDH.genPQPrekey b idStateIdx) :=
  getKey b idStateIdx .identity >>=ᵀ fun _ hik => genRand 64 >>=ᵀ fun _ hpq =>
    genRand 64 >>=ᵀ fun _ hn => logPQEvent trivial >>=ᵀ fun _ _ => storePQLocalState b hpq >>=ᵀ fun _ _ =>
    sendMessage (termRandAt_kemPk hpq) >>=ᵀ fun _ _ =>
    sendMessage (termRandAt_sign hik hn (termRandAt_concat trLit (termRandAt_kemPk hpq))) >>=ᵀ fun _ _ => pure trivial

private theorem TRand.genOneTimePrekey (b : Participant) :
    TRnd (fun _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  genRand 32 >>=ᵀ fun _ hopk => logPQEvent trivial >>=ᵀ fun _ _ =>
    storePQLocalState b hopk >>=ᵀ fun _ _ => sendMessage (termRandAt_dhPk hopk) >>=ᵀ fun _ _ => pure trivial

private theorem termRandAt_serializedIk {pk : DY.Bytes} (hpk : TRA pk) : TRA (serializedIk pk) :=
  termRandAt_concat trLit hpk

private theorem termRandAt_agree {pk sk : DY.Bytes} (hpk : TRA pk) (hsk : TRA sk) : TRA (agree pk sk) :=
  termRandAt_dh (termRandAt_x25519Key hpk) hsk

private theorem termRandAt_pqxdhIkm {dh1 dh2 dh3 : DY.Bytes} {dh4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : TRA dh1) (h2 : TRA dh2) (h3 : TRA dh3) (h4 : ∀ x, dh4 = some x → TRA x) (hss : TRA ss) :
    TRA (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm; refine termRandAt_concat trLit (termRandAt_concat h1 (termRandAt_concat h2 (termRandAt_concat h3 ?_)))
  cases dh4 with | none => exact hss | some d => exact termRandAt_concat (h4 d rfl) hss

private theorem termRandAt_pqxdhKdf {ikm : DY.Bytes} (hikm : TRA ikm) :
    TRA (pqxdhKdf ikm).rk ∧ TRA (pqxdhKdf ikm).ck ∧ TRA (pqxdhKdf ikm).pqr :=
  ⟨termRandAt_hkdfBlock1 (termRandAt_hmac trLit hikm) trLit,
   termRandAt_hkdfBlock2 (termRandAt_hmac trLit hikm) trLit,
   termRandAt_hkdfBlock3 (termRandAt_hmac trLit hikm) trLit⟩

private theorem termRandAt_aliceAgreement {ikA ek ikBPk spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {entropy : DY.Bytes} (hikA : TRA ikA) (hek : TRA ek) (hikB : TRA ikBPk) (hspk : TRA spk)
    (hpqpk : TRA pqpk) (hopk : ∀ o, opk = some o → TRA o) (hent : TRA entropy) :
    TRA (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).1 ∧
      TRA (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.rk ∧
      TRA (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.ck ∧
      TRA (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.pqr := by
  unfold aliceAgreement; obtain ⟨hct, hss⟩ := termRandAt_kemEncap hpqpk hent
  have hikm := termRandAt_pqxdhIkm (termRandAt_agree hspk hikA) (termRandAt_agree hikB hek)
    (termRandAt_agree hspk hek) (fun d hd => by
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hd; exact termRandAt_agree (hopk o ho) hek) hss
  obtain ⟨hrk, hck, hpqr⟩ := termRandAt_pqxdhKdf hikm; exact ⟨hct, hrk, hck, hpqr⟩

private theorem termRandAt_bobAgreement {ikB spkSk pqsk : DY.Bytes} {opkSk : Option DY.Bytes}
    {ikAPk ek ct : DY.Bytes} {keys : HandshakeKeys} (hikB : TRA ikB) (hspkSk : TRA spkSk)
    (hpqsk : TRA pqsk) (hopkSk : ∀ o, opkSk = some o → TRA o) (hikA : TRA ikAPk) (hek : TRA ek)
    (hct : TRA ct) (hba : bobAgreement ikB spkSk pqsk opkSk ikAPk ek ct = some keys) :
    TRA keys.rk ∧ TRA keys.ck ∧ TRA keys.pqr := by
  have hdh4 : ∀ x, (opkSk.map fun o => agree ek o) = some x → TRA x := fun x hx => by
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hx; exact termRandAt_agree hek (hopkSk o ho)
  rcases hdec : DY.PQKem.kemDecap pqsk ct with _ | ss <;>
    (simp only [bobAgreement, DY.Libsignal.PQXDH.errToOption, hdec, Option.getD_none, Option.getD_some,
      Option.pure_def, Option.some.injEq] at hba; subst hba)
  · exact termRandAt_pqxdhKdf (termRandAt_pqxdhIkm (termRandAt_agree hikA hspkSk)
      (termRandAt_agree hek hikB) (termRandAt_agree hek hspkSk) hdh4 (termRandAt_kemRej hpqsk hct))
  · exact termRandAt_pqxdhKdf (termRandAt_pqxdhIkm (termRandAt_agree hikA hspkSk)
      (termRandAt_agree hek hikB) (termRandAt_agree hek hspkSk) hdh4 (termRandAt_kemDecap hdec hct))

private def AliceHandshakeOk (o : AliceHandshakeOut) : Prop :=
  TRA o.ikA ∧ TRA o.ikB ∧ TRA o.spk ∧ TRA o.pqpk ∧ (∀ opk, o.opk = some opk → TRA opk) ∧
  TRA o.ek ∧ TRA o.ct ∧ TRA o.keys.rk ∧ TRA o.keys.ck ∧ TRA o.keys.pqr

private theorem TRand.bind_opt_jp {o : Option Nat} {f : Nat → Traceful DY.Bytes} {α : Type}
    {P : α → Prop} {jp : Option DY.Bytes → Traceful α} (hf : ∀ k, TRnd TRA (f k))
    (hjp : ∀ ob, (∀ b, ob = some b → TRA b) → TRnd P (jp ob)) :
    TRnd P (match o with
      | some k => do let x ← f k; let y ← Pure.pure (some x); jp y
      | none => do let y ← Pure.pure none; jp y) := by
  cases o with
  | none =>
    exact (pure rfl : TRnd (fun ob => ob = none) _) >>=ᵀ fun _ hob => hob ▸ hjp none (fun _ h => nomatch h)
  | some k =>
    exact hf k >>=ᵀ fun x hb =>
      (pure rfl : TRnd (fun ob => ob = some x) _) >>=ᵀ fun _ hob => hob ▸ hjp (some x) (fun _ h => Option.some.inj h ▸ hb)

private theorem TRand.aliceHandshake (a b : Participant) (idStateIdx regIdxB : Nat) (h : BundleHandles) :
    TRnd (AliceHandshakeOk (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  refine getKey a idStateIdx .identity >>=ᵀ fun ikA hikA =>
    lookupIdentity b regIdxB >>=ᵀ fun ⟨ikB, _⟩ hkv =>
    receiveMessage h.spk >>=ᵀ fun spk hspk => receiveMessage h.spkSig >>=ᵀ fun _ _ =>
    receiveMessage h.pqpk >>=ᵀ fun pqpk hpqpk => receiveMessage h.pqpkSig >>=ᵀ fun _ _ =>
    guardP _ >>=ᵀ fun _ _ => guardP _ >>=ᵀ fun _ _ =>
    TRand.bind_opt_jp receiveMessage fun opk hopk =>
    genRand 32 >>=ᵀ fun ek hek => guardP _ >>=ᵀ fun _ _ =>
    guardP _ >>=ᵀ fun _ _ => genRand 32 >>=ᵀ fun entropy hent => by
      obtain ⟨hct, hrk, hck, hpqr⟩ := termRandAt_aliceAgreement hikA hek hkv.1 hspk hpqpk hopk hent
      exact pure ⟨termRandAt_dhPk hikA, hkv.1, hspk, hpqpk, hopk, termRandAt_dhPk hek, hct, hrk, hck, hpqr⟩

private theorem TRand.aliceStart (a b : Participant) (idStateIdx regIdxB : Nat) (h : BundleHandles) :
    TRnd (fun _ => True) (DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB h) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine TRand.aliceHandshake a b idStateIdx regIdxB h >>=ᵀ fun o ho =>
    genRand 32 >>=ᵀ fun dhsA hdhsA => sendMessage ho.2.2.2.2.2.1 >>=ᵀ fun _ _ =>
    sendMessage ho.2.2.2.2.2.2.1 >>=ᵀ fun _ _ => traceLength >>=ᵀ fun _ _ =>
    logPQEvent trivial >>=ᵀ fun _ _ => logEvent trivial >>=ᵀ fun _ _ => logCEvent _ >>=ᵀ fun _ _ => ?_
  rcases ho with ⟨hikA, hikB, hspk, _, _, _, _, hrk, hck, hpqr⟩
  have hc := termRandAt_createChain hrk hspk hdhsA
  exact storeLocalState a ⟨termRandAt_serializedIk hikA, termRandAt_serializedIk hikB, hc.1, hdhsA, hc.2,
    termRandAt_concat (termRandAt_dhPk hdhsA) hrk, termRandAt_spqrInit hpqr (termRandAt_spqrParams i S g T .a2b),
    fun _ hmem => by rcases List.mem_singleton.mp hmem with rfl; exact ⟨hspk, hck⟩⟩

private def BobHandshakeOk (o : BobHandshakeOut) : Prop :=
  TRA o.ikA ∧ TRA o.ikB ∧ TRA o.spkSk ∧ TRA o.keys.rk ∧ TRA o.keys.ck ∧ TRA o.keys.pqr ∧ TRA o.ek

private theorem TRand.bobHandshake (b a : Participant) (h : BobKeyHandles) (regIdxA ekIdx ctIdx : Nat) :
    TRnd (BobHandshakeOk (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.PQXDH.bobHandshake b a h regIdxA ekIdx ctIdx) := by
  unfold DY.Libsignal.PQXDH.bobHandshake
  exact getKey b h.ik .identity >>=ᵀ fun ikB hikB =>
    getKey b h.spk .signedPrekey >>=ᵀ fun spkSk hspkSk =>
    getKey b h.pqspk .pqPrekey >>=ᵀ fun pqsk hpqsk =>
    TRand.bind_opt_jp (fun k => getKey b k .oneTimePrekey) fun _ hopk =>
    lookupIdentity a regIdxA >>=ᵀ fun ⟨_, _⟩ hkv =>
    receiveMessage ekIdx >>=ᵀ fun ek hek => receiveMessage ctIdx >>=ᵀ fun ct hct =>
    guardP _ >>=ᵀ fun _ _ => by
      split
      · next keys hba =>
        obtain ⟨hrk, hck, hpqr⟩ := termRandAt_bobAgreement hikB hspkSk hpqsk hopk hkv.1 hek hct hba
        exact pure ⟨hkv.1, termRandAt_dhPk hikB, hspkSk, hrk, hck, hpqr, hek⟩
      · exact failure

private theorem TRand.bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TRnd (fun _ => True) (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.Composed.bobStart_eq_inline]
  refine TRand.bobHandshake b a kh regIdxA mh.ek mh.ct >>=ᵀ fun o ho =>
    receiveSignalMsg mh.msg >>=ᵀ fun msg hmsg => ?_
  rcases ho with ⟨hikA, hikB, hspkSk, hrk, hck, hpqr, hek⟩
  have hst0 : StateRandAt i S g T
      { peer := a, myIk := serializedIk o.ikB, peerIk := serializedIk o.ikA, rk := o.keys.rk, dhs := o.spkSk,
        cks := o.keys.ck, ns := 0, pn := 0, sid := Concat.concat (DY.X25519.normalizeX25519Key msg.ratchetKey) o.keys.rk,
        initiator := false, rIdx := 0, recv := [], spqr := DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrB2A } :=
    ⟨termRandAt_serializedIk hikB, termRandAt_serializedIk hikA, hrk, hspkSk, hck,
     termRandAt_concat (termRandAt_x25519Key hmsg.2.2.1) hrk,
     termRandAt_spqrInit hpqr (termRandAt_spqrParams i S g T .b2a), fun _ hmem => nomatch hmem⟩
  refine ensureReceiverChain hst0 hmsg.2.2.1 >>=ᵀ fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
  dsimp only; split
  · next seed c' hcm =>
    obtain ⟨_, hc'⟩ := termRandAt_consumeMessageKey hc hcm; split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termRandAt_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      refine sendMessage hkey >>=ᵀ fun _ _ => receiveMessage pqIdx >>=ᵀ fun pqSalt _ =>
        verifyMacAndDecrypt hmsg >>=ᵀ fun m hm => ?_
      have hpost : ∀ doneIdx, TRnd (fun _ => True)
          (do if ratcheted then
                DY.ProtocolEvent.logEvent (TREvent.DHRatchet b st.peer msg.ratchetKey (DY.DiffieHellman.dhPk st.dhs))
                DY.ProtocolEvent.logEvent (TREvent.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2))
              DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
              let skipped := msg.counter.toNat - c.index.toNat
              let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
              DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
              DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx childIdx
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) := fun _ =>
        TRand.if_jp2 (logEvent trivial) (logEvent trivial) fun _ =>
          logCEvent _ >>=ᵀ fun _ _ => traceLength >>=ᵀ fun _ _ =>
          logSkippedKeys _ _ _ _ hmsg.2.2.1 _ _ _ hc.2 >>=ᵀ fun _ _ =>
          logEvent (ev := TREvent.Received b st.peer msg.ratchetKey msg.counter m) hm >>=ᵀ fun _ _ =>
          logMessageKeyAndStore b _ .receiver _ _ _ _ _ (stateRandAt_setRecvChain hst hc' hspqr')
      cases o.opk <;> dsimp only
      · exact traceLength >>=ᵀ fun d _ => logPQEvent hek >>=ᵀ fun _ _ => hpost d
      · exact requireTracePredicate _ >>=ᵀ fun _ _ => logPQEvent trivial >>=ᵀ fun _ _ =>
          traceLength >>=ᵀ fun d _ => logPQEvent hek >>=ᵀ fun _ _ => hpost d
    · exact failure
  · exact failure

private theorem termRandAt_of_dhSkOf {pk sk : DY.Bytes}
    (h : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) = some sk) (hpk : TRA pk) : TRA sk := by
  have hk := termRandAt_x25519Key hpk; unfold extractDhSecretKey at h; split at h <;> try cases h
  next hx =>
    have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (DY.X25519.normalizeX25519Key pk)
    change (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF = some { sk := sk } at hx
    rw [hx] at hpv; rw [← hpv] at hk; exact (termRandAt_dhPk_pack i S g T { sk := sk }).mp hk

private theorem termRandAt_of_kemPkInvert {pk sk : DY.Bytes}
    (h : (DY.PQKem.invertKemPublicKey pk : Option DY.Bytes) = some sk) (hpk : TRA pk) : TRA sk := by
  unfold DY.PQKem.invertKemPublicKey at h; split at h <;> try cases h
  next hx =>
    have hpv := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk
    change pk.view? DY.PQKem.Pk.SubF = some { sk := sk } at hx
    rw [hx] at hpv; rw [← hpv] at hpk; exact (termRandAt_kemPk_pack i S g T { sk := sk }).mp hpk

private theorem TRand.compromiseKey (p : Participant) (stateIdx : Nat) (k : KeyKind)
    (mkEv : DY.Bytes → PQXDHEvent) (hok : ∀ sk, PQEventRandAt i S g T (mkEv sk)) :
    TRnd (fun _ => True) (do let sk ← DY.Libsignal.PQXDH.getKey p stateIdx k; DY.ProtocolEvent.logEvent (mkEv sk); DY.Network.sendMessage sk) :=
  getKey p stateIdx k >>=ᵀ fun sk hsk => logPQEvent (hok sk) >>=ᵀ fun _ _ => sendMessage hsk

private theorem TRand.invertDH (pkIdx : Nat) : TRnd (fun _ => True) (DY.Libsignal.PQXDH.invertDH pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine requireTracePredicate _ >>=ᵀ fun _ _ => receiveMessage pkIdx >>=ᵀ fun pk hpk => ?_
  rcases hdh : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with _ | sk
  · exact failure
  · exact sendMessage (termRandAt_of_dhSkOf hdh hpk)

private theorem TRand.invertKEM (pkIdx : Nat) : TRnd (fun _ => True) (DY.Libsignal.PQXDH.invertKEM pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM
  exact requireTracePredicate _ >>=ᵀ fun _ _ => receiveMessage pkIdx >>=ᵀ fun pk hpk =>
    bind (Q₁ := TRA) (fun _ _ htr => by
      erw [DY.Traceful.run_mk]; exact ⟨htr, fun _ hsk => termRandAt_of_kemPkInvert hsk hpk⟩)
      fun _ => sendMessage

private theorem traceEntriesRand_step (input : reachability.Input) (tr : ExecTrace)
    (hpre : reachability.PreCond input tr) (hle : (((reachability.step input).snd).run tr).2.val ≤ T)
    (htr : TraceEntriesRand i S g T tr) :
    TraceEntriesRand i S g T (((reachability.step input).snd).run tr).2.val := by
  suffices h : TRnd (fun _ => True) (reachability.step input).snd from (h tr hle htr).1
  rcases input with ⟨⟨k, hk⟩, inp⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · exact sendMessage (traceEntriesRand_knows htr hpre)
  · exact TRand.registerIdentity inp
  · exact TRand.registerCorruptIdentity inp.1 inp.2
  · exact TRand.genSignedPrekey inp.1 inp.2
  · exact TRand.genPQPrekey inp.1 inp.2
  · exact TRand.genOneTimePrekey inp
  · exact TRand.aliceStart inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2
  · exact TRand.bobStart inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2.1 inp.2.2.2.2.2.2
  · exact TRand.messageEncrypt inp.1 inp.2.1 inp.2.2.1 inp.2.2.2
  · exact TRand.messageEncryptAbort inp.1 inp.2
  · exact TRand.messageDecrypt inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2
  · exact TRand.messageDecryptSkipped inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2
  · exact TRand.exposeKey inp.1 inp.2.1 inp.2.2
  · exact TRand.exposeSpqr inp.1 inp.2
  · exact TRand.exposeSkipped inp
  · exact TRand.compromiseKey inp.1 inp.2 .identity (PQXDHEvent.CompromisedIK inp.1 ∘ DY.DiffieHellman.dhPk) (fun _ => trivial)
  · exact TRand.compromiseKey inp.1 inp.2 .signedPrekey (PQXDHEvent.CompromisedSPK inp.1 ∘ DY.DiffieHellman.dhPk) (fun _ => trivial)
  · exact TRand.compromiseKey inp.1 inp.2 .pqPrekey (PQXDHEvent.CompromisedPQSPK inp.1 ∘ DY.PQKem.kemPk) (fun _ => trivial)
  · exact getKey inp.1 inp.2 .oneTimePrekey >>=ᵀ fun _ h =>
      requireTracePredicate _ >>=ᵀ fun _ _ => logPQEvent trivial >>=ᵀ fun _ _ => sendMessage h
  · exact logPQEvent (ev := PQXDHEvent.BrokenDH) trivial
  · exact logPQEvent (ev := PQXDHEvent.BrokenKEM) trivial
  · exact TRand.invertDH inp
  · exact TRand.invertKEM inp
  · omega

theorem traceEntriesRand_of_reachable_le {tr : ExecTrace} (hreach : tr.Reachable reachability)
    (hle : tr ≤ T) : TraceEntriesRand i S g T tr := by
  induction hreach with
  | Base => exact traceEntriesRand_nil
  | @Step tr₀ input hpre _ ih =>
    exact traceEntriesRand_step input tr₀ hpre hle
      (ih (DY.Trace.le_trans _ _ _ (((reachability.step input).snd).run tr₀).2.property hle))

theorem traceEntriesRand_of_reachable (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {tr : ExecTrace} (hreach : tr.Reachable reachability) :
    TraceEntriesRand i S g tr tr :=
  traceEntriesRand_of_reachable_le hreach (DY.Trace.le_refl tr)

end Core

/-! ## Memo-Entry Inversion and Non-`Random` Byte-Length Exclusion (`≠ 9`) -/

@[expose] def MemoEntryProp (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) : Prop :=
  ∀ (u sh : DY.Bytes) (v : HwBytes), (u, sh, v) ∈ (gamma' i S g t).memo → v = gamma i S g u ∧
      ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes, u = x.pack → (gamma i S g x.entropy).length = 32

unseal DY.Bytes in
theorem pack_of_view_eq_some {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    {u : DY.Bytes} {x : F DY.Bytes} (h : u.view? F = some x) : u = DY.BytesView.pack x := by
  have hp := DY.Bytes.pack_view? F u; rw [h] at hp; exact hp.symm

section UnsealedMemo
unseal DY.Bytes

private theorem partialFunDep_memo_step (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F ConcretizedTerm) [DY.Bytes.SubFunction pf (concretizeAll i S g)]
    (hstep : ∀ (x : F DY.Bytes),
      (∀ (y : DY.Bytes), sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x → MemoEntryProp i S g y) →
      gamma' i S g (DY.BytesView.pack x) = pf x (fun y _ => gamma' i S g y) →
      MemoEntryProp i S g (DY.BytesView.pack x)) :
    PartialFunDep F (g := DY.BytesF) (MemoEntryProp i S g) := by
  intro x ih; rw [← DY.BytesView.pack_eq_container_pack x]
  apply hstep x ih; unfold gamma'; exact DY.Bytes.rec_eq pf (concretizeAll i S g) x

private theorem memoEntryProp_node {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {v : HwBytes} {self sh : DY.Bytes} {kids : List DY.Bytes}
    (hge : gamma' i S g self = node v self sh (kids.map (gamma' i S g)))
    (hnot_ss : self.view? DY.PQKem.SharedSecret.SubF = none) (hkids : ∀ y ∈ kids, MemoEntryProp i S g y) :
    MemoEntryProp i S g self := by
  intro u sh' v' hmem; rw [hge] at hmem
  rcases List.mem_cons.mp hmem with ⟨rfl, rfl, rfl⟩ | hmem'
  · refine ⟨by unfold gamma; rw [hge]; rfl, fun x hx => ?_⟩
    rw [hx, BytesView.view_pack x] at hnot_ss; cases hnot_ss
  · obtain ⟨c, hc, hcm⟩ := List.mem_flatMap.mp hmem'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    exact hkids y hy u sh' v' hcm

private theorem memoEntryProp_opaque {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {self : DY.Bytes} {ct : ConcretizedTerm} {kids : List DY.Bytes} (hge : gamma' i S g self = ct)
    (hmemo : ct.memo = (kids.map (gamma' i S g)).flatMap (·.memo)) (hkids : ∀ y ∈ kids, MemoEntryProp i S g y) :
    MemoEntryProp i S g self := by
  intro u sh' v' hmem; rw [hge, hmemo] at hmem
  obtain ⟨c, hc, hcm⟩ := List.mem_flatMap.mp hmem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
  exact hkids y hy u sh' v' hcm

local macro "memo_sz" : tactic =>
  `(tactic| (
    intro x y hy; cases x; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    all_goals first
      | exact False.elim hy
      | (subst hy; simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
      | (rcases hy with h | h <;> subst h <;> simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
      | (rcases hy with h | h | h <;> subst h <;> simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])))

private theorem memo_step_node (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F ConcretizedTerm) [DY.Bytes.SubFunction pf (concretizeAll i S g)]
    (kids : F DY.Bytes → List DY.Bytes)
    (hnode : ∀ x, ∃ v sh, pf x (fun y _ => gamma' i S g y) =
      node v (DY.BytesView.pack x) sh ((kids x).map (gamma' i S g)) := by intro _; exact ⟨_, _, rfl⟩)
    (hnot_ss : ∀ x : F DY.Bytes, (DY.BytesView.pack x).view? DY.PQKem.SharedSecret.SubF = none := by
      intro _; exact DY.BytesView.view?_pack_eq_none _ _)
    (hsz : ∀ (x : F DY.Bytes) y, y ∈ kids x → sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by memo_sz) :
    PartialFunDep F (g := DY.BytesF) (MemoEntryProp i S g) :=
  partialFunDep_memo_step i S g pf fun x ih hg => by
    obtain ⟨v, sh, hpf⟩ := hnode x
    exact memoEntryProp_node (kids := kids x) (hg.trans hpf) (hnot_ss x) fun y hy => ih y (hsz x y hy)

private theorem memo_step_opaque (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F ConcretizedTerm) [DY.Bytes.SubFunction pf (concretizeAll i S g)]
    (kids : F DY.Bytes → List DY.Bytes)
    (hmemo : ∀ x, (pf x (fun y _ => gamma' i S g y)).memo =
      ((kids x).map (gamma' i S g)).flatMap (·.memo) := by intro _; rfl)
    (hsz : ∀ (x : F DY.Bytes) y, y ∈ kids x → sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by memo_sz) :
    PartialFunDep F (g := DY.BytesF) (MemoEntryProp i S g) :=
  partialFunDep_memo_step i S g pf fun x ih hg =>
    memoEntryProp_opaque (kids := kids x) hg (hmemo x) fun y hy => ih y (hsz x y hy)

local macro "sn" f:term "," k:term : term => `(memo_step_node _ _ _ $f $k)
local macro "so" f:term "," k:term : term => `(memo_step_opaque _ _ _ $f $k)

theorem memo_entry_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) : MemoEntryProp i S g t := by
  refine Symbolic.Swarm.CREF.bytes_rec_composed (MemoEntryProp i S g)
    (partialFunDep_memo_step i S g (concretizeRandom g) fun x _ hg => by
      dsimp only [concretizeRandom] at hg; by_cases h0 : x.size = 0 <;> simp only [h0, ↓reduceIte] at hg
      · intro _ _ _ hm; rw [hg] at hm; cases hm
      · exact memoEntryProp_node (kids := []) hg (DY.BytesView.view?_pack_eq_none _ _) (fun _ hy => nomatch hy))
    (sn concretizeLit, (fun _ => [])) (sn concretizeConcat, (fun x => [x.lhs, x.rhs]))
    (sn (concretizeDhPk i), (fun x => [x.sk])) (sn (concretizeDh i), (fun x => [x.pk, x.sk]))
    (sn (concretizeKdf i), (fun x => [x.salt, x.ikm])) (sn (concretizeSym i), (fun x => [x.key, x.iv, x.msg]))
    (sn concretizeTrunc, (fun x => [x.input])) (sn (concretizeVariant i), (fun x => [x.key]))
    (so (concretizeKemPk S), (fun x => [x.sk]))
    (partialFunDep_memo_step i S g (concretizeKemEncap i) fun ⟨p, e⟩ ih hg => by
      dsimp only [concretizeKemEncap] at hg
      have hk : ∀ y ∈ [p, e], MemoEntryProp i S g y := fun y hy => by
        simp at hy; rcases hy with rfl | rfl <;> exact ih _ (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
      by_cases h32 : (gamma' i S g e).bytes.length = 32 <;> simp only [h32, ↓reduceIte] at hg
      · exact memoEntryProp_node (kids := [p, e]) hg (DY.BytesView.view?_pack_eq_none _ _) hk
      · exact memoEntryProp_opaque (kids := [p, e]) hg rfl hk)
    (partialFunDep_memo_step i S g (concretizeKemSS i S) fun ⟨p, e⟩ ih hg => by
      dsimp only [concretizeKemSS] at hg
      have hp := ih p (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
      have he := ih e (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
      by_cases h32 : (gamma' i S g e).bytes.length = 32 <;> simp only [h32, ↓reduceIte] at hg
      · intro u sh' v' hmem; rw [hg] at hmem
        rcases List.mem_cons.mp hmem with ⟨rfl, rfl, rfl⟩ | hmem'
        · refine ⟨by unfold gamma; rw [hg]; rfl, fun x' hx' => ?_⟩
          have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.SharedSecret.SubF) hx'
          rw [BytesView.view_pack ({ pk := p, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes), BytesView.view_pack x'] at hv
          injection hv with heq; cases heq; exact h32
        · obtain ⟨c, hc, hcm⟩ := List.mem_flatMap.mp hmem'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> [exact hp u sh' v' hcm; exact he u sh' v' hcm]
      · exact memoEntryProp_opaque (kids := [p, e]) hg rfl (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption))
    (sn (concretizeKemRej S), (fun x => [x.sk, x.cipher]))
    (so (concretizeVk S), (fun x => [x.sk])) (so (concretizeSign S), (fun x => [x.sk, x.nonce, x.msg]))
    (so (concretizeSpqrInit S), (fun x => [x.authKey, x.params]))
    (so (concretizeSpqrSendState S), (fun x => [x.st, x.coins]))
    (so (concretizeSpqrSendKey S), (fun x => [x.st, x.coins]))
    (so (concretizeSpqrSendMsg S), (fun x => [x.st, x.coins]))
    (so (concretizeSpqrRecvState S), (fun x => [x.st, x.msg]))
    (so (concretizeSpqrRecvKey S), (fun x => [x.st, x.msg]))
    (so (concretizeSpqrChainKey S), (fun x => [x.authKey, x.params, x.idx]))
    (sn (concretizeTrWire g), (fun x => [x.senderRatchetKey, x.ciphertext, x.pqRatchet]))
    t

theorem gamma'_randTerm_32 (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) :
    (gamma' i S g (randTerm ts 32)).memo = [(randTerm ts 32, randTerm ts 32, g.σ ts 32)] ∧
      gamma i S g (randTerm ts 32) = g.σ ts 32 := by
  unfold gamma gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]; exact ⟨rfl, rfl⟩

theorem gamma_randTerm_of_ne_zero (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (rnd : DY.Random.Random DY.Bytes) (hne : rnd.size ≠ 0) :
    gamma i S g rnd.pack = g.σ rnd.timestamp rnd.size ∧ rnd.pack = randTerm rnd.timestamp rnd.size := by
  refine ⟨?_, rfl⟩; unfold gamma gamma'
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]
  dsimp only [concretizeRandom, node]; simp only [hne, ↓reduceIte]

theorem nonRandom_assumedInjective_len_ne_9 (S : OpaqueSymbolSemantics) (g : Ghost) (u : DY.Bytes)
    (hinj : assumedInjective u = true) (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes,
      u = x.pack → (gamma myInterp S g x.entropy).length = 32)
    (hlen9 : (gamma myInterp S g u).length = 9) :
    ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  have hc : ∀ {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
      (pf : DY.Bytes.PartialFunction F ConcretizedTerm) [DY.Bytes.SubFunction pf (concretizeAll myInterp S g)],
      (u.view? F).isSome = true →
      (∀ x : F DY.Bytes, u = DY.BytesView.pack x →
        (pf x (fun y _ => y.rec (concretizeAll myInterp S g))).bytes.length ≠ 9) →
      ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 :=
    fun pf _ hv hne => False.elim <| by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
      have hp := pack_of_view_eq_some hx; have hlen' := hlen9
      rw [hp] at hlen'; unfold gamma gamma' at hlen'; rw [DY.Bytes.rec_eq pf (concretizeAll myInterp S g)] at hlen'
      exact hne x hp hlen'
  rcases (assumedInjective_eq_true_iff u).mp hinj with hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · exact hc (concretizeDhPk myInterp) hdhPk fun _ _ => by dsimp only [concretizeDhPk, node]; rw [length_myInterp_dhPk]; omega
  · exact hc (concretizeDh myInterp) hdh fun _ _ => by dsimp only [concretizeDh, node]; rw [length_myInterp_dh]; omega
  · exact hc (concretizeKdf myInterp) hkdf fun _ _ => by dsimp only [concretizeKdf, node]; rw [length_hmacWith_32 (sha256CompressFunction myInterp)]; omega
  · exact hc (concretizeSym myInterp) hsym fun _ _ => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (le_length_myInterp_aesEnc _ _ _))
  · exact hc concretizeTrunc htrunc fun x _ => by dsimp only [concretizeTrunc, node]; have := List.length_take_le 8 (x.input.rec (concretizeAll myInterp S g)).bytes; omega
  · exact hc (concretizeKemEncap myInterp) hencap fun x _ => by
      dsimp only [concretizeKemEncap]; split
      · have := length_myInterp_kyberEncap_take (x.pk.rec (concretizeAll myInterp S g)).bytes (x.entropy.rec (concretizeAll myInterp S g)).bytes
        dsimp only [node]; omega
      · dsimp only [opaqueNode]; decide
  · exact hc (concretizeKemSS myInterp S) hss fun x hp => by
      dsimp only [concretizeKemSS]
      simp only [show ((x.entropy.rec (concretizeAll myInterp S g)).bytes).length = 32 from hss32 x hp, ↓reduceIte]
      dsimp only [node]; rw [length_myInterp_kyberEncap_drop]; omega

end UnsealedMemo

end Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
