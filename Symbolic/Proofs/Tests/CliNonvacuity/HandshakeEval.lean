/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps -- proof-setup: allow-public-import
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace

/-!
# Shared Handshake Setup, Pre-Key Field, and Decryption Helpers

Provides shared computable setup and pre-key field helpers (`mkRecordsComp`, `p0Fields`,
`honestPreKeyRep`, `honestSalts_msPrefix2_*`) and symbolic decryption non-match lemmas
(`zeroKey_ne_spqrSendKey`, `symDec_ne_salt`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval

open scoped DY.Libsignal.Composed

open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal.PQXDH (errToOption agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet (TRState trMsgKeys kdfCk computeMac createChain consumeMessageKey skippedSeeds spqrB2A)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step PreKeyFields PreKeyRep parsePreKeyWire preKeySpqrIndex setupPublic setupSecret
   randTerm honestSaltsOf honestKeysOf TrialCtx bobTrials trialTerms)
open Symbolic.Swarm.CREF (b1_setupPublic_6)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB o1 stA0 coins0 key0 m0 t5_length oOpk stA0Opk coins0Opk key0Opk m0Opk t5Opk_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (NetE RndE encTr rnd encSig encMsg kemDecap_kemEncap agree_comm createChain_comm dec_ok)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (mySigBytes freshBytes myKyberPubBytes myKyberSecField mkRecords)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval (decEqBytesFast)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel (wire0)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (m0Of m1Of msPrefix2 setupTrace_false_eq setupTrace_true_eq m0_next_false m0_next_true m1_next_false m1_next_true)

/-! ## Computable Setup Wrapper and Pre-Key Fields -/

@[expose] def mkRecordsComp (withOpk : Bool) : ProtocolSetup :=
  { alice := "alice", bob := "bob", withOpk := withOpk, regIdA := 10#32, regIdB := 20#32,
    spkId := 1#32, kpkId := 2#32, opkId := 3#32, kyberSecB := myKyberSecField,
    fresh := freshBytes, opaqueBytes := fun t =>
      match decEqBytesFast t (kemPk (randTerm 16 64)) with
      | isTrue _ => myKyberPubBytes
      | isFalse _ => mySigBytes }

theorem mkRecords_eq_comp (withOpk : Bool) : mkRecords withOpk = mkRecordsComp withOpk := by
  unfold mkRecords mkRecordsComp; dsimp only; congr 1; funext t
  rw [b1_setupPublic_6 _ (by show "alice" ≠ "bob"; decide)]
  cases decEqBytesFast t (kemPk (randTerm 16 64)) with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

@[expose] def p0Fields (withOpk : Bool) : PreKeyFields :=
  (parsePreKeyWire (wire0 withOpk)).get (by cases withOpk <;> decide +kernel)

theorem parsePreKeyWire_wire0 (withOpk : Bool) : parsePreKeyWire (wire0 withOpk) = some (p0Fields withOpk) :=
  (Option.some_get _).symm

@[expose] def honestPreKeyRep (withOpk : Bool) : PreKeyRep :=
  if withOpk then
    { ek := oOpk.ek, ct := oOpk.ct, msg := encMsg stA0Opk coins0Opk key0Opk m0Opk }
  else
    { ek := o1.ek, ct := o1.ct, msg := encMsg stA0 coins0 key0 m0 }

theorem p0_pkId_false : (p0Fields false).preKeyId = none := by decide +kernel
theorem p0_pkId_true : (p0Fields true).preKeyId = some 3#32 := by decide +kernel
theorem p0_spqrIdx_false : preKeySpqrIndex (p0Fields false) = 1 := by decide +kernel
theorem p0_spqrIdx_true : preKeySpqrIndex (p0Fields true) = 1 := by decide +kernel

private theorem encTr_at?_pq {tr : DY.ExecTrace} {me : DY.Participant} {stH : Nat} {st : TRState}
    {pq : DY.Bytes} {len : Nat} (hlen : tr.length = len) :
    ((encTr tr me stH st pq).at? (len + 2) : Option DY.Network.ExecEntryT) =
      some (NetE (DY.Spqr.spqrSend st.spqr (rnd (tr.length + 1) 32)).2.1) := by
  unfold encTr; dsimp only
  iterate 4 refine Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some (DY.Trace.append_le _ _) ?_
  have hl : ((tr.append (RndE 32)).append (RndE 32)).length = len + 2 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen]
  exact hl ▸ DY.Trace.at?_append _ _

private theorem honestSalts_msPrefix2_aux {b : Bool} {tr4 tr5 : DY.ExecTrace} {stH len : Nat}
    {st : TRState} {key : DY.Bytes} (h4 : DY.Libsignal.Composed.Refinement.setupTrace (mkRecords b) = tr4)
    (hm0 : (m0Of b).next tr4 = tr5) (hm1 : (m1Of b).next tr5 = encTr tr5 "alice" stH st key)
    (hm1_eq : m1Of b = .messageEncrypt "alice" stH 32 (len + 2)) (hlen : tr5.length = len)
    (hkey : (DY.Spqr.spqrSend st.spqr (rnd (len + 1) 32)).2.1 = key) :
    honestSaltsOf (mkRecords b) (msPrefix2 b) = [DY.Spqr.zeroKey, key] := by
  unfold honestSaltsOf msPrefix2
  simp only [honestKeysOf, Step.publishedSpqrKey?,
    DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx, DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx]
  rw [h4, hm0, hm1_eq]; dsimp only
  rw [show (Step.messageEncrypt "alice" stH 32 (len + 2)).next tr5 = encTr tr5 "alice" stH st key from hm1_eq ▸ hm1]
  have hat := encTr_at?_pq (tr := tr5) (me := "alice") (stH := stH) (st := st) (pq := key) hlen
  rw [hlen, hkey] at hat
  simp only [hlen, show ¬(len + 2 = len + 3) by omega, ↓reduceIte, DY.Trace.getMessageSentAt_eq_1, hat]; rfl

theorem honestSalts_msPrefix2_false : honestSaltsOf (mkRecords false) (msPrefix2 false) = [DY.Spqr.zeroKey, key0] :=
  honestSalts_msPrefix2_aux setupTrace_false_eq m0_next_false m1_next_false rfl t5_length rfl

theorem honestSalts_msPrefix2_true : honestSaltsOf (mkRecords true) (msPrefix2 true) = [DY.Spqr.zeroKey, key0Opk] :=
  honestSalts_msPrefix2_aux setupTrace_true_eq m0_next_true m1_next_true rfl t5Opk_length rfl

/-! ## Symbolic Decryption Helpers and Shared Handshake Trial Context -/

section UnsealHelpers
unseal DY.Bytes

theorem zeroKey_ne_spqrSendKey (st coins : DY.Bytes) : DY.Spqr.zeroKey ≠ (DY.Spqr.spqrSend st coins).2.1 := by
  intro h
  have h1 := congrArg (fun b => (b.view? DY.Literal.Literal.SubF).isSome) h
  have hz : (DY.Spqr.zeroKey.view? DY.Literal.Literal.SubF).isSome = true := by
    simp only [DY.Spqr.zeroKey, DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes, DY.BytesView.view_pack]; rfl
  rw [hz] at h1; dsimp only [DY.Spqr.spqrSend] at h1
  rcases hst : st.view? DY.Spqr.InitState.SubF with _ | ⟨⟨authKey, params⟩⟩ <;> simp only [hst] at h1
  · rw [DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF ({ st := st, coins := coins } : DY.Spqr.SendKey.SubF DY.Bytes)] at h1
    exact Bool.noConfusion h1
  · rw [DY.Spqr.spqrChainKey, DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ authKey := authKey, params := params, idx := DY.Spqr.encodeSpqrIndexTerm 1 } : DY.Spqr.ChainKey.SubF DY.Bytes)] at h1
    exact Bool.noConfusion h1

theorem symDec_ne_salt {stS : TRState} {coins salt pq m : DY.Bytes} (hne : salt ≠ pq) :
    DY.SymEnc.symDec (trMsgKeys salt (kdfCk stS.cks).2).cipherKey (trMsgKeys salt (kdfCk stS.cks).2).iv
      (encSig stS coins pq m).ciphertext = none := by
  dsimp only [encSig, DY.SymEnc.symDec, DY.SymEnc.symEnc, DY.SymEnc.instCanSymEncBytes]
  rw [DY.BytesView.view_pack]; simp only [ite_eq_right_iff]; rintro ⟨hck, _⟩
  apply False.elim (hne ?_)
  have h1 := congrArg (fun b : DY.Bytes => b.view? DY.KdfExtract.KdfExtract.SubF) hck
  simp only [trMsgKeys, DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hmac,
    DY.KdfExtract.kdfExtract, DY.BytesView.view_pack, Option.some.injEq, DY.KdfExtract.KdfExtract.SubF.mk.injEq] at h1
  have h2 := congrArg (fun b : DY.Bytes => b.view? DY.KdfExtract.KdfExtract.SubF) h1.1
  simp only [DY.BytesView.view_pack, Option.some.injEq, DY.KdfExtract.KdfExtract.SubF.mk.injEq] at h2
  exact h2.1

end UnsealHelpers

@[expose] def bobCtxOf (keys : DY.Libsignal.PQXDH.HandshakeKeys) (stA : TRState) (key : DY.Bytes) : TrialCtx :=
  { peerIk := serializedIk (dhPk ikA), myIk := serializedIk (dhPk ikB),
    extra := [keys.rk, keys.ck, keys.pqr, stA.cks, (kdfCk stA.cks).1],
    ownSalts := [key], seed? := some (kdfCk stA.cks).2 }

@[expose] def bobTrialTermsOf (keys : DY.Libsignal.PQXDH.HandshakeKeys) (stA : TRState)
    (coins key m : DY.Bytes) : List DY.Bytes :=
  let seed := (kdfCk stA.cks).2
  let wire := (encSig stA coins key m).wire
  let mk0 := trMsgKeys DY.Spqr.zeroKey seed
  let mk1 := trMsgKeys key seed
  [keys.rk, keys.ck, keys.pqr, stA.cks, (kdfCk stA.cks).1, mk0.cipherKey, mk0.macKey, mk0.iv,
   computeMac mk0.macKey (serializedIk (dhPk ikA)) (serializedIk (dhPk ikB)) wire,
   mk1.cipherKey, mk1.macKey, mk1.iv,
   computeMac mk1.macKey (serializedIk (dhPk ikA)) (serializedIk (dhPk ikB)) wire, m]

theorem bobTrials_honest_or_nil {r : ProtocolSetup} {tr : DY.ExecTrace} {pf : PreKeyFields}
    {rep : PreKeyRep} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {stA : TRState}
    {dhsA coins key pqm m : DY.Bytes} {ekTs entTs : Nat} {opk : Option DY.Bytes} {st' : DY.Bytes}
    (hspqr : preKeySpqrIndex pf = 1) (hpub0 : setupPublic r 0 = dhPk ikA)
    (hpub2 : setupPublic r 2 = dhPk ikB) (hsec1 : setupSecret r 1 = ikB)
    (hsec2 : setupSecret r 2 = spkB) (hsec4 : setupSecret r 4 = pqskB)
    (hopk : (match pf.preKeyId with
      | none => some none
      | some id => if r.withOpk && (id == r.opkId) then some (some r.opkSecTerm) else none) = some opk)
    (hek : rep.ek = dhPk (rnd ekTs 32))
    (hct : rep.ct = (DY.PQKem.kemEncap (kemPk pqskB) (rnd entTs 32)).1)
    (hkeys : pqxdhKdf (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (rnd ekTs 32))
      (agree (dhPk spkB) (rnd ekTs 32)) (opk.map fun s => agree (dhPk s) (rnd ekTs 32))
      (DY.PQKem.kemEncap (kemPk pqskB) (rnd entTs 32)).2) = keys)
    (hdhs : (encSig stA coins key m).ratchetKey = dhPk dhsA)
    (hcks : (createChain keys.rk (dhPk spkB) dhsA).2 = stA.cks)
    (hcnt : (encSig stA coins key m).counter = 0)
    (hpqm : (encSig stA coins key m).pqRatchet = pqm)
    (hrecv : DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A) pqm 1 = some (st', key)) :
    bobTrials r tr pf rep (encSig stA coins key m) = [] ∨
    bobTrials r tr pf rep (encSig stA coins key m) = [bobCtxOf keys stA key] := by
  unfold bobTrials DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm
  have hopk_dh : Option.map (agree (dhPk (rnd ekTs 32))) opk =
      opk.map fun s => agree (dhPk s) (rnd ekTs 32) := by
    cases opk with | none => rfl | some s => exact congrArg some (agree_comm (rnd ekTs 32) s)
  rcases hpid : pf.preKeyId with _ | id <;> simp only [hpid] at hopk ⊢ <;>
    (first | (injection hopk with hopk; rw [← hopk] at hkeys hopk_dh) | (rw [hopk]; dsimp only)
     rw [hspqr]; split
     · exact .inl rfl
     · right
       rw [hpub0, hpub2, hsec1, hsec2, hsec4, hct, kemDecap_kemEncap]; dsimp only [errToOption, Option.getD]
       rw [hek, agree_comm ikA spkB, agree_comm (rnd ekTs 32) ikB, agree_comm (rnd ekTs 32) spkB,
         hopk_dh, hkeys, hdhs, createChain_comm keys.rk dhsA spkB, hcks, hcnt, hpqm]
       dsimp only [consumeMessageKey, skippedSeeds, List.append_nil]; rw [hrecv]; rfl)

theorem bobTrialTermsOf_eq (keys : DY.Libsignal.PQXDH.HandshakeKeys) (stA : TRState) (coins m : DY.Bytes) :
    let key := (DY.Spqr.spqrSend stA.spqr coins).2.1
    [bobCtxOf keys stA key].flatMap (trialTerms [DY.Spqr.zeroKey, key] (encSig stA coins key m)) =
      bobTrialTermsOf keys stA coins key m := by
  intro key; unfold bobCtxOf trialTerms bobTrialTermsOf
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [symDec_ne_salt (zeroKey_ne_spqrSendKey stA.spqr coins), dec_ok rfl]; rfl

@[expose] def storedSecretsBase : List DY.Bytes :=
  [DY.Comparse.serialize ({ participant := "alice", state := { kind := .identity, sk := ikA } } :
     DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState),
   DY.Comparse.serialize ({ participant := "bob", state := { kind := .identity, sk := ikB } } :
     DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState),
   DY.Comparse.serialize ({ participant := "bob", state := { kind := .signedPrekey, sk := spkB } } :
     DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState),
   DY.Comparse.serialize ({ participant := "bob", state := { kind := .pqPrekey, sk := pqskB } } :
     DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)]

end Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval
