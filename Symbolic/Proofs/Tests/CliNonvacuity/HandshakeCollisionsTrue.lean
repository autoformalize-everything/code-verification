/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval -- proof-setup: allow-public-import
import all DY.ALaCarte.Basic
import all DY.ALaCarte.Ordering
import all DY.Misc.Instances
import all DY.Bytes.Basic
import all Comparse.Basic
import all Comparse.Formats.Basic
import all Comparse.Formats.Derived
import all DY.Comparse
import all DY.Trace.Basic
import all DY.Trace.Monad
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState
import all DY.Actions.ProtocolEvent
import all DY.Actions.Random
import all Init.Data.Array.Attach
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake

/-!
# Bob Session-Start Non-Collision for `withOpk`

Discharges `¬ BobSessionStartCollidesOrImplicitRejectsOn` for the `withOpk = true` PQXDH + Triple
Ratchet handshake trace via certified table checkers and `decide +kernel`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue

open DY.Libsignal.PQXDH (PQXDHState)
open DY.PersistentLocalState (LocalState)

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open _root_.Comparse.NonExtensibleMessageFormat (bool uint32)
open DY.Literal (literalToBytes)
open DY.DiffieHellman (dhPk)
open DY.KdfExtract (kdfExtract)
open DY.SymEnc (symEnc symDec)
open DY.Trunc (trunc8)
open DY.X25519 (x25519TorsionVariant normalizeX25519Key)
open DY.PQKem (kemPk kemEncap kemDecap)
open DY.Spqr (spqrInit spqrChainKey spqrSend spqrRecv)
open DY.Libsignal.TripleRatchet (parseTrSignalMsg)
open DY.Libsignal.Composed.Refinement
  (setupPublic setupSecret setupSent setupRandoms storedStates storedSecrets bobTrials trialTerms
   runTrace honestSaltsOf BobSessionStartCollidesOrImplicitRejectsOn)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (opkB keysOpk dhsAOpk oOpk stA0Opk stA1Opk coins0Opk key0Opk m0Opk t6Opk recv7Opk)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSig encMsg parse_encMsg)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp mkRecords mySem)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (noBobStartCollisionBool not_bobSessionStartCollidesOrImplicitRejectsOn_check)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (msPrefix2 mySem_eq_comp ghostOf visPrefix2Comp setupTrace_true_eq runTrace_msPrefix2_true)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval
  (p0Fields honestPreKeyRep p0_pkId_true p0_spqrIdx_true honestSalts_msPrefix2_true
   bobCtxOf bobTrialTermsOf bobTrials_honest_or_nil bobTrialTermsOf_eq storedSecretsBase)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake (hsTrue_sound gamma_comp_eq_hsTrueGamma)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
  (noMemoCollisionBool_of_hsTableBool noMacForgeryBool_of_tableBool)

private theorem bobTrials_true_or_nil (tr : DY.ExecTrace) :
    bobTrials (mkRecords true) tr (p0Fields true) (honestPreKeyRep true) (encSig stA0Opk coins0Opk key0Opk m0Opk) = [] ∨
    bobTrials (mkRecords true) tr (p0Fields true) (honestPreKeyRep true)
      (encSig stA0Opk coins0Opk key0Opk m0Opk) = [bobCtxOf keysOpk stA0Opk key0Opk] :=
  bobTrials_honest_or_nil (dhsA := dhsAOpk) (ekTs := 26) (entTs := 27) (opk := some opkB) p0_spqrIdx_true
    (by unfold setupPublic setupSent; rw [setupTrace_true_eq]; rfl)
    (by unfold setupPublic setupSent; rw [setupTrace_true_eq]; rfl)
    (by unfold setupSecret setupRandoms; rw [setupTrace_true_eq]; rfl)
    (by unfold setupSecret setupRandoms; rw [setupTrace_true_eq]; rfl)
    (by unfold setupSecret setupRandoms; rw [setupTrace_true_eq]; rfl)
    (by rw [p0_pkId_true]; unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.opkSecTerm setupSecret setupRandoms
        rw [setupTrace_true_eq]; rfl)
    rfl rfl rfl rfl rfl rfl rfl recv7Opk

theorem not_bobStartCollides_true :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn myInterp (mkRecords true) (mySem true)
        (ghostOf true) (runTrace (mkRecords true) (msPrefix2 true)) (visPrefix2Comp true)
        (honestSaltsOf (mkRecords true) (msPrefix2 true)) (p0Fields true) (honestPreKeyRep true) :=
  not_bobSessionStartCollidesOrImplicitRejectsOn_check <| by
    unfold noBobStartCollisionBool
    have hst : storedStates (mkRecords true) t6Opk =
        [{ participant := "alice", state := stA0Opk }, { participant := "alice", state := stA1Opk }] := by
      unfold storedStates; rw [setupTrace_true_eq]; rfl
    have hsec : storedSecrets t6Opk = storedSecretsBase ++
        [DY.Comparse.serialize ({ participant := "bob", state := { kind := .oneTimePrekey, sk := opkB } } :
          LocalState PQXDHState)] := rfl
    rw [runTrace_msPrefix2_true, honestSalts_msPrefix2_true,
      show parseTrSignalMsg (honestPreKeyRep true).msg = some (encSig stA0Opk coins0Opk key0Opk m0Opk) from parse_encMsg stA0Opk coins0Opk key0Opk m0Opk,
      mySem_eq_comp true]
    dsimp only
    rcases bobTrials_true_or_nil t6Opk with hbt | hbt <;>
      (rw [hbt, Bool.and_eq_true]
       try rw [List.flatMap_nil, List.append_nil]
       try rw [show [bobCtxOf keysOpk stA0Opk key0Opk].flatMap (trialTerms [DY.Spqr.zeroKey, key0Opk]
           (encSig stA0Opk coins0Opk key0Opk m0Opk)) = bobTrialTermsOf keysOpk stA0Opk coins0Opk key0Opk m0Opk from
         bobTrialTermsOf_eq keysOpk stA0Opk coins0Opk m0Opk]
       exact ⟨noMemoCollisionBool_of_hsTableBool hsTrue_sound gamma_comp_eq_hsTrueGamma
           hst (by rfl : _ = [oOpk.ek, oOpk.ct, encMsg stA0Opk coins0Opk key0Opk m0Opk]) hsec rfl (by decide +kernel),
         noMacForgeryBool_of_tableBool gamma_comp_eq_hsTrueGamma (by decide +kernel)⟩)

theorem attackerKnows_torsionVariant_bridge (v : Fin 4) (t : Fin 8) (tr : DY.ExecTrace) (k : DY.Bytes)
    (hak : k.AttackerKnows tr) : (x25519TorsionVariant k v t).AttackerKnows tr :=
  DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ tr ⟨k, v, t, rfl, hak⟩

theorem symEnc_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.SymEnc.symEnc.attackerKnowledge.pred p out = (∃ key iv msg, out = symEnc key iv msg ∧ p key ∧ p iv ∧ p msg) := by rfl
theorem symDec_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.SymEnc.symDec.attackerKnowledge.pred p out = (∃ key iv ct, some out = symDec key iv ct ∧ p key ∧ p iv ∧ p ct) := by rfl
theorem trunc8_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Trunc.trunc8.attackerKnowledge.pred p out = (∃ inp, out = trunc8 inp ∧ p inp) := by rfl
theorem x25519Variant_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.X25519.x25519Variant.attackerKnowledge.pred p out =
      (∃ key v t, out = x25519TorsionVariant key v t ∧ p key) := by rfl
theorem x25519VariantKey_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    normalizeX25519Key.attackerKnowledge.pred p out =
      (∃ x : DY.X25519.Variant.SubF DY.Bytes, p x.pack ∧ out = x.key) := by rfl
theorem kemPk_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.PQKem.kemPk.attackerKnowledge.pred p out = (∃ sk, out = kemPk sk ∧ p sk) := by rfl
theorem kemEncapCipher_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.PQKem.kemEncapCipher.attackerKnowledge.pred p out =
      (∃ pk entropy rhs, (out, rhs) = kemEncap pk entropy ∧ p pk ∧ p entropy) := by rfl
theorem kemEncapSS_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.PQKem.kemEncapSS.attackerKnowledge.pred p out =
      (∃ pk entropy lhs, (lhs, out) = kemEncap pk entropy ∧ p pk ∧ p entropy) := by rfl
theorem kemDecap_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.PQKem.kemDecap.attackerKnowledge.pred p out = (∃ sk cipher, some out = kemDecap sk cipher ∧ p sk ∧ p cipher) := by rfl
theorem spqrInit_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    spqrInit.attackerKnowledge.pred p out = (∃ authKey params, out = spqrInit authKey params ∧ p authKey ∧ p params) := by rfl
theorem spqrChainKey_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    spqrChainKey.attackerKnowledge.pred p out =
      (∃ authKey params idx, out = spqrChainKey authKey params idx ∧ p authKey ∧ p params ∧ p idx) := by rfl
theorem spqrSendState_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrSendState.attackerKnowledge.pred p out =
      (∃ st coins, out = (spqrSend st coins).1 ∧ p st ∧ p coins) := by rfl
theorem spqrSendKey_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrSendKey.attackerKnowledge.pred p out =
      (∃ st coins, out = (spqrSend st coins).2.1 ∧ p st ∧ p coins) := by rfl
theorem spqrSendMsg_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrSendMsg.attackerKnowledge.pred p out =
      (∃ st coins, out = (spqrSend st coins).2.2 ∧ p st ∧ p coins) := by rfl
theorem spqrRecvState_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrRecvState.attackerKnowledge.pred p out =
      (∃ st msg idx r, spqrRecv st msg idx = some r ∧ out = r.1 ∧ p st ∧ p msg) := by rfl
theorem spqrRecvKey_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrRecvKey.attackerKnowledge.pred p out =
      (∃ st msg idx r, spqrRecv st msg idx = some r ∧ out = r.2 ∧ p st ∧ p msg) := by rfl
theorem spqrStateArg_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrStateArg.attackerKnowledge.pred p out =
      ((∃ x : DY.Spqr.InitState.SubF DY.Bytes, p x.pack ∧ (out = x.authKey ∨ out = x.params)) ∨
       (∃ x : DY.Spqr.SendState.SubF DY.Bytes, p x.pack ∧ (out = x.st ∨ out = x.coins)) ∨
       (∃ x : DY.Spqr.RecvState.SubF DY.Bytes, p x.pack ∧ (out = x.st ∨ out = x.msg))) := by rfl
theorem trWireMsg_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.TrWire.trWireMsg.attackerKnowledge.pred p out = (∃ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
        out = x.pack ∧ p x.senderRatchetKey ∧ p x.ciphertext ∧ p x.pqRatchet) := by rfl
theorem trWireMsgArg_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.TrWire.trWireMsgArg.attackerKnowledge.pred p out = (∃ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
        p x.pack ∧ (out = x.senderRatchetKey ∨ out = x.ciphertext ∨ out = x.pqRatchet)) := by rfl

theorem bool_serialize_singleton_head (b : Bool) : ∃ ba : ByteArray, ba.size = 1 ∧
      ba = (if b then ⟨#[1]⟩ else ⟨#[0]⟩) ∧ (bool (Bytes := DY.Bytes)).serialize b = [literalToBytes ba] := by
  unfold Comparse.NonExtensibleMessageFormat.bool
  exact ⟨_, @Subtype.prop ByteArray (fun a => a.size = 1) _, by cases b <;> decide +kernel, rfl⟩

theorem uint32_serialize_singleton_head (x : UInt32) (hx : x = 0 ∨ x = 1 ∨ x = 2) : ∃ ba : ByteArray, ba.size = 4 ∧
      (ba = ⟨#[0, 0, 0, 0]⟩ ∨ ba = ⟨#[0, 0, 0, 1]⟩ ∨ ba = ⟨#[1, 0, 0, 0]⟩ ∨
       ba = ⟨#[0, 0, 0, 2]⟩ ∨ ba = ⟨#[2, 0, 0, 0]⟩) ∧
      (uint32 (Bytes := DY.Bytes)).serialize x = [literalToBytes ba] := by
  unfold uint32
  refine ⟨_, @Subtype.prop ByteArray (fun a => a.size = 4) _, ?_, rfl⟩
  rcases hx with rfl | rfl | rfl <;> decide +kernel

unseal DY.Bytes in
theorem variant_view?_none (k : DY.Bytes) (v : Fin 4) (t : Fin 8) :
    let x := (({ key := k, variation := v, torsion := t } : DY.X25519.Variant.SubF DY.Bytes).pack)
    x.view? DY.Random.Random = none ∧ x.view? DY.DiffieHellman.DhPk.SubF = none ∧
    x.view? DY.DiffieHellman.Dh.SubF = none ∧ x.view? DY.KdfExtract.KdfExtract.SubF = none ∧
    x.view? DY.SymEnc.Enc.SubF = none ∧ x.view? DY.Trunc.Trunc8.SubF = none ∧
    x.view? DY.PQKem.Encap.SubF = none ∧ x.view? DY.PQKem.SharedSecret.SubF = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

unseal DY.Bytes in
theorem randTerm_zero_view? (ts : Nat) :
    let x := (({ timestamp := ts, size := 0 } : DY.Random.Random DY.Bytes).pack)
    x.view? DY.Random.Random = some { timestamp := ts, size := 0 } ∧ x.view? DY.DiffieHellman.DhPk.SubF = none ∧
    x.view? DY.DiffieHellman.Dh.SubF = none ∧ x.view? DY.KdfExtract.KdfExtract.SubF = none ∧
    x.view? DY.SymEnc.Enc.SubF = none ∧ x.view? DY.Trunc.Trunc8.SubF = none ∧
    x.view? DY.PQKem.Encap.SubF = none ∧ x.view? DY.PQKem.SharedSecret.SubF = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dhPk_ne_kdfExtract (x s m : DY.Bytes) : dhPk x ≠ kdfExtract s m := by intro h; cases h
theorem dh_pack_ne_kdfExtract (a b s m : DY.Bytes) :
    ({ pk := a, sk := b } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack ≠ kdfExtract s m := by intro h; cases h
theorem trunc8_ne_kdfExtract (a s m : DY.Bytes) : trunc8 a ≠ kdfExtract s m := by intro h; cases h

end Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
