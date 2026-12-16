/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Tests.Nonvacuity.SetupTrace
public import Symbolic.Proofs.Tests.CliNonvacuity.Defs
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Provisioning Setup, Plaintexts, and `keySetupTrace` Reachability

Defines uniform output-length lemmas for `myInterp` on `assumedInjective` primitives, the concrete
`ProtocolSetup`, `OpaqueSymbolSemantics`, and 9-byte ASCII plaintexts (`pt0`, `pt1`, `ptReply0`,
`pt2`) shared across the CLI non-vacuity suite, `not_kyberMismatch_myInterp`, and
`cliReachable_keySetupTrace`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Witness

open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (x25519AgreementSymbol x25519PublicKeySymbol aesCbcEncryptSymbol)
open CryptoGames.CBC (bytesToBlock)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcEncrypt)
open DY.Libsignal.Composed.Refinement.ProtocolSetup (pqpkPubTerm)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol kyberDecapsSymbol)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost GhostAndSemMatchSetup MatchesEventsAt
   ProtocolSetupWF PreKeyFields PreKeyRep KyberMismatchOn kyberEncapsBytes kyberDecapsBytes
   gamma concretizeAll concretizeRandom concretizeLit concretizeConcat
   concretizeKemPk concretizeSign node ofByteArray setupRandomsAt setupPublic slice randTerm)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli HooksMatchInterpretation ModelAgree CliTraces)
open Symbolic.Tests.Nonvacuity (keySetupTrace)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs
  (CliTraceReachableProof modelRunWF_nil invertsGuarded_of_noInverts)
open Symbolic.Proofs.Tests.Refinement.Cli (cliWitnessInterp_contracts cliWitnessHooks_agree)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli (externContractsHoldCli_of_x25519_hmac)
open Symbolic.Swarm.CREF
  (compSemOf b1_setupRandomsAt_eq b1_setupPublic_5 b1_setupPublic_6 b1_setupPublic_7)
open Symbolic.Swarm.CREF.Cli
  (interpOfParams interpOfParams_other externContractsHoldCli_interpOfParams modelAgree_interpOfParams)

private theorem myBaseInterp_contracts : ExternContractsHoldCli myBaseInterp :=
  externContractsHoldCli_of_x25519_hmac cliWitnessInterp_contracts
    (myBaseInterp_other (by decide)) (myBaseInterp_other (by decide))
    (myBaseInterp_other (by decide)) (myBaseInterp_other (by decide))
    (fun pt k iv => by
      change CryptoGames.LibsignalSession.aesCbcDecrypt xorBlock (bytesToKey32 k) (bytesToBlock iv)
        (aesCbcEncrypt xorBlock (bytesToKey32 k) (bytesToBlock iv) pt) = some pt
      rw [aesCbcEncrypt_eq_byteSpecs, aesCbcDecrypt_eq_byteSpecs]
      exact ByteSpecs.cbcDecRaw_correct xorBlock_involutive _ _ (⟨pt, rfl⟩ : ByteSpecs.Plain pt.length))
    (fun c _ _ p _ _ hdec => congrArg some (aesCbcEncrypt_of_decrypt_xor c p _ _ hdec))

theorem myInterp_contracts : ExternContractsHoldCli myInterp :=
  externContractsHoldCli_interpOfParams myParams myBaseInterp_contracts

theorem myHooks_agree : HooksMatchInterpretation myInterp myHooks := by
  change ModelAgree (interpOfParams myBaseInterp myParams) myParams; rw [modelAgree_interpOfParams]
  change HooksMatchInterpretation myBaseInterp myHooks; rcases cliWitnessHooks_agree with ⟨_, _, _, hx, hpk, _, _⟩
  exact ⟨rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun a b => by rw [myBaseInterp_other (by decide)]; exact hx a b,
    fun a => by rw [myBaseInterp_other (by decide)]; exact hpk a, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Uniform Output Lengths of `myInterp` on `assumedInjective` Primitives -/

theorem length_myInterp_dhPk (s : ByteString) : ((myInterp x25519PublicKeySymbol [s]).getD []).length = 32 := by
  rw [myInterp, interpOfParams_other _ _ _ _ (by decide), myBaseInterp_other (by decide)]
  exact myBaseInterp_contracts.1.x25519_public_key_length s

theorem length_myInterp_dh (s p : ByteString) : ((myInterp x25519AgreementSymbol [s, p]).getD []).length = 32 := by
  rw [myInterp, interpOfParams_other _ _ _ _ (by decide), myBaseInterp_other (by decide)]
  exact myBaseInterp_contracts.1.x25519_agreement_length s p

theorem le_length_myInterp_aesEnc (m k iv : ByteString) :
    16 ≤ ((myInterp aesCbcEncryptSymbol [m, k, iv]).getD []).length := by
  rw [myInterp, interpOfParams_other _ _ _ _ (by decide)]; exact le_length_aesCbcEncrypt xorBlock _ _ m

theorem length_myInterp_kyberEncap_take (pk e : ByteString) :
    (((myInterp kyberEncapsSymbol [pk, e]).getD []).take 1568).length = 1568 := by
  rw [myInterp, interpOfParams_other _ _ _ _ (by decide)]
  change ((myKyberCt pk e ++ myKyberSsFromRand pk e).take 1568).length = 1568
  simp only [List.length_take, List.length_append, length_myKyberCt, length_myKyberSsFromRand]; omega

theorem length_myInterp_kyberEncap_drop (pk e : ByteString) :
    (((myInterp kyberEncapsSymbol [pk, e]).getD []).drop 1568).length = 32 := by
  rw [myInterp, interpOfParams_other _ _ _ _ (by decide)]
  change ((myKyberCt pk e ++ myKyberSsFromRand pk e).drop 1568).length = 32
  simp only [List.length_drop, List.length_append, length_myKyberCt, length_myKyberSsFromRand]

/-! ## Provisioning `ProtocolSetup`, `OpaqueSymbolSemantics`, Plaintexts, and `not_kyberMismatch_myInterp` -/

@[expose] def mySigBytes : HwBytes := 1#8 :: List.replicate 63 0#8
@[expose] def mySigVec : List.Vector (BitVec 8) 64 := ⟨mySigBytes, rfl⟩

@[expose] def freshByte (ts : Nat) : BitVec 8 :=
  if ts = 5 then 9#8 else if ts = 26 then 94#8 else BitVec.ofNat 8 (ts % 96 + 1)

@[expose] def freshBytes (ts n : Nat) : HwBytes := List.replicate n (freshByte ts)

theorem freshBytes_byte_le (ts n : Nat) {b : BitVec 8} (hb : b ∈ freshBytes ts n) : b.toNat ≤ 96 := by
  rcases (List.mem_replicate.mp hb) with ⟨_, rfl⟩
  unfold freshByte; split; · decide
  · split; · decide
    · simp only [BitVec.toNat_ofNat]; omega

theorem not_mem_109_freshBytes (ts n : Nat) : (109#8 : BitVec 8) ∉ freshBytes ts n := fun h => by
  have := freshBytes_byte_le ts n h; have : (109#8 : BitVec 8).toNat = 109 := rfl; omega

/-- 9-byte printable ASCII plaintext starting with `'m'` (`109#8`), disjoint in byte values from
all coin draws (`<= 96`) and distinct in length from 8-byte tags, 16-byte blocks, and 32-byte keys. -/
@[expose] def pt0 : HwBytes := [109#8, 48#8, 48#8, 48#8, 48#8, 48#8, 48#8, 48#8, 49#8]
@[expose] def pt1 : HwBytes := [109#8, 48#8, 48#8, 48#8, 48#8, 48#8, 48#8, 48#8, 50#8]
@[expose] def ptReply0 : HwBytes := [109#8, 48#8, 48#8, 48#8, 48#8, 48#8, 48#8, 48#8, 51#8]
@[expose] def pt2 : HwBytes := [109#8, 48#8, 48#8, 48#8, 48#8, 48#8, 48#8, 48#8, 52#8]

@[expose] def myKyberPubBytes : HwBytes := List.replicate 1568 0x77#8
@[expose] def myKyberSecField : HwBytes :=
  List.replicate 1537 0#8 ++ myKyberPubBytes ++ List.replicate 64 0#8

@[expose] def mkRecords (withOpk : Bool) : ProtocolSetup :=
  let dummy : ProtocolSetup :=
    { alice := "alice", bob := "bob", withOpk := withOpk
      regIdA := 10#32, regIdB := 20#32, spkId := 1#32, kpkId := 2#32, opkId := 3#32
      kyberSecB := myKyberSecField, fresh := freshBytes, opaqueBytes := fun _ => [] }
  let pk6 := setupPublic dummy 6
  { dummy with opaqueBytes := fun t => if t = pk6 then myKyberPubBytes else mySigBytes }

private theorem mkRecords_opaqueBytes (withOpk : Bool) (t : DY.Bytes) :
    (mkRecords withOpk).opaqueBytes t =
      if t = DY.PQKem.kemPk (randTerm 16 64) then myKyberPubBytes else mySigBytes := by
  dsimp only [mkRecords]; rw [b1_setupPublic_6 _ (by show "alice" ≠ "bob"; decide)]

theorem mkRecords_opaqueBytes_6 (withOpk : Bool) :
    (mkRecords withOpk).opaqueBytes (setupPublic (mkRecords withOpk) 6) = myKyberPubBytes := by
  rw [mkRecords_opaqueBytes, b1_setupPublic_6 _ (by show "alice" ≠ "bob"; decide)]
  simp only [↓reduceIte]

theorem mkRecords_wf (withOpk : Bool) : ProtocolSetupWF (mkRecords withOpk) := by
  have hNe : (mkRecords withOpk).alice ≠ (mkRecords withOpk).bob := by show "alice" ≠ "bob"; decide
  have hne : ∀ sk n m s, DY.Signature.sign sk n m ≠ DY.PQKem.kemPk s := fun _ _ _ _ h =>
    DY.BytesView.pack_ne_pack_of_proj_none (F1 := DY.Signature.Sign.SubF) (F2 := DY.PQKem.Pk.SubF) h
  have o5 : (mkRecords withOpk).opaqueBytes (setupPublic (mkRecords withOpk) 5) = mySigBytes := by
    rw [mkRecords_opaqueBytes, b1_setupPublic_5 _ hNe]; simp only [hne, ↓reduceIte]
  have o6 := mkRecords_opaqueBytes_6 withOpk
  have o7 : (mkRecords withOpk).opaqueBytes (setupPublic (mkRecords withOpk) 7) = mySigBytes := by
    rw [mkRecords_opaqueBytes, b1_setupPublic_7 _ hNe]; simp only [hne, ↓reduceIte]
  refine ⟨hNe, fun _ _ => List.length_replicate,
    by rw [b1_setupRandomsAt_eq _ hNe]; cases withOpk <;> decide,
    by dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm]; rw [o5]; decide,
    by dsimp only [pqpkPubTerm]; rw [o6]; exact List.length_replicate,
    by dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]; rw [o7]; decide,
    by dsimp only [mkRecords, myKyberSecField, myKyberPubBytes]
       simp only [List.length_append, List.length_replicate], ?_⟩
  unfold slice pqpkPubTerm; rw [o6]
  show (myKyberSecField.drop 1537).take 1568 = myKyberPubBytes
  unfold myKyberSecField
  rw [List.append_assoc, List.drop_left' List.length_replicate,
    List.take_left' (by simp only [myKyberPubBytes, List.length_replicate])]

theorem not_kyberMismatchOn_myInterp (withOpk : Bool) (S : OpaqueSymbolSemantics)
    (g : Ghost) (p : PreKeyFields) (x : PreKeyRep) :
    ¬ KyberMismatchOn myInterp (mkRecords withOpk) S g p x := by
  rintro ⟨eTerm, ct, ss, _, he32, _, henc, hndec⟩
  set e := gamma myInterp S g eTerm
  unfold kyberEncapsBytes pqpkPubTerm at henc
  rw [mkRecords_opaqueBytes_6, myInterp,
    interpOfParams_other myBaseInterp myParams kyberEncapsSymbol [myKyberPubBytes, e] (by decide)] at henc
  change some ((myKyberCt myKyberPubBytes e ++ myKyberSsFromRand myKyberPubBytes e).take 1568,
      (myKyberCt myKyberPubBytes e ++ myKyberSsFromRand myKyberPubBytes e).drop 1568) =
      some (ct, ss) at henc
  rw [List.take_left' (length_myKyberCt _ _), List.drop_left' (length_myKyberCt _ _)] at henc
  injection henc with hpair; injection hpair with hct hss; subst hct hss
  apply hndec; unfold kyberDecapsBytes
  rw [myInterp, interpOfParams_other myBaseInterp myParams kyberDecapsSymbol _ (by decide)]
  change some (myKyberDecapRaw (myKyberSecField.drop 1) (myKyberCt myKyberPubBytes e)) =
    some (myKyberSsFromRand myKyberPubBytes e)
  apply congrArg some; unfold myKyberDecapRaw myKyberSsFromRand
  have hr : ((myKyberCt myKyberPubBytes e).drop 1 ++ List.replicate 32 0#8).take 32 =
      (e ++ List.replicate 32 0#8).take 32 := by
    unfold myKyberCt
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.take_left' he32]
    rw [List.append_assoc, List.append_assoc, List.take_left' he32]
  have hp : ((myKyberSecField.drop 1).drop 1536 ++ List.replicate 32 0#8).take 32 =
      (myKyberPubBytes ++ List.replicate 32 0#8).take 32 := by
    have hlen : 32 ≤ myKyberPubBytes.length := by
      simp only [myKyberPubBytes, List.length_replicate]; omega
    rw [List.drop_drop]
    show (myKyberSecField.drop 1537 ++ List.replicate 32 0#8).take 32 = _
    unfold myKyberSecField
    rw [List.append_assoc, List.drop_left' List.length_replicate,
      List.append_assoc, List.take_append_of_le_length hlen, List.take_append_of_le_length hlen]
  rw [hr, hp]

/-- Expands a 32-byte symbolic `messageEncrypt` SPQR coin slice to the 64-byte repeated-byte coin
slice consumed by SPQR V1 ML-KEM-768 keypair generation on initial sends. -/
@[expose] def padSendCoins (c : HwBytes) : HwBytes := if c.length = 32 then c ++ c else c

@[expose] def padCompSemOf (i : ExternInterpretation) (r : ProtocolSetup) : OpaqueSymbolSemantics :=
  let base := compSemOf i r
  { base with
    sendState := fun st c => base.sendState st (padSendCoins c)
    sendKey := fun st c => base.sendKey st (padSendCoins c)
    sendMsg := fun st c => base.sendMsg st (padSendCoins c) }

@[expose] def mySem (withOpk : Bool) : OpaqueSymbolSemantics := padCompSemOf myInterp (mkRecords withOpk)

private theorem gamma_sign_concat_lit (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (sk nonce : DY.Bytes) (b : ByteArray) (r : DY.Bytes) :
    gamma i S g (DY.Signature.sign sk nonce (DY.Concat.concat (DY.Literal.literalToBytes b) r)) =
      S.sign (gamma i S g sk) (gamma i S g nonce) (ofByteArray b ++ gamma i S g r) := by
  change (DY.Bytes.rec (concretizeAll i S g)
    ({ sk, nonce, msg := ({ lhs := ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack, rhs := r } :
      DY.Concat.Concat.SubF DY.Bytes).pack } :
      DY.Signature.Sign.SubF DY.Bytes).pack).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign S) (concretizeAll i S g)]
  dsimp only [concretizeSign, DY.Libsignal.Composed.Refinement.opaqueNode]
  rw [DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g)]
  dsimp only [concretizeConcat, node]
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll i S g)]; rfl

theorem mySem_compat (withOpk : Bool) (g : Ghost)
    (hσ : ∀ p ∈ setupRandomsAt (mkRecords withOpk), g.σ p.1 p.2 = freshBytes p.1 p.2) :
    GhostAndSemMatchSetup myInterp (mkRecords withOpk) (mySem withOpk) g := by
  have hNe := (mkRecords_wf withOpk).1
  refine ⟨hσ, fun t ht => ?_, fun _ => rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · conv_lhs =>
      unfold ProtocolSetup.spkSigTerm; rw [b1_setupPublic_5 _ hNe]
      unfold DY.Libsignal.PQXDH.encodeEC DY.Libsignal.TripleRatchet.litByte
      rw [gamma_sign_concat_lit]
    rfl
  · have h16 : g.σ 16 64 = (mkRecords withOpk).fresh 16 64 :=
      hσ (16, 64) (by rw [b1_setupRandomsAt_eq _ hNe]; simp)
    conv_lhs =>
      unfold ProtocolSetup.pqpkPubTerm; rw [b1_setupPublic_6 _ hNe]
      change (DY.Bytes.rec (concretizeAll myInterp (mySem withOpk) g)
        ({ sk := ({ timestamp := 16, size := 64 } : DY.Random.Random DY.Bytes).pack } :
          DY.PQKem.Pk.SubF DY.Bytes).pack).bytes
      rw [DY.Bytes.rec_eq (concretizeKemPk (mySem withOpk)) (concretizeAll myInterp (mySem withOpk) g),
        show concretizeKemPk (mySem withOpk) _ _ = DY.Libsignal.Composed.Refinement.opaqueNode _ _ from rfl,
        DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll myInterp (mySem withOpk) g)]
    change (if g.σ 16 64 = (mkRecords withOpk).fresh 16 64 then
      (mkRecords withOpk).opaqueBytes (setupPublic (mkRecords withOpk) 6) else 0xFF#8 :: g.σ 16 64) = _
    simp only [h16, ↓reduceIte]; rfl
  · conv_lhs =>
      unfold ProtocolSetup.pqpkSigTerm; rw [b1_setupPublic_7 _ hNe]
      unfold DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
      rw [gamma_sign_concat_lit]
    rfl

/-! ## CLI-Level Reachability of `keySetupTrace` -/

theorem cliReachable_keySetupTrace : CliTraceReachableProof keySetupTrace :=
  ⟨myInterp, myHooks, mkRecords false, mySem false, [], ⟨freshBytes, fun _ => []⟩, [], [],
    (fun _ _ _ => CliTraces.done _), (fun _ h => nomatch h),
    ⟨mySem_compat false _ (fun _ _ => rfl), ⟨(fun _ h => nomatch h), fun _ => .inl rfl, fun _ h => nomatch h⟩,
      modelRunWF_nil (mkRecords false) (mkRecords_wf false), MatchesEventsAt.nil (fun _ h => nomatch h)⟩,
    rfl, myInterp_total, myInterp_contracts, myHooks_agree, mkRecords_wf false,
    invertsGuarded_of_noInverts rfl,
    by unfold DY.Libsignal.Composed.Refinement.Cli.CoinsFresh DY.Libsignal.Composed.Refinement.Cli.setupDHSecrets
         DY.Libsignal.Composed.Refinement.secretBytes
       rw [b1_setupRandomsAt_eq _ (mkRecords_wf false).1]; decide +kernel,
    fun ⟨evs₁, _, _, _, _, _, heq, _⟩ => by cases evs₁ <;> cases heq⟩

end Symbolic.Proofs.Tests.CliNonvacuity.Witness
