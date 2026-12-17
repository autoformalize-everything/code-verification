/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import Symbolic.Proofs.Refinement.EncodeWithCovered
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Refinement.RecordBytesBridge
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Tests.Refinement.Cli.RecvWhisperNonVacuityBase
import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhCorrectModel
public import LibsignalBinary.Specifications.LibsignalE2E.State
public import LibsignalBinary.Specifications.LibsignalE2E.StateXModel
public import LibsignalBinary.Specifications.SignalSession.PqDir
public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs

/-!
# SPQR-V1 Model-Initiated Session Record

Constructs `chevalSessionBytes` from the SPQR-V1 `initiateState` model and `encodeRecordUnderExtras`,
proves its non-emptiness and `< 2^31` length bound, and shows via top-level protobuf field injectivity
(`pbFields_inj`) that any `RecordRec` encoding to `chevalSessionBytes` has `aliceBaseKey` starting
with `[0x05#8, 0x01#8]` without kernel-reducing `spqrV1Init`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Refinement.Cli.Cheval26

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.SignalSession
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (PbValue)
open CryptoVerification.LibsignalProtoCodec (encodeKey)
open DY.Libsignal.Composed.Refinement (chainBytes recordBytes sessionBytes u32Field)
open DY.Libsignal.Rust (SessionRec)
open DY.Libsignal.TripleRatchet.Refinement (pbFields PbOk)
open Symbolic.Proofs.Swarm.SharedLowHelpers (pbFields_inj)
open Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers
  (u8Vec_vecU8 vecU8_length sigVerify_sigZero64_of_zeroSha512)
open Swarm.Phase0WholeFunctionBridge
  (bytesField_eq_record_bytesField msgField_eq_lenField u32Field_eq_uint32Field)

/-! ## Local `W0` Witness and `chevalSessionBytes` Length Bounds -/

@[expose] def nzVec32 : List.Vector (BitVec 8) 32 := ⟨1#8 :: List.replicate 31 0#8, rfl⟩
@[expose] def u9Vec32 : List.Vector (BitVec 8) 32 := ⟨9#8 :: List.replicate 31 0#8, rfl⟩
@[expose] def sigZero64 : List.Vector (BitVec 8) 64 := ⟨1#8 :: List.replicate 63 0#8, rfl⟩
@[expose] def sigZeroEd64 : List UInt8 := (1 : UInt8) :: List.replicate 63 0

@[expose] def C0 : Crypto where
  F st _ := st; E _ b := b; D _ b := b; X _ _ := nzVec32; pubKey _ := nzVec32

@[expose] def K0 : CryptoVerification.LibsignalSpqrV1.MlKem where
  keyPair _ := List.Vector.replicate 2400 0#8
  encaps1 _ _ :=
    some (List.Vector.replicate 960 0#8, List.Vector.replicate 2080 0#8, List.Vector.replicate 32 0#8)
  encaps2 _ _ := List.Vector.replicate 128 0#8
  decaps _ _ _ := List.Vector.replicate 32 0#8
  validPk _ _ := true

@[expose] def Q0 : PqxdhPrims where
  F512 _ _ := List.Vector.replicate 8 0#64
  encaps _ _ := (List.Vector.replicate 1568 0#8, List.Vector.replicate 32 0#8)
  decaps _ _ := List.Vector.replicate 32 0#8
  K := K0

@[expose] def W0 : PEParams := ⟨C0, Q0⟩

@[expose] def b0 : PreKeyBundleFields where
  regId := 0; opk := none; spkId := 0; spkPub := List.Vector.replicate 32 0#8
  spkSig := sigZero64; kpkId := 0; kpkPub := List.Vector.replicate 1568 0#8
  kpkSig := sigZero64; idPub := u9Vec32

@[expose] def t0 : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.replicate initiateTapeLen 0#8

@[expose] def X0 : UnreachedPqxdhPrimitives where
  sigPkGen _ := []; sigSign _ _ _ := []; scalarMul _ _ := []; scalarAdd _ _ := []
  kemKeyGen _ := ([], []); pow8 _ := []; isValidDhTriple _ _ _ := false

section W0Init

private theorem foldl_fix {α β : Type} (f : α → β → α) (z : α) (hf : ∀ x, f z x = z) :
    ∀ (l : List β), l.foldl f z = z
  | [] => rfl
  | _ :: xs => by simp only [List.foldl_cons, hf]; exact foldl_fix f z hf xs

private theorem w0_sigVerify_u9 (m : List UInt8) :
    (modelPrims X0 W0).sigVerify (vecU8 u9Vec32) m (vecU8 sigZero64) = true := by
  rcases LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint.signalMontLiftEd_u9_torsionFree
    (b := u9Vec32.toList) u9Vec32.toList_length (by decide) with ⟨P, hmont, _⟩
  exact sigVerify_sigZero64_of_zeroSha512 X0 W0 u9Vec32 P hmont
    (fun _ _ => by unfold SignalPqxdh.sha512Step; dsimp only [blockLevelPrims, W0, Q0]; decide) m

private abbrev w0B1 : SignalPqxdh.Primitives :=
  { blockLevelPrims X0 W0 with sha512 := SignalPqxdh.sha512Ref (blockLevelPrims X0 W0) }

private theorem sha256Ref_w0B1 (msg : List UInt8) :
    SignalPqxdh.sha256Ref w0B1 msg = SignalPqxdh.sha256InitState := by
  dsimp only [SignalPqxdh.sha256Ref]
  rw [foldl_fix (SignalPqxdh.sha256Step w0B1) SignalPqxdh.sha256InitState (fun _ => rfl)]; rfl

private def w0Dk : SignalPqxdh.DRKey :=
  { rootKey := SignalPqxdh.sha256InitState, chainKey := SignalPqxdh.sha256InitState,
    pqrKey := SignalPqxdh.sha256InitState }

private theorem hkdfDerive96_w0 (secrets : List UInt8) :
    (modelPrims X0 W0).hkdfDerive96 secrets = w0Dk := by
  dsimp only [modelPrims, SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExtractRef,
    SignalPqxdh.hkdfExpand96Ref, SignalPqxdh.hmacSha256Ref]
  simp only [sha256Ref_w0B1]; rfl

private def w0Vec1568 : List.Vector (BitVec 8) 1568 := List.Vector.replicate 1568 0#8
private theorem w0Vec1568_eq : List.Vector.replicate 1568 0#8 = w0Vec1568 := rfl
attribute [local irreducible] w0Vec1568

private def w0IdA : KeyPair := keyPairOf C0 emptyParty.me.idPriv
private def w0BaseA : KeyPair := keyPairOf C0 (List.Vector.replicate 32 0#8)
private def w0EphA : KeyPair := KeyPair.generate C0 (HKDF.bytesToKey32 (List.replicate 32 0#8))
private def w0Key0 : BitVec 256 := HKDF.bytesToKey32 (ofU8 SignalPqxdh.sha256InitState)
private def w0PqA0 : List (BitVec 8) := (pqxdhSpqrSession W0).init .a2b w0Key0

private def w0SA0 : SessionState (List (BitVec 8)) :=
  (((SessionState.new currentVersion ⟨w0IdA.publicKey⟩ ⟨⟨b0.idPub⟩⟩
      (Ratchet.rootKdf C0.F w0Key0 nzVec32.toList).1 w0PqA0).addReceiverChain
      ⟨b0.spkPub⟩ ⟨w0Key0, 0#32⟩).setSenderChain
    w0EphA ⟨(Ratchet.rootKdf C0.F w0Key0 nzVec32.toList).2, 0#32⟩).setUnacknowledgedPreKeyMessage

private def w0XA : RecordExtras :=
  initiatorRecordExtras emptyParty.me b0 w0BaseA.publicKey w0Vec1568

set_option maxRecDepth 8192 in
private theorem w0_initiateState_eq : initiateState X0 W0 .A emptyParty.me b0 t0 =
      some (w0XA, ⟨.A, w0SA0, 0, [0]⟩) := by
  have hkem : (modelPrims X0 W0).kemEncaps (vecU8 w0Vec1568) (vecU8 (initiateKemCoins t0)) =
      some (vecU8 (List.Vector.replicate 32 0#8), vecU8 w0Vec1568) := by
    have hpkLen : ((vecU8 w0Vec1568).length == 1568) = true := by rw [vecU8_length]; rfl
    dsimp only [modelPrims, blockLevelPrims, SignalPqxdh.kyberPkLen, W0, Q0]
    simp only [hpkLen, ↓reduceIte]; rw [w0Vec1568_eq]
  have hxBne : ∀ a b, ((modelPrims X0 W0).x25519 a b != List.replicate 32 0) = true := fun _ _ => rfl
  have hbase : (modelPrims X0 W0).x25519Base (toU8 (t0.toList.take 32)) = vecU8 w0BaseA.publicKey.bytes := rfl
  have hinp : initiateInput W0 emptyParty.me b0 t0 =
      { ikASk := vecU8 w0IdA.privateKey.bytes, ikAPk := vecU8 w0IdA.publicKey.bytes,
        ekASk := toU8 (t0.toList.take 32), kemCoins := vecU8 (initiateKemCoins t0),
        trustedPeer := true,
        bundle := {
          ikB := vecU8 u9Vec32, spkId := u32 0#32, spkB := vecU8 b0.spkPub,
          spkSig := vecU8 sigZero64, opkB? := none, pqspkId := u32 0#32,
          pqspkB := vecU8 w0Vec1568, pqspkSig := vecU8 sigZero64 } } := by
    dsimp only [initiateInput, b0, w0IdA]; rw [w0Vec1568_eq]; rfl
  unfold initiateState; rw [hinp]; unfold SignalPqxdh.Model.initiateKeys
  simp only [«guard», bind, Bind.bind, Option.bind, Pure.pure, Option.map, ↓reduceIte,
    w0_sigVerify_u9, hkem, hxBne, SignalPqxdh.dhOptNonZero, hkdfDerive96_w0, hbase]
  rw [show (t0.toList.drop 160).take 32 = List.replicate 32 0#8 from rfl]
  erw [show initializeInitiatorSession C0 (pqxdhSpqrSession W0)
        ⟨(keyPairOf C0 emptyParty.me.idPriv).publicKey⟩ ⟨⟨b0.idPub⟩⟩ ⟨b0.spkPub⟩
        w0Key0 w0Key0 w0Key0 (HKDF.bytesToKey32 (List.replicate 32 0#8)) =
      .ok (((SessionState.new currentVersion ⟨w0IdA.publicKey⟩ ⟨⟨b0.idPub⟩⟩
          (Ratchet.rootKdf C0.F w0Key0 nzVec32.toList).1 w0PqA0).addReceiverChain
          ⟨b0.spkPub⟩ ⟨w0Key0, 0#32⟩).setSenderChain
        w0EphA ⟨(Ratchet.rootKdf C0.F w0Key0 nzVec32.toList).2, 0#32⟩) from rfl]
  dsimp only; rw [u8Vec_vecU8, u8Vec_vecU8]; rfl

end W0Init

theorem initiateState_W0_isSome : (initiateState X0 W0 .A emptyParty.me b0 t0).isSome = true := by
  rw [w0_initiateState_eq]; rfl

/-- Session file bytes produced by running `initiateState` (SPQR V1 active) and `encodeRecordUnderExtras`. -/
@[expose] def chevalSessionBytes : List (BitVec 8) :=
  match initiateState X0 W0 .A emptyParty.me b0 t0 with
  | some (x, g) => encodeRecordUnderExtras (fun _ => x) g
  | none => []

theorem chevalSessionBytes_ne_nil : chevalSessionBytes ≠ [] := by
  unfold chevalSessionBytes; rw [w0_initiateState_eq]
  dsimp only [encodeRecordUnderExtras, msgField, lenField]
  rw [show encodeKey 1 .lengthDelimited = [0x0a#8] by decide]; simp

theorem chevalSessionBytes_lt : chevalSessionBytes.length < 2 ^ 31 := by
  unfold chevalSessionBytes; rw [w0_initiateState_eq]; dsimp only; decide +kernel

/-! ## Top-Level Protobuf Field Injectivity -/

private def optF (t : Nat) : Option PbValue → List (Nat × PbValue)
  | none => [] | some v => [(t, v)]
private abbrev bf (t : Nat) (b : HwBytes) := optF t (if b = [] then none else some (.bytes b))
private abbrev uf (t : Nat) (v : BitVec 32) := optF t (if v = 0 then none else some (.varint v.toNat))
private abbrev mf (t : Nat) (o : Option HwBytes) := optF t (o.map .bytes)

private theorem pbFields_append (l₁ l₂ : List (Nat × PbValue)) :
    pbFields (l₁ ++ l₂) = pbFields l₁ ++ pbFields l₂ := by simp only [pbFields, List.flatMap_append]

private theorem pbOk_append {l₁ l₂ : List (Nat × PbValue)}
    (h₁ : ∀ x ∈ l₁, PbOk x) (h₂ : ∀ x ∈ l₂, PbOk x) : ∀ x ∈ l₁ ++ l₂, PbOk x :=
  fun x hx => (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

private theorem pbOk_optF (t : Nat) {o : Option PbValue} (ho : ∀ v, o = some v → PbOk (t, v)) :
    ∀ x ∈ optF t o, PbOk x := by
  cases o with
  | none => intro _ h; cases h
  | some v => intro _ h; rw [optF, List.mem_singleton] at h; exact h ▸ ho v rfl

private theorem filter13_optF {t : Nat} (ht : (t == 13) = false) (o : Option PbValue) :
    (optF t o).filter (fun p => p.1 == 13) = [] := by
  cases o <;> simp [optF, ht]

private theorem lenField_payload_le (t : Nat) (b : HwBytes) :
    b.length ≤ (CryptoVerification.E2E.lenField t b).length := by
  unfold CryptoVerification.E2E.lenField; simp only [List.length_append]; omega

private theorem pbFields_uf (t : Nat) (v : BitVec 32) : pbFields (uf t v) = u32Field t v := by
  unfold uf u32Field; split <;> simp [optF, pbFields]

private theorem pbFields_bf (t : Nat) (b : HwBytes) :
    pbFields (bf t b) = DY.Libsignal.Composed.Refinement.bytesField t b := by
  unfold bf DY.Libsignal.Composed.Refinement.bytesField; split <;> simp [optF, pbFields]

private theorem pbFields_bf_e2e (t : Nat) (b : HwBytes)
    (hlen : (CryptoVerification.E2E.bytesField t b).length < 2 ^ 64) (ht : t * 8 + 2 < 2 ^ 64 := by decide) :
    pbFields (bf t b) = CryptoVerification.E2E.bytesField t b := by
  rw [pbFields_bf]; refine bytesField_eq_record_bytesField t b ?_ ht
  unfold CryptoVerification.E2E.bytesField at hlen; split_ifs at hlen with hb
  · simp [hb]
  · exact Nat.lt_of_le_of_lt (lenField_payload_le t b) hlen

private theorem pbFields_mf_e2e (t : Nat) (o : Option HwBytes)
    (hlen : (CryptoVerification.E2E.msgField t o).length < 2 ^ 64) (ht : t * 8 + 2 < 2 ^ 64 := by decide) :
    pbFields (mf t o) = CryptoVerification.E2E.msgField t o := by
  cases o with
  | none => rfl
  | some b =>
    dsimp only [mf, optF, Option.map, CryptoVerification.E2E.msgField] at hlen ⊢
    rw [show pbFields [(t, .bytes b)] = DY.Libsignal.Composed.Refinement.msgField t b by
      simp [pbFields, DY.Libsignal.Composed.Refinement.msgField]]
    exact msgField_eq_lenField t b (Nat.lt_of_le_of_lt (lenField_payload_le t b) hlen) ht

private theorem pbFields_rc_e2e (cs : List ReceiverChain) (hlen : ((cs.map fun c =>
      CryptoVerification.E2E.lenField 7 (encReceiverChain c)).flatten).length < 2 ^ 64) :
    pbFields (cs.map fun c => (7, PbValue.bytes (encReceiverChain c))) =
      (cs.map fun c => CryptoVerification.E2E.lenField 7 (encReceiverChain c)).flatten := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hlen ⊢
    change DY.Libsignal.Composed.Refinement.msgField 7 (encReceiverChain c) ++
      pbFields (rest.map fun c => (7, PbValue.bytes (encReceiverChain c))) = _
    rw [msgField_eq_lenField 7 (encReceiverChain c)
      (Nat.lt_of_le_of_lt (lenField_payload_le 7 _) (by omega)), ih (by omega)]; rfl

private def mkSessionFields (ver prev rReg lReg : BitVec 32)
    (locId remId rk abk pq : HwBytes) (sc ppk pkp : Option HwBytes)
    (rcs : List HwBytes) : List (Nat × PbValue) :=
  uf 1 ver ++ bf 2 locId ++ bf 3 remId ++ bf 4 rk ++ uf 5 prev ++ mf 6 sc ++
  (rcs.map fun b => (7, PbValue.bytes b)) ++ mf 9 ppk ++ uf 10 rReg ++ uf 11 lReg ++
  bf 13 abk ++ mf 14 pkp ++ bf 15 pq

private theorem pbOk_mkSessionFields (ver prev rReg lReg : BitVec 32)
    (locId remId rk abk pq : HwBytes) (sc ppk pkp : Option HwBytes) (rcs : List HwBytes) :
    ∀ p ∈ mkSessionFields ver prev rReg lReg locId remId rk abk pq sc ppk pkp rcs, PbOk p := by
  unfold mkSessionFields; repeat apply pbOk_append
  all_goals first
    | exact pbOk_optF _ fun _ h => by split at h <;> cases h; trivial
    | exact pbOk_optF _ fun _ h => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
    | (intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; trivial)

private theorem filter13_mkSessionFields (ver prev rReg lReg : BitVec 32)
    (locId remId rk abk pq : HwBytes) (sc ppk pkp : Option HwBytes) (rcs : List HwBytes) :
    (mkSessionFields ver prev rReg lReg locId remId rk abk pq sc ppk pkp rcs).filter (fun p => p.1 == 13) =
      bf 13 abk := by
  have hm7 : ∀ l : List HwBytes, (l.map fun b => (7, PbValue.bytes b)).filter (fun p => p.1 == 13) = [] := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
  unfold mkSessionFields; simp [List.filter_append, filter13_optF, hm7]; unfold bf; split <;> simp [optF]

private theorem pbFields_topFieldsX_eq (x : RecordExtras) (st : SessionState Bytes)
    (hlen : (encStateUnderExtras x st).length < 2 ^ 64) :
    pbFields (mkSessionFields st.sessionVersion st.previousCounter x.remoteRegistrationId x.localRegistrationId
      st.localIdentity.serialize ((st.remoteIdentity.map IdentityKey.serialize).getD [])
      (HMAC.keyToBytes32 st.rootKey) x.aliceBaseKey st.pqRatchetState
      (st.senderChain.map encSenderChain) (if st.pendingPreKey then some (encPendingPreKeyX x.pending) else none)
      (if st.pendingPreKey then x.kyber.map encPendingKyberX else none)
      (st.receiverChains.map encReceiverChain)) = encStateUnderExtras x st := by
  unfold encStateUnderExtras at hlen ⊢; unfold mkSessionFields
  simp only [List.length_append] at hlen; simp only [pbFields_append, List.map_map, Function.comp_def]
  rw [pbFields_uf, u32Field_eq_uint32Field 1, pbFields_bf_e2e 2 _ (by omega),
      pbFields_bf_e2e 3 _ (by omega), pbFields_bf_e2e 4 _ (by omega), pbFields_uf,
      u32Field_eq_uint32Field 5, pbFields_mf_e2e 6 _ (by omega), pbFields_rc_e2e _ (by omega),
      pbFields_mf_e2e 9 _ (by omega), pbFields_uf, u32Field_eq_uint32Field 10, pbFields_uf,
      u32Field_eq_uint32Field 11, pbFields_bf_e2e 13 _ (by omega), pbFields_mf_e2e 14 _ (by omega),
      pbFields_bf_e2e 15 _ (by omega)]; rfl

private theorem pbFields_sessionFieldsRec (s : SessionRec) :
    pbFields (mkSessionFields s.sessionVersion s.previousCounter s.remoteRegistrationId s.localRegistrationId
      s.localIdentityPublic s.remoteIdentityPublic s.rootKey s.aliceBaseKey s.pqRatchetState
      (s.senderChain.map chainBytes) (s.pendingPreKey.map fun p => p.1 ++ p.2)
      (s.pendingKyberPreKey.map fun p => p.1 ++ p.2) (s.receiverChains.map chainBytes)) = sessionBytes s := by
  have hm7 (cs : List DY.Libsignal.Rust.ChainRec) :
      pbFields ((cs.map chainBytes).map fun b => (7, PbValue.bytes b)) =
        cs.flatMap (DY.Libsignal.Composed.Refinement.msgField 7 ∘ chainBytes) := by
    induction cs with | nil => rfl | cons _ _ ih =>
      simp only [List.map_cons, pbFields, List.flatMap_cons,
        Function.comp_def, DY.Libsignal.Composed.Refinement.msgField] at ih ⊢; rw [ih]
  unfold mkSessionFields sessionBytes
  simp only [pbFields_append, pbFields_uf, pbFields_bf, hm7]
  cases s.senderChain <;> cases s.pendingPreKey <;> cases s.pendingKyberPreKey <;>
    simp [mf, optF, pbFields, DY.Libsignal.Composed.Refinement.msgField]

/-- Any `RecordRec` with `previous = []` whose `recordBytes` equals `chevalSessionBytes` has
`current.aliceBaseKey` beginning with `[0x05#8, 0x01#8]` (proved without reducing `spqrV1Init`). -/
theorem chevalSessionBytes_recordBytes_aliceBaseKey_take2
    {rr : DY.Libsignal.Rust.RecordRec} (hrec : chevalSessionBytes = recordBytes rr) (hprev : rr.previous = []) :
    rr.current.aliceBaseKey.take 2 = [0x05#8, 0x01#8] := by
  have hlt : chevalSessionBytes.length < 2 ^ 64 := Nat.lt_trans chevalSessionBytes_lt (by decide)
  unfold chevalSessionBytes at hrec hlt; rw [w0_initiateState_eq] at hrec hlt; dsimp only at hrec hlt
  have htop1 := pbFields_inj (pbOk_optF 1 fun _ h => by cases h; trivial) (pbOk_optF 1 fun _ h => by cases h; trivial)
    ((pbFields_mf_e2e 1 (some (encStateUnderExtras w0XA w0SA0)) hlt).trans (hrec.trans
      (by unfold recordBytes sessionBytes; simp [hprev, mf, optF, pbFields, DY.Libsignal.Composed.Refinement.msgField] :
        pbFields (mf 1 (some (sessionBytes rr.current))) = recordBytes rr).symm))
  simp only [optF, Option.map_some, List.cons.injEq, Prod.mk.injEq, PbValue.bytes.injEq, true_and, and_true] at htop1
  have hfilt := congrArg (List.filter (fun p => p.1 == 13))
    (pbFields_inj (pbOk_mkSessionFields _ _ _ _ _ _ _ _ _ _ _ _ _)
      (pbOk_mkSessionFields _ _ _ _ _ _ _ _ _ _ _ _ _)
      ((pbFields_topFieldsX_eq w0XA w0SA0 (Nat.lt_of_le_of_lt (lenField_payload_le 1 _) hlt)).trans
        (htop1.trans (pbFields_sessionFieldsRec rr.current).symm)))
  rw [filter13_mkSessionFields, filter13_mkSessionFields] at hfilt
  have hbk : w0XA.aliceBaseKey = rr.current.aliceBaseKey := by
    unfold bf at hfilt
    by_cases h₁ : w0XA.aliceBaseKey = [] <;> by_cases h₂ : rr.current.aliceBaseKey = [] <;> simp_all [optF]
  rw [← hbk]; rfl

end Symbolic.Proofs.Tests.Refinement.Cli.Cheval26
