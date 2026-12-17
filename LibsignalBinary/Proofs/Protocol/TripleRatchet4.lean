/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `OutgoingTripleRatchet::from_session_state` Spec & Soundness (`Protocol.TripleRatchet4`, `P118`)

Defines the pure extraction/update models, `SessionState`-refinement soundness lemmas, exact
`remote_identity_key` hardware envelope, and canonical `AbiSpec` for `P118`
(`OutgoingTripleRatchet::from_session_state`, `0x263f50`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec Dfrac SepProp Entails ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepExists_intro emp_sepConj)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey PrivateKey IdentityKey ChainKey
  SenderChain OutgoingTripleRatchet SignalProtocolError Mut)
open CryptoGames.LibsignalSessionApi (Session)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord isSpeCopyTag
  SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
  ProtoChainKeyData ProtoChainData ProtoSessionData SessionStructureOwn IdentityKeyAt
  OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (curveKeyPairDecode)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom)

/-! ## 1. Shared Key/Chain Decoders & `SessionState` Soundness Lemmas -/

private theorem getLsbD_bytesToKey32 (bs : List (BitVec 8)) :
    ∀ i < 256, (bytesToKey32 bs).getLsbD i = ((bs[i / 8]?).getD 0#8).getLsbD (i % 8) := by
  induction bs with
  | nil => intro i _; simp [bytesToKey32]
  | cons b rest ih =>
    intro i hi
    have hstep : (bytesToKey32 (b :: rest)).getLsbD i =
        ((!decide (i < 8) && (bytesToKey32 rest).getLsbD (i - 8)) || b.getLsbD i) := by
      unfold bytesToKey32
      simp only [List.foldr_cons, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    rw [hstep]
    by_cases h8 : i < 8
    · simp [h8, Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]
    · have hge8 : 8 ≤ i := Nat.le_of_not_lt h8
      rw [ih (i - 8) (by omega), show i / 8 = (i - 8) / 8 + 1 by omega,
          show i % 8 = (i - 8) % 8 by omega,
          List.getElem?_cons_succ, BitVec.getLsbD_of_ge b i hge8]
      simp [h8]

@[simp] theorem length_keyToBytes32 (k : BitVec 256) : (keyToBytes32 k).length = 32 := by
  simp [keyToBytes32]

@[simp] theorem bytesToKey32_keyToBytes32 (k : BitVec 256) :
    bytesToKey32 (keyToBytes32 k) = k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bytesToKey32 _ i hi]
  have hmod8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [keyToBytes32, List.getElem?_ofFn, show i / 8 < 32 by omega, ↓reduceDIte,
    Option.getD_some, BitVec.getLsbD_extractLsb', hmod8, decide_true, Bool.true_and]
  congr 1; omega

theorem keyToBytes32_bytesToKey32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [h]) fun j _ h2 => ?_
  simp only [keyToBytes32, List.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_extractLsb', getLsbD_bytesToKey32 bs (8 * j + b) (by omega)]
  simp [hb, show (8 * j + b) / 8 = j by omega, show (8 * j + b) % 8 = b by omega, h2]

@[simp] theorem publicKey_deserialize_serialize (pk : PublicKey) :
    PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, hbs⟩⟩
  simp [PublicKey.serialize, PublicKey.deserialize, hbs, List.take_of_length_le (Nat.le_of_eq hbs)]

@[simp] theorem decodeIdentityKey_serialize (ik : IdentityKey) :
    decodeIdentityKey ik.serialize = .ok ik := by
  rcases ik with ⟨pk⟩; simp [IdentityKey.serialize, decodeIdentityKey]; rfl

@[expose] def PrivateKeyClamped (sk : PrivateKey) : Prop :=
  clampScalarBytes sk.bytes.toList = sk.bytes.toList

@[expose] def SenderChainClamped (optSc : Option SenderChain) : Prop :=
  ∀ sc, optSc = some sc → PrivateKeyClamped sc.ratchetKey.privateKey

@[expose] def protoChainKeyDecode : Option ProtoChainKeyData → Option ChainKey
  | none => none
  | some ck => if ck.key.length == 32 then some ⟨bytesToKey32 ck.key, ck.index⟩ else none

@[simp] theorem protoChainKeyDecode_ofChainKey (ck : ChainKey) :
    protoChainKeyDecode (some (.ofChainKey ck)) = some ck := by
  rcases ck with ⟨k, idx⟩; simp [protoChainKeyDecode, ProtoChainKeyData.ofChainKey]

@[expose] def protoSenderChainDecode (ch : ProtoChainData) : Option SenderChain :=
  match curveKeyPairDecode ch.senderRatchetKey ch.senderRatchetKeyPrivate with
  | .error _ => none
  | .ok kp =>
    match protoChainKeyDecode ch.chainKey with
    | none => none
    | some ck => some ⟨kp, ck⟩

theorem protoSenderChainDecode_ofSenderChain {sc : SenderChain}
    (hclamped : PrivateKeyClamped sc.ratchetKey.privateKey) :
    protoSenderChainDecode (.ofSenderChain sc) = some sc := by
  rcases sc with ⟨⟨pk, ⟨⟨privBs, hpriv32⟩⟩⟩, ck⟩
  have hcl : clampScalarBytes privBs = privBs := hclamped
  simp [protoSenderChainDecode, ProtoChainData.ofSenderChain, curveKeyPairDecode, hpriv32, hcl]

@[expose] def protoSessionVersion (sd : ProtoSessionData) : BitVec 32 :=
  if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion

@[expose] def protoRemoteIkDecode (bs : List (BitVec 8)) :
    Except SignalProtocolError (Option IdentityKey) :=
  if bs.isEmpty then .ok none else (decodeIdentityKey bs).map some

@[simp] theorem protoRemoteIkDecode_optSerialize (optIk : Option IdentityKey) :
    protoRemoteIkDecode ((optIk.map IdentityKey.serialize).getD []) = .ok optIk := by
  cases optIk with
  | none => rfl
  | some ik =>
    have hne : ik.serialize.isEmpty = false := by rcases ik with ⟨⟨⟨bs, _⟩⟩⟩; rfl
    simp [protoRemoteIkDecode, hne]; rfl

/-! ## 2. Exact `SessionState::remote_identity_key` Envelope (`rfl`-Identical to `SessionBuild3`) -/

@[expose] def RemoteIkExactResultOwn (pl : LinkPlacement)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (Option IdentityKey)) : SepProp :=
  match res with
  | .ok none =>
    ∃ₛ pad54 : List (BitVec 8), ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad54.length = 54⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ ptsToU8 (sretPtr + 1#64) dq 0#8 ∗ ptsTo (sretPtr + 2#64) dq pad54
  | .ok (some ik) =>
    ∃ₛ pad22 : List (BitVec 8), ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad22.length = 22⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ ptsToU8 (sretPtr + 1#64) dq 1#8 ∗
      IdentityKeyAt (sretPtr + 2#64) dq ik ∗ ptsTo (sretPtr + 0x22#64) dq pad22
  | .error _ =>
    ∃ₛ pad7 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail32.length = 32⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ∗
      ptsToU64 (sretPtr + 16#64) dq 27#64 ∗ ptsTo (sretPtr + 24#64) dq tail32

@[expose] def sessionStateRemoteIkExactSpec (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    let res : Except SignalProtocolError (Option IdentityKey) :=
      if sd.remoteIdentityPublic.isEmpty then .ok none
      else (decodeIdentityKey sd.remoteIdentityPublic).map some
    RemoteIkExactResultOwn pl sretPtr .full res ∗
    SessionStructureOwn block selfPtr dq sd

#derive_abi_frames sessionStateRemoteIkExactSpec

/-! ## 3. `P118` Pure Models, Canonical `AbiSpec`, & `LibsignalSession` Soundness -/

@[expose] def otrExtract (sd : ProtoSessionData) :
    Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))) :=
  match sd.senderChain.bind protoSenderChainDecode with
  | none => .error (.invalidSessionStructure .missingSenderChain)
  | some sc =>
    let ver := protoSessionVersion sd
    if 256 ≤ ver.toNat then .error (.invalidSessionStructure .versionTooLarge)
    else
      match decodeIdentityKey sd.localIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingSenderChain)
      | .ok localIk =>
        match protoRemoteIkDecode sd.remoteIdentityPublic with
        | .error _ | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok (some remoteIk) =>
          .ok ⟨sc.ratchetKey, sc.chainKey, sd.previousCounter, sd.pqRatchetState,
            BitVec.ofNat 8 ver.toNat, localIk, remoteIk⟩

@[expose] def otrSessionAfter (sd : ProtoSessionData) : ProtoSessionData :=
  match sd.senderChain.bind protoSenderChainDecode with
  | none => sd
  | some _ => { sd with pqRatchetState := [] }

theorem otr_session_after_eq (sd : ProtoSessionData) :
    otrSessionAfter sd = sd ∨ otrSessionAfter sd = { sd with pqRatchetState := [] } := by
  unfold otrSessionAfter
  cases sd.senderChain.bind protoSenderChainDecode with
  | none => exact .inl rfl
  | some _ => exact .inr rfl

private theorem otrFromSessionState_exec_some (ver : BitVec 32) (loc : IdentityKey)
    (rem : Option IdentityKey) (rk : CryptoGames.LibsignalSession.RootKey) (prev : BitVec 32)
    (sc : SenderChain) (rcs : List CryptoGames.LibsignalSession.ReceiverChain)
    (ppk : Bool) (pqr : List (BitVec 8)) :
    Mut.exec OutgoingTripleRatchet.fromSessionState
      { sessionVersion := ver, localIdentity := loc, remoteIdentity := rem, rootKey := rk,
        previousCounter := prev, senderChain := some sc, receiverChains := rcs,
        pendingPreKey := ppk, pqRatchetState := pqr } =
      (if 256 ≤ (if ver = 0#32 then 2#32 else ver).toNat then
        .error (.invalidSessionStructure .versionTooLarge)
      else
        match rem with
        | some remote => .ok
          { senderRatchetKey := sc.ratchetKey, senderChainKey := sc.chainKey,
            previousCounter := prev, pqrState := pqr,
            sessionVersion := BitVec.ofNat 8 (if ver = 0#32 then 2#32 else ver).toNat,
            localIdentityKey := loc, remoteIdentityKey := remote }
        | none => .error (.invalidSessionStructure .missingRemoteIdentity),
       { sessionVersion := ver, localIdentity := loc, remoteIdentity := rem, rootKey := rk,
         previousCounter := prev, senderChain := some sc, receiverChains := rcs,
         pendingPreKey := ppk, pqRatchetState := [] }) := by
  unfold Mut.exec OutgoingTripleRatchet.fromSessionState
    CryptoGames.LibsignalSession.SessionState.takePqRatchetState
    CryptoGames.LibsignalSession.SessionState.version
  dsimp only [StateT.run, ExceptT.run, Bind.bind, Pure.pure, Functor.map,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk, ExceptT.lift,
    StateT.bind, StateT.pure, StateT.map, StateT.get, StateT.modifyGet,
    MonadStateOf.get, MonadStateOf.modifyGet, get, getThe, modifyGet,
    liftM, monadLift, MonadLift.monadLift, throw, throwThe, MonadExcept.throw,
    MonadExceptOf.throw, default]
  simp only [show (0 : BitVec 32) = 0#32 from rfl, show (2 : BitVec 32) = 2#32 from rfl]
  by_cases hv : 256 ≤ (if ver = 0#32 then 2#32 else ver).toNat
  · simp only [hv, ↓reduceIte]; rfl
  · simp only [hv, ↓reduceIte]; cases rem <;> rfl

theorem otrExtract_ofSession (s : Session (List (BitVec 8)))
    (hclamped : SenderChainClamped s.state.senderChain) :
    otrExtract (.ofSession s) =
      (Mut.exec OutgoingTripleRatchet.fromSessionState s.state).1 := by
  rcases hst : s.state with ⟨ver, loc, rem, rk, prev, sc, rcs, ppk, pqr⟩
  have hcl : SenderChainClamped sc := by rwa [hst] at hclamped
  dsimp only [otrExtract, ProtoSessionData.ofSession, protoSessionVersion]; rw [hst]
  cases sc with
  | none => rfl
  | some sc =>
    dsimp only [Option.map, Option.bind]
    rw [protoSenderChainDecode_ofSenderChain (hcl sc rfl), decodeIdentityKey_serialize,
        otrFromSessionState_exec_some]
    by_cases hv : 256 ≤ (if ver = 0#32 then 2#32 else ver).toNat
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      cases rem with
      | none => rfl
      | some r =>
        have hr : protoRemoteIkDecode r.serialize = .ok (some r) := protoRemoteIkDecode_optSerialize (some r)
        dsimp only [Option.getD]; rw [hr]

theorem otrSessionAfter_ofSession (s : Session (List (BitVec 8)))
    (hclamped : SenderChainClamped s.state.senderChain) :
    otrSessionAfter (.ofSession s) =
      .ofSession { s with state := (Mut.exec OutgoingTripleRatchet.fromSessionState s.state).2 } := by
  rcases hst : s.state with ⟨ver, loc, rem, rk, prev, sc, rcs, ppk, pqr⟩
  have hcl : SenderChainClamped sc := by rwa [hst] at hclamped
  dsimp only [otrSessionAfter, ProtoSessionData.ofSession]; rw [hst]
  cases sc with
  | none => rfl
  | some sc =>
    dsimp only [Option.map, Option.bind]
    rw [protoSenderChainDecode_ofSenderChain (hcl sc rfl), otrFromSessionState_exec_some]

@[expose] def otrFromPhysNeed : Nat := 0
@[expose] def otrFromSlotsNeed : Nat := 0

@[expose] def otrFromStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  384 + max 176 m.freeStackNeed

@[expose] def otrFromSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (otrExtract : ProtoSessionData → Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))))
    (otrSessionAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = statePtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 200 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 200 ∗
    SessionStructureOwn block statePtr .full sd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      OutgoingTripleRatchetResultOwn block sretPtr .full (otrExtract sd) ∗
      SessionStructureOwn block statePtr .full (otrSessionAfter sd) ∗
      heap pa sa

#derive_abi_frames otrFromSessionStateSpec

/-! ## 4. `.rodata` & Error Packing Lemmas for `P118` (`0x263f50`) -/

theorem cst16_off120_extract (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off120Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes :=
  AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem cst16_off120_le128 :
    leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64) := by
  decide

theorem pack_otr_err20 {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    {payload40 tail144 : List (BitVec 8)}
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hpl40 : payload40.length = 40) (htail144 : tail144.length = 144) :
    (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64)) ∗
      ptsTo (sretPtr + 0x10#64) .full payload40 ∗
      ptsTo (sretPtr + 0x38#64) .full tail144) ⊢
    OutgoingTripleRatchetResultOwn block sretPtr .full (.error (.invalidSessionStructure r)) := by
  have hsret48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hmatch : SpeMatchesModel (.copy 20 payload40) (.invalidSessionStructure r) := fun _ h => by
    injection h with htag; omega
  rw [← ptsToU64_pair_eq sretPtr]
  dsimp only [OutgoingTripleRatchetResultOwn, SignalProtocolErrorOwn, SignalProtocolErrorValOwn, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ tail144)
  rw [pure_eq_emp ⟨hsret200, htail144⟩, emp_sepConj]
  refine Entails.trans ?_
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (sepExists_intro _ (.copy 20 payload40))))
  dsimp only
  rw [pure_eq_emp hmatch, emp_sepConj, pure_eq_emp ⟨hsret48, by decide, hpl40⟩, emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat, BitVec.add_assoc]; sep_frame

end LibsignalBinary.Proofs.Protocol.TripleRatchet4
