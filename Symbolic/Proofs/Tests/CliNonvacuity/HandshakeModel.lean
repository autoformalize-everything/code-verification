/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.Witness -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint
meta import Lean

/-!
# Concrete 3-Call CLI Model Steps for Handshake Non-Vacuity

Evaluates the 3-call CLI execution (`init` on Alice, `send` on Alice, `recv` on Bob) against
`CliSpecPqxdh` for every `X : UnreachedPqxdhPrimitives` and both `withOpk = false` and
`withOpk = true`, together with `PqxdhPartyInSpecDomain` well-formedness witnesses and shared
`reprOut` / `PqxdhPartyInSpecDomain` helpers reused by `SessionCliModel04`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel

set_option maxRecDepth 200000

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (setupPublic)
open CryptoGames.LibsignalSession (GhostState SessionState SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E
  (UnreachedPqxdhPrimitives PEParams LocalIdentity ResponderPreKeySecrets PreKeyBundleFields
   PreKeyMessageFields RecordExtras Bytes initiateTapeLen initiateInput acceptInput initiateState
   recvPrekeyState ReachablePqxdhSession keyPairOf wirePrekey encodeRecordUnderExtras pqxdhSpqrSession
   pqxdhSessionParams modelPrims blockLevelPrims vecU8 u8Vec)
open CryptoVerification.SignalSession
  (PqParty pqInitModel pqSendModel pqRecvPrekeyModel pqRecvWhisperModel
   preKeysNamedBy markKyberUsed removeOpk encodeDir PqxdhPartyInSpecDomain
   signedRecordBytes oneTimeRecordBytes fileCapBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (myParams mySigBytes mySigVec freshBytes pt0 myKyberPubBytes mkRecords mkRecords_wf)
open Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers
  (nvX u8Vec_vecU8 sigVerify_sigZero64_of_zeroSha512)

/-! ## Elaboration-Time Hex Literal Macro (`hex%`) -/

private meta def hexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

elab "hex%" s:str : term => do
  let cs := s.getString.toList.filter (!·.isWhitespace)
  if cs.length % 2 ≠ 0 then Lean.throwError "hex%: odd number of hex digits"
  let bv8 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkRawNatLit 8)
  let rec go : List Char → Lean.Elab.Term.TermElabM Lean.Expr
    | [] => return Lean.mkApp (Lean.mkConst ``List.nil [0]) bv8
    | hi :: lo :: rest => do
      let some h := hexNibble hi | Lean.throwError "hex%: invalid hex digit"
      let some l := hexNibble lo | Lean.throwError "hex%: invalid hex digit"
      let b := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkRawNatLit 8)
        (Lean.mkRawNatLit (h * 16 + l))
      return Lean.mkApp3 (Lean.mkConst ``List.cons [0]) bv8 b (← go rest)
    | _ => Lean.throwError "hex%: unexpected trailing nibble"
  go cs

/-! ## Timestamps, Coin Tapes, and Universal `X` Independence -/

@[expose] def tsEk (withOpk : Bool) : Nat := if withOpk then 26 else 22
@[expose] def tsEnt (withOpk : Bool) : Nat := if withOpk then 27 else 23
@[expose] def tsDhsA (withOpk : Bool) : Nat := if withOpk then 28 else 24
@[expose] def tsM0 (withOpk : Bool) : Nat := if withOpk then 35 else 31
@[expose] def tsC0 (withOpk : Bool) : Nat := if withOpk then 36 else 32
@[expose] def tsDhsB (withOpk : Bool) : Nat := if withOpk then 42 else 38
@[expose] def entByte (withOpk : Bool) : BitVec 8 := BitVec.ofNat 8 (tsEnt withOpk + 1)

/-- 192-byte `init` random tape: `ek (32B) ++ replicate 128 entByte ++ dhsA (32B)`. -/
@[expose] def tapeInitBytes (withOpk : Bool) : HwBytes :=
  freshBytes (tsEk withOpk) 32 ++
  List.replicate 128 (entByte withOpk) ++
  freshBytes (tsDhsA withOpk) 32

@[expose] def tapeInit (withOpk : Bool) : List.Vector (BitVec 8) initiateTapeLen :=
  if withOpk then ⟨tapeInitBytes true, rfl⟩ else ⟨tapeInitBytes false, rfl⟩

/-- 64-byte `send` coins (`0x31 = 49 ≤ 96`, disjoint from `'m' = 109`). -/
@[expose] def cSend0 : HwBytes := List.replicate 64 0x31#8
@[expose] def cSend0Vec : List.Vector (BitVec 8) 64 := ⟨cSend0, rfl⟩

@[expose] def rcBytes (withOpk : Bool) : HwBytes := freshBytes (tsDhsB withOpk) 32
@[expose] def rcVal (withOpk : Bool) : BitVec 256 :=
  CryptoGames.HKDF.bytesToKey32 (rcBytes withOpk)

theorem keyToBytes32_rcVal (withOpk : Bool) :
    CryptoGames.HMAC.keyToBytes32 (rcVal withOpk) = rcBytes withOpk := by
  cases withOpk <;> decide

theorem pqInitModel_congr_extras (X Y : UnreachedPqxdhPrimitives) (W : PEParams)
    (st : PqParty) (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    pqInitModel X W st b t = pqInitModel Y W st b t := by
  have hs : SignalPqxdh.sha512Ref (blockLevelPrims X W) =
      SignalPqxdh.sha512Ref (blockLevelPrims Y W) := funext fun _ => by
    unfold SignalPqxdh.sha512Ref; congr 1
  have hsv : (modelPrims X W).sigVerify = (modelPrims Y W).sigVerify :=
    funext fun _ => funext fun _ => funext fun _ => by
      unfold modelPrims SignalPqxdh.xeddsaVerifyRef; dsimp only; rw [hs]; rfl
  unfold pqInitModel initiateState
  rw [show SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W st.me b t) =
      SignalPqxdh.Model.initiateKeys (modelPrims Y W) (initiateInput W st.me b t) by
    unfold SignalPqxdh.Model.initiateKeys
    rw [hsv, show (modelPrims X W).kemEncaps = (modelPrims Y W).kemEncaps from rfl,
      show (modelPrims X W).x25519Base = (modelPrims Y W).x25519Base from rfl,
      show (modelPrims X W).x25519 = (modelPrims Y W).x25519 from rfl,
      show (modelPrims X W).hkdfDerive96 = (modelPrims Y W).hkdfDerive96 from rfl]]

theorem pqRecvPrekeyModel_congr_extras (X Y : UnreachedPqxdhPrimitives) (W : PEParams)
    (st : PqParty) (m : PreKeyMessageFields) (rc : BitVec 256) :
    pqRecvPrekeyModel X W st m rc = pqRecvPrekeyModel Y W st m rc := by
  unfold pqRecvPrekeyModel recvPrekeyState
  rw [show SignalPqxdh.Model.acceptKeys (modelPrims X W) =
    SignalPqxdh.Model.acceptKeys (modelPrims Y W) from
    funext fun _ => by unfold SignalPqxdh.Model.acceptKeys; rfl]

/-! ## Computable Initial States and Bundle (`stA0_cli`, `stB0_cli`, `bE_cli`) -/

@[expose] def pubVec32 (a b : BitVec 8) : List.Vector (BitVec 8) 32 :=
  ⟨[a] ++ List.replicate 24 b ++ List.replicate 7 0#8, rfl⟩

@[expose] def privVec32 (a b c : BitVec 8) : List.Vector (BitVec 8) 32 :=
  ⟨[a] ++ List.replicate 30 b ++ [c], rfl⟩

@[expose] def idPubA_vec : List.Vector (BitVec 8) 32 := pubVec32 11#8 1#8
@[expose] def idPubB_vec : List.Vector (BitVec 8) 32 := pubVec32 19#8 9#8
@[expose] def spkPubB_vec : List.Vector (BitVec 8) 32 := pubVec32 19#8 11#8
@[expose] def opkPubB_vec : List.Vector (BitVec 8) 32 := pubVec32 27#8 23#8

@[expose] def basePubA_vec (withOpk : Bool) : List.Vector (BitVec 8) 32 :=
  if withOpk then pubVec32 99#8 94#8 else pubVec32 27#8 23#8

@[expose] def ephPubA_vec (withOpk : Bool) : List.Vector (BitVec 8) 32 :=
  if withOpk then pubVec32 35#8 29#8 else pubVec32 35#8 25#8

@[expose] def ephPrivA_vec (withOpk : Bool) : List.Vector (BitVec 8) 32 :=
  if withOpk then privVec32 24#8 29#8 93#8 else privVec32 24#8 25#8 89#8

@[expose] def ephPubB_vec (withOpk : Bool) : List.Vector (BitVec 8) 32 :=
  if withOpk then pubVec32 51#8 43#8 else pubVec32 43#8 39#8

@[expose] def ephPrivB_vec (withOpk : Bool) : List.Vector (BitVec 8) 32 :=
  if withOpk then privVec32 40#8 43#8 107#8 else privVec32 32#8 39#8 103#8

@[expose] def myKyberPub1568 : List.Vector (BitVec 8) 1568 :=
  List.Vector.replicate 1568 0x77#8

@[expose] def myKyberSec3168 : List.Vector (BitVec 8) 3168 :=
  ⟨List.replicate 1536 0#8 ++ List.replicate 1568 0x77#8 ++ List.replicate 64 0#8, rfl⟩

@[expose] def stA0_cli (_withOpk : Bool) : PqParty where
  party := .A
  me := ⟨List.Vector.replicate 32 1#8, 10#32⟩
  peerId := some ⟨⟨idPubB_vec⟩⟩
  session := none
  signed := []
  oneTime := []
  kyberOneTime := []
  kyberLastResort := []

@[expose] def stB0_cli (withOpk : Bool) : PqParty where
  party := .B
  me := ⟨List.Vector.replicate 32 9#8, 20#32⟩
  peerId := some ⟨⟨idPubA_vec⟩⟩
  session := none
  signed := [(1#32, ⟨List.Vector.replicate 32 11#8, mySigVec, 0⟩)]
  oneTime := if withOpk then [(3#32, some (List.Vector.replicate 32 23#8))] else []
  kyberOneTime := []
  kyberLastResort := [(2#32, ⟨myKyberPub1568, myKyberSec3168, mySigVec, 0⟩, [])]

@[expose] def bE_cli (withOpk : Bool) : PreKeyBundleFields where
  regId := 20#32
  spkId := 1#32
  spkPub := spkPubB_vec
  spkSig := mySigVec
  kpkId := 2#32
  kpkPub := myKyberPub1568
  kpkSig := mySigVec
  idPub := idPubB_vec
  opk := if withOpk then some (3#32, opkPubB_vec) else none

private theorem mkRecords_opaque_sig {withOpk : Bool} {t : DY.Bytes}
    (h : ((mkRecords withOpk).opaqueBytes t).length = 64) : (mkRecords withOpk).opaqueBytes t = mySigBytes := by
  dsimp only [mkRecords] at h ⊢; split_ifs at h ⊢
  · rw [myKyberPubBytes, List.length_replicate] at h; cases h
  · rfl

theorem mkRecords_opaque5 (withOpk : Bool) : (mkRecords withOpk).opaqueBytes (setupPublic (mkRecords withOpk) 5) = mySigBytes :=
  mkRecords_opaque_sig (mkRecords_wf withOpk).2.2.2.1
theorem mkRecords_opaque7 (withOpk : Bool) : (mkRecords withOpk).opaqueBytes (setupPublic (mkRecords withOpk) 7) = mySigBytes :=
  mkRecords_opaque_sig (mkRecords_wf withOpk).2.2.2.2.2.1

theorem keyPair_idA : (keyPairOf myParams.C (List.Vector.replicate 32 1#8)).publicKey.bytes = idPubA_vec := by decide +kernel
theorem keyPair_idB : (keyPairOf myParams.C (List.Vector.replicate 32 9#8)).publicKey.bytes = idPubB_vec := by decide +kernel
theorem keyPair_spkB : (keyPairOf myParams.C (List.Vector.replicate 32 11#8)).publicKey.bytes = spkPubB_vec := by decide +kernel
theorem keyPair_opkB : (keyPairOf myParams.C (List.Vector.replicate 32 23#8)).publicKey.bytes = opkPubB_vec := by decide +kernel

/-! ## Fast Curve25519 / XEdDSA Short-Circuit Bridge -/

section FastCurveBridge

open VerifiedLibraries.Common (edOrderL fpInv recoverXEven EdPoint edZero edSmul)
open LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint (
  edSmul_edOrderL_eq_edZero_of_extLoop montLiftEd montLiftEd_eq_some_of_witness montToEdwards
  signalMontLiftEd_eq
)

attribute [local irreducible] fpInv recoverXEven montLiftEd montToEdwards edSmul

private def idPubB_ed : EdPoint :=
  ⟨12893379769937409070885078791022480091371600713997733562655374796140365054228,
   36986324700564178333755582630076033137746665216206247752428381271191542462764⟩

private def basePubA_ed : Bool → EdPoint
  | false =>
    ⟨894876293613336184566816227755714946995729436247532007424569491225980213466,
     5939010571823288455604064213266007737308572192818143217675549303121767558536⟩
  | true =>
    ⟨9925413356699933603403806410407956843182943490071438606480536933878847155632,
     21791398587281720237891747852681656448169713247134360314039759257844630496033⟩

private theorem hm_ite_true {α : Sort _} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

local macro "mk_montLift" u:term "," inv:term "," P:term "," v:term : term =>
  `((montLiftEd_eq_some_of_witness (uNat := $u) (inv1my := $inv) (P := $P)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    $v 0#8 (by decide) (by decide))

private theorem idPubB_montLiftEd : montLiftEd idPubB_vec 0#8 = some idPubB_ed :=
  mk_montLift 56715460385611421489716309141452797736077752721745629481235,
    28357730192805710744858154570726398868038876360872814740618, idPubB_ed, idPubB_vec

private theorem basePubA_montLiftEd (withOpk : Bool) :
    montLiftEd (basePubA_vec withOpk) 0#8 = some (basePubA_ed withOpk) := by
  cases withOpk
  · exact mk_montLift 144939509874340299362608345583712705325532034733349942007579,
      72469754937170149681304172791856352662766017366674971003790, basePubA_ed false, basePubA_vec false
  · exact mk_montLift 592361475138608180003703673255173665243478750649343241248355,
      296180737569304090001851836627586832621739375324671620624178, basePubA_ed true, basePubA_vec true

private theorem sigVerify_myParams_idPubB (msg : List UInt8) :
    (modelPrims nvX myParams).sigVerify (vecU8 idPubB_vec) msg (vecU8 mySigVec) = true :=
  sigVerify_sigZero64_of_zeroSha512 nvX myParams idPubB_vec idPubB_ed
    ((signalMontLiftEd_eq idPubB_vec 0#8).trans idPubB_montLiftEd)
    (fun _ _ => by unfold SignalPqxdh.sha512Step; dsimp only [blockLevelPrims, myParams, WitnessBase.myParams, WitnessBase.myHooks]; decide)
    msg

private theorem hm_isCanonicalRef_of_some (B : SignalPqxdh.Primitives) (pk : List UInt8) (P : EdPoint)
    (hg : (pk.length == 32 && ((pk.getD 31 0 &&& 0x80) == 0) && SignalPqxdh.scalarIsInRange pk) = true)
    (hm : B.montToEd pk 0 = some P) :
    SignalPqxdh.isCanonicalRef B pk = B.isTorsionFree P := by
  rw [SignalPqxdh.isCanonicalRef.eq_def, hm_ite_true hg]
  split
  · rename_i Q hQ; exact congrArg B.isTorsionFree (Option.some.inj (hQ.symm.trans hm))
  · rename_i hQ; exact absurd (hQ.symm.trans hm) nofun

private theorem hm_upd9_isCanonical (B1 : SignalPqxdh.Primitives)
    (sv h96 rcc cks ckn dmk ae ad) (pk : List UInt8) :
    ({ B1 with
        sigVerify := sv, isCanonical := SignalPqxdh.isCanonicalRef B1, hkdfDerive96 := h96,
        rootCreateChain := rcc, chainKdfSeed := cks, chainKdfNext := ckn,
        deriveMsgKeys := dmk, aeadEnc := ae, aeadDec := ad } : SignalPqxdh.Primitives).isCanonical pk =
      SignalPqxdh.isCanonicalRef B1 pk := rfl

private theorem hm_upd1_isCanonicalRef (B : SignalPqxdh.Primitives) (s512) (pk : List UInt8) :
    SignalPqxdh.isCanonicalRef { B with sha512 := s512 } pk = SignalPqxdh.isCanonicalRef B pk := rfl

private theorem hm_upd_isTorsionFree (B : SignalPqxdh.Primitives) (f : EdPoint → Bool) (P : EdPoint) :
    ({ B with isTorsionFree := f } : SignalPqxdh.Primitives).isTorsionFree P = f P := rfl

private theorem isCanonical_myParams_basePubA (withOpk : Bool) :
    (modelPrims nvX myParams).isCanonical (vecU8 (basePubA_vec withOpk)) = true := by
  have hguard : ((vecU8 (basePubA_vec withOpk)).length == 32 &&
      (((vecU8 (basePubA_vec withOpk)).getD 31 0 &&& 0x80) == 0) &&
      SignalPqxdh.scalarIsInRange (vecU8 (basePubA_vec withOpk))) = true := by cases withOpk <;> decide
  have hm : (blockLevelPrims nvX myParams).montToEd (vecU8 (basePubA_vec withOpk)) 0 =
      some (basePubA_ed withOpk) := by
    change SignalPqxdh.montLiftEd (u8Vec 32 (vecU8 (basePubA_vec withOpk))).toList (0 : UInt8).toBitVec = _
    rw [show (0 : UInt8).toBitVec = 0#8 from rfl, signalMontLiftEd_eq, u8Vec_vecU8]
    exact basePubA_montLiftEd withOpk
  have hcanon : ∀ pk, (modelPrims nvX myParams).isCanonical pk =
      SignalPqxdh.isCanonicalRef (blockLevelPrims nvX myParams) pk := fun pk =>
    (hm_upd9_isCanonical _ _ _ _ _ _ _ _ _ pk).trans (hm_upd1_isCanonicalRef _ _ pk)
  have htf : ∀ P, (blockLevelPrims nvX myParams).isTorsionFree P = (edSmul edOrderL P == edZero) := fun P =>
    (congrArg (fun B : SignalPqxdh.Primitives => B.isTorsionFree P)
      (show blockLevelPrims nvX myParams =
        { blockLevelPrims nvX myParams with isTorsionFree := fun Q => edSmul edOrderL Q == edZero } from rfl)).trans
      (hm_upd_isTorsionFree _ _ P)
  rw [hcanon, hm_isCanonicalRef_of_some _ _ (basePubA_ed withOpk) hguard hm, htf]
  cases withOpk <;> (rw [edSmul_edOrderL_eq_edZero_of_extLoop (by decide +kernel)]; decide)

@[expose] def myModelPrimsFast : SignalPqxdh.Primitives :=
  { modelPrims nvX myParams with sigVerify := fun _ _ _ => true, isCanonical := fun _ => true }

theorem initiateKeys_eq_fast {b : PreKeyBundleFields}
    (hikB : b.idPub = idPubB_vec) (hspk : b.spkSig = mySigVec) (hkpk : b.kpkSig = mySigVec)
    (me : LocalIdentity) (t : List.Vector (BitVec 8) initiateTapeLen) :
    SignalPqxdh.Model.initiateKeys (modelPrims nvX myParams) (initiateInput myParams me b t) =
      SignalPqxdh.Model.initiateKeys myModelPrimsFast (initiateInput myParams me b t) := by
  unfold SignalPqxdh.Model.initiateKeys initiateInput; dsimp only []
  rw [hikB, hspk, hkpk, sigVerify_myParams_idPubB, sigVerify_myParams_idPubB]; rfl

theorem acceptKeys_eq_fast {m : PreKeyMessageFields} {withOpk : Bool}
    (hbase : m.baseKey = basePubA_vec withOpk) (me : LocalIdentity) (k : ResponderPreKeySecrets) :
    SignalPqxdh.Model.acceptKeys (modelPrims nvX myParams) (acceptInput myParams me k m) =
      SignalPqxdh.Model.acceptKeys myModelPrimsFast (acceptInput myParams me k m) := by
  unfold SignalPqxdh.Model.acceptKeys acceptInput; dsimp only []
  rw [hbase, isCanonical_myParams_basePubA withOpk]; rfl

end FastCurveBridge

/-! ## Closed-Form Evaluation of the 3 CLI Calls -/

@[expose] def kyberCt0_vec (withOpk : Bool) : List.Vector (BitVec 8) 1568 :=
  ⟨[0xa1#8] ++ List.replicate 32 (if withOpk then 0x1c#8 else 0x18#8) ++
    List.replicate 32 0x77#8 ++ List.replicate 1503 0x00#8, by cases withOpk <;> rfl⟩

@[expose] def kyberWithTag0 (withOpk : Bool) : HwBytes :=
  [0x08#8] ++ (kyberCt0_vec withOpk).1

@[expose] def x_A (withOpk : Bool) : RecordExtras :=
  { pending := ⟨if withOpk then some 3#32 else none, 1#32, ⟨basePubA_vec withOpk⟩, 0#64⟩
    kyber := some ⟨2#32, kyberWithTag0 withOpk⟩
    remoteRegistrationId := 20#32
    localRegistrationId := 10#32
    aliceBaseKey := [5#8] ++ (basePubA_vec withOpk).1 }

@[expose] def x_B (withOpk : Bool) : RecordExtras :=
  { pending := ⟨none, 0#32, ⟨basePubA_vec withOpk⟩, 0#64⟩
    kyber := none
    remoteRegistrationId := 10#32
    localRegistrationId := 20#32
    aliceBaseKey := [5#8] ++ (basePubA_vec withOpk).1 }

@[expose] def pqHdrA0 (withOpk : Bool) : HwBytes :=
  hex% "0a260a20" ++
  (if withOpk then hex% "67aab4e7b05697b39265cc9deb85a2df36bbe8af0671e4686309a791106c7fcc"
   else hex% "ce74e41add00bfb00748b54866abc010057ba382161af8435fd14f7bb9074281") ++
  hex% "18012200"

@[expose] def pqCore (withOpk : Bool) : HwBytes :=
  if withOpk then
    hex% "080112440a206b143d5cb9e1fd13101514274e8aca67d119d42ece89b0442275
          683f5cdca569122053353c744233b5d6952943eec9d2389e0059501ae21798ef
          db291259da89fcfb"
  else
    hex% "080112440a202535764e75c8e1cd3a0ad6157b076dc225de6cb3bd774c18b7d7
          c006d39f1d3d1220ea4c8a9c62cef42a1abfee5910b54950b48c1971fbd6ed45
          184cb286ecde7ad1"

@[expose] def pqKey1 (withOpk : Bool) : HwBytes :=
  if withOpk then hex% "dc9384f059346c30e4b2ef595f79b5f6bc8ed5843e990c85a392f91c59d5e508"
  else hex% "79d3becbb0b921deecb974fc8de1ae50184173eb93e112e59f796b4e5407ed3c"

@[expose] def pqKey2 (withOpk : Bool) : HwBytes :=
  if withOpk then hex% "889d56285dec733d470ea84568caa394af6f69400535eb728c39165dc0dc047c"
  else hex% "53c890e6a896277a8fed055775b152d28320f78dc5754b4869873ce047e3d7bc"

@[expose] def pqKey3 (withOpk : Bool) : HwBytes :=
  if withOpk then hex% "d164224c7518c495dfd77adfc22706f5e07ec2a852010efe9f42bb4ed7e29ce9"
  else hex% "7f5701cb778ab534053c2125dbc2ea1c027549087f054c8cd7ff5e3a89ce8d5e"

@[expose] def pqPairs (withOpk : Bool) : HwBytes :=
  if withOpk then hex% "ce29059e4751b616b44892cd077f190f2e64b7d9a9ce466b932ab9f2e24f6dc2"
  else hex% "fb283990248187a5e30fffaf48abd9d3eda3b62eb328cb43100b473686d58679"

@[expose] def pqPairEntries : HwBytes → HwBytes
  | a :: b :: rest => hex% "120600000000" ++ [a, b] ++ pqPairEntries rest
  | _ => []

@[expose] def pqEpochTail (withOpk : Bool) (idx : BitVec 8) : HwBytes :=
  hex% "1ab91d12b61d0aae1c" ++ pqCore withOpk ++ hex% "1a8009" ++
  List.replicate 1152 0x00#8 ++ hex% "22e012" ++ List.replicate 2400 0x00#8 ++
  hex% "12820108" ++ [idx] ++ pqPairEntries (pqPairs withOpk)

@[expose] def pqA0 (withOpk : Bool) : HwBytes :=
  pqHdrA0 withOpk ++ hex% "1a4c0a4a0a48" ++ pqCore withOpk

@[expose] def pqA1 (withOpk : Bool) : HwBytes :=
  pqHdrA0 withOpk ++ hex% "12701a4a0a2408011220" ++ pqKey1 withOpk ++
  hex% "12221220" ++ pqKey2 withOpk ++ hex% "2220" ++ pqKey3 withOpk ++
  hex% "3200" ++ pqEpochTail withOpk 1#8

@[expose] def pqB1 (withOpk : Bool) : HwBytes :=
  hex% "127208011a4a0a221220" ++ pqKey2 withOpk ++ hex% "122408011220" ++ pqKey1 withOpk ++
  hex% "2220" ++ pqKey3 withOpk ++ hex% "32001ab30132b0010a48" ++ pqCore withOpk ++
  hex% "126408301010" ++ (List.replicate 16 (hex% "1a0400000000")).flatten

@[expose] def rkA1 (withOpk : Bool) : BitVec 256 :=
  if withOpk then 0x3c01b0ab17b7b5be172d37e8bd6e2bf0772e490dfa1a9567f80ecb7758cf0cfc#256
  else 0xfdb888904f1a367fc174f4659658580c763ba158762cbc5b0252da3cc448edac#256

@[expose] def cksA1 (withOpk : Bool) : BitVec 256 :=
  if withOpk then 0x053b1e9ae021748969783b423f14a20f600502c3df99b3223b4179dfe3aaf665#256
  else 0xc2c1f5c5a8d431d07ea977dfc0fcbe08112d70bb0417841beb1d00ba63f50a96#256

@[expose] def ckrA1 (withOpk : Bool) : BitVec 256 :=
  if withOpk then 0xbbd58f58490818108a330de81ef41d4c4f8acc0b13614f90159038de044b44ac#256
  else 0xa886fc2f2cec35c909c03f0d7fcfbcd12ae8993676557c8f408b9ba3a7459cb8#256

@[expose] def cksA2 (withOpk : Bool) : BitVec 256 :=
  if withOpk then 0x0e7596039b2aa87c6036d42eb0f2fdca1a240e146f63fdb4a6c614dad13e657c#256
  else 0xaa5e60529f6a3b3c7cda3a8cc5bcd6a5c929511ef7652cd9eaaa2fac3f398b68#256

@[expose] def g_A1 (withOpk : Bool) : GhostState HwBytes :=
  ⟨.A,
    { sessionVersion := 4#32
      localIdentity := ⟨⟨idPubA_vec⟩⟩
      remoteIdentity := some ⟨⟨idPubB_vec⟩⟩
      rootKey := rkA1 withOpk
      previousCounter := 0#32
      senderChain := some ⟨⟨⟨ephPubA_vec withOpk⟩, ⟨ephPrivA_vec withOpk⟩⟩, ⟨cksA1 withOpk, 0#32⟩⟩
      receiverChains := [⟨⟨spkPubB_vec⟩, some ⟨ckrA1 withOpk, 0#32⟩, []⟩]
      pendingPreKey := true
      pqRatchetState := pqA0 withOpk },
    0, [0]⟩

@[expose] def g_A2 (withOpk : Bool) : GhostState HwBytes :=
  ⟨.A,
    { (g_A1 withOpk).session with
      senderChain := some ⟨⟨⟨ephPubA_vec withOpk⟩, ⟨ephPrivA_vec withOpk⟩⟩, ⟨cksA2 withOpk, 1#32⟩⟩
      pqRatchetState := pqA1 withOpk },
    0, [0]⟩

@[expose] def stA1_cli (withOpk : Bool) : PqParty :=
  { stA0_cli withOpk with peerId := some ⟨⟨idPubB_vec⟩⟩, session := some (x_A withOpk, g_A1 withOpk) }

@[expose] def stA2_cli (withOpk : Bool) : PqParty :=
  { stA0_cli withOpk with peerId := some ⟨⟨idPubB_vec⟩⟩, session := some (x_A withOpk, g_A2 withOpk) }

@[expose] def pkAddrMid : HwBytes :=
  hex% "3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601"

@[expose] def innerBytes0 (withOpk : Bool) : HwBytes :=
  hex% "440a2105" ++ (ephPubA_vec withOpk).1 ++
  (if withOpk then hex% "100018002210353f0d3cdc2bce9ae773a4c303cd709b2a25"
   else hex% "100018002210e960bb04661c89c46313d636861bf6882a25") ++
  List.replicate 4 0x01#8 ++ List.replicate 33 0x00#8 ++ pkAddrMid ++
  (if withOpk then hex% "329cc969b93676c5" else hex% "7ea7544c37cae473")

@[expose] def pkMsg0 (withOpk : Bool) : PreKeyMessageFields where
  regId := 10#32
  opkId := if withOpk then some 3#32 else none
  spkId := 1#32
  kpkId := 2#32
  kyberCt := kyberCt0_vec withOpk
  baseKey := basePubA_vec withOpk
  idPub := idPubA_vec
  inner := innerBytes0 withOpk

@[expose] def wire0 (withOpk : Bool) : HwBytes := wirePrekey :: (pkMsg0 withOpk).bytes

@[expose] def rkB1 (withOpk : Bool) : BitVec 256 :=
  if withOpk then 0xa38193e9e37473741d83c45a49a6923e138c9cf45dd3c79b4e5ee3c88a2021ae#256
  else 0x1fad72f18e51578c9453491933b63c52ed12bc983d5cccefcf3015eb51e07d02#256

@[expose] def cksB1 (withOpk : Bool) : BitVec 256 :=
  if withOpk then 0x0b9ec3a6cf4014de4b35b96ef106d99551724aae88d7f08659ea7abbe4ada8cc#256
  else 0xbe27055e7e3a248bfe4b781ae1eb29db832c222487b49430aafcb7c672667aa1#256

@[expose] def g_B1 (withOpk : Bool) : GhostState HwBytes :=
  ⟨.B,
    { sessionVersion := 4#32
      localIdentity := ⟨⟨idPubB_vec⟩⟩
      remoteIdentity := some ⟨⟨idPubA_vec⟩⟩
      rootKey := rkB1 withOpk
      previousCounter := 0#32
      senderChain := some ⟨⟨⟨ephPubB_vec withOpk⟩, ⟨ephPrivB_vec withOpk⟩⟩, ⟨cksB1 withOpk, 0#32⟩⟩
      receiverChains := [⟨⟨ephPubA_vec withOpk⟩, some ⟨cksA2 withOpk, 1#32⟩, []⟩]
      pendingPreKey := false
      pqRatchetState := pqB1 withOpk },
    1, [1]⟩

@[expose] def stB0Marked (withOpk : Bool) : PqParty :=
  { stB0_cli withOpk with
    kyberLastResort :=
      [(2#32, ⟨myKyberPub1568, myKyberSec3168, mySigVec, 0⟩, [(1#32, basePubA_vec withOpk)])] }

@[expose] def stB1_cli (withOpk : Bool) : PqParty :=
  { stB0Marked withOpk with
    peerId := some ⟨⟨idPubA_vec⟩⟩
    session := some (x_B withOpk, g_B1 withOpk)
    oneTime := if withOpk then [(3#32, none)] else [] }

theorem wire0_eq (withOpk : Bool) : wire0 withOpk = wirePrekey :: (pkMsg0 withOpk).bytes := rfl

/-! ## Decidable `PqParty` Structural Equality (`eq_of_decReprOut`) -/

@[expose] def eqOpt {α : Type} (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true | some a, some b => eq a b | _, _ => false

@[expose] def eqList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true | a :: as, b :: bs => eq a b && eqList eq as bs | _, _ => false

@[expose] def eqParty : CryptoGames.Party → CryptoGames.Party → Bool
  | .A, .A | .B, .B => true | _, _ => false

@[expose] def eqKyber (a b : CryptoVerification.SignalSession.PqKyberKey) : Bool :=
  a.1.1 == b.1.1 && a.2.1 == b.2.1 && a.3.1 == b.3.1 && a.4 == b.4

@[expose] def eqSess (a b : SessionState Bytes) : Bool :=
  a.1 == b.1 && a.2.1.1.1 == b.2.1.1.1 && eqOpt (fun x y => x.1.1.1 == y.1.1.1) a.3 b.3 &&
  a.4 == b.4 && a.5 == b.5 &&
  eqOpt (fun x y => x.1.1.1.1 == y.1.1.1.1 && x.1.2.1.1 == y.1.2.1.1 &&
    x.2.1 == y.2.1 && x.2.2 == y.2.2) a.6 b.6 &&
  eqList (fun x y => x.1.1.1 == y.1.1.1 &&
    eqOpt (fun c d => c.1 == d.1 && c.2 == d.2) x.2 y.2 &&
    eqList (fun c d => c.1 == d.1 && c.2 == d.2) x.3 y.3) a.7 b.7 &&
  a.8 == b.8 && a.9 == b.9

@[expose] def eqPqParty (a b : PqParty) : Bool :=
  eqParty a.1 b.1 && a.2.1.1 == b.2.1.1 && a.2.2 == b.2.2 &&
  eqOpt (fun x y => x.1.1.1 == y.1.1.1) a.3 b.3 &&
  eqOpt (fun (x, g) (y, h) =>
    x.1.1 == y.1.1 && x.1.2 == y.1.2 && x.1.3.1.1 == y.1.3.1.1 && x.1.4 == y.1.4 &&
    eqOpt (fun (k₁ k₂ : CryptoGames.LibsignalSessionApi.PendingKyberPreKey) =>
      k₁.preKeyId == k₂.preKeyId && k₁.ciphertext == k₂.ciphertext) x.2 y.2 &&
    x.3 == y.3 && x.4 == y.4 && x.5 == y.5 &&
    eqParty g.1 h.1 && eqSess g.2 h.2 && g.3 == h.3 && g.4 == h.4) a.4 b.4 &&
  eqList (fun (i, s) (j, t) => i == j && s.1.1 == t.1.1 && s.2.1 == t.2.1 && s.3 == t.3) a.5 b.5 &&
  eqList (fun (i, o) (j, p) => i == j && eqOpt (fun x y => x.1 == y.1) o p) a.6 b.6 &&
  eqList (fun (i, o) (j, p) => i == j && eqOpt eqKyber o p) a.7 b.7 &&
  eqList (fun (i, k, us) (j, l, vs) => i == j && eqKyber k l &&
    eqList (fun (u v : BitVec 32 × List.Vector (BitVec 8) 32) => u.1 == v.1 && u.2.1 == v.2.1) us vs)
    a.8 b.8

private theorem eqOpt_sound {α : Type} {eq : α → α → Bool}
    (h : ∀ a b, eq a b = true → a = b) : ∀ {a b : Option α}, eqOpt eq a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, he => congrArg some (h _ _ he)

private theorem eqList_sound {α : Type} {eq : α → α → Bool}
    (h : ∀ a b, eq a b = true → a = b) : ∀ {a b : List α}, eqList eq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, he => by
    simp only [eqList, Bool.and_eq_true] at he; rw [h _ _ he.1, eqList_sound h he.2]

private theorem eqParty_sound : ∀ {a b : CryptoGames.Party}, eqParty a b = true → a = b
  | .A, .A, _ | .B, .B, _ => rfl

private theorem eqId_sound : ∀ {a b : CryptoGames.LibsignalSession.IdentityKey},
    (a.1.1.1 == b.1.1.1) = true → a = b
  | ⟨⟨⟨_, _⟩⟩⟩, ⟨⟨⟨_, _⟩⟩⟩, h => by simp only [beq_iff_eq] at h; subst h; rfl

private theorem eqKyber_sound : ∀ {a b : CryptoVerification.SignalSession.PqKyberKey},
    eqKyber a b = true → a = b
  | ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _⟩, h => by
    simp only [eqKyber, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

private theorem eqSess_sound : ∀ {a b : SessionState Bytes}, eqSess a b = true → a = b
  | ⟨_, ⟨⟨⟨_, _⟩⟩⟩, _, _, _, _, _, _, _⟩, ⟨_, ⟨⟨⟨_, _⟩⟩⟩, _, _, _, _, _, _, _⟩, h => by
    simp only [eqSess, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h3⟩, rfl⟩, rfl⟩, h6⟩, h7⟩, rfl⟩, rfl⟩
    rw [eqOpt_sound (fun _ _ => eqId_sound) h3,
      eqOpt_sound (fun ⟨⟨⟨⟨_, _⟩⟩, ⟨⟨_, _⟩⟩⟩, ⟨_, _⟩⟩ ⟨⟨⟨⟨_, _⟩⟩, ⟨⟨_, _⟩⟩⟩, ⟨_, _⟩⟩ h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl) h6,
      eqList_sound (fun ⟨⟨⟨_, _⟩⟩, _, _⟩ ⟨⟨⟨_, _⟩⟩, _, _⟩ h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨rfl, hc⟩, hm⟩
        rw [eqOpt_sound (fun ⟨_, _⟩ ⟨_, _⟩ h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl) hc,
            eqList_sound (fun ⟨_, _⟩ ⟨_, _⟩ h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl) hm]) h7]

private theorem eqPqParty_sound : ∀ {a b : PqParty}, eqPqParty a b = true → a = b
  | ⟨_, ⟨⟨_, _⟩, _⟩, _, _, _, _, _, _⟩, ⟨_, ⟨⟨_, _⟩, _⟩, _, _, _, _, _, _⟩, h => by
    simp only [eqPqParty, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, rfl⟩, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    rw [eqParty_sound h1, eqOpt_sound (fun _ _ => eqId_sound) h3,
      eqOpt_sound (fun ⟨⟨⟨_, _, ⟨⟨_, _⟩⟩, _⟩, _, _, _, _⟩, ⟨_, _, _, _⟩⟩
          ⟨⟨⟨_, _, ⟨⟨_, _⟩⟩, _⟩, _, _, _, _⟩, ⟨_, _, _, _⟩⟩ h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩, rfl⟩, rfl⟩, rfl⟩, hg1⟩, hg2⟩, rfl⟩, rfl⟩
        rw [eqOpt_sound (fun ⟨_, _⟩ ⟨_, _⟩ h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl) hk,
            eqParty_sound hg1, eqSess_sound hg2]) h4,
      eqList_sound (fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩, _⟩⟩ ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩, _⟩⟩ h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl) h5,
      eqList_sound (fun ⟨_, _⟩ ⟨_, _⟩ h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, eqOpt_sound (fun ⟨_, _⟩ ⟨_, _⟩ h => by simp only [beq_iff_eq] at h; cases h; rfl) h.2]) h6,
      eqList_sound (fun ⟨_, _⟩ ⟨_, _⟩ h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, eqOpt_sound (fun _ _ => eqKyber_sound) h.2]) h7,
      eqList_sound (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, eqKyber_sound h.1.2, eqList_sound (fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl) h.2]) h8]

@[expose] def decReprOut (a b : Option (Option (PqParty × HwBytes))) : Bool :=
  eqOpt (eqOpt fun (p, bs) (q, cs) => eqPqParty p q && bs == cs) a b

theorem eq_of_decReprOut {a b : Option (Option (PqParty × HwBytes))} (h : decReprOut a b = true) : a = b :=
  eqOpt_sound (fun _ _ => eqOpt_sound fun ⟨_, _⟩ ⟨_, _⟩ h => by
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [eqPqParty_sound h.1, h.2]) h

private theorem tapeInit_eq (withOpk : Bool) :
    tapeInit withOpk = ⟨tapeInitBytes withOpk, by cases withOpk <;> rfl⟩ := by cases withOpk <;> rfl

private theorem initStep_eq (withOpk : Bool) :
    pqInitModel nvX myParams (stA0_cli withOpk) (bE_cli withOpk) (tapeInit withOpk) =
      some (some (stA1_cli withOpk, [])) := by
  unfold pqInitModel initiateState
  rw [initiateKeys_eq_fast rfl rfl rfl, tapeInit_eq]
  cases withOpk <;> exact eq_of_decReprOut (by decide +kernel)

theorem initStep_eq_any (X : UnreachedPqxdhPrimitives) (withOpk : Bool) :
    pqInitModel X myParams (stA0_cli withOpk) (bE_cli withOpk) (tapeInit withOpk) =
      some (some (stA1_cli withOpk, [])) :=
  (pqInitModel_congr_extras X nvX ..).trans (initStep_eq withOpk)

theorem sendStep_eq (withOpk : Bool) :
    pqSendModel myParams (stA1_cli withOpk) pt0 cSend0 = some (some (stA2_cli withOpk, wire0 withOpk)) := by
  cases withOpk <;> exact eq_of_decReprOut (by decide +kernel)

theorem markKyberUsed_stB0 (withOpk : Bool) :
    markKyberUsed (stB0_cli withOpk) (pkMsg0 withOpk) = some (stB0Marked withOpk) := by
  cases withOpk <;>
    (unfold markKyberUsed
     rw [show (stB0_cli _).kyberOneTime.lookup (pkMsg0 _).kpkId = none from rfl,
         show (stB0_cli _).kyberLastResort.lookup (pkMsg0 _).kpkId =
           some (⟨myKyberPub1568, myKyberSec3168, mySigVec, 0⟩, []) from rfl]
     simp only [List.not_mem_nil]; rfl)

private theorem recvStep_eq (withOpk : Bool) :
    pqRecvPrekeyModel nvX myParams (stB0_cli withOpk) (pkMsg0 withOpk) (rcVal withOpk) =
      some (some (stB1_cli withOpk, pt0)) := by
  unfold pqRecvPrekeyModel recvPrekeyState
  simp only [acceptKeys_eq_fast (m := pkMsg0 withOpk) (withOpk := withOpk) rfl, markKyberUsed_stB0]
  cases withOpk <;> exact eq_of_decReprOut (by decide +kernel)

theorem recvStep_eq_any (X : UnreachedPqxdhPrimitives) (withOpk : Bool) :
    pqRecvPrekeyModel X myParams (stB0_cli withOpk) (pkMsg0 withOpk) (rcVal withOpk) =
      some (some (stB1_cli withOpk, pt0)) :=
  (pqRecvPrekeyModel_congr_extras X nvX ..).trans (recvStep_eq withOpk)

/-! ## Shared `PqxdhPartyInSpecDomain` and Reachability Helpers -/

private theorem wf_file_pair_of_le_cap {f : String × HwBytes} (h : f.2.length ≤ fileCapBytes) :
    f.2.length < 2 ^ 31 ∧
      ((∀ i, f.1 ≠ CryptoVerification.SignalSession.baseKeysFile i) → f.2.length ≤ fileCapBytes) :=
  ⟨by unfold fileCapBytes at h; omega, fun _ => h⟩

private theorem encodeDir_some_of_none (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
    (hsess : st.session = some (x, g))
    (hbase : ∀ f ∈ encodeDir myParams { st with session := none }, f.2.length ≤ fileCapBytes)
    (hrec : (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes) :
    ∀ f ∈ encodeDir myParams st, f.2.length < 2 ^ 31 ∧
      ((∀ i, f.1 ≠ CryptoVerification.SignalSession.baseKeysFile i) → f.2.length ≤ fileCapBytes) := by
  intro f hf; apply wf_file_pair_of_le_cap
  unfold encodeDir at hf hbase; dsimp only at hf hbase; rw [hsess] at hf
  simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hf hbase
  by_cases h : f = (CryptoVerification.SignalSession.sessionFile
      (CryptoVerification.SignalSession.partyAddress st.party.other), encodeRecordUnderExtras (fun _ => x) g)
  · subst h; exact hrec
  · simp only [h, or_false] at hf; exact hbase f hf

theorem mkWfPq_some {st : PqParty} {x₀ : RecordExtras} {g : GhostState HwBytes}
    (hsess : st.session = some (x₀, g))
    (hreach : ∃ g₀ : GhostState HwBytes,
      ReachablePqxdhSession myParams st.me x₀ g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session)
    (hparty : g.party = st.party) (hrec : (encodeRecordUnderExtras (fun _ => x₀) g).length ≤ fileCapBytes)
    (hbase : ∀ f ∈ encodeDir myParams { st with session := none }, f.2.length ≤ fileCapBytes)
    (hnd : (st.signed.map (·.1)).Nodup ∧ (st.oneTime.map (·.1)).Nodup ∧
      (st.kyberOneTime.map (·.1)).Nodup ∧ (st.kyberLastResort.map (·.1)).Nodup) :
    PqxdhPartyInSpecDomain myParams st := by
  refine ⟨fun x g' hs => ?_, encodeDir_some_of_none st x₀ g hsess hbase hrec, hnd.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2⟩
  rw [hsess] at hs; rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, rfl⟩
  exact ⟨hreach, hparty, by unfold fileCapBytes at hrec; omega⟩

private theorem pqParty_step_fields {st st' : PqParty} {x : RecordExtras} {g g' : GhostState HwBytes}
    {s : SessionState HwBytes} {w w' : HwBytes} {p}
    (hsess' : st'.session = some (x, g'))
    (h : some (some ({ st with peerId := p, session := some (x, { g with session := s }) }, w)) =
      some (some (st', w'))) :
    st'.me = st.me ∧ { g with session := s } = g' := by
  have hst := (Prod.mk.inj (Option.some.inj (Option.some.inj h))).1
  have hs := congrArg PqParty.session hst; rw [hsess'] at hs
  exact ⟨by rw [← hst], (Prod.mk.inj (Option.some.inj hs)).2⟩

private theorem reachPq_of_pqInitModel {st st' : PqParty} {b : PreKeyBundleFields}
    {t : List.Vector (BitVec 8) initiateTapeLen} {x : RecordExtras} {g : GhostState HwBytes}
    (htr : st.trusts ⟨⟨b.idPub⟩⟩ = true) (hsess' : st'.session = some (x, g))
    (hinit : pqInitModel nvX myParams st b t = some (some (st', []))) :
    ∃ g₀ : GhostState HwBytes, ReachablePqxdhSession myParams st'.me x g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session := by
  unfold pqInitModel at hinit; simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinit
  rcases hi : initiateState nvX myParams st.party st.me b t with _ | ⟨x0, g0⟩ <;> rw [hi] at hinit; · cases hinit
  have hst := (Prod.mk.inj (Option.some.inj (Option.some.inj hinit))).1
  have hsess := congrArg PqParty.session hst; rw [hsess'] at hsess
  rcases Prod.mk.inj (Option.some.inj hsess) with ⟨rfl, rfl⟩
  exact ⟨g0, (by rw [← hst] : st'.me = st.me) ▸ .initiate nvX st.party st.me b t x0 g0 hi, rfl, rfl⟩

theorem reachPq_of_pqSendModel {st st' : PqParty} {x : RecordExtras} {g g' : GhostState HwBytes} {m r wire : HwBytes}
    (hsess : st.session = some (x, g)) (hsess' : st'.session = some (x, g'))
    (hR : ∃ g₀ : GhostState HwBytes, ReachablePqxdhSession myParams st.me x g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31)
    (hsend : pqSendModel myParams st m r = some (some (st', wire))) :
    ∃ g₁ : GhostState HwBytes, ReachablePqxdhSession myParams st'.me x g₁ ∧ g₁.party = g'.party ∧ g₁.session = g'.session := by
  rcases hR with ⟨g₀, hR₀, hgp, hgs⟩
  have hlen₀ : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by simpa only [encodeRecordUnderExtras, hgs] using hlen
  unfold pqSendModel at hsend; rw [hsess] at hsend; dsimp only at hsend
  rcases henc : SessionState.messageEncrypt myParams.C protoSignalCodec (pqxdhSpqrSession myParams)
      ((pqxdhSessionParams myParams).sendAddrs g.party) m r g.session with ⟨err | msg, s⟩
  · cases err <;> simp [henc] at hsend
  · rw [henc] at hsend; dsimp only at hsend
    rcases hrem : g.session.remoteIdentity with _ | k <;> rw [hrem] at hsend; · cases hsend
    dsimp only at hsend; split_ifs at hsend; · cases hsend
    all_goals
      obtain ⟨hme, hg'⟩ := pqParty_step_fields hsess' hsend
      have hpeq : ((pqxdhSessionParams myParams).send g₀ m r).1.party = g.party ∧
          ((pqxdhSessionParams myParams).send g₀ m r).1.session = s := by
        unfold CryptoGames.LibsignalSession.Params.send
        rw [show (pqxdhSessionParams myParams).C = myParams.C from rfl,
          show (pqxdhSessionParams myParams).codec = protoSignalCodec from rfl,
          show (pqxdhSessionParams myParams).spqr = pqxdhSpqrSession myParams from rfl, hgp, hgs, henc]
        exact ⟨rfl, rfl⟩
      exact ⟨_, hme ▸ ReachablePqxdhSession.send m r hR₀ hlen₀, by rw [hpeq.1, ← hg'], by rw [hpeq.2, ← hg']⟩

theorem reachPq_of_pqRecvPrekeyFresh {st st1 st' : PqParty} {m : PreKeyMessageFields}
    {rc : BitVec 256} {x : RecordExtras} {g : GhostState HwBytes} {pt : HwBytes}
    (htr : st.trusts ⟨⟨m.idPub⟩⟩ = true) (hs0 : st.session = none)
    (hmk : markKyberUsed st m = some st1) (hme1 : st1.me = st.me) (hsess' : st'.session = some (x, g))
    (hrecv : pqRecvPrekeyModel nvX myParams st m rc = some (some (st', pt))) :
    ∃ g₀ : GhostState HwBytes, ReachablePqxdhSession myParams st'.me x g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session := by
  unfold pqRecvPrekeyModel at hrecv
  rcases htry : SignalMessage.tryFrom protoSignalCodec m.inner with err | inner <;> rw [htry] at hrecv; · cases hrecv
  dsimp only at hrecv; rw [htr, hs0] at hrecv; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrecv
  rcases hk : preKeysNamedBy st m with _ | k <;> rw [hk] at hrecv; · cases hrecv
  dsimp only at hrecv
  rcases hrs : recvPrekeyState nvX myParams st.party st.me k m rc with _ | (_ | ⟨x0, g0, pt'⟩) <;>
    rw [hrs] at hrecv <;> try cases hrecv
  rw [hmk] at hrecv; dsimp only at hrecv
  have hst := (Prod.mk.inj (Option.some.inj (Option.some.inj hrecv))).1
  have hme : st'.me = st.me := by rw [← hst]; dsimp only; unfold removeOpk; split <;> exact hme1
  have hsess := congrArg PqParty.session hst; rw [hsess'] at hsess
  rcases Prod.mk.inj (Option.some.inj hsess) with ⟨rfl, rfl⟩
  exact ⟨g0, hme ▸ .recvPrekey nvX st.party st.me k m rc x0 g0 pt' hrs, rfl, rfl⟩

theorem reachPq_of_pqRecvWhisperModel {st st' : PqParty} {x : RecordExtras}
    {g g' : GhostState HwBytes} {c pt : HwBytes} {rc : BitVec 256}
    (hsess : st.session = some (x, g)) (hsess' : st'.session = some (x, g'))
    (hR : ∃ g₀ : GhostState HwBytes, ReachablePqxdhSession myParams st.me x g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31)
    (hrecv : pqRecvWhisperModel myParams st c rc = some (some (st', pt))) :
    ∃ g₁ : GhostState HwBytes, ReachablePqxdhSession myParams st'.me x g₁ ∧ g₁.party = g'.party ∧ g₁.session = g'.session := by
  rcases hR with ⟨g₀, hR₀, hgp, hgs⟩
  have hlen₀ : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by simpa only [encodeRecordUnderExtras, hgs] using hlen
  unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel at hrecv; rw [hsess] at hrecv; dsimp only at hrecv
  rcases hc : SignalMessage.tryFrom protoSignalCodec c with err | msg <;> rw [hc] at hrecv; · cases hrecv
  dsimp only at hrecv
  rcases hd : SessionState.tryDecryptFromRecord myParams.C (pqxdhSpqrSession myParams)
      ((pqxdhSessionParams myParams).expectedAddrs g.party) msg .whisper rc g.session with ⟨err | pt₀, s⟩
  · cases err <;> simp [hd] at hrecv
  · rw [hd] at hrecv; dsimp only at hrecv
    rcases hrem : s.remoteIdentity with _ | k <;> rw [hrem] at hrecv; · cases hrecv
    dsimp only at hrecv; split_ifs at hrecv; · cases hrecv
    obtain ⟨hme, hg'⟩ := pqParty_step_fields hsess' hrecv
    have hrec_eq : ∃ g₁ r, (pqxdhSessionParams myParams).receive g₀ c rc = some (g₁, r) ∧
        g₁.party = g₀.party ∧ g₁.session = s := by
      unfold CryptoGames.LibsignalSession.Params.receive
      rw [show (pqxdhSessionParams myParams).codec = protoSignalCodec from rfl, hc]; dsimp only
      rw [show (pqxdhSessionParams myParams).C = myParams.C from rfl,
        show (pqxdhSessionParams myParams).spqr = pqxdhSpqrSession myParams from rfl, hgp, hgs, hd]
      exact ⟨_, _, rfl, rfl, rfl⟩
    rcases hrec_eq with ⟨g₁, _, hrec, hp1, hs1⟩
    exact ⟨g₁, hme ▸ ReachablePqxdhSession.recv hR₀ hlen₀ hrec, by rw [hp1, hgp, ← hg'], by rw [hs1, ← hg']⟩

private theorem textBytes_partyAddress_eq (p : CryptoGames.Party) :
    CryptoVerification.SignalSession.textBytes (CryptoVerification.SignalSession.partyAddress p).text =
    CryptoVerification.SignalSession.textBytes (CryptoVerification.E2E.partyAddressName p ++ "." ++ "1") := by
  unfold CryptoVerification.SignalSession.partyAddress CryptoVerification.SignalSession.Address.text
  dsimp only
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem mem_snd_le_of_all {l : List (String × HwBytes)}
    (h : ∀ b ∈ l.map Prod.snd, b.length ≤ fileCapBytes) :
    ∀ f ∈ l, f.2.length ≤ fileCapBytes := fun f hf => h f.2 (List.mem_map_of_mem hf)

theorem encodeDir_stA0_le_cap (withOpk : Bool) :
    ∀ f ∈ encodeDir myParams (stA0_cli withOpk), f.2.length ≤ fileCapBytes :=
  mem_snd_le_of_all (by
    cases withOpk <;>
      (unfold encodeDir fileCapBytes; dsimp only [stA0_cli, List.map]
       rw [keyPair_idA, textBytes_partyAddress_eq]; decide +kernel))

private theorem encodeDir_stB0_le_cap (withOpk : Bool) :
    ∀ f ∈ encodeDir myParams (stB0_cli withOpk), f.2.length ≤ fileCapBytes :=
  mem_snd_le_of_all (by
    cases withOpk <;>
      (unfold encodeDir signedRecordBytes oneTimeRecordBytes fileCapBytes
       dsimp only [stB0_cli, ↓reduceIte, List.map]
       rw [keyPair_idB, keyPair_spkB, textBytes_partyAddress_eq]; try rw [keyPair_opkB]
       decide +kernel))

theorem encodeDir_stB1Base_le_cap (withOpk : Bool) :
    ∀ f ∈ encodeDir myParams { stB1_cli withOpk with session := none }, f.2.length ≤ fileCapBytes :=
  mem_snd_le_of_all (by
    cases withOpk <;>
      (unfold encodeDir signedRecordBytes fileCapBytes
       dsimp only [stB1_cli, stB0Marked, stB0_cli, ↓reduceIte, List.map]
       rw [keyPair_idB, keyPair_spkB, textBytes_partyAddress_eq]; decide +kernel))

private theorem mkWfPq_none {st : PqParty} (hs : st.session = none)
    (hcap : ∀ f ∈ encodeDir myParams st, f.2.length ≤ fileCapBytes)
    (hnd : (st.signed.map (·.1)).Nodup ∧ (st.oneTime.map (·.1)).Nodup ∧
      (st.kyberOneTime.map (·.1)).Nodup ∧ (st.kyberLastResort.map (·.1)).Nodup) :
    PqxdhPartyInSpecDomain myParams st :=
  ⟨(fun _ _ h => nomatch (hs.symm.trans h)), fun f hf => wf_file_pair_of_le_cap (hcap f hf),
    hnd.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2⟩

theorem wfPq_stA0 (withOpk : Bool) : PqxdhPartyInSpecDomain myParams (stA0_cli withOpk) :=
  mkWfPq_none rfl (encodeDir_stA0_le_cap withOpk) (by cases withOpk <;> decide)

theorem wfPq_stB0 (withOpk : Bool) : PqxdhPartyInSpecDomain myParams (stB0_cli withOpk) :=
  mkWfPq_none rfl (encodeDir_stB0_le_cap withOpk) (by cases withOpk <;> decide)

private theorem reachPq_A1_ex (withOpk : Bool) : ∃ g₀ : GhostState HwBytes,
    ReachablePqxdhSession myParams (stA1_cli withOpk).me (x_A withOpk) g₀ ∧
    g₀.party = (g_A1 withOpk).party ∧ g₀.session = (g_A1 withOpk).session :=
  reachPq_of_pqInitModel (by cases withOpk <;> rfl) rfl (initStep_eq withOpk)

theorem wfPq_stA1 (withOpk : Bool) : PqxdhPartyInSpecDomain myParams (stA1_cli withOpk) :=
  mkWfPq_some rfl (reachPq_A1_ex withOpk) rfl (by unfold fileCapBytes; cases withOpk <;> decide +kernel)
    (encodeDir_stA0_le_cap withOpk) (by cases withOpk <;> decide)

theorem reachPq_A2_ex (withOpk : Bool) : ∃ g₀ : GhostState HwBytes,
    ReachablePqxdhSession myParams (stA2_cli withOpk).me (x_A withOpk) g₀ ∧
    g₀.party = (g_A2 withOpk).party ∧ g₀.session = (g_A2 withOpk).session :=
  reachPq_of_pqSendModel rfl rfl (reachPq_A1_ex withOpk)
    ((wfPq_stA1 withOpk).1 (x_A withOpk) (g_A1 withOpk) rfl).2.2 (sendStep_eq withOpk)

theorem wfPq_stA2 (withOpk : Bool) : PqxdhPartyInSpecDomain myParams (stA2_cli withOpk) :=
  mkWfPq_some rfl (reachPq_A2_ex withOpk) rfl (by unfold fileCapBytes; cases withOpk <;> decide +kernel)
    (encodeDir_stA0_le_cap withOpk) (by cases withOpk <;> decide)

theorem wfPq_stB1 (withOpk : Bool) : PqxdhPartyInSpecDomain myParams (stB1_cli withOpk) :=
  mkWfPq_some rfl
    (reachPq_of_pqRecvPrekeyFresh (by cases withOpk <;> rfl) rfl (markKyberUsed_stB0 withOpk) rfl rfl (recvStep_eq withOpk))
    rfl (by unfold fileCapBytes; cases withOpk <;> decide +kernel)
    (encodeDir_stB1Base_le_cap withOpk) (by cases withOpk <;> decide)

end Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel
