/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscDefs
import DY.Bytes.Basic

/-!
# Shared Concrete `Val` DAG & `ValCovers` Proofs for `RealBsc40` and `RealBsc81`

Builds the zero-NTT DAG-shared `Val` representations and `bscShapeFn` shape map covering all
protocol terms, `TRState` proxy roots, `PQXDHState` secrets, and `bobTerms` trial blocks at both
Split 40 (`Call 3`) and Split 81 (`Call 6`) of `Cheval26WeakStateIdx1`.
-/

public section
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals

open scoped DY.Libsignal.Composed

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

unseal DY.Bytes

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut HandshakeKeys PQXDHState agree aliceAgreement discontinuity encodeEC
   pqxdhIkm pqxdhKdf pqxdhLabel serializedIk)
open DY.Libsignal.TripleRatchet
  (MessageKeys RecvChain TRSignalMsg TRState chainKeyAt computeMac consumeMessageKey createChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte parseTrSignalMsg skippedSeeds
   spqrA2B spqrB2A trHonestWireMsg trMsgKeys zeroSalt)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (Compat Ghost OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup bobChain bobKeys
   bobTerms gamma gamma' ofByteArray parsePreKeyWire plaintextTerms randTerm setupPublic
   setupSecret spqrIdx spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt1_length compKyberCt2 compKyberCt2_length
   compKyberE1 compKyberE2 compKyberPk compKyberPk_length compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast hmacSha256Fast x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers listCovers_append listCovers_mono listCovers_nil)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.Census443Defs
  (encMac encOut encSalt encSt encWire iniAliceOut iniAliceStartState)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40 (sendAt37_eq_fast sendAt37_parses)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs (bobSt81 serBob)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix40EnumDefs (serAlice)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
  (wireAt wireAt40_eq_fast wireAt40_parses wireAt81_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
  (sendAt80_eq_fast sendAt80_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40
  (compKyberE1_length compKyberE2_length compKyberRow1_encaps_decaps compKyberRow2_encaps_decaps)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Raw `setup`-Normalized Symbolic Helpers -/

@[expose] def rawOut (tr : ExecTrace) : AliceHandshakeOut :=
  iniAliceOut tr (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32))
    (DY.DiffieHellman.dhPk (randTerm 10 32)) (DY.PQKem.kemPk (randTerm 16 64)) none

@[expose] def rawSt0 (tr : ExecTrace) : TRState :=
  iniAliceStartState tr "bob" (rawOut tr)

@[expose] def rawEncWire (tr : ExecTrace) (stA : TRState) (cl : Nat) : DY.Bytes :=
  let (_, key, pqMsg) := DY.Spqr.spqrSend stA.spqr (randTerm (tr.length + 1) cl)
  let (_, seed) := kdfCk stA.cks
  let keys := trMsgKeys key seed
  trHonestWireMsg (DY.DiffieHellman.dhPk stA.dhs) stA.ns stA.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr.length 32)) pqMsg

@[expose] def rawEncMac (tr : ExecTrace) (stA : TRState) (cl : Nat) : DY.Bytes :=
  let (_, key, _) := DY.Spqr.spqrSend stA.spqr (randTerm (tr.length + 1) cl)
  let (_, seed) := kdfCk stA.cks
  let keys := trMsgKeys key seed
  computeMac keys.macKey stA.myIk stA.peerIk (rawEncWire tr stA cl)

@[expose] def rawEncOut (tr : ExecTrace) (stA : TRState) (cl : Nat) : DY.Bytes :=
  DY.Concat.concat (rawEncWire tr stA cl) (rawEncMac tr stA cl)

theorem iniAliceOut_eq_rawOut {r : ProtocolSetup} (hNe : r.alice ≠ r.bob) (tr : ExecTrace) :
    iniAliceOut tr (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none =
      rawOut tr := by
  rw [CompMemoInjGt.setupSecret_0 hNe, CompMemoInjGt.setupPublic_2 hNe,
      CompMemoInjGt.setupPublic_4 hNe, CompMemoInjGt.setupPublic_6 hNe]
  rfl

theorem iniAliceStartState_eq_rawSt0 {r : ProtocolSetup} (hNe : r.alice ≠ r.bob)
    (hbob : r.bob = "bob") (tr : ExecTrace) :
    iniAliceStartState tr r.bob
      (iniAliceOut tr (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) =
      rawSt0 tr := by
  rw [iniAliceOut_eq_rawOut hNe, hbob]
  rfl

theorem encWire_self_eq_raw (tr : ExecTrace) (stA : TRState) (cl : Nat) :
    encWire tr stA cl (tr.length + 2) = rawEncWire tr stA cl := by
  unfold encWire rawEncWire
  rw [WsIdx1Split40OwnSalt.encSalt_self]

theorem encMac_self_eq_raw (tr : ExecTrace) (stA : TRState) (cl : Nat) :
    encMac tr stA cl (tr.length + 2) = rawEncMac tr stA cl := by
  unfold encMac rawEncMac
  rw [WsIdx1Split40OwnSalt.encSalt_self, encWire_self_eq_raw]

theorem encOut_self_eq_raw (tr : ExecTrace) (stA : TRState) (cl : Nat) :
    encOut tr stA cl (tr.length + 2) = rawEncOut tr stA cl := by
  unfold encOut rawEncOut
  rw [encWire_self_eq_raw, encMac_self_eq_raw]

private theorem rawEncWire_rawSt0_eq (tr tr' : ExecTrace) (cl : Nat) :
    rawEncWire tr' (rawSt0 tr) cl =
      DY.TrWire.trWireMsg DY.Libsignal.TripleRatchet.messageVersion
        (DY.DiffieHellman.dhPk (rawSt0 tr).dhs) (rawSt0 tr).ns (rawSt0 tr).pn
        (DY.SymEnc.symEnc
          (trMsgKeys
            (DY.Spqr.spqrChainKey (rawOut tr).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
            (kdfCk (rawSt0 tr).cks).2).cipherKey
          (trMsgKeys
            (DY.Spqr.spqrChainKey (rawOut tr).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
            (kdfCk (rawSt0 tr).cks).2).iv
          (randTerm tr'.length 32))
        (DY.Spqr.spqrSend (rawSt0 tr).spqr (randTerm (tr'.length + 1) cl)).2.2
        DY.TrWire.canonicalVariation := by
  unfold rawEncWire
  change DY.TrWire.trWireMsg DY.Libsignal.TripleRatchet.messageVersion
    (DY.DiffieHellman.dhPk (rawSt0 tr).dhs) (rawSt0 tr).ns (rawSt0 tr).pn
    (DY.SymEnc.symEnc
      (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit (rawOut tr).keys.pqr spqrA2B)
        (randTerm (tr'.length + 1) cl)).2.1 (kdfCk (rawSt0 tr).cks).2).cipherKey
      (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit (rawOut tr).keys.pqr spqrA2B)
        (randTerm (tr'.length + 1) cl)).2.1 (kdfCk (rawSt0 tr).cks).2).iv
      (randTerm tr'.length 32))
    (DY.Spqr.spqrSend (rawSt0 tr).spqr (randTerm (tr'.length + 1) cl)).2.2
    DY.TrWire.canonicalVariation = _
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq]

private theorem rawEncMac_rawSt0_eq (tr tr' : ExecTrace) (cl : Nat) :
    rawEncMac tr' (rawSt0 tr) cl =
      computeMac
        (trMsgKeys
          (DY.Spqr.spqrChainKey (rawOut tr).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
          (kdfCk (rawSt0 tr).cks).2).macKey
        (rawSt0 tr).myIk (rawSt0 tr).peerIk (rawEncWire tr' (rawSt0 tr) cl) := by
  unfold rawEncMac
  change computeMac
    (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit (rawOut tr).keys.pqr spqrA2B)
      (randTerm (tr'.length + 1) cl)).2.1 (kdfCk (rawSt0 tr).cks).2).macKey
    (rawSt0 tr).myIk (rawSt0 tr).peerIk (rawEncWire tr' (rawSt0 tr) cl) = _
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq]

/-! ## 2. Reusable Protocol `Val` Builders & `ValCovers` Proofs -/

private theorem ofByteArray_b0 : ofByteArray ⟨#[0]⟩ = [0#8] := by decide +kernel
private theorem ofByteArray_b1 : ofByteArray ⟨#[1]⟩ = [1#8] := by decide +kernel
private theorem ofByteArray_b2 : ofByteArray ⟨#[2]⟩ = [2#8] := by decide +kernel
private theorem ofByteArray_b3 : ofByteArray ⟨#[3]⟩ = [3#8] := by decide +kernel
private theorem ofByteArray_b5 : ofByteArray ⟨#[5]⟩ = [5#8] := by decide +kernel
private theorem ofByteArray_zero32 : ofByteArray ⟨Array.replicate 32 0⟩ = zeroSaltBytes := by
  decide +kernel
private theorem ofByteArray_ff32 : ofByteArray ⟨Array.replicate 32 0xFF⟩ = ff32Bytes := by
  decide +kernel
private theorem ofByteArray_idx1 : ofByteArray ⟨#[1, 0, 0, 0]⟩ = [1#8, 0#8, 0#8, 0#8] := by
  decide +kernel

@[expose] def vSerializedIk (pk : Val) : Val := vConcat (vLit [5#8]) pk

theorem covers_vSerializedIk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {pk : Val} {tpk : DY.Bytes}
    (hpk : ValCovers interp S g pts shapeFn pk tpk) :
    ValCovers interp S g pts shapeFn (vSerializedIk pk) (serializedIk tpk) :=
  covers_vConcat (covers_vLitBytes ofByteArray_b5) hpk

theorem covers_vHandshakeKeysKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {baseTag ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat}
    {ikA ikB spkB pqpk ekSk ent : Val}
    {tikA tikB tspkB tpqpk tek tent : DY.Bytes}
    {ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ctBs ssBs : HwBytes}
    {c : HkCert}
    (hikA : ValCovers interp S g pts shapeFn ikA tikA)
    (hikB : ValCovers interp S g pts shapeFn ikB tikB)
    (hspkB : ValCovers interp S g pts shapeFn spkB tspkB)
    (hpqpk : ValCovers interp S g pts shapeFn pqpk tpqpk)
    (hekSk : ValCovers interp S g pts shapeFn ekSk tek)
    (hent : ValCovers interp S g pts shapeFn ent tent)
    (hikA_len : ikA.1.length = 32) (hikB_len : ikB.1.length = 32)
    (hspkB_len : spkB.1.length = 32) (hek_len : ekSk.1.length = 32)
    (hpqpk_len : pqpk.1.length = 1568) (hent_len : ent.1.length = 32)
    (hct_len : ctBs.length = 1568)
    (hpk_ikA : x25519PubBytesFast ikA.1 = ikAPkBs)
    (hpk_ikB : x25519PubBytesFast ikB.1 = ikBPkBs)
    (hpk_spkB : x25519PubBytesFast spkB.1 = spkBPkBs)
    (hpk_ek : x25519PubBytesFast ekSk.1 = ekPkBs)
    (hdh1_eq : x25519DhBytesFast ikA.1 spkBPkBs = dh1Bs)
    (hdh2_eq : x25519DhBytesFast ekSk.1 ikBPkBs = dh2Bs)
    (hdh3_eq : x25519DhBytesFast ekSk.1 spkBPkBs = dh3Bs)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps pqpk.1 ent.1 = (ctBs, ssBs))
    (hcOk : HkCertOk dh1Bs dh2Bs dh3Bs ssBs c)
    (hikAPk_sh : ikAPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tikA)).shape = shapeFn ikAPkTag)
    (hikBPk_sh : ikBPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tikB)).shape = shapeFn ikBPkTag)
    (hspkBPk_sh : spkBPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tspkB)).shape = shapeFn spkBPkTag)
    (hekPk_sh : ekPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tek)).shape = shapeFn ekPkTag)
    (hdh1_sh : dh1Tag ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tspkB) tikA)).shape = shapeFn dh1Tag)
    (h0_sh : baseTag + 0 ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tikB) tek)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tspkB) tek)).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 →
      (gamma' interp S g (DY.PQKem.kemEncap tpqpk tent).2).shape = shapeFn (baseTag + 2))
    (h3_sh : baseTag + 3 ≠ 0 →
      (gamma' interp S g (hmac zeroSalt
        (pqxdhIkm (agree (DY.DiffieHellman.dhPk tspkB) tikA)
          (agree (DY.DiffieHellman.dhPk tikB) tek)
          (agree (DY.DiffieHellman.dhPk tspkB) tek) none
          (DY.PQKem.kemEncap tpqpk tent).2))).shape = shapeFn (baseTag + 3))
    (h4_sh : baseTag + 4 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.rk).shape = shapeFn (baseTag + 4))
    (h5_sh : baseTag + 5 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.ck).shape = shapeFn (baseTag + 5))
    (h6_sh : baseTag + 6 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.pqr).shape = shapeFn (baseTag + 6)) :
    let v := vHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
      ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBs c
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag
    let keys := (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
      (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2
    ValCovers interp S g pts shapeFn v.1 keys.rk ∧
    ValCovers interp S g pts shapeFn v.2.1 keys.ck ∧
    ValCovers interp S g pts shapeFn v.2.2 keys.pqr := by
  dsimp only [vHandshakeKeysKnown]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hcOk
  have hdh1 := covers_vAgreeDhPkKnown hc hReal hdh1_sh hikAPk_sh hspkBPk_sh
    hikA hspkB hikA_len hspkB_len hpk_ikA hpk_spkB hdh1_eq
  have hdh2 := covers_vAgreeDhPkKnown hc hReal h0_sh hekPk_sh hikBPk_sh
    hekSk hikB hek_len hikB_len hpk_ek hpk_ikB hdh2_eq
  have hdh3 := covers_vAgreeDhPkKnown hc hReal h1_sh hekPk_sh hspkBPk_sh
    hekSk hspkB hek_len hspkB_len hpk_ek hpk_spkB hdh3_eq
  have hss := covers_vKemEncapSndKnown hReal h2_sh hpqpk hent hpqpk_len hent_len hct_len hEnc
  have hikm := covers_vConcat (covers_vLitBytes ofByteArray_ff32)
    (covers_vConcat hdh1 (covers_vConcat hdh2 (covers_vConcat hdh3 hss)))
  have hprk := valCovers_dedup (covers_vKdfKnown (outBs := c.prk) hReal h3_sh
    (covers_vLitBytes ofByteArray_zero32) hikm hc0)
  have hinfo : ValCovers interp S g pts shapeFn (vLit pqxdhLabelBytes) pqxdhLabel :=
    covers_vLitBytes pqxdhLabelBytes_eq
  have hb1 := valCovers_dedup (covers_vKdfKnown (outBs := c.rk) hReal h4_sh hprk
    (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b1))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, id_eq]; exact hc1))
  have hb2 := valCovers_dedup (covers_vKdfKnown (outBs := c.ck) hReal h5_sh hprk
    (covers_vConcat hb1 (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b2)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc2))
  have hb3 := valCovers_dedup (covers_vKdfKnown (outBs := c.pqr) hReal h6_sh hprk
    (covers_vConcat hb2 (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b3)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc3))
  exact ⟨hb1, hb2, hb3⟩

@[expose] def withHandshakeKeysKnown {α : Type} (baseTag : Nat)
    (ikA ikB spkB pqpk ekSk ent : Val)
    (ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes : HwBytes)
    (c : HkCert)
    (ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat)
    (k : Val → Val → Val → α) : α :=
  let dh1 := vAgreeDhPkKnown dh1Tag ikAPkTag spkBPkTag ikA spkB ikAPkBs spkBPkBs dh1Bs
  let dh2 := vAgreeDhPkKnown (baseTag + 0) ekPkTag ikBPkTag ekSk ikB ekPkBs ikBPkBs dh2Bs
  let dh3 := vAgreeDhPkKnown (baseTag + 1) ekPkTag spkBPkTag ekSk spkB ekPkBs spkBPkBs dh3Bs
  let ss := vKemEncapSndKnown (baseTag + 2) pqpk ent ssBytes
  let ikm := vConcat (vLit ff32Bytes) (vConcat dh1 (vConcat dh2 (vConcat dh3 ss)))
  withVal (vKdfKnown (baseTag + 3) (vLit zeroSaltBytes) ikm c.prk) fun prk =>
  let info := vLit pqxdhLabelBytes
  withVal (vKdfKnown (baseTag + 4) prk (vConcat info (vLit [1#8])) c.rk) fun b1 =>
  withVal (vKdfKnown (baseTag + 5) prk (vConcat b1 (vConcat info (vLit [2#8]))) c.ck) fun b2 =>
  withVal (vKdfKnown (baseTag + 6) prk (vConcat b2 (vConcat info (vLit [3#8])) ) c.pqr) fun b3 =>
    k b1 b2 b3

theorem withHandshakeKeysKnown_eq {α : Type} (baseTag : Nat)
    (ikA ikB spkB pqpk ekSk ent : Val)
    (ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes : HwBytes)
    (c : HkCert)
    (ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat)
    (k : Val → Val → Val → α) :
    withHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
      ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes c
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag k =
    let v := vHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
      ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes c
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag
    k v.1 v.2.1 v.2.2 := by
  unfold withHandshakeKeysKnown vHandshakeKeysKnown
  simp only [withVal_eq]

theorem step_withHandshakeKeysKnown {α : Type} {baseTag : Nat}
    {ikA ikB spkB pqpk ekSk ent : Val}
    {ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes : HwBytes}
    {c : HkCert}
    {ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat}
    {rk ck pqr : Val}
    (h : vHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
           ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes c
           ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag = (rk, ck, pqr))
    (k : Val → Val → Val → α) :
    withHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
      ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes c
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag k = k rk ck pqr := by
  rw [withHandshakeKeysKnown_eq]; dsimp only; rw [h]

@[expose] def vKdfRk (baseTag : Nat) (rk dhOut : Val) (c : RkCert) : Val × Val :=
  let prk := vDedup (vKdfKnown (baseTag + 0) rk dhOut c.prk)
  let wr := vLit whisperRatchetBytes
  let b1 := vDedup (vKdfKnown (baseTag + 1) prk (vConcat wr (vLit [1#8])) c.b1)
  let b2 := vDedup (vKdfKnown (baseTag + 2) prk (vConcat b1 (vConcat wr (vLit [2#8]))) c.b2)
  (b1, b2)

theorem covers_vKdfRk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {baseTag : Nat} {rk dhOut : Val} {trk tdh : DY.Bytes}
    {rkBs dhBs : HwBytes} {c : RkCert}
    (hrk : ValCovers interp S g pts shapeFn rk trk)
    (hdh : ValCovers interp S g pts shapeFn dhOut tdh)
    (hrk_bs : rk.1 = rkBs) (hdh_bs : dhOut.1 = dhBs)
    (hcOk : RkCertOk rkBs dhBs c)
    (h0_sh : baseTag + 0 ≠ 0 → (gamma' interp S g (hmac trk tdh)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 → (gamma' interp S g (kdfRk trk tdh).1).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 → (gamma' interp S g (kdfRk trk tdh).2).shape = shapeFn (baseTag + 2)) :
    ValCovers interp S g pts shapeFn (vKdfRk baseTag rk dhOut c).1 (kdfRk trk tdh).1 ∧
    ValCovers interp S g pts shapeFn (vKdfRk baseTag rk dhOut c).2 (kdfRk trk tdh).2 := by
  dsimp only [vKdfRk]
  obtain ⟨hc0, hc1, hc2⟩ := hcOk
  have hprk := valCovers_dedup (covers_vKdfKnown (outBs := c.prk) hReal h0_sh hrk hdh
    (by rw [hrk_bs, hdh_bs]; exact hc0))
  have hwr : ValCovers interp S g pts shapeFn (vLit whisperRatchetBytes) (lit "WhisperRatchet") :=
    covers_vLitBytes whisperRatchetBytes_eq
  have hb1 := valCovers_dedup (covers_vKdfKnown (outBs := c.b1) hReal h1_sh hprk
    (covers_vConcat hwr (covers_vLitBytes ofByteArray_b1))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, id_eq]; exact hc1))
  have hb2 := valCovers_dedup (covers_vKdfKnown (outBs := c.b2) hReal h2_sh hprk
    (covers_vConcat hb1 (covers_vConcat hwr (covers_vLitBytes ofByteArray_b2)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc2))
  exact ⟨hb1, hb2⟩

@[expose] def vKdfCk (ckTag seedTag : Nat) (ck : Val) (c : CkCert) : Val × Val :=
  (vDedup (vKdfKnown ckTag ck (vLit [2#8]) c.c1),
   vDedup (vKdfKnown seedTag ck (vLit [1#8]) c.c2))

theorem covers_vKdfCk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {ckTag seedTag : Nat} {ck : Val} {tck : DY.Bytes}
    {ckBs : HwBytes} {c : CkCert}
    (hck : ValCovers interp S g pts shapeFn ck tck)
    (hck_bs : ck.1 = ckBs)
    (hcOk : CkCertOk ckBs c)
    (h1_sh : ckTag ≠ 0 → (gamma' interp S g (kdfCk tck).1).shape = shapeFn ckTag)
    (h2_sh : seedTag ≠ 0 → (gamma' interp S g (kdfCk tck).2).shape = shapeFn seedTag) :
    ValCovers interp S g pts shapeFn (vKdfCk ckTag seedTag ck c).1 (kdfCk tck).1 ∧
    ValCovers interp S g pts shapeFn (vKdfCk ckTag seedTag ck c).2 (kdfCk tck).2 :=
  ⟨valCovers_dedup (covers_vKdfKnown (outBs := c.c1) hReal h1_sh hck (covers_vLitBytes ofByteArray_b2)
    (by dsimp only [vLit]; rw [hck_bs]; exact hcOk.1)),
   valCovers_dedup (covers_vKdfKnown (outBs := c.c2) hReal h2_sh hck (covers_vLitBytes ofByteArray_b1)
    (by dsimp only [vLit]; rw [hck_bs]; exact hcOk.2))⟩

@[expose] def vTrMsgKeys (baseTag : Nat) (salt seed : Val) (c : MkCert) : Val × Val × Val :=
  let prk := vDedup (vKdfKnown (baseTag + 0) salt seed c.prk)
  let wm := vLit whisperMsgKeysBytes
  let ck := vDedup (vKdfKnown (baseTag + 1) prk (vConcat wm (vLit [1#8])) c.ck)
  let mk := vDedup (vKdfKnown (baseTag + 2) prk (vConcat ck (vConcat wm (vLit [2#8]))) c.macKey)
  let iv := vDedup (vKdfKnown (baseTag + 3) prk (vConcat mk (vConcat wm (vLit [3#8]))) c.iv)
  (ck, mk, iv)

theorem covers_vTrMsgKeys {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {baseTag : Nat} {salt seed : Val} {tsalt tseed : DY.Bytes}
    {saltBs seedBs : HwBytes} {c : MkCert}
    (hsalt : ValCovers interp S g pts shapeFn salt tsalt)
    (hseed : ValCovers interp S g pts shapeFn seed tseed)
    (hsalt_bs : salt.1 = saltBs) (hseed_bs : seed.1 = seedBs)
    (hcOk : MkCertOk saltBs seedBs c)
    (h0_sh : baseTag + 0 ≠ 0 → (gamma' interp S g (hmac tsalt tseed)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).cipherKey).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).macKey).shape = shapeFn (baseTag + 2))
    (h3_sh : baseTag + 3 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).iv).shape = shapeFn (baseTag + 3)) :
    let v := vTrMsgKeys baseTag salt seed c
    let mk := trMsgKeys tsalt tseed
    ValCovers interp S g pts shapeFn v.1 mk.cipherKey ∧
    ValCovers interp S g pts shapeFn v.2.1 mk.macKey ∧
    ValCovers interp S g pts shapeFn v.2.2 mk.iv := by
  dsimp only [vTrMsgKeys]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hcOk
  have hprk := valCovers_dedup (covers_vKdfKnown (outBs := c.prk) hReal h0_sh hsalt hseed
    (by rw [hsalt_bs, hseed_bs]; exact hc0))
  have hwm : ValCovers interp S g pts shapeFn (vLit whisperMsgKeysBytes) (lit "WhisperMessageKeys") :=
    covers_vLitBytes whisperMsgKeysBytes_eq
  have hck := valCovers_dedup (covers_vKdfKnown (outBs := c.ck) hReal h1_sh hprk
    (covers_vConcat hwm (covers_vLitBytes ofByteArray_b1))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, id_eq]; exact hc1))
  have hmk := valCovers_dedup (covers_vKdfKnown (outBs := c.macKey) hReal h2_sh hprk
    (covers_vConcat hck (covers_vConcat hwm (covers_vLitBytes ofByteArray_b2)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc2))
  have hiv := valCovers_dedup (covers_vKdfKnown (outBs := c.iv) hReal h3_sh hprk
    (covers_vConcat hmk (covers_vConcat hwm (covers_vLitBytes ofByteArray_b3)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc3))
  exact ⟨hck, hmk, hiv⟩

@[expose] def vComputeMac (hmacTag macTag : Nat) (macKey senderIk receiverIk wire : Val)
    (hmacBs : HwBytes) : Val :=
  vDedup (vTrunc8 macTag
    (vKdfKnown hmacTag macKey (vConcat senderIk (vConcat receiverIk wire)) hmacBs))

theorem covers_vComputeMac {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {hmacTag macTag : Nat}
    {macKey senderIk receiverIk wire : Val} {tmk tsik trik twire : DY.Bytes}
    {mkBs sikBs rikBs wireBs hmacBs : HwBytes}
    (hmk : ValCovers interp S g pts shapeFn macKey tmk)
    (hsik : ValCovers interp S g pts shapeFn senderIk tsik)
    (hrik : ValCovers interp S g pts shapeFn receiverIk trik)
    (hwire : ValCovers interp S g pts shapeFn wire twire)
    (hmk_bs : macKey.1 = mkBs) (hsik_bs : senderIk.1 = sikBs)
    (hrik_bs : receiverIk.1 = rikBs) (hwire_bs : wire.1 = wireBs)
    (hhmac : hmacSha256Fast mkBs (sikBs ++ (rikBs ++ wireBs)) = hmacBs)
    (hh_sh : hmacTag ≠ 0 →
      (gamma' interp S g (hmac tmk (DY.Concat.concat tsik (DY.Concat.concat trik twire)))).shape =
        shapeFn hmacTag)
    (hm_sh : macTag ≠ 0 →
      (gamma' interp S g (computeMac tmk tsik trik twire)).shape = shapeFn macTag) :
    ValCovers interp S g pts shapeFn (vComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs)
      (computeMac tmk tsik trik twire) :=
  valCovers_dedup <| covers_vTrunc8 hm_sh <|
    covers_vKdfKnown (outBs := hmacBs) hReal hh_sh hmk (covers_vConcat hsik (covers_vConcat hrik hwire))
      (by dsimp only [vConcat]; rw [hmk_bs, hsik_bs, hrik_bs, hwire_bs]; exact hhmac)

/-- 4-element `Val` list `[mk.cipherKey, mk.macKey, mk.iv, computeMac ...]` using 6 tags
`baseTag + 0 .. baseTag + 5`. -/
@[expose] def vTrialFour (baseTag : Nat) (salt seed senderIk receiverIk wire : Val)
    (c : TrialCert) : List Val :=
  let (ck, mk, iv) := vTrMsgKeys baseTag salt seed c.keys
  [ck, mk, iv, vComputeMac (baseTag + 4) (baseTag + 5) mk senderIk receiverIk wire c.hmac]

theorem covers_vTrialFour {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {baseTag : Nat}
    {salt seed senderIk receiverIk wire : Val} {tsalt tseed tsik trik twire : DY.Bytes}
    {saltBs seedBs sikBs rikBs wireBs : HwBytes} {c : TrialCert}
    (hsalt : ValCovers interp S g pts shapeFn salt tsalt)
    (hseed : ValCovers interp S g pts shapeFn seed tseed)
    (hsik : ValCovers interp S g pts shapeFn senderIk tsik)
    (hrik : ValCovers interp S g pts shapeFn receiverIk trik)
    (hwire : ValCovers interp S g pts shapeFn wire twire)
    (hsalt_bs : salt.1 = saltBs) (hseed_bs : seed.1 = seedBs)
    (hsik_bs : senderIk.1 = sikBs) (hrik_bs : receiverIk.1 = rikBs)
    (hwire_bs : wire.1 = wireBs)
    (hcOk : TrialCertOk saltBs seedBs sikBs rikBs wireBs c)
    (h0_sh : baseTag + 0 ≠ 0 → (gamma' interp S g (hmac tsalt tseed)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).cipherKey).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).macKey).shape = shapeFn (baseTag + 2))
    (h3_sh : baseTag + 3 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).iv).shape = shapeFn (baseTag + 3))
    (h4_sh : baseTag + 4 ≠ 0 →
      (gamma' interp S g (hmac (trMsgKeys tsalt tseed).macKey
        (DY.Concat.concat tsik (DY.Concat.concat trik twire)))).shape = shapeFn (baseTag + 4))
    (h5_sh : baseTag + 5 ≠ 0 →
      (gamma' interp S g (computeMac (trMsgKeys tsalt tseed).macKey tsik trik twire)).shape =
        shapeFn (baseTag + 5)) :
    let mk := trMsgKeys tsalt tseed
    List.Forall₂ (ValCovers interp S g pts shapeFn)
      (vTrialFour baseTag salt seed senderIk receiverIk wire c)
      [mk.cipherKey, mk.macKey, mk.iv, computeMac mk.macKey tsik trik twire] := by
  obtain ⟨hck, hmk, hiv⟩ := covers_vTrMsgKeys hReal hsalt hseed hsalt_bs hseed_bs hcOk.1
    h0_sh h1_sh h2_sh h3_sh
  have hmac := covers_vComputeMac hReal hmk hsik hrik hwire
    (forceListBV8_eq _ _) hsik_bs hrik_bs hwire_bs hcOk.2 h4_sh h5_sh
  exact .cons hck (.cons hmk (.cons hiv (.cons hmac .nil)))

@[expose] def withKdfRk {α : Type} (baseTag : Nat) (rk dhOut : Val) (c : RkCert)
    (k : Val → Val → α) : α :=
  withVal (vKdfKnown (baseTag + 0) rk dhOut c.prk) fun prk =>
  let wr := vLit whisperRatchetBytes
  withVal (vKdfKnown (baseTag + 1) prk (vConcat wr (vLit [1#8])) c.b1) fun b1 =>
  withVal (vKdfKnown (baseTag + 2) prk (vConcat b1 (vConcat wr (vLit [2#8]))) c.b2) fun b2 =>
    k b1 b2

theorem withKdfRk_eq {α : Type} (baseTag : Nat) (rk dhOut : Val) (c : RkCert)
    (k : Val → Val → α) :
    withKdfRk baseTag rk dhOut c k = k (vKdfRk baseTag rk dhOut c).1 (vKdfRk baseTag rk dhOut c).2 := by
  unfold withKdfRk vKdfRk
  simp only [withVal_eq]

theorem step_withKdfRk {α : Type} {baseTag : Nat} {rk dhOut b1 b2 : Val} {c : RkCert}
    (h : vKdfRk baseTag rk dhOut c = (b1, b2)) (k : Val → Val → α) :
    withKdfRk baseTag rk dhOut c k = k b1 b2 := by
  rw [withKdfRk_eq, h]

@[expose] def withKdfCk {α : Type} (ckTag seedTag : Nat) (ck : Val) (c : CkCert)
    (k : Val → Val → α) : α :=
  withVal (vKdfKnown ckTag ck (vLit [2#8]) c.c1) fun c1 =>
  withVal (vKdfKnown seedTag ck (vLit [1#8]) c.c2) fun c2 =>
    k c1 c2

theorem withKdfCk_eq {α : Type} (ckTag seedTag : Nat) (ck : Val) (c : CkCert)
    (k : Val → Val → α) :
    withKdfCk ckTag seedTag ck c k =
      k (vKdfCk ckTag seedTag ck c).1 (vKdfCk ckTag seedTag ck c).2 := by
  unfold withKdfCk vKdfCk
  simp only [withVal_eq]

theorem step_withKdfCk {α : Type} {ckTag seedTag : Nat} {ck c1 c2 : Val} {c : CkCert}
    (h : vKdfCk ckTag seedTag ck c = (c1, c2)) (k : Val → Val → α) :
    withKdfCk ckTag seedTag ck c k = k c1 c2 := by
  rw [withKdfCk_eq, h]

@[expose] def withTrMsgKeys {α : Type} (baseTag : Nat) (salt seed : Val) (c : MkCert)
    (k : Val → Val → Val → α) : α :=
  withVal (vKdfKnown (baseTag + 0) salt seed c.prk) fun prk =>
  let wm := vLit whisperMsgKeysBytes
  withVal (vKdfKnown (baseTag + 1) prk (vConcat wm (vLit [1#8])) c.ck) fun ck =>
  withVal (vKdfKnown (baseTag + 2) prk (vConcat ck (vConcat wm (vLit [2#8]))) c.macKey) fun mk =>
  withVal (vKdfKnown (baseTag + 3) prk (vConcat mk (vConcat wm (vLit [3#8]))) c.iv) fun iv =>
    k ck mk iv

theorem withTrMsgKeys_eq {α : Type} (baseTag : Nat) (salt seed : Val) (c : MkCert)
    (k : Val → Val → Val → α) :
    withTrMsgKeys baseTag salt seed c k =
      let v := vTrMsgKeys baseTag salt seed c
      k v.1 v.2.1 v.2.2 := by
  unfold withTrMsgKeys vTrMsgKeys
  simp only [withVal_eq]

theorem step_withTrMsgKeys {α : Type} {baseTag : Nat} {salt seed ck mk iv : Val} {c : MkCert}
    (h : vTrMsgKeys baseTag salt seed c = (ck, mk, iv))
    (k : Val → Val → Val → α) :
    withTrMsgKeys baseTag salt seed c k = k ck mk iv := by
  rw [withTrMsgKeys_eq]; dsimp only; rw [h]

@[expose] def withComputeMac {α : Type} (hmacTag macTag : Nat)
    (macKey senderIk receiverIk wire : Val) (hmacBs : HwBytes) (k : Val → α) : α :=
  withVal (vTrunc8 macTag
    (vKdfKnown hmacTag macKey (vConcat senderIk (vConcat receiverIk wire)) hmacBs)) k

theorem withComputeMac_eq {α : Type} (hmacTag macTag : Nat)
    (macKey senderIk receiverIk wire : Val) (hmacBs : HwBytes) (k : Val → α) :
    withComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs k =
      k (vComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs) := by
  unfold withComputeMac vComputeMac
  rw [withVal_eq]

theorem step_withComputeMac {α : Type} {hmacTag macTag : Nat}
    {macKey senderIk receiverIk wire m : Val} {hmacBs : HwBytes}
    (h : vComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs = m)
    (k : Val → α) :
    withComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs k = k m := by
  rw [withComputeMac_eq, h]

@[expose] def withTrialFour {α : Type} (baseTag : Nat)
    (salt seed senderIk receiverIk wire : Val) (c : TrialCert) (k : List Val → α) : α :=
  withTrMsgKeys baseTag salt seed c.keys fun ck mk iv =>
  withComputeMac (baseTag + 4) (baseTag + 5) mk senderIk receiverIk wire c.hmac fun mac =>
    k [ck, mk, iv, mac]

theorem withTrialFour_eq {α : Type} (baseTag : Nat)
    (salt seed senderIk receiverIk wire : Val) (c : TrialCert) (k : List Val → α) :
    withTrialFour baseTag salt seed senderIk receiverIk wire c k =
      k (vTrialFour baseTag salt seed senderIk receiverIk wire c) := by
  unfold withTrialFour vTrialFour
  rw [withTrMsgKeys_eq]
  dsimp only
  rw [withComputeMac_eq]

/-! ## 3. Unified `bscShapeFn` (`1..124`) & Concrete `Val` DAG -/

@[expose] def trialShapeAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (salt seed senderIk receiverIk wire : DY.Bytes) : Nat → DY.Bytes
  | 0 => (gamma' i S g (hmac salt seed)).shape
  | 1 => (gamma' i S g (trMsgKeys salt seed).cipherKey).shape
  | 2 => (gamma' i S g (trMsgKeys salt seed).macKey).shape
  | 3 => (gamma' i S g (trMsgKeys salt seed).iv).shape
  | 4 => (gamma' i S g (hmac (trMsgKeys salt seed).macKey
            (DY.Concat.concat senderIk (DY.Concat.concat receiverIk wire)))).shape
  | 5 => (gamma' i S g (computeMac (trMsgKeys salt seed).macKey senderIk receiverIk wire)).shape
  | _ => Comparse.BytesLike.empty

@[expose] def encShapeAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (salt seed myIk peerIk wire : DY.Bytes) (trE : ExecTrace) : Nat → DY.Bytes
  | 0 => trialShapeAt i S g salt seed myIk peerIk wire 0
  | 1 => trialShapeAt i S g salt seed myIk peerIk wire 1
  | 2 => trialShapeAt i S g salt seed myIk peerIk wire 2
  | 3 => trialShapeAt i S g salt seed myIk peerIk wire 3
  | 4 => (gamma' i S g (DY.SymEnc.symEnc (trMsgKeys salt seed).cipherKey
            (trMsgKeys salt seed).iv (randTerm trE.length 32))).shape
  | 5 => trialShapeAt i S g salt seed myIk peerIk wire 4
  | 6 => trialShapeAt i S g salt seed myIk peerIk wire 5
  | _ => Comparse.BytesLike.empty

@[expose] def aliceSessionShapeAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (trA trE : ExecTrace) (cl : Nat) : Nat → DY.Bytes
  | 0 => randTerm trA.length 32
  | 1 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm trA.length 32))).shape
  | 2 => randTerm (trA.length + 1) 32
  | 3 => (gamma' i S g (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
            (randTerm (trA.length + 1) 32)).1).shape
  | 4 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 5 32))
            (randTerm trA.length 32))).shape
  | 5 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 10 32))
            (randTerm trA.length 32))).shape
  | 6 => (gamma' i S g (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
            (randTerm (trA.length + 1) 32)).2).shape
  | 7 => (gamma' i S g (hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))
              (agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm trA.length 32))
              (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm trA.length 32)) none
              (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
                (randTerm (trA.length + 1) 32)).2))).shape
  | 8 => (gamma' i S g (rawOut trA).keys.rk).shape
  | 9 => (gamma' i S g (rawOut trA).keys.ck).shape
  | 10 => (gamma' i S g (rawOut trA).keys.pqr).shape
  | 11 => randTerm (trA.length + 2) 32
  | 12 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm (trA.length + 2) 32))).shape
  | 13 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 trA).dhs)).shape
  | 14 => (gamma' i S g (hmac (rawOut trA).keys.rk
            (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 trA).dhs))).shape
  | 15 => (gamma' i S g (rawSt0 trA).rk).shape
  | 16 => (gamma' i S g (rawSt0 trA).cks).shape
  | 17 => (gamma' i S g (kdfCk (rawSt0 trA).cks).1).shape
  | 18 => (gamma' i S g (kdfCk (rawSt0 trA).cks).2).shape
  | 19 => randTerm trE.length 32
  | 20 => randTerm (trE.length + 1) cl
  | k => encShapeAt i S g
      (DY.Spqr.spqrChainKey (rawOut trA).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
      (kdfCk (rawSt0 trA).cks).2 (rawSt0 trA).myIk (rawSt0 trA).peerIk
      (rawEncWire trE (rawSt0 trA) cl) trE (k - 21)

@[expose] def bscShapeFn (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace) (cl₁ cl₂ cl₅ : Nat) (tag : Nat) : DY.Bytes :=
  let o₁ := rawOut tr₁
  let stA₁ := rawSt0 tr₁
  let stA₁' := encSt tr₂ stA₁ cl₁
  let salt₁ := DY.Spqr.spqrChainKey o₁.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let wire₁ := rawEncWire tr₂ stA₁ cl₁
  let salt₂ := (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.1
  let seed₂ := (kdfCk stA₁'.cks).2
  let wire₂ := rawEncWire tr₃ stA₁' cl₂
  let dhsB := randTerm tr_bob.length 32
  let dhB := agree (DY.DiffieHellman.dhPk stA₁.dhs) dhsB
  let o₂ := rawOut tr₄
  let salt₅ := DY.Spqr.spqrChainKey o₂.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let dh_s1 := agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA₁.dhs
  let c81Ck := (kdfRk o₂.keys.rk dh_s1).2
  let seed₈₁ := (kdfCk c81Ck).2
  match tag with
  | 1 => randTerm 0 32
  | 2 => randTerm 5 32
  | 3 => randTerm 10 32
  | 4 => randTerm 16 64
  | 5 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 0 32))).shape
  | 6 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 5 32))).shape
  | 7 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 10 32))).shape
  | 8 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))).shape
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 =>
    aliceSessionShapeAt i S g tr₁ tr₂ cl₁ (tag - 10)
  | 29 => (gamma' i S g (kdfCk stA₁'.cks).1).shape
  | 30 => (gamma' i S g seed₂).shape
  | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 =>
    aliceSessionShapeAt i S g tr₁ tr₂ cl₁ (tag - 12)
  | 40 => randTerm tr₃.length 32
  | 41 => randTerm (tr₃.length + 1) cl₂
  | 42 | 43 | 44 | 45 | 46 | 47 | 48 =>
    encShapeAt i S g salt₂ seed₂ stA₁.myIk stA₁.peerIk wire₂ tr₃ (tag - 42)
  | 50 | 51 | 52 | 53 | 54 | 55 =>
    trialShapeAt i S g DY.Spqr.zeroKey seed₂ stA₁.myIk stA₁.peerIk wire₂ (tag - 50)
  | 56 | 57 | 58 | 59 | 60 | 61 =>
    trialShapeAt i S g salt₁ seed₂ stA₁.myIk stA₁.peerIk wire₂ (tag - 56)
  | 62 => dhsB
  | 63 => (gamma' i S g (DY.DiffieHellman.dhPk dhsB)).shape
  | 64 => (gamma' i S g dhB).shape
  | 65 => (gamma' i S g (hmac stA₁.rk dhB)).shape
  | 66 => (gamma' i S g (kdfRk stA₁.rk dhB).1).shape
  | 67 => (gamma' i S g (kdfRk stA₁.rk dhB).2).shape
  | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81
  | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 =>
    aliceSessionShapeAt i S g tr₄ tr₅ cl₅ (tag - 68)
  | 96 => (gamma' i S g (hmac o₂.keys.rk dh_s1)).shape
  | 97 => (gamma' i S g (kdfRk o₂.keys.rk dh_s1).1).shape
  | 98 => (gamma' i S g c81Ck).shape
  | 99 => (gamma' i S g (kdfCk c81Ck).1).shape
  | 100 => (gamma' i S g seed₈₁).shape
  | 101 | 102 | 103 | 104 | 105 | 106 =>
    trialShapeAt i S g DY.Spqr.zeroKey seed₈₁ stA₁.myIk stA₁.peerIk wire₁ (tag - 101)
  | 107 | 108 | 109 | 110 | 111 | 112 =>
    trialShapeAt i S g salt₁ seed₈₁ stA₁.myIk stA₁.peerIk wire₁ (tag - 107)
  | 113 | 114 | 115 | 116 | 117 | 118 =>
    trialShapeAt i S g salt₂ seed₈₁ stA₁.myIk stA₁.peerIk wire₁ (tag - 113)
  | 119 | 120 | 121 | 122 | 123 | 124 =>
    trialShapeAt i S g salt₅ seed₈₁ stA₁.myIk stA₁.peerIk wire₁ (tag - 119)
  | _ => Comparse.BytesLike.empty

/-! ### Concrete `Val` Nodes (DAG-Forced via `vDedup`) -/

@[expose] def vIkA : Val := vRand 1 false aliceIdFast
@[expose] def vIkB : Val := vRand 2 false bobIdFast
@[expose] def vSpkB : Val := vRand 3 false spkFast
@[expose] def vPqsk : Val := vRand 4 false pqskFast

@[expose] def vIkAPk : Val := vDedup (vDhPkKnown 5 vIkA ikAPkCert)
@[expose] def vIkBPk : Val := vDedup (vDhPkKnown 6 vIkB ikBPkCert)
@[expose] def vSpkBPk : Val := vDedup (vDhPkKnown 7 vSpkB spkBPkCert)
@[expose] def vPqpk : Val := vDedup (vKemPk vPqsk compKyberPk)
@[expose] def vSerIkA : Val := vDedup (vSerializedIk vIkAPk)
@[expose] def vSerIkB : Val := vDedup (vSerializedIk vIkBPk)
@[expose] def vZeroKey : Val := vLit zeroSaltBytes
@[expose] def vSpqrA2B : Val := vLit [0#8]
@[expose] def vSpqrB2A : Val := vLit [1#8]
@[expose] def vSpqrIdx1 : Val := vLit [1#8, 0#8, 0#8, 0#8]

@[expose] def vSecrets4 : List Val :=
  [vSerializePqxdh true .identity vIkA,
   vSerializePqxdh false .identity vIkB,
   vSerializePqxdh false .signedPrekey vSpkB,
   vSerializePqxdh false .pqPrekey vPqsk]

@[expose] def withSecrets4 {α : Type} (ikA ikB spkB pqsk : Val) (k : List Val → α) : α :=
  withVal (let (b1, b2) := DY.Libsignal.PQXDH.KeyKind.identity.toBits
    vConcatPrefixes (vParticipant true ++ (vBool b1 ++ vBool b2)) ikA) fun s0 =>
  withVal (let (b1, b2) := DY.Libsignal.PQXDH.KeyKind.identity.toBits
    vConcatPrefixes (vParticipant false ++ (vBool b1 ++ vBool b2)) ikB) fun s1 =>
  withVal (let (b1, b2) := DY.Libsignal.PQXDH.KeyKind.signedPrekey.toBits
    vConcatPrefixes (vParticipant false ++ (vBool b1 ++ vBool b2)) spkB) fun s2 =>
  withVal (let (b1, b2) := DY.Libsignal.PQXDH.KeyKind.pqPrekey.toBits
    vConcatPrefixes (vParticipant false ++ (vBool b1 ++ vBool b2)) pqsk) fun s3 =>
    k [s0, s1, s2, s3]

theorem withSecrets4_eq {α : Type} (k : List Val → α) :
    withSecrets4 vIkA vIkB vSpkB vPqsk k = k vSecrets4 := by
  unfold withSecrets4 vSecrets4 vSerializePqxdh
  simp only [withVal_eq]

-- Session 1
@[expose] def vEk1Sk : Val := vRand 10 false rng1Fast
@[expose] def vEk1Pk : Val := vDedup (vDhPkKnown 11 vEk1Sk ek1PkCert)
@[expose] def vEnt1 : Val := vRand 12 false compKyberE1
@[expose] def vCt1 : Val := vDedup (vKemEncapFstKnown 13 vPqpk vEnt1 compKyberCt1)
@[expose] def vKeys1 : Val × Val × Val :=
  vHandshakeKeysKnown 14 vIkA vIkB vSpkB vPqpk vEk1Sk vEnt1
    ikAPkCert ikBPkCert spkBPkCert ek1PkCert dh1Cert dh2_s1Cert dh3_s1Cert compKyberSs1 hk1Cert
    5 6 7 11 8
@[expose] def vRk1 : Val := vKeys1.1
@[expose] def vCk1 : Val := vKeys1.2.1
@[expose] def vPqr1 : Val := vKeys1.2.2

@[expose] def vDhs1 : Val := vRand 21 false rng34Fast
@[expose] def vDhs1Pk : Val := vDedup (vDhPkKnown 22 vDhs1 dhs1PkCert)
@[expose] def vDhS1 : Val := vDedup (vAgreeDhPkKnown 23 22 7 vDhs1 vSpkB dhs1PkCert spkBPkCert dhS1Cert)
@[expose] def vChain1 : Val × Val := vKdfRk 24 vRk1 vDhS1 chain1Cert
@[expose] def vStA1Rk : Val := vChain1.1
@[expose] def vStA1Cks : Val := vChain1.2
@[expose] def vSid1 : Val := vDedup (vConcat vDhs1Pk vRk1)

@[expose] def vStep1 : Val × Val := vKdfCk 27 28 vStA1Cks step1Cert
@[expose] def vStA1'Cks : Val := vStep1.1
@[expose] def vSeed1 : Val := vStep1.2

@[expose] def vStep2 : Val × Val := vKdfCk 29 30 vStA1'Cks step2Cert
@[expose] def vStA1''Cks : Val := vStep2.1
@[expose] def vSeed2 : Val := vStep2.2

@[expose] def vSpqrSt0_s1 : Val := vDedup (vSpqrInitKnown vPqr1 vSpqrA2B st0Cert_s1)
@[expose] def vSalt1_s1 : Val := vDedup (vSpqrChainKeyKnown vPqr1 vSpqrA2B vSpqrIdx1 ck1Cert_s1)
@[expose] def vPt1 : Val := vRand 31 true pt35Fast
@[expose] def vCoins1 : Val := vRand 32 false rng36Fast
@[expose] def vSpqrSt1_s1 : Val := vDedup (vSpqrSendStateKnown vSpqrSt0_s1 vCoins1 st1Cert_s1)
@[expose] def vPqMsg1_s1 : Val := vDedup (vSpqrSendMsgKnown vSpqrSt0_s1 vCoins1 pqMsg1Cert_s1)

@[expose] def vMk1 : Val × Val × Val := vTrMsgKeys 33 vSalt1_s1 vSeed1 mk1Cert
@[expose] def vSym1 : Val := vDedup (vSymEncKnown 37 vMk1.1 vMk1.2.2 vPt1 sym1Cert)
@[expose] def vWire1 (wire1Bs : HwBytes) : Val :=
  vDedup (vTrWireKnown vDhs1Pk vSym1 vPqMsg1_s1 wire1Bs)
@[expose] def vMac1 (wire1Bs : HwBytes) : Val :=
  vComputeMac 38 39 vMk1.2.1 vSerIkA vSerIkB (vWire1 wire1Bs) mac1HmacCert
@[expose] def vEncOut1 (wire1Bs : HwBytes) : Val :=
  vDedup (vConcat (vWire1 wire1Bs) (vMac1 wire1Bs))

@[expose] def vPt2 : Val := vRand 40 true pt38Fast
@[expose] def vSpqrSt2_s1 : Val := vDedup (st2Cert_s1, vSpqrSt1_s1.2 ++ coins2ExtraCands 41)
@[expose] def vSalt2_s1 : Val :=
  vDedup (spqrKeyBytes salt2RawCert_s1, vSpqrSt1_s1.2 ++ coins2ExtraCands 41)
@[expose] def vPqMsg2_s1 : Val := vDedup (pqMsg2Cert_s1, vSpqrSt1_s1.2 ++ coins2ExtraCands 41)

@[expose] def vMk2 : Val × Val × Val := vTrMsgKeys 42 vSalt2_s1 vSeed2 mk2Cert
@[expose] def vSym2 : Val := vDedup (vSymEncKnown 46 vMk2.1 vMk2.2.2 vPt2 sym2Cert)
@[expose] def vWire2 : Val := vDedup (vTrWireKnown vDhs1Pk vSym2 vPqMsg2_s1 innerWire40Fast)
@[expose] def vMac2 : Val := vComputeMac 47 48 vMk2.2.1 vSerIkA vSerIkB vWire2 mac2HmacCert
@[expose] def vEncOut2 : Val := vDedup (vConcat vWire2 vMac2)

-- Split-40 Bob trial list
@[expose] def vBobTerms40 : List Val :=
  [vRk1, vCk1, vPqr1, vStA1Cks, vStA1''Cks, vSeed1, vPt2] ++
  vTrialFour 50 vZeroKey vSeed2 vSerIkA vSerIkB vWire2 trZ40Cert ++
  vTrialFour 56 vSalt1_s1 vSeed2 vSerIkA vSerIkB vWire2 trS1_40Cert ++
  [vMk2.1, vMk2.2.1, vMk2.2.2, vMac2]

-- Bob Call 3 (`bobSt81`)
@[expose] def vDhsBob : Val := vRand 62 false rng41Fast
@[expose] def vDhsBobPk : Val := vDedup (vDhPkKnown 63 vDhsBob dhsBobPkCert)
@[expose] def vDhBob : Val :=
  vDedup (vAgreeDhPkKnown 64 63 22 vDhsBob vDhs1 dhsBobPkCert dhs1PkCert dhBobCert)
@[expose] def vChainBob : Val × Val := vKdfRk 65 vStA1Rk vDhBob chainBobCert
@[expose] def vBobRk2 : Val := vChainBob.1
@[expose] def vBobCks : Val := vChainBob.2
@[expose] def vSpqrBob0_s1 : Val := vDedup (vSpqrInitKnown vPqr1 vSpqrB2A st0BobCert_s1)
@[expose] def vSpqrBob1_s1 : Val :=
  vDedup (vSpqrRecvStateKnown vSpqrBob0_s1 vPqMsg2_s1 stBCert_s1)

-- Session 2
@[expose] def vEk2Sk : Val := vRand 68 false rng44Fast
@[expose] def vEk2Pk : Val := vDedup (vDhPkKnown 69 vEk2Sk ek2PkCert)
@[expose] def vEnt2 : Val := vRand 70 false compKyberE2
@[expose] def vCt2 : Val := vDedup (vKemEncapFstKnown 71 vPqpk vEnt2 compKyberCt2)
@[expose] def vKeys2 : Val × Val × Val :=
  vHandshakeKeysKnown 72 vIkA vIkB vSpkB vPqpk vEk2Sk vEnt2
    ikAPkCert ikBPkCert spkBPkCert ek2PkCert dh1Cert dh2_s2Cert dh3_s2Cert compKyberSs2 hk2Cert
    5 6 7 69 8
@[expose] def vRk2 : Val := vKeys2.1
@[expose] def vCk2 : Val := vKeys2.2.1
@[expose] def vPqr2 : Val := vKeys2.2.2

@[expose] def vDhs2 : Val := vRand 79 false rng77Fast
@[expose] def vDhs2Pk : Val := vDedup (vDhPkKnown 80 vDhs2 dhs2PkCert)
@[expose] def vDhS2 : Val :=
  vDedup (vAgreeDhPkKnown 81 80 7 vDhs2 vSpkB dhs2PkCert spkBPkCert dhS2Cert)
@[expose] def vChain2 : Val × Val := vKdfRk 82 vRk2 vDhS2 chain2Cert
@[expose] def vStA2Rk : Val := vChain2.1
@[expose] def vStA2Cks : Val := vChain2.2
@[expose] def vSid2 : Val := vDedup (vConcat vDhs2Pk vRk2)

@[expose] def vStep5 : Val × Val := vKdfCk 85 86 vStA2Cks step5Cert
@[expose] def vStA2'Cks : Val := vStep5.1
@[expose] def vSeed5 : Val := vStep5.2

@[expose] def vSpqrSt0_s2 : Val := vDedup (vSpqrInitKnown vPqr2 vSpqrA2B st0Cert_s2)
@[expose] def vSalt5_s2 : Val := vDedup (vSpqrChainKeyKnown vPqr2 vSpqrA2B vSpqrIdx1 ck1Cert_s2)
@[expose] def vPt5 : Val := vRand 87 true pt78Fast
@[expose] def vCoins5 : Val := vRand 88 false rng79Fast
@[expose] def vSpqrSt1_s2 : Val := vDedup (vSpqrSendStateKnown vSpqrSt0_s2 vCoins5 st1Cert_s2)
@[expose] def vPqMsg1_s2 : Val := vDedup (vSpqrSendMsgKnown vSpqrSt0_s2 vCoins5 pqMsg1Cert_s2)

@[expose] def vMk5 : Val × Val × Val := vTrMsgKeys 89 vSalt5_s2 vSeed5 mk5Cert
@[expose] def vSym5 : Val := vDedup (vSymEncKnown 93 vMk5.1 vMk5.2.2 vPt5 sym5Cert)
@[expose] def vWire5 : Val := vDedup (vTrWireKnown vDhs2Pk vSym5 vPqMsg1_s2 innerWire80Fast)
@[expose] def vMac5 : Val := vComputeMac 94 95 vMk5.2.1 vSerIkA vSerIkB vWire5 mac5HmacCert
@[expose] def vEncOut5 : Val := vDedup (vConcat vWire5 vMac5)

-- Split-81 spliced Bob chain & trial list
@[expose] def vChain81 : Val × Val := vKdfRk 96 vRk2 vDhS1 chain81Cert
@[expose] def vC81Ck : Val := vChain81.2
@[expose] def vStep81 : Val × Val := vKdfCk 99 100 vC81Ck step81Cert
@[expose] def vC81'Ck : Val := vStep81.1
@[expose] def vSeed81 : Val := vStep81.2

@[expose] def vBobTerms81 : List Val :=
  let w1 := vWire1 innerWire81Fast
  [vRk2, vCk2, vPqr2, vC81Ck, vC81'Ck, vPt1] ++
  vTrialFour 101 vZeroKey vSeed81 vSerIkA vSerIkB w1 trZ81Cert ++
  vTrialFour 107 vSalt1_s1 vSeed81 vSerIkA vSerIkB w1 trS1_81Cert ++
  vTrialFour 113 vSalt2_s1 vSeed81 vSerIkA vSerIkB w1 trS2_81Cert ++
  vTrialFour 119 vSalt5_s2 vSeed81 vSerIkA vSerIkB w1 trS5_81Cert

/-! ## 4. Setup & Session-1 `ValCovers` Bundle -/

private theorem aliceIdFast_len : aliceIdFast.length = 32 := by decide +kernel
private theorem bobIdFast_len : bobIdFast.length = 32 := by decide +kernel
private theorem spkFast_len : spkFast.length = 32 := by decide +kernel

theorem vSerIkA_fst : vSerIkA.1 = serIkACert := by
  dsimp only [vSerIkA, vSerializedIk, vIkAPk, vDedup, vConcat, vLit, vDhPkKnown]
  rw [forceListBV8_eq, forceListBV8_eq, id_eq]; rfl

theorem vSerIkB_fst : vSerIkB.1 = serIkBCert := by
  dsimp only [vSerIkB, vSerializedIk, vIkBPk, vDedup, vConcat, vLit, vDhPkKnown]
  rw [forceListBV8_eq, forceListBV8_eq, id_eq]; rfl

theorem vSalt1_s1_fst : vSalt1_s1.1 = ck1Cert_s1 :=
  (forceListBV8_eq _ _).trans (by decide +kernel)
theorem vSalt2_s1_fst : vSalt2_s1.1 = ck2Cert_s1 :=
  (forceListBV8_eq _ _).trans (by decide +kernel)
theorem vSalt5_s2_fst : vSalt5_s2.1 = ck1Cert_s2 :=
  (forceListBV8_eq _ _).trans (by decide +kernel)

theorem pqr1Cert_eq_vPqr1 : vPqr1.1 = pqr1Cert := (forceListBV8_eq _ _).trans rfl
theorem pqr2Cert_eq_vPqr2 : vPqr2.1 = pqr2Cert := (forceListBV8_eq _ _).trans rfl
theorem vSeed2_fst : vSeed2.1 = step2Cert.c2 := forceListBV8_eq _ _
theorem vWire2_fst : vWire2.1 = innerWire40Cert :=
  (forceListBV8_eq _ _).trans innerWire40Fast_eq_cert
private theorem vWire5_fst : vWire5.1 = innerWire80Cert :=
  (forceListBV8_eq _ _).trans innerWire80Fast_eq_cert
theorem vSeed81_fst : vSeed81.1 = step81Cert.c2 := forceListBV8_eq _ _

structure AliceSend1Vals where
  ekSk : Val
  ekPk : Val
  ent : Val
  ct : Val
  rk : Val
  ck : Val
  pqr : Val
  dhs : Val
  dhsPk : Val
  dhS : Val
  stRk : Val
  stCks : Val
  sid : Val
  st'Cks : Val
  seed : Val
  spqrSt0 : Val
  salt1 : Val
  pt : Val
  coins : Val
  spqrSt1 : Val
  pqMsg1 : Val
  mk_ck : Val
  mk_mk : Val
  mk_iv : Val
  sym : Val

@[expose] def mkAliceSend1Vals (baseTag sendTag : Nat)
    (ekBs ekPkBs entBs ctBs ssBs dh2Bs dh3Bs : HwBytes) (hkC : HkCert)
    (dhsBs dhsPkBs dhSBs : HwBytes) (chainC : RkCert) (stepC : CkCert)
    (st0Bs ck1Bs ptBs coinsBs st1Bs pqMsg1Bs : HwBytes) (mkC : MkCert) (symBs : HwBytes) :
    AliceSend1Vals :=
  let ekSk := vRand baseTag false ekBs
  let ekPk := vDedup (vDhPkKnown (baseTag + 1) ekSk ekPkBs)
  let ent := vRand (baseTag + 2) false entBs
  let ct := vDedup (vKemEncapFstKnown (baseTag + 3) vPqpk ent ctBs)
  let keys := vHandshakeKeysKnown (baseTag + 4) vIkA vIkB vSpkB vPqpk ekSk ent
    ikAPkCert ikBPkCert spkBPkCert ekPkBs dh1Cert dh2Bs dh3Bs ssBs hkC 5 6 7 (baseTag + 1) 8
  let dhs := vRand (baseTag + 11) false dhsBs
  let dhsPk := vDedup (vDhPkKnown (baseTag + 12) dhs dhsPkBs)
  let dhS := vDedup (vAgreeDhPkKnown (baseTag + 13) (baseTag + 12) 7 dhs vSpkB dhsPkBs spkBPkCert dhSBs)
  let chain := vKdfRk (baseTag + 14) keys.1 dhS chainC
  let sid := vDedup (vConcat dhsPk keys.1)
  let step := vKdfCk (baseTag + 17) (baseTag + 18) chain.2 stepC
  let spqrSt0 := vDedup (vSpqrInitKnown keys.2.2 vSpqrA2B st0Bs)
  let salt1 := vDedup (vSpqrChainKeyKnown keys.2.2 vSpqrA2B vSpqrIdx1 ck1Bs)
  let pt := vRand sendTag true ptBs
  let coins := vRand (sendTag + 1) false coinsBs
  let spqrSt1 := vDedup (vSpqrSendStateKnown spqrSt0 coins st1Bs)
  let pqMsg1 := vDedup (vSpqrSendMsgKnown spqrSt0 coins pqMsg1Bs)
  let mk := vTrMsgKeys (sendTag + 2) salt1 step.2 mkC
  let sym := vDedup (vSymEncKnown (sendTag + 6) mk.1 mk.2.2 pt symBs)
  ⟨ekSk, ekPk, ent, ct, keys.1, keys.2.1, keys.2.2, dhs, dhsPk, dhS, chain.1, chain.2,
   sid, step.1, step.2, spqrSt0, salt1, pt, coins, spqrSt1, pqMsg1, mk.1, mk.2.1, mk.2.2, sym⟩

structure AliceSend1PreWire (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (trA trE : ExecTrace) (cl : Nat) (v : AliceSend1Vals) : Prop where
  ekPk : ValCovers i S g pts shapeFn v.ekPk (rawOut trA).ek
  ct : ValCovers i S g pts shapeFn v.ct (rawOut trA).ct
  rk : ValCovers i S g pts shapeFn v.rk (rawOut trA).keys.rk
  ck : ValCovers i S g pts shapeFn v.ck (rawOut trA).keys.ck
  pqr : ValCovers i S g pts shapeFn v.pqr (rawOut trA).keys.pqr
  dhs : ValCovers i S g pts shapeFn v.dhs (rawSt0 trA).dhs
  dhsPk : ValCovers i S g pts shapeFn v.dhsPk (DY.DiffieHellman.dhPk (rawSt0 trA).dhs)
  dhS : ValCovers i S g pts shapeFn v.dhS
    (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 trA).dhs)
  stRk : ValCovers i S g pts shapeFn v.stRk (rawSt0 trA).rk
  stCks : ValCovers i S g pts shapeFn v.stCks (rawSt0 trA).cks
  sid : ValCovers i S g pts shapeFn v.sid (rawSt0 trA).sid
  st'Cks : ValCovers i S g pts shapeFn v.st'Cks (kdfCk (rawSt0 trA).cks).1
  seed : ValCovers i S g pts shapeFn v.seed (kdfCk (rawSt0 trA).cks).2
  spqrSt0 : ValCovers i S g pts shapeFn v.spqrSt0 (rawSt0 trA).spqr
  salt1 : ValCovers i S g pts shapeFn v.salt1
    (DY.Spqr.spqrChainKey (rawOut trA).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
  pt : ValCovers i S g pts shapeFn v.pt (randTerm trE.length 32)
  spqrSt1 : ValCovers i S g pts shapeFn v.spqrSt1 (encSt trE (rawSt0 trA) cl).spqr
  pqMsg1 : ValCovers i S g pts shapeFn v.pqMsg1
    (DY.Spqr.spqrSend (rawSt0 trA).spqr (randTerm (trE.length + 1) cl)).2.2
  mk_mk : ValCovers i S g pts shapeFn v.mk_mk
    (trMsgKeys (DY.Spqr.spqrChainKey (rawOut trA).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
      (kdfCk (rawSt0 trA).cks).2).macKey
  sym : ValCovers i S g pts shapeFn v.sym
    (DY.SymEnc.symEnc
      (trMsgKeys (DY.Spqr.spqrChainKey (rawOut trA).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
        (kdfCk (rawSt0 trA).cks).2).cipherKey
      (trMsgKeys (DY.Spqr.spqrChainKey (rawOut trA).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
        (kdfCk (rawSt0 trA).cks).2).iv
      (randTerm trE.length 32))

private theorem bscShapeFn_s1_base (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace) (cl₁ cl₂ cl₅ : Nat) :
    ∀ k < 19, bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ (10 + k) =
      aliceSessionShapeAt i S g tr₁ tr₂ cl₁ k := by
  intro k hk; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
  | _ + 19 => omega

private theorem bscShapeFn_s1_send (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace) (cl₁ cl₂ cl₅ : Nat) :
    ∀ k < 9, bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ (31 + k) =
      aliceSessionShapeAt i S g tr₁ tr₂ cl₁ (19 + k) := by
  intro k hk; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | _ + 9 => omega

private theorem bscShapeFn_s2_base (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace) (cl₁ cl₂ cl₅ : Nat) :
    ∀ k < 19, bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ (68 + k) =
      aliceSessionShapeAt i S g tr₄ tr₅ cl₅ k := by
  intro k hk; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
  | _ + 19 => omega

private theorem bscShapeFn_s2_send (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace) (cl₁ cl₂ cl₅ : Nat) :
    ∀ k < 9, bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ (87 + k) =
      aliceSessionShapeAt i S g tr₄ tr₅ cl₅ (19 + k) := by
  intro k hk; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | _ + 9 => omega

section CoversProofs

attribute [local irreducible] dedupCands dedupCandsAcc

private theorem build_aliceSend1PreWire {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {baseTag sendTag : Nat} {trA trE : ExecTrace} {cl : Nat}
    {ekBs ekPkBs entBs ctBs ssBs dh2Bs dh3Bs : HwBytes} {hkC : HkCert}
    {dhsBs dhsPkBs dhSBs : HwBytes} {chainC : RkCert} {stepC : CkCert}
    {st0Bs ck1Bs ptBs coinsBs st1Bs pqMsg1Bs : HwBytes} {mkC : MkCert} {symBs : HwBytes}
    (hECli : ExternContractsHoldCli i) (hReal : RealPrimsMatch i) (hSpqr : RealSpqrSemantics S)
    (hikA : ValCovers i S g pts shapeFn vIkA (randTerm 0 32))
    (hikB : ValCovers i S g pts shapeFn vIkB (randTerm 5 32))
    (hspkB : ValCovers i S g pts shapeFn vSpkB (randTerm 10 32))
    (hpqpk : ValCovers i S g pts shapeFn vPqpk (DY.PQKem.kemPk (randTerm 16 64)))
    (hsh5 : (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 0 32))).shape = shapeFn 5)
    (hsh6 : (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 5 32))).shape = shapeFn 6)
    (hsh7 : (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 10 32))).shape = shapeFn 7)
    (hsh8 : (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))).shape = shapeFn 8)
    (hshB : ∀ k < 19, shapeFn (baseTag + k) = aliceSessionShapeAt i S g trA trE cl k)
    (hshS : ∀ k < 9, shapeFn (sendTag + k) = aliceSessionShapeAt i S g trA trE cl (19 + k))
    (hek_len : ekBs.length = 32) (hent_len : entBs.length = 32) (hct_len : ctBs.length = 1568)
    (hdhs_len : dhsBs.length = 32)
    (hek_pk : x25519PubBytesFast ekBs = ekPkBs) (hdh2 : x25519DhBytesFast ekBs ikBPkCert = dh2Bs)
    (hdh3 : x25519DhBytesFast ekBs spkBPkCert = dh3Bs)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps compKyberPk entBs = (ctBs, ssBs))
    (hhkOk : HkCertOk dh1Cert dh2Bs dh3Bs ssBs hkC)
    (hdhs_pk : x25519PubBytesFast dhsBs = dhsPkBs) (hdhS : x25519DhBytesFast dhsBs spkBPkCert = dhSBs)
    (hchainOk : RkCertOk hkC.rk dhSBs chainC) (hstepOk : CkCertOk chainC.b2 stepC)
    (hst0_eq : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast hkC.pqr [0#8] = st0Bs)
    (hck1_eq : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast
      hkC.pqr [0#8] [1#8, 0#8, 0#8, 0#8] = ck1Bs)
    (hspqr_ck1 : spqrKeyBytes ck1Bs = ck1Bs)
    (hsend_st : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState st0Bs coinsBs = st1Bs)
    (hsend_msg : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg st0Bs coinsBs = pqMsg1Bs)
    (hmkOk : MkCertOk ck1Bs stepC.c2 mkC)
    (hmk_ck_len : mkC.ck.length = 32) (hmk_iv_len : 16 ≤ mkC.iv.length)
    (hsym_eq : aesCbcEncryptFast mkC.ck mkC.iv ptBs = symBs)
    (hek : gamma i S g (randTerm trA.length 32) = ekBs)
    (hent : gamma i S g (randTerm (trA.length + 1) 32) = entBs)
    (hdhs : gamma i S g (randTerm (trA.length + 2) 32) = dhsBs)
    (hpt : gamma i S g (randTerm trE.length 32) = ptBs)
    (hpt_mem : randTerm trE.length 32 ∈ pts)
    (hcoins_pin : gamma i S g (rawSt0 trA).spqr = st0Bs →
      cl ≠ 0 ∧ gamma i S g (randTerm (trE.length + 1) cl) = coinsBs) :
    AliceSend1PreWire i S g pts shapeFn trA trE cl
      (mkAliceSend1Vals baseTag sendTag ekBs ekPkBs entBs ctBs ssBs dh2Bs dh3Bs hkC
        dhsBs dhsPkBs dhSBs chainC stepC st0Bs ck1Bs ptBs coinsBs st1Bs pqMsg1Bs mkC symBs) := by
  have hB : ∀ k (hk : k < 19), baseTag + k ≠ 0 →
      aliceSessionShapeAt i S g trA trE cl k = shapeFn (baseTag + k) :=
    fun k hk _ => (hshB k hk).symm
  have hS : ∀ k (hk : k < 9), sendTag + k ≠ 0 →
      aliceSessionShapeAt i S g trA trE cl (19 + k) = shapeFn (sendTag + k) :=
    fun k hk _ => (hshS k hk).symm
  have hpqpk_fst : vPqpk.1 = compKyberPk := forceListBV8_eq _ _
  have hpqpk_len : vPqpk.1.length = 1568 := (congrArg List.length hpqpk_fst).trans compKyberPk_length
  have hpqpk_enc : CryptoGames.MLKEM.kyber1024Encaps vPqpk.1 entBs = (ctBs, ssBs) :=
    (congrArg (fun pk => CryptoGames.MLKEM.kyber1024Encaps pk entBs) hpqpk_fst).trans hEnc
  have hekSk : ValCovers i S g pts shapeFn (vRand baseTag false ekBs) (randTerm trA.length 32) :=
    covers_vRand (by decide) hek (hB 0 (by decide)) (fun h => Bool.noConfusion h)
  have hekPk := valCovers_dedup (covers_vDhPkKnown hReal (hB 1 (by decide)) hekSk hek_len hek_pk)
  have hentC : ValCovers i S g pts shapeFn
      (vRand (baseTag + 2) false entBs) (randTerm (trA.length + 1) 32) :=
    covers_vRand (by decide) hent (hB 2 (by decide)) (fun h => Bool.noConfusion h)
  have hct := valCovers_dedup (covers_vKemEncapFstKnown hReal (hB 3 (by decide)) hpqpk hentC
    hpqpk_len hent_len hct_len hpqpk_enc)
  obtain ⟨hrk, hck, hpqr⟩ := covers_vHandshakeKeysKnown (baseTag := baseTag + 4)
    (ikAPkTag := 5) (ikBPkTag := 6) (spkBPkTag := 7) (ekPkTag := baseTag + 1) (dh1Tag := 8)
    hECli hReal hikA hikB hspkB hpqpk hekSk hentC
    aliceIdFast_len bobIdFast_len spkFast_len hek_len hpqpk_len hent_len hct_len
    ikAPkCert_eq ikBPkCert_eq spkBPkCert_eq hek_pk dh1Cert_eq hdh2 hdh3 hpqpk_enc hhkOk
    (fun _ => hsh5) (fun _ => hsh6) (fun _ => hsh7) (hB 1 (by decide)) (fun _ => hsh8)
    (hB 4 (by decide)) (hB 5 (by decide)) (hB 6 (by decide)) (hB 7 (by decide))
    (hB 8 (by decide)) (hB 9 (by decide)) (hB 10 (by decide))
  have hdhsC : ValCovers i S g pts shapeFn (vRand (baseTag + 11) false dhsBs) (rawSt0 trA).dhs :=
    covers_vRand (by decide) hdhs (hB 11 (by decide)) (fun h => Bool.noConfusion h)
  have hdhsPk := valCovers_dedup (covers_vDhPkKnown hReal (hB 12 (by decide)) hdhsC hdhs_len hdhs_pk)
  have hdhSC := valCovers_dedup (covers_vAgreeDhPkKnown hECli hReal (hB 13 (by decide))
    (hB 12 (by decide)) (fun _ => hsh7) hdhsC hspkB hdhs_len spkFast_len hdhs_pk spkBPkCert_eq hdhS)
  obtain ⟨hstRk, hstCks⟩ := covers_vKdfRk (baseTag := baseTag + 14) hReal hrk hdhSC
    (forceListBV8_eq _ _) (forceListBV8_eq _ _) hchainOk
    (hB 14 (by decide)) (hB 15 (by decide)) (hB 16 (by decide))
  have hsid := valCovers_dedup (covers_vConcat hdhsPk hrk)
  obtain ⟨hst'Cks, hseed⟩ := covers_vKdfCk (ckTag := baseTag + 17) (seedTag := baseTag + 18) hReal
    hstCks (forceListBV8_eq _ _) hstepOk (hB 17 (by decide)) (hB 18 (by decide))
  have hspqrA2B : ValCovers i S g pts shapeFn vSpqrA2B spqrA2B := covers_vLitBytes ofByteArray_b0
  have hspqrIdx1 : ValCovers i S g pts shapeFn vSpqrIdx1 (DY.Spqr.encodeSpqrIndexTerm 1) :=
    covers_vLitBytes ofByteArray_idx1
  let pqrVal := (vHandshakeKeysKnown (baseTag + 4) vIkA vIkB vSpkB vPqpk (vRand baseTag false ekBs)
      (vRand (baseTag + 2) false entBs) ikAPkCert ikBPkCert spkBPkCert ekPkBs dh1Cert dh2Bs dh3Bs ssBs hkC
      5 6 7 (baseTag + 1) 8).2.2
  have hpqr_fst : pqrVal.1 = hkC.pqr := forceListBV8_eq _ _
  have hspqrSt0 := valCovers_dedup (covers_vSpqrInitKnown hSpqr hpqr hspqrA2B
    ((congrArg (fun p => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast p [0#8])
      hpqr_fst).trans hst0_eq))
  have hsalt1 := valCovers_dedup (covers_vSpqrChainKeyKnown hSpqr hpqr hspqrA2B hspqrIdx1
    ((congrArg (fun p => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast p [0#8]
      [1#8, 0#8, 0#8, 0#8]) hpqr_fst).trans hck1_eq))
  have hst0_fst : (vDedup (vSpqrInitKnown pqrVal vSpqrA2B st0Bs)).1 = st0Bs := forceListBV8_eq _ _
  obtain ⟨hcl_nz, hγc⟩ := hcoins_pin (hspqrSt0.1.trans hst0_fst)
  have hptC : ValCovers i S g pts shapeFn (vRand sendTag true ptBs) (randTerm trE.length 32) :=
    covers_vRand (by decide) hpt (hS 0 (by decide)) (fun _ => hpt_mem)
  have hcoinsC : ValCovers i S g pts shapeFn
      (vRand (sendTag + 1) false coinsBs) (randTerm (trE.length + 1) cl) :=
    covers_vRand hcl_nz hγc (hS 1 (by decide)) (fun h => Bool.noConfusion h)
  have hspqrSt1 := valCovers_dedup (covers_vSpqrSendStateReal hSpqr hspqrSt0 hcoinsC
    ((congrArg (fun s => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState s coinsBs)
      hst0_fst).trans hsend_st))
  have hpqMsg1 := valCovers_dedup (covers_vSpqrSendMsgReal hSpqr hspqrSt0 hcoinsC
    ((congrArg (fun s => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg s coinsBs)
      hst0_fst).trans hsend_msg))
  obtain ⟨hmk_ck, hmk_mk, hmk_iv⟩ := covers_vTrMsgKeys (baseTag := sendTag + 2) hReal hsalt1 hseed
    ((forceListBV8_eq _ _).trans hspqr_ck1) (forceListBV8_eq _ _) hmkOk
    (hS 2 (by decide)) (hS 3 (by decide)) (hS 4 (by decide)) (hS 5 (by decide))
  have hsym := valCovers_dedup (covers_vSymEncKnown (tag := sendTag + 6) hReal
    (hS 6 (by decide)) hmk_ck hmk_iv hptC
    ((congrArg List.length (forceListBV8_eq _ _)).trans hmk_ck_len)
    ((congrArg (fun (b : HwBytes) => 16 ≤ b.length) (forceListBV8_eq _ _)).mpr hmk_iv_len)
    ((congrArg₂ (fun (ck iv : HwBytes) => aesCbcEncryptFast ck iv ptBs)
      (forceListBV8_eq _ _) (forceListBV8_eq _ _)).trans hsym_eq))
  exact ⟨hekPk, hct, hrk, hck, hpqr, hdhsC, hdhsPk, hdhSC, hstRk, hstCks, hsid, hst'Cks, hseed,
    hspqrSt0, hsalt1, hptC, hspqrSt1, hpqMsg1, hmk_mk, hsym⟩

private theorem build_aliceSend1WireMac {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {sendTag : Nat} {trA trE : ExecTrace} {cl : Nat} {v : AliceSend1Vals}
    {mkKeyBs wireBs wireCert macHmacBs : HwBytes}
    (hReal : RealPrimsMatch i)
    (hserIkA : ValCovers i S g pts shapeFn vSerIkA (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))))
    (hserIkB : ValCovers i S g pts shapeFn vSerIkB (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))))
    (hpre : AliceSend1PreWire i S g pts shapeFn trA trE cl v)
    (hmk_fst : v.mk_mk.1 = mkKeyBs)
    (hwire : gamma i S g (rawEncWire trE (rawSt0 trA) cl) = wireBs)
    (hw_cert : wireBs = wireCert)
    (hmac_eq : hmacSha256Fast mkKeyBs (serIkACert ++ (serIkBCert ++ wireCert)) = macHmacBs)
    (hsh7 : sendTag + 7 ≠ 0 → aliceSessionShapeAt i S g trA trE cl 26 = shapeFn (sendTag + 7))
    (hsh8 : sendTag + 8 ≠ 0 → aliceSessionShapeAt i S g trA trE cl 27 = shapeFn (sendTag + 8)) :
    let vW := vDedup (vTrWireKnown v.dhsPk v.sym v.pqMsg1 wireBs)
    let vM := vComputeMac (sendTag + 7) (sendTag + 8) v.mk_mk vSerIkA vSerIkB vW macHmacBs
    ValCovers i S g pts shapeFn vW (rawEncWire trE (rawSt0 trA) cl) ∧
    ValCovers i S g pts shapeFn (vDedup (vConcat vW vM)) (rawEncOut trE (rawSt0 trA) cl) := by
  let vW := vDedup (vTrWireKnown v.dhsPk v.sym v.pqMsg1 wireBs)
  let vM := vComputeMac (sendTag + 7) (sendTag + 8) v.mk_mk vSerIkA vSerIkB vW macHmacBs
  have hW : ValCovers i S g pts shapeFn vW (rawEncWire trE (rawSt0 trA) cl) := by
    have hw := hwire; rw [rawEncWire_rawSt0_eq] at hw ⊢
    exact valCovers_dedup (covers_vTrWireKnown hw hpre.dhsPk hpre.sym hpre.pqMsg1)
  have hM : ValCovers i S g pts shapeFn vM (rawEncMac trE (rawSt0 trA) cl) := by
    rw [rawEncMac_rawSt0_eq]
    exact covers_vComputeMac hReal hpre.mk_mk hserIkA hserIkB hW
      hmk_fst vSerIkA_fst vSerIkB_fst ((forceListBV8_eq _ _).trans hw_cert) hmac_eq hsh7 hsh8
  exact ⟨hW, valCovers_dedup (covers_vConcat hW hM)⟩

theorem build_s2PreWire_pin {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hSpqr : RealSpqrSemantics S) (hc : Compat i r S g)
    (hpqpk : ValCovers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      vPqpk (DY.PQKem.kemPk (randTerm 16 64)))
    (hek₂ : gamma i S g (randTerm tr₄.length 32) = rng44Fast)
    (hent₂ : gamma i S g (randTerm (tr₄.length + 1) 32) = compKyberE2)
    (hdhs₂ : gamma i S g (randTerm (tr₄.length + 2) 32) = rng77Fast)
    (hpt₅ : gamma i S g (randTerm tr₅.length 32) = pt78Fast)
    (hpt₅_mem : randTerm tr₅.length 32 ∈ pts)
    (hcoins₅_pin : gamma i S g (rawSt0 tr₄).spqr = st0Cert_s2 →
      cl₅ ≠ 0 ∧ gamma i S g (randTerm (tr₅.length + 1) cl₅) = rng79Fast) :
    AliceSend1PreWire i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₄ tr₅ cl₅
      (mkAliceSend1Vals 68 87 rng44Fast ek2PkCert compKyberE2 compKyberCt2 compKyberSs2
        dh2_s2Cert dh3_s2Cert hk2Cert rng77Fast dhs2PkCert dhS2Cert chain2Cert step5Cert
        st0Cert_s2 ck1Cert_s2 pt78Fast rng79Fast st1Cert_s2 pqMsg1Cert_s2 mk5Cert sym5Cert) := by
  let shapeFn := bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
  obtain ⟨_, _, _, _, hγ0, hγ5, hγ10, _, _⟩ := setup_secret_gamma_pins hfit hc
  exact build_aliceSend1PreWire hfit.1.2.1 hfit.1.2.2 hSpqr
    (covers_vRand (by decide) hγ0 (fun _ => rfl) (fun h => Bool.noConfusion h))
    (covers_vRand (by decide) hγ5 (fun _ => rfl) (fun h => Bool.noConfusion h))
    (covers_vRand (by decide) hγ10 (fun _ => rfl) (fun h => Bool.noConfusion h))
    hpqpk rfl rfl rfl rfl
    (bscShapeFn_s2_base i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
    (bscShapeFn_s2_send i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
    (by decide +kernel) compKyberE2_length compKyberCt2_length (by decide +kernel)
    ek2PkCert_eq dh2_s2Cert_eq dh3_s2Cert_eq compKyberRow2_encaps_decaps.1 hk2Cert_ok
    dhs2PkCert_eq dhS2Cert_eq chain2Cert_ok step5Cert_ok st0Cert_s2_eq ck1Cert_s2_eq
    (by decide +kernel) send5_s2_real_state send5_s2_real_msg mk5Cert_ok
    (by decide) (by decide) sym5Cert_eq hek₂ hent₂ hdhs₂ hpt₅ hpt₅_mem hcoins₅_pin

structure S1Covers (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (tr₁ tr₂ tr₃ : ExecTrace) (cl₁ cl₂ : Nat) (wire1Bs : HwBytes) : Prop where
  secrets4 : List.Forall₂ (ValCovers i S g pts shapeFn) vSecrets4 setupSecrets4
  serIkA : ValCovers i S g pts shapeFn vSerIkA (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
  serIkB : ValCovers i S g pts shapeFn vSerIkB (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)))
  spkBPk : ValCovers i S g pts shapeFn vSpkBPk (DY.DiffieHellman.dhPk (randTerm 10 32))
  pqpk : ValCovers i S g pts shapeFn vPqpk (DY.PQKem.kemPk (randTerm 16 64))
  zeroKey : ValCovers i S g pts shapeFn vZeroKey DY.Spqr.zeroKey
  ek1Pk : ValCovers i S g pts shapeFn vEk1Pk (rawOut tr₁).ek
  ct1 : ValCovers i S g pts shapeFn vCt1 (rawOut tr₁).ct
  rk1 : ValCovers i S g pts shapeFn vRk1 (rawOut tr₁).keys.rk
  ck1 : ValCovers i S g pts shapeFn vCk1 (rawOut tr₁).keys.ck
  pqr1 : ValCovers i S g pts shapeFn vPqr1 (rawOut tr₁).keys.pqr
  dhs1 : ValCovers i S g pts shapeFn vDhs1 (rawSt0 tr₁).dhs
  dhs1Pk : ValCovers i S g pts shapeFn vDhs1Pk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs)
  dhS1 : ValCovers i S g pts shapeFn vDhS1
    (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)
  stA1Rk : ValCovers i S g pts shapeFn vStA1Rk (rawSt0 tr₁).rk
  stA1Cks : ValCovers i S g pts shapeFn vStA1Cks (rawSt0 tr₁).cks
  sid1 : ValCovers i S g pts shapeFn vSid1 (rawSt0 tr₁).sid
  stA1'Cks : ValCovers i S g pts shapeFn vStA1'Cks (kdfCk (rawSt0 tr₁).cks).1
  seed1 : ValCovers i S g pts shapeFn vSeed1 (kdfCk (rawSt0 tr₁).cks).2
  stA1''Cks : ValCovers i S g pts shapeFn vStA1''Cks (kdfCk (kdfCk (rawSt0 tr₁).cks).1).1
  seed2 : ValCovers i S g pts shapeFn vSeed2 (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2
  spqrSt0 : ValCovers i S g pts shapeFn vSpqrSt0_s1 (rawSt0 tr₁).spqr
  salt1 : ValCovers i S g pts shapeFn vSalt1_s1
    (DY.Spqr.spqrChainKey (rawOut tr₁).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
  pt1 : ValCovers i S g pts shapeFn vPt1 (randTerm tr₂.length 32)
  spqrSt1 : ValCovers i S g pts shapeFn vSpqrSt1_s1 (encSt tr₂ (rawSt0 tr₁) cl₁).spqr
  wire1 : ValCovers i S g pts shapeFn (vWire1 wire1Bs) (rawEncWire tr₂ (rawSt0 tr₁) cl₁)
  encOut1 : ValCovers i S g pts shapeFn (vEncOut1 wire1Bs) (rawEncOut tr₂ (rawSt0 tr₁) cl₁)
  pt2 : ValCovers i S g pts shapeFn vPt2 (randTerm tr₃.length 32)
  spqrSt2 : ValCovers i S g pts shapeFn vSpqrSt2_s1
    (encSt tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂).spqr
  salt2 : ValCovers i S g pts shapeFn vSalt2_s1
    (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1
  pqMsg2 : ValCovers i S g pts shapeFn vPqMsg2_s1
    (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.2
  mk2_ck : ValCovers i S g pts shapeFn vMk2.1
    (trMsgKeys (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1
      (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2).cipherKey
  mk2_mk : ValCovers i S g pts shapeFn vMk2.2.1
    (trMsgKeys (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1
      (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2).macKey
  mk2_iv : ValCovers i S g pts shapeFn vMk2.2.2
    (trMsgKeys (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1
      (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2).iv
  wire2 : ValCovers i S g pts shapeFn vWire2 (rawEncWire tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂)
  mac2 : ValCovers i S g pts shapeFn vMac2 (rawEncMac tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂)
  encOut2 : ValCovers i S g pts shapeFn vEncOut2 (rawEncOut tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂)

theorem build_s1Covers {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat} {wire1Bs : HwBytes}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hc : Compat i r S g)
    (hek₁ : gamma i S g (randTerm tr₁.length 32) = rng1Fast)
    (hent₁ : gamma i S g (randTerm (tr₁.length + 1) 32) = compKyberE1)
    (hdhs₁ : gamma i S g (randTerm (tr₁.length + 2) 32) = rng34Fast)
    (hpt₁ : gamma i S g (randTerm tr₂.length 32) = pt35Fast)
    (hpt₁_mem : randTerm tr₂.length 32 ∈ pts)
    (hcoins₁ : cl₁ = 0 ∨ (cl₁ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ rng36Fast.length ∧
      gamma i S g (randTerm (tr₂.length + 1) cl₁) = rng36Fast.take n))
    (hpq₁_ne : gamma i S g (DY.Spqr.spqrSend (rawSt0 tr₁).spqr (randTerm (tr₂.length + 1) cl₁)).2.2 ≠ [])
    (hwire₁ : gamma i S g (rawEncWire tr₂ (rawSt0 tr₁) cl₁) = wire1Bs)
    (hw1_cert : wire1Bs = innerWire37Cert)
    (hpt₂ : gamma i S g (randTerm tr₃.length 32) = pt38Fast)
    (hpt₂_mem : randTerm tr₃.length 32 ∈ pts)
    (hcoins₂ : cl₂ = 0 ∨ (cl₂ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ WsIdx1CensusDefs.cliCoins2Fast.length ∧
      gamma i S g (randTerm (tr₃.length + 1) cl₂) = WsIdx1CensusDefs.cliCoins2Fast.take n))
    (hwire₂ : gamma i S g (rawEncWire tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂) = innerWire40Fast) :
    S1Covers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₁ tr₂ tr₃ cl₁ cl₂ wire1Bs := by
  let shapeFn := bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
  have hECli : ExternContractsHoldCli i := hfit.1.2.1
  have hReal : RealPrimsMatch i := hfit.1.2.2
  obtain ⟨_, _, _, hNe, hγ0, hγ5, hγ10, hγ16, hγpk6⟩ := setup_secret_gamma_pins hfit hc
  rw [CompMemoInjGt.setupPublic_6 hNe] at hγpk6
  have hikA : ValCovers i S g pts shapeFn vIkA (randTerm 0 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 1) (isPt := false)
      (by decide) hγ0 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hikB : ValCovers i S g pts shapeFn vIkB (randTerm 5 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 2) (isPt := false)
      (by decide) hγ5 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hspkB : ValCovers i S g pts shapeFn vSpkB (randTerm 10 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 3) (isPt := false)
      (by decide) hγ10 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hpqsk : ValCovers i S g pts shapeFn vPqsk (randTerm 16 64) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 4) (isPt := false)
      (by decide) hγ16 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hikAPk : ValCovers i S g pts shapeFn vIkAPk (DY.DiffieHellman.dhPk (randTerm 0 32)) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 5) hReal (fun _ => rfl) hikA aliceIdFast_len ikAPkCert_eq)
  have hikBPk : ValCovers i S g pts shapeFn vIkBPk (DY.DiffieHellman.dhPk (randTerm 5 32)) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 6) hReal (fun _ => rfl) hikB bobIdFast_len ikBPkCert_eq)
  have hspkBPk : ValCovers i S g pts shapeFn vSpkBPk (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 7) hReal (fun _ => rfl) hspkB spkFast_len spkBPkCert_eq)
  have hpqpk : ValCovers i S g pts shapeFn vPqpk (DY.PQKem.kemPk (randTerm 16 64)) :=
    valCovers_dedup (covers_vKemPk hγpk6 hpqsk)
  have hserIkA : ValCovers i S g pts shapeFn vSerIkA
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))) :=
    valCovers_dedup (covers_vSerializedIk hikAPk)
  have hserIkB : ValCovers i S g pts shapeFn vSerIkB
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) :=
    valCovers_dedup (covers_vSerializedIk hikBPk)
  have hzeroKey : ValCovers i S g pts shapeFn vZeroKey DY.Spqr.zeroKey :=
    covers_vLitBytes ofByteArray_zero32
  have hsec4 : List.Forall₂ (ValCovers i S g pts shapeFn) vSecrets4 setupSecrets4 :=
    .cons (covers_vSerializePqxdh true rfl .identity hikA)
      (.cons (covers_vSerializePqxdh false rfl .identity hikB)
        (.cons (covers_vSerializePqxdh false rfl .signedPrekey hspkB)
          (.cons (covers_vSerializePqxdh false rfl .pqPrekey hpqsk) .nil)))
  have hpre1 := build_aliceSend1PreWire (baseTag := 10) (sendTag := 31) hECli hReal hSpqr
    hikA hikB hspkB hpqpk rfl rfl rfl rfl
    (bscShapeFn_s1_base i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
    (bscShapeFn_s1_send i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
    (by decide +kernel) compKyberE1_length compKyberCt1_length (by decide +kernel)
    ek1PkCert_eq dh2_s1Cert_eq dh3_s1Cert_eq compKyberRow1_encaps_decaps.1 hk1Cert_ok
    dhs1PkCert_eq dhS1Cert_eq chain1Cert_ok step1Cert_ok st0Cert_s1_eq ck1Cert_s1_eq
    (by decide +kernel) send1_s1_real_state send1_s1_real_msg mk1Cert_ok
    (by decide) (by decide) sym1Cert_eq hek₁ hent₁ hdhs₁ hpt₁ hpt₁_mem
    (fun hst0 => pin_coins_of_pqMsg_ne_nil hSpqr hst0 rng36Fast_len st0Cert_s1_isKeysUnsampled hcoins₁ hpq₁_ne)
  obtain ⟨hwire1, hencOut1⟩ := build_aliceSend1WireMac (sendTag := 31) hReal hserIkA hserIkB hpre1
    (forceListBV8_eq _ _) hwire₁ hw1_cert mac1HmacCert_eq (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hstA1''Cks, hseed2⟩ := covers_vKdfCk (ckTag := 29) (seedTag := 30) hReal
    hpre1.st'Cks (forceListBV8_eq _ _) step2Cert_ok (fun _ => rfl) (fun _ => rfl)
  have hpt2 : ValCovers i S g pts shapeFn vPt2 (randTerm tr₃.length 32) :=
    covers_vRand (by decide) hpt₂ (fun _ => rfl) (fun _ => hpt₂_mem)
  obtain ⟨hspqrSt2_raw, hsalt2_raw, hpqMsg2_raw⟩ :=
    call2_spqr_pins (tag := 41) hSpqr hpre1.spqrSt1 (forceListBV8_eq _ _) (fun _ => rfl) hcoins₂
  have hspqrSt2 := valCovers_dedup hspqrSt2_raw
  have hsalt2 : ValCovers i S g pts shapeFn vSalt2_s1
      (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1 := by
    change ValCovers i S g pts shapeFn vSalt2_s1
      (DY.Spqr.spqrSend (DY.Spqr.spqrSend (rawSt0 tr₁).spqr (randTerm (tr₂.length + 1) cl₁)).1
        (randTerm (tr₃.length + 1) cl₂)).2.1
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_after_send_key_eq]
    exact valCovers_dedup hsalt2_raw
  have hpqMsg2 := valCovers_dedup hpqMsg2_raw
  obtain ⟨hmk2_ck, hmk2_mk, hmk2_iv⟩ := covers_vTrMsgKeys (baseTag := 42) hReal
    hsalt2 hseed2 vSalt2_s1_fst vSeed2_fst mk2Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hsym2 := valCovers_dedup (covers_vSymEncKnown (tag := 46) hReal (fun _ => rfl) hmk2_ck hmk2_iv hpt2
    ((congrArg List.length (forceListBV8_eq _ _)).trans (by decide))
    ((congrArg (fun (b : HwBytes) => 16 ≤ b.length) (forceListBV8_eq _ _)).mpr (by decide))
    ((congrArg₂ (fun (ck iv : HwBytes) => aesCbcEncryptFast ck iv pt38Fast)
      (forceListBV8_eq _ _) (forceListBV8_eq _ _)).trans sym2Cert_eq))
  have hwire2 := valCovers_dedup (covers_vTrWireKnown hwire₂ hpre1.dhsPk hsym2 hpqMsg2)
  have hmac2 := covers_vComputeMac (hmacTag := 47) (macTag := 48) hReal
    hmk2_mk hserIkA hserIkB hwire2 (forceListBV8_eq _ _) vSerIkA_fst vSerIkB_fst vWire2_fst
    mac2HmacCert_eq (fun _ => rfl) (fun _ => rfl)
  exact
    { secrets4 := hsec4, serIkA := hserIkA, serIkB := hserIkB, spkBPk := hspkBPk, pqpk := hpqpk,
      zeroKey := hzeroKey, ek1Pk := hpre1.ekPk, ct1 := hpre1.ct, rk1 := hpre1.rk, ck1 := hpre1.ck,
      pqr1 := hpre1.pqr, dhs1 := hpre1.dhs, dhs1Pk := hpre1.dhsPk, dhS1 := hpre1.dhS,
      stA1Rk := hpre1.stRk, stA1Cks := hpre1.stCks, sid1 := hpre1.sid, stA1'Cks := hpre1.st'Cks,
      seed1 := hpre1.seed, stA1''Cks := hstA1''Cks, seed2 := hseed2, spqrSt0 := hpre1.spqrSt0,
      salt1 := hpre1.salt1, pt1 := hpre1.pt, spqrSt1 := hpre1.spqrSt1, wire1 := hwire1,
      encOut1 := hencOut1, pt2 := hpt2, spqrSt2 := hspqrSt2, salt2 := hsalt2, pqMsg2 := hpqMsg2,
      mk2_ck := hmk2_ck, mk2_mk := hmk2_mk, mk2_iv := hmk2_iv, wire2 := hwire2, mac2 := hmac2,
      encOut2 := valCovers_dedup (covers_vConcat hwire2 hmac2) }

/-! ## 5. Session-2 & Bob-81 `ValCovers` Bundle -/

structure S2Covers (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace) (cl₁ cl₂ cl₅ : Nat) (spqr₂' : DY.Bytes) : Prop where
  dhsBob : ValCovers i S g pts shapeFn vDhsBob (randTerm tr_bob.length 32)
  bobRk2 : ValCovers i S g pts shapeFn vBobRk2
    (createChain (rawSt0 tr₁).rk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs)
      (randTerm tr_bob.length 32)).1
  bobCks : ValCovers i S g pts shapeFn vBobCks
    (createChain (rawSt0 tr₁).rk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs)
      (randTerm tr_bob.length 32)).2
  spqrBob1 : ValCovers i S g pts shapeFn vSpqrBob1_s1 spqr₂'
  ek2Pk : ValCovers i S g pts shapeFn vEk2Pk (rawOut tr₄).ek
  ct2 : ValCovers i S g pts shapeFn vCt2 (rawOut tr₄).ct
  rk2 : ValCovers i S g pts shapeFn vRk2 (rawOut tr₄).keys.rk
  ck2 : ValCovers i S g pts shapeFn vCk2 (rawOut tr₄).keys.ck
  pqr2 : ValCovers i S g pts shapeFn vPqr2 (rawOut tr₄).keys.pqr
  dhs2 : ValCovers i S g pts shapeFn vDhs2 (rawSt0 tr₄).dhs
  stA2Rk : ValCovers i S g pts shapeFn vStA2Rk (rawSt0 tr₄).rk
  stA2Cks : ValCovers i S g pts shapeFn vStA2Cks (rawSt0 tr₄).cks
  sid2 : ValCovers i S g pts shapeFn vSid2 (rawSt0 tr₄).sid
  stA2'Cks : ValCovers i S g pts shapeFn vStA2'Cks (kdfCk (rawSt0 tr₄).cks).1
  spqrSt0_s2 : ValCovers i S g pts shapeFn vSpqrSt0_s2 (rawSt0 tr₄).spqr
  salt5_s2 : ValCovers i S g pts shapeFn vSalt5_s2
    (DY.Spqr.spqrChainKey (rawOut tr₄).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
  pt5 : ValCovers i S g pts shapeFn vPt5 (randTerm tr₅.length 32)
  spqrSt1_s2 : ValCovers i S g pts shapeFn vSpqrSt1_s2 (encSt tr₅ (rawSt0 tr₄) cl₅).spqr
  encOut5 : ValCovers i S g pts shapeFn vEncOut5 (rawEncOut tr₅ (rawSt0 tr₄) cl₅)
  c81Ck : ValCovers i S g pts shapeFn vC81Ck
    (kdfRk (rawOut tr₄).keys.rk
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2
  c81'Ck : ValCovers i S g pts shapeFn vC81'Ck
    (kdfCk (kdfRk (rawOut tr₄).keys.rk
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2).1
  seed81 : ValCovers i S g pts shapeFn vSeed81
    (kdfCk (kdfRk (rawOut tr₄).keys.rk
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2).2

theorem build_s2Covers {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat}
    {spqrMsgIdx₂ : UInt32} {spqr₂' : DY.Bytes}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hc : Compat i r S g)
    (hs1 : S1Covers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₁ tr₂ tr₃ cl₁ cl₂ innerWire81Fast)
    (hbob_rng : gamma i S g (randTerm tr_bob.length 32) = rng41Fast)
    (hbob_spqr : (DY.Spqr.spqrRecv (DY.Spqr.spqrInit (rawOut tr₁).keys.pqr spqrB2A)
      (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.2
      spqrMsgIdx₂).map Prod.fst = some spqr₂')
    (hek₂ : gamma i S g (randTerm tr₄.length 32) = rng44Fast)
    (hent₂ : gamma i S g (randTerm (tr₄.length + 1) 32) = compKyberE2)
    (hdhs₂ : gamma i S g (randTerm (tr₄.length + 2) 32) = rng77Fast)
    (hpt₅ : gamma i S g (randTerm tr₅.length 32) = pt78Fast)
    (hpt₅_mem : randTerm tr₅.length 32 ∈ pts)
    (hcoins₅ : cl₅ = 0 ∨ (cl₅ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ rng79Fast.length ∧
      gamma i S g (randTerm (tr₅.length + 1) cl₅) = rng79Fast.take n))
    (hpq₅_ne : gamma i S g (DY.Spqr.spqrSend (rawSt0 tr₄).spqr (randTerm (tr₅.length + 1) cl₅)).2.2 ≠ [])
    (hwire₅ : gamma i S g (rawEncWire tr₅ (rawSt0 tr₄) cl₅) = innerWire80Fast) :
    S2Covers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ spqr₂' := by
  let shapeFn := bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
  have hECli : ExternContractsHoldCli i := hfit.1.2.1
  have hReal : RealPrimsMatch i := hfit.1.2.2
  have hdhsBob : ValCovers i S g pts shapeFn vDhsBob (randTerm tr_bob.length 32) :=
    covers_vRand (by decide) hbob_rng (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hdhBob := valCovers_dedup (covers_vAgreeDhPkKnown (tag := 64) (pkTag1 := 63) (pkTag2 := 22)
    hECli hReal (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hdhsBob hs1.dhs1 (by decide +kernel) (by decide +kernel) dhsBobPkCert_eq dhs1PkCert_eq dhBobCert_eq)
  obtain ⟨hbobRk2, hbobCks⟩ := covers_vKdfRk (baseTag := 65) hReal hs1.stA1Rk hdhBob
    (forceListBV8_eq _ _) (forceListBV8_eq _ _) chainBobCert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hspqrBob0 := valCovers_dedup (covers_vSpqrInitKnown hSpqr hs1.pqr1
    (covers_vLitBytes ofByteArray_b1)
    ((congrArg (fun p => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast p [1#8])
      pqr1Cert_eq_vPqr1).trans st0BobCert_s1_eq))
  have hspqrBob1 : ValCovers i S g pts shapeFn vSpqrBob1_s1 spqr₂' := by
    rw [spqrRecv_fst_eq hbob_spqr]
    exact valCovers_dedup (covers_vSpqrRecvStateKnown hSpqr hspqrBob0 hs1.pqMsg2
      ((congrArg₂ (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrRecvFuelOk
        Symbolic.BugInjection.Proofs.RealPrims.KyberEval.defaultKyberFuel)
        (forceListBV8_eq _ _) (forceListBV8_eq _ _)).trans recvB_s1_fuelOk)
      ((congrArg₂ (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrRecvStateFast
        Symbolic.BugInjection.Proofs.RealPrims.KyberEval.defaultKyberFuel)
        (forceListBV8_eq _ _) (forceListBV8_eq _ _)).trans recvB_s1_state))
  have hpre2 := build_s2PreWire_pin hfit hSpqr hc hs1.pqpk hek₂ hent₂ hdhs₂ hpt₅ hpt₅_mem
    (fun hst0 => pin_coins_of_pqMsg_ne_nil hSpqr hst0 rng79Fast_len st0Cert_s2_isKeysUnsampled hcoins₅ hpq₅_ne)
  obtain ⟨_, hencOut5⟩ := build_aliceSend1WireMac (sendTag := 87) hReal hs1.serIkA hs1.serIkB hpre2
    (forceListBV8_eq _ _) hwire₅ innerWire80Fast_eq_cert mac5HmacCert_eq (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_, hc81Ck⟩ := covers_vKdfRk (baseTag := 96) hReal hpre2.rk hs1.dhS1
    (forceListBV8_eq _ _) (forceListBV8_eq _ _) chain81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hc81'Ck, hseed81⟩ := covers_vKdfCk (ckTag := 99) (seedTag := 100) hReal hc81Ck
    (forceListBV8_eq _ _) step81Cert_ok (fun _ => rfl) (fun _ => rfl)
  exact
    { dhsBob := hdhsBob, bobRk2 := hbobRk2, bobCks := hbobCks, spqrBob1 := hspqrBob1,
      ek2Pk := hpre2.ekPk, ct2 := hpre2.ct, rk2 := hpre2.rk, ck2 := hpre2.ck, pqr2 := hpre2.pqr,
      dhs2 := hpre2.dhs, stA2Rk := hpre2.stRk, stA2Cks := hpre2.stCks, sid2 := hpre2.sid,
      stA2'Cks := hpre2.st'Cks, spqrSt0_s2 := hpre2.spqrSt0, salt5_s2 := hpre2.salt1,
      pt5 := hpre2.pt, spqrSt1_s2 := hpre2.spqrSt1, encOut5 := hencOut5,
      c81Ck := hc81Ck, c81'Ck := hc81'Ck, seed81 := hseed81 }

end CoversProofs

theorem spqrRecv_init_b2a_snd {authKey msg : DY.Bytes} {idx : UInt32} {st' own : DY.Bytes}
    (hidx : idx ≠ 0)
    (h : DY.Spqr.spqrRecv (DY.Spqr.spqrInit authKey spqrB2A) msg idx = some (st', own)) :
    own = DY.Spqr.spqrChainKey authKey spqrA2B (DY.Spqr.encodeSpqrIndexTerm idx) := by
  have hb :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrRecv_spqrInit_spqrB2A_eq_bridge h
  simpa [hidx] using hb

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals
