/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscVals
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Shared Session-1 CPS Evaluation Prefix for `RealBsc40` and `RealBsc81` (`RealBscPrefix.lean`)

Factors out the shared 40-step forced `Val` + `singleRecvTrStateCands` Session-1 prefix and its
soundness proof (`withS1Prefix_eq`) shared across `RealBsc40`, `RealBsc81`, and
`Binary.WeakState.NodesCert`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberPk compKyberSs1)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals

/-- Forced Session-1 `Val` values and `TRState` proxy-root candidates parameterized by `innerWire1`. -/
structure S1Cps where
  spkBPk : Val
  pqpk : Val
  serIkA : Val
  serIkB : Val
  sec4 : List Val
  ek1Pk : Val
  ct1 : Val
  rk1 : Val
  ck1 : Val
  pqr1 : Val
  dhs1Pk : Val
  dhS1 : Val
  stA1Rk : Val
  stA1Cks : Val
  sid1 : Val
  stA1''Cks : Val
  seed1 : Val
  seed2 : Val
  salt1_s1 : Val
  wire1 : Val
  encOut1 : Val
  salt2_s1 : Val
  pqMsg2_s1 : Val
  mk2_ck : Val
  mk2_mk : Val
  mk2_iv : Val
  wire2 : Val
  mac2 : Val
  encOut2 : Val
  stC1 : List CandEntry
  stC2 : List CandEntry
  stC3 : List CandEntry

@[expose] def s1CpsVal (innerWire1 : HwBytes) : S1Cps where
  spkBPk := vSpkBPk
  pqpk := vPqpk
  serIkA := vSerIkA
  serIkB := vSerIkB
  sec4 := vSecrets4
  ek1Pk := vEk1Pk
  ct1 := vCt1
  rk1 := vRk1
  ck1 := vCk1
  pqr1 := vPqr1
  dhs1Pk := vDhs1Pk
  dhS1 := vDhS1
  stA1Rk := vStA1Rk
  stA1Cks := vStA1Cks
  sid1 := vSid1
  stA1''Cks := vStA1''Cks
  seed1 := vSeed1
  seed2 := vSeed2
  salt1_s1 := vSalt1_s1
  wire1 := vWire1 innerWire1
  encOut1 := vEncOut1 innerWire1
  salt2_s1 := vSalt2_s1
  pqMsg2_s1 := vPqMsg2_s1
  mk2_ck := vMk2.1
  mk2_mk := vMk2.2.1
  mk2_iv := vMk2.2.2
  wire2 := vWire2
  mac2 := vMac2
  encOut2 := vEncOut2
  stC1 := singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1Cks vSid1 1
    vSpqrSt0_s1 vSpkBPk vCk1 1
  stC2 := singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1'Cks vSid1 1
    vSpqrSt1_s1 vSpkBPk vCk1 1
  stC3 := singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1''Cks vSid1 1
    vSpqrSt2_s1 vSpkBPk vCk1 1

@[expose] def withS1Prefix (innerWire1 : HwBytes) (k : S1Cps → Bool) : Bool :=
  let ikA := vIkA
  let ikB := vIkB
  let spkB := vSpkB
  let pqsk := vPqsk
  withVal (vDhPkKnown 5 ikA ikAPkCert) fun ikAPk =>
  withVal (vDhPkKnown 6 ikB ikBPkCert) fun ikBPk =>
  withVal (vDhPkKnown 7 spkB spkBPkCert) fun spkBPk =>
  withVal (vKemPk pqsk compKyberPk) fun pqpk =>
  withVal (vSerializedIk ikAPk) fun serIkA =>
  withVal (vSerializedIk ikBPk) fun serIkB =>
  withSecrets4 ikA ikB spkB pqsk fun sec4 =>
  let ek1Sk := vEk1Sk
  withVal (vDhPkKnown 11 ek1Sk ek1PkCert) fun ek1Pk =>
  let ent1 := vEnt1
  withVal (vKemEncapFstKnown 13 pqpk ent1 compKyberCt1) fun ct1 =>
  withHandshakeKeysKnown 14 ikA ikB spkB pqpk ek1Sk ent1
    ikAPkCert ikBPkCert spkBPkCert ek1PkCert dh1Cert dh2_s1Cert dh3_s1Cert compKyberSs1 hk1Cert
    5 6 7 11 8 fun rk1 ck1 pqr1 =>
  let dhs1 := vDhs1
  withVal (vDhPkKnown 22 dhs1 dhs1PkCert) fun dhs1Pk =>
  withVal (vAgreeDhPkKnown 23 22 7 dhs1 spkB dhs1PkCert spkBPkCert dhS1Cert) fun dhS1 =>
  withKdfRk 24 rk1 dhS1 chain1Cert fun stA1Rk stA1Cks =>
  withVal (vConcat dhs1Pk rk1) fun sid1 =>
  withKdfCk 27 28 stA1Cks step1Cert fun stA1'Cks seed1 =>
  withKdfCk 29 30 stA1'Cks step2Cert fun stA1''Cks seed2 =>
  withVal (vSpqrInitKnown pqr1 vSpqrA2B st0Cert_s1) fun spqrSt0_s1 =>
  withVal (vSpqrChainKeyKnown pqr1 vSpqrA2B vSpqrIdx1 ck1Cert_s1) fun salt1_s1 =>
  let pt1 := vPt1
  let coins1 := vCoins1
  withVal (vSpqrSendStateKnown spqrSt0_s1 coins1 st1Cert_s1) fun spqrSt1_s1 =>
  withVal (vSpqrSendMsgKnown spqrSt0_s1 coins1 pqMsg1Cert_s1) fun pqMsg1_s1 =>
  withTrMsgKeys 33 salt1_s1 seed1 mk1Cert fun mk1_ck mk1_mk mk1_iv =>
  withVal (vSymEncKnown 37 mk1_ck mk1_iv pt1 sym1Cert) fun sym1 =>
  withVal (vTrWireKnown dhs1Pk sym1 pqMsg1_s1 innerWire1) fun wire1 =>
  withComputeMac 38 39 mk1_mk serIkA serIkB wire1 mac1HmacCert fun mac1 =>
  withVal (vConcat wire1 mac1) fun encOut1 =>
  let pt2 := vPt2
  withVal (st2Cert_s1, spqrSt1_s1.2 ++ coins2ExtraCands 41) fun spqrSt2_s1 =>
  withVal (spqrKeyBytes salt2RawCert_s1, spqrSt1_s1.2 ++ coins2ExtraCands 41) fun salt2_s1 =>
  withVal (pqMsg2Cert_s1, spqrSt1_s1.2 ++ coins2ExtraCands 41) fun pqMsg2_s1 =>
  withTrMsgKeys 42 salt2_s1 seed2 mk2Cert fun mk2_ck mk2_mk mk2_iv =>
  withVal (vSymEncKnown 46 mk2_ck mk2_iv pt2 sym2Cert) fun sym2 =>
  withVal (vTrWireKnown dhs1Pk sym2 pqMsg2_s1 innerWire40Fast) fun wire2 =>
  withComputeMac 47 48 mk2_mk serIkA serIkB wire2 mac2HmacCert fun mac2 =>
  withVal (vConcat wire2 mac2) fun encOut2 =>
  withSingleRecvTrStateCands true false serIkA serIkB stA1Rk dhs1 stA1Cks sid1 1
    spqrSt0_s1 spkBPk ck1 1 fun stC1 =>
  withSingleRecvTrStateCands true false serIkA serIkB stA1Rk dhs1 stA1'Cks sid1 1
    spqrSt1_s1 spkBPk ck1 1 fun stC2 =>
  withSingleRecvTrStateCands true false serIkA serIkB stA1Rk dhs1 stA1''Cks sid1 1
    spqrSt2_s1 spkBPk ck1 1 fun stC3 =>
    k ⟨spkBPk, pqpk, serIkA, serIkB, sec4, ek1Pk, ct1, rk1, ck1, pqr1, dhs1Pk, dhS1, stA1Rk,
       stA1Cks, sid1, stA1''Cks, seed1, seed2, salt1_s1, wire1, encOut1, salt2_s1, pqMsg2_s1,
       mk2_ck, mk2_mk, mk2_iv, wire2, mac2, encOut2, stC1, stC2, stC3⟩

section
attribute [local irreducible]
  Symbolic.BugInjection.hexBytes dedupCands dedupCandsAcc singleRecvTrStateCands

theorem withS1Prefix_eq (innerWire1 : HwBytes) (k : S1Cps → Bool) :
    withS1Prefix innerWire1 k = k (s1CpsVal innerWire1) := by
  unfold withS1Prefix s1CpsVal
  rw [step_withVal (v := vIkAPk) rfl]; dsimp only
  rw [step_withVal (v := vIkBPk) rfl]
  rw [step_withVal (v := vSpkBPk) rfl]
  rw [step_withVal (v := vPqpk) rfl]
  rw [step_withVal (v := vSerIkA) rfl]
  rw [step_withVal (v := vSerIkB) rfl]
  rw [withSecrets4_eq]
  rw [step_withVal (v := vEk1Pk) rfl]
  rw [step_withVal (v := vCt1) rfl]
  rw [step_withHandshakeKeysKnown (rk := vRk1) (ck := vCk1) (pqr := vPqr1) rfl]
  rw [step_withVal (v := vDhs1Pk) rfl]
  rw [step_withVal (v := vDhS1) rfl]
  rw [step_withKdfRk (b1 := vStA1Rk) (b2 := vStA1Cks) rfl]
  rw [step_withVal (v := vSid1) rfl]
  rw [step_withKdfCk (c1 := vStA1'Cks) (c2 := vSeed1) rfl]
  rw [step_withKdfCk (c1 := vStA1''Cks) (c2 := vSeed2) rfl]
  rw [step_withVal (v := vSpqrSt0_s1) rfl]
  rw [step_withVal (v := vSalt1_s1) rfl]
  rw [step_withVal (v := vSpqrSt1_s1) rfl]
  rw [step_withVal (v := vPqMsg1_s1) rfl]
  rw [step_withTrMsgKeys (ck := vMk1.1) (mk := vMk1.2.1) (iv := vMk1.2.2) rfl]
  rw [step_withVal (v := vSym1) rfl]
  rw [step_withVal (v := vWire1 innerWire1) rfl]
  rw [step_withComputeMac (m := vMac1 innerWire1) rfl]
  rw [step_withVal (v := vEncOut1 innerWire1) rfl]
  rw [step_withVal (v := vSpqrSt2_s1) rfl]
  rw [step_withVal (v := vSalt2_s1) rfl]
  rw [step_withVal (v := vPqMsg2_s1) rfl]
  rw [step_withTrMsgKeys (ck := vMk2.1) (mk := vMk2.2.1) (iv := vMk2.2.2) rfl]
  rw [step_withVal (v := vSym2) rfl]
  rw [step_withVal (v := vWire2) rfl]
  rw [step_withComputeMac (m := vMac2) rfl]
  rw [step_withVal (v := vEncOut2) rfl]
  rw [withSingleRecvTrStateCands_eq]
  rw [withSingleRecvTrStateCands_eq]
  rw [withSingleRecvTrStateCands_eq]

theorem forall2_append {α β : Type} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

end

section SharedCoverage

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

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal.PQXDH (AliceHandshakeOut serializedIk)
open DY.Libsignal.TripleRatchet
  (RecvChain TRState chainKeyAt computeMac consumeMessageKey createChain kdfCk kdfRk maxForwardJumps
   skippedSeeds spqrA2B trMsgKeys u32Max)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics PreKeyFields ProtocolSetup bobChain bobKeys bobTerms gamma gamma'
   randTerm setupPublic setupSecret)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (ListCovers)
open Symbolic.BugInjection.Proofs.Common443.Census443Defs (encSt)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair trStateProxyRoots)

@[expose] def bobTermsFlatMap (salts : List DY.Bytes) (stPrev : TRState) (tr : ExecTrace)
    (cl : Nat) (seed : DY.Bytes) : List DY.Bytes :=
  let wire := rawEncWire tr stPrev cl
  let mkEnc := trMsgKeys
    (DY.Spqr.spqrSend stPrev.spqr (randTerm (tr.length + 1) cl)).2.1 (kdfCk stPrev.cks).2
  salts.flatMap fun salt =>
    [(trMsgKeys salt seed).cipherKey, (trMsgKeys salt seed).macKey, (trMsgKeys salt seed).iv,
     computeMac (trMsgKeys salt seed).macKey stPrev.myIk stPrev.peerIk wire] ++
    (DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv
      (DY.SymEnc.symEnc mkEnc.cipherKey mkEnc.iv (randTerm tr.length 32))).toList

private theorem bobTerms_rawEncOut_core {r : ProtocolSetup} {salts : List DY.Bytes}
    {p : PreKeyFields} {o : AliceHandshakeOut} {stPrev : TRState} {tr : ExecTrace} {cl : Nat}
    {cCk seed c'Ck : DY.Bytes} {skipped : List DY.Bytes}
    (hNe : r.alice ≠ r.bob)
    (hbkeys : bobKeys r p ⟨o.ek, o.ct, rawEncOut tr stPrev cl⟩ = some o.keys)
    (hcc : (createChain o.keys.rk (DY.DiffieHellman.dhPk stPrev.dhs) (setupSecret r 2)).2 = cCk)
    (hcons : consumeMessageKey
      { ratchetKey := DY.DiffieHellman.dhPk stPrev.dhs, chainKey := cCk, index := 0, rIdx := 2 }
      stPrev.ns = some (seed, RecvChain.mk (DY.DiffieHellman.dhPk stPrev.dhs) c'Ck (stPrev.ns + 1) 2))
    (hskip : skippedSeeds
      ({ ratchetKey := DY.DiffieHellman.dhPk stPrev.dhs, chainKey := cCk, index := 0, rIdx := 2 } :
        RecvChain) stPrev.ns = skipped)
    (hmy : stPrev.myIk = serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
    (hpeer : stPrev.peerIk = serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) :
    bobTerms r salts p ⟨o.ek, o.ct, rawEncOut tr stPrev cl⟩ =
      [o.keys.rk, o.keys.ck, o.keys.pqr, cCk] ++
      ([c'Ck] ++ skipped ++ bobTermsFlatMap salts stPrev tr cl seed) := by
  unfold bobTerms bobTermsFlatMap; rw [hbkeys]; dsimp only [rawEncOut, rawEncWire, rawEncMac]
  rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.parse_honest]; dsimp only [bobChain]
  change [o.keys.rk, o.keys.ck, o.keys.pqr,
    (createChain o.keys.rk (DY.DiffieHellman.dhPk stPrev.dhs) (setupSecret r 2)).2] ++
    (match consumeMessageKey
        { ratchetKey := DY.DiffieHellman.dhPk stPrev.dhs,
          chainKey := (createChain o.keys.rk (DY.DiffieHellman.dhPk stPrev.dhs)
            (setupSecret r 2)).2,
          index := 0, rIdx := 2 } stPrev.ns with
     | none => []
     | some (seed', c') =>
       [c'.chainKey] ++
       skippedSeeds
         { ratchetKey := DY.DiffieHellman.dhPk stPrev.dhs,
           chainKey := (createChain o.keys.rk (DY.DiffieHellman.dhPk stPrev.dhs)
             (setupSecret r 2)).2,
           index := 0, rIdx := 2 } stPrev.ns ++
       salts.flatMap fun salt =>
         [(trMsgKeys salt seed').cipherKey, (trMsgKeys salt seed').macKey,
          (trMsgKeys salt seed').iv,
          computeMac (trMsgKeys salt seed').macKey (serializedIk (setupPublic r 0))
            (serializedIk (setupPublic r 2)) (rawEncWire tr stPrev cl)] ++
         (DY.SymEnc.symDec (trMsgKeys salt seed').cipherKey (trMsgKeys salt seed').iv
           (DY.SymEnc.symEnc _ _ (randTerm tr.length 32))).toList) = _
  rw [hcc, hcons, hskip, hmy, hpeer,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.setupPublic_0_bridge r hNe,
      Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupPublic_2 hNe]
  rfl

theorem bobTerms_rawEncOut_ns0_eq {r : ProtocolSetup} {salts : List DY.Bytes}
    {p : PreKeyFields} {o : AliceHandshakeOut} {stPrev : TRState} {tr : ExecTrace} {cl : Nat}
    {cCk : DY.Bytes} (hNe : r.alice ≠ r.bob)
    (hbkeys : bobKeys r p ⟨o.ek, o.ct, rawEncOut tr stPrev cl⟩ = some o.keys)
    (hcc : (createChain o.keys.rk (DY.DiffieHellman.dhPk stPrev.dhs) (setupSecret r 2)).2 = cCk)
    (hns : stPrev.ns = 0)
    (hmy : stPrev.myIk = serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
    (hpeer : stPrev.peerIk = serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) :
    bobTerms r salts p ⟨o.ek, o.ct, rawEncOut tr stPrev cl⟩ =
      [o.keys.rk, o.keys.ck, o.keys.pqr, cCk] ++
      ([(kdfCk cCk).1] ++ bobTermsFlatMap salts stPrev tr cl (kdfCk cCk).2) := by
  have hcons : consumeMessageKey
      { ratchetKey := DY.DiffieHellman.dhPk stPrev.dhs, chainKey := cCk, index := 0, rIdx := 2 }
      stPrev.ns = some ((kdfCk cCk).2,
        RecvChain.mk (DY.DiffieHellman.dhPk stPrev.dhs) (kdfCk cCk).1 (stPrev.ns + 1) 2) := by
    rw [hns]; unfold consumeMessageKey
    simp only [show ¬ ((0 : UInt32) < 0) by decide,
      show ¬ ((0 : UInt32).toNat - (0 : UInt32).toNat > maxForwardJumps) by decide,
      show ¬ ((0 : UInt32) = u32Max) by decide, ↓reduceIte]; rfl
  have h := bobTerms_rawEncOut_core (salts := salts) (skipped := []) hNe hbkeys hcc hcons
    (by rw [hns]; rfl) hmy hpeer
  simp only [List.append_nil] at h
  exact h

theorem bobTerms_rawEncOut_ns1_eq {r : ProtocolSetup} {salts : List DY.Bytes}
    {p : PreKeyFields} {o : AliceHandshakeOut} {stPrev : TRState} {tr : ExecTrace} {cl : Nat}
    {cCk : DY.Bytes} (hNe : r.alice ≠ r.bob)
    (hbkeys : bobKeys r p ⟨o.ek, o.ct, rawEncOut tr stPrev cl⟩ = some o.keys)
    (hcc : (createChain o.keys.rk (DY.DiffieHellman.dhPk stPrev.dhs) (setupSecret r 2)).2 = cCk)
    (hns : stPrev.ns = 1)
    (hmy : stPrev.myIk = serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
    (hpeer : stPrev.peerIk = serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) :
    bobTerms r salts p ⟨o.ek, o.ct, rawEncOut tr stPrev cl⟩ =
      [o.keys.rk, o.keys.ck, o.keys.pqr, cCk] ++
      ([(kdfCk (kdfCk cCk).1).1] ++ [(kdfCk cCk).2] ++
       bobTermsFlatMap salts stPrev tr cl (kdfCk (kdfCk cCk).1).2) := by
  have hcons : consumeMessageKey
      { ratchetKey := DY.DiffieHellman.dhPk stPrev.dhs, chainKey := cCk, index := 0, rIdx := 2 }
      stPrev.ns = some ((kdfCk (kdfCk cCk).1).2,
        RecvChain.mk (DY.DiffieHellman.dhPk stPrev.dhs) (kdfCk (kdfCk cCk).1).1 (stPrev.ns + 1) 2) := by
    rw [hns]; unfold consumeMessageKey
    simp only [show ¬ ((1 : UInt32) < 0) by decide,
      show ¬ ((1 : UInt32).toNat - (0 : UInt32).toNat > maxForwardJumps) by decide,
      show ¬ ((1 : UInt32) = u32Max) by decide, ↓reduceIte]; rfl
  exact bobTerms_rawEncOut_core hNe hbkeys hcc hcons (by rw [hns]; rfl) hmy hpeer

abbrev SingleRecvCovers (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (anchorBs : HwBytes) (cands : List CandEntry)
    (ls : DY.PersistentLocalState.LocalState TRState) : Prop :=
  ((gamma i S g (stateAnchorPair ls).1 ++ gamma i S g (stateAnchorPair ls).2) ∈
    singleRecvAnchorSfxs 1 anchorBs) ∧
  ListCovers pts shapeFn cands ((trStateProxyRoots ls).flatMap fun t => (gamma' i S g t).memo)

theorem s1AliceStates_covers {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {tr₁ tr₂ tr₃ : ExecTrace} {cl₁ cl₂ : Nat} {wire1Bs : HwBytes}
    (hs1 : S1Covers i S g pts shapeFn tr₁ tr₂ tr₃ cl₁ cl₂ wire1Bs) :
    SingleRecvCovers i S g pts shapeFn vCk1.1
      (singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1Cks vSid1 1
        vSpqrSt0_s1 vSpkBPk vCk1 1) ⟨"alice", rawSt0 tr₁⟩ ∧
    SingleRecvCovers i S g pts shapeFn vCk1.1
      (singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1'Cks vSid1 1
        vSpqrSt1_s1 vSpkBPk vCk1 1) ⟨"alice", encSt tr₂ (rawSt0 tr₁) cl₁⟩ ∧
    SingleRecvCovers i S g pts shapeFn vCk1.1
      (singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1''Cks vSid1 1
        vSpqrSt2_s1 vSpkBPk vCk1 1) ⟨"alice", encSt tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂⟩ :=
  ⟨covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", rawSt0 tr₁⟩)
     (partIsAlice := true) (peerIsAlice := false) rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl)
     hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1Cks hs1.sid1 hs1.spqrSt0 hs1.spkBPk hs1.ck1,
   covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", encSt tr₂ (rawSt0 tr₁) cl₁⟩)
     (partIsAlice := true) (peerIsAlice := false) rfl rfl rfl (.inr (.inl rfl)) (.inl rfl) (.inl rfl)
     hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1'Cks hs1.sid1 hs1.spqrSt1 hs1.spkBPk hs1.ck1,
   covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", encSt tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂⟩)
     (partIsAlice := true) (peerIsAlice := false) rfl rfl rfl (.inr (.inr rfl)) (.inl rfl) (.inl rfl)
     hs1.serIkA hs1.serIkB hs1.stA1Rk hs1.dhs1 hs1.stA1''Cks hs1.sid1 hs1.spqrSt2 hs1.spkBPk hs1.ck1⟩

theorem s2AliceStates_covers {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat} {spqr₂' : DY.Bytes}
    (hs1 : S1Covers i S g pts shapeFn tr₁ tr₂ tr₃ cl₁ cl₂ innerWire81Fast)
    (hs2 : S2Covers i S g pts shapeFn tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ spqr₂') :
    SingleRecvCovers i S g pts shapeFn vCk2.1
      (singleRecvTrStateCands true false vSerIkA vSerIkB vStA2Rk vDhs2 vStA2Cks vSid2 1
        vSpqrSt0_s2 vSpkBPk vCk2 1) ⟨"alice", rawSt0 tr₄⟩ ∧
    SingleRecvCovers i S g pts shapeFn vCk2.1
      (singleRecvTrStateCands true false vSerIkA vSerIkB vStA2Rk vDhs2 vStA2'Cks vSid2 1
        vSpqrSt1_s2 vSpkBPk vCk2 1) ⟨"alice", encSt tr₅ (rawSt0 tr₄) cl₅⟩ :=
  ⟨covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", rawSt0 tr₄⟩)
     (partIsAlice := true) (peerIsAlice := false) rfl rfl rfl (.inl rfl) (.inl rfl) (.inl rfl)
     hs1.serIkA hs1.serIkB hs2.stA2Rk hs2.dhs2 hs2.stA2Cks hs2.sid2 hs2.spqrSt0_s2 hs1.spkBPk hs2.ck2,
   covers_singleRecvTrStateProxyRoots (ls := ⟨"alice", encSt tr₅ (rawSt0 tr₄) cl₅⟩)
     (partIsAlice := true) (peerIsAlice := false) rfl rfl rfl (.inr (.inl rfl)) (.inl rfl) (.inl rfl)
     hs1.serIkA hs1.serIkB hs2.stA2Rk hs2.dhs2 hs2.stA2'Cks hs2.sid2 hs2.spqrSt1_s2 hs1.spkBPk hs2.ck2⟩

@[expose] noncomputable def newTerms81Of (tr₁ tr₂ tr₃ tr₄ : ExecTrace) (cl₁ cl₂ : Nat) :
    List DY.Bytes :=
  let o₁ := rawOut tr₁; let stA₁ := rawSt0 tr₁; let o₂ := rawOut tr₄
  let wire₁ := rawEncWire tr₂ stA₁ cl₁
  let c81Ck := (kdfRk o₂.keys.rk (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA₁.dhs)).2
  let seed₈₁ := (kdfCk c81Ck).2
  let mk4 := fun s => let mk := trMsgKeys s seed₈₁
    [mk.cipherKey, mk.macKey, mk.iv, computeMac mk.macKey stA₁.myIk stA₁.peerIk wire₁]
  [o₂.ek, o₂.ct, rawEncOut tr₂ stA₁ cl₁] ++
  ([o₂.keys.rk, o₂.keys.ck, o₂.keys.pqr, c81Ck, (kdfCk c81Ck).1, randTerm tr₂.length 32] ++
   mk4 DY.Spqr.zeroKey ++
   mk4 (DY.Spqr.spqrChainKey o₁.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)) ++
   mk4 (DY.Spqr.spqrSend (encSt tr₂ stA₁ cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1 ++
   mk4 (DY.Spqr.spqrChainKey o₂.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)))

theorem covers_newVals81 {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat}
    {spqr₂' : DY.Bytes} (hReal : RealPrimsMatch i)
    (hs1 : S1Covers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₁ tr₂ tr₃ cl₁ cl₂ innerWire81Fast)
    (hs2 : S2Covers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ spqr₂') :
    ListCovers pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      (dedupCands (([vEk2Pk, vCt2, vEncOut1 innerWire81Fast] ++ vBobTerms81).flatMap Prod.snd))
      ((newTerms81Of tr₁ tr₂ tr₃ tr₄ cl₁ cl₂).flatMap fun t => (gamma' i S g t).memo) := by
  have hw1_fst : (vWire1 innerWire81Fast).1 = innerWire37Cert :=
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq _ _).trans
      innerWire81Fast_eq_cert
  have htZ := covers_vTrialFour (baseTag := 101) hReal hs1.zeroKey hs2.seed81 hs1.serIkA hs1.serIkB
    hs1.wire1 rfl vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trZ81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have htS1 := covers_vTrialFour (baseTag := 107) hReal hs1.salt1 hs2.seed81 hs1.serIkA hs1.serIkB
    hs1.wire1 vSalt1_s1_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS1_81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have htS2 := covers_vTrialFour (baseTag := 113) hReal hs1.salt2 hs2.seed81 hs1.serIkA hs1.serIkB
    hs1.wire1 vSalt2_s1_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS2_81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have htS5 := covers_vTrialFour (baseTag := 119) hReal hs2.salt5_s2 hs2.seed81 hs1.serIkA hs1.serIkB
    hs1.wire1 vSalt5_s2_fst vSeed81_fst vSerIkA_fst vSerIkB_fst hw1_fst trS5_81Cert_ok
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact valCovers_list (forall2_append (.cons hs2.ek2Pk (.cons hs2.ct2 (.cons hs1.encOut1 .nil)))
    (forall2_append (forall2_append (forall2_append (forall2_append
      (.cons hs2.rk2 (.cons hs2.ck2 (.cons hs2.pqr2
        (.cons hs2.c81Ck (.cons hs2.c81'Ck (.cons hs1.pt1 .nil))))))
      htZ) htS1) htS2) htS5))

theorem listCovers_proxy_of_sts {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {baseVals : List Val} {baseTerms : List DY.Bytes}
    {stCands : List (List CandEntry)} {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {proxyCs : List CandEntry}
    (hbase : List.Forall₂ (ValCovers i S g pts shapeFn) baseVals baseTerms)
    (hsts : List.Forall₂ (fun cs ls =>
      ListCovers pts shapeFn cs ((trStateProxyRoots ls).flatMap fun t => (gamma' i S g t).memo))
      stCands sts)
    (hsubB : ∀ c ∈ baseVals.flatMap Prod.snd, c ∈ proxyCs)
    (hsubS : ∀ cs ∈ stCands, ∀ c ∈ cs, c ∈ proxyCs) :
    ListCovers pts shapeFn proxyCs
      ((baseTerms ++ sts.flatMap trStateProxyRoots).flatMap fun t => (gamma' i S g t).memo) := by
  have hbc := valCovers_list hbase
  intro x hx; rw [List.flatMap_append, List.mem_append] at hx
  rcases hx with hxb | hxs
  · obtain ⟨c, hc, hcov⟩ := hbc x hxb
    exact ⟨c, hsubB c (mem_dedupCands_sub hc), hcov⟩
  · simp only [List.mem_flatMap] at hxs
    obtain ⟨t, ⟨ls, hls, ht⟩, hxt⟩ := hxs
    have hx_ls : x ∈ (trStateProxyRoots ls).flatMap fun t => (gamma' i S g t).memo :=
      List.mem_flatMap.mpr ⟨t, ht, hxt⟩
    induction hsts with
    | nil => nomatch hls
    | @cons cs0 ls0 css lss h0 _ ih =>
      rcases List.mem_cons.mp hls with rfl | hls'
      · obtain ⟨c, hc, hcov⟩ := h0 x hx_ls
        exact ⟨c, hsubS cs0 List.mem_cons_self c hc, hcov⟩
      · exact ih (fun cs hcs => hsubS cs (List.mem_cons_of_mem _ hcs)) hls'

end SharedCoverage

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix
