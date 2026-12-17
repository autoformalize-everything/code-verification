/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscPrefix

/-!
# Real-Primitive & Real-SPQR `¬ BobStartCollision` at Split 81 (`Call 6`)
-/

public section
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81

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
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (agree serializedIk)
open DY.Libsignal.TripleRatchet
  (RecvChain TRState chainKeyAt computeMac consumeMessageKey createChain kdfCk kdfRk maxForwardJumps
   parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trMsgKeys u32Max)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (BobStartCollision Compat Ghost Move OpaqueSymbolSemantics PreKeyFields ProtocolSetup bobChain
   bobKeys bobTerms gamma gamma' honestSalts parsePreKeyWire plaintextTerms prefixTerms randTerm
   runTraceMoves runVis setupPublic setupSecret spqrIdx spqrKeyBytes)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt2 compKyberE1 compKyberE2 compKyberPk compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.Census443Defs (encSt)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs (x81Idx1)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs (bobSt81)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
  (wireAt wireAt40_eq_fast wireAt40_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80 (sendAt80_eq_fast sendAt80_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp81 (Split81RealWitness)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair trStateProxyRoots)

@[expose] def newVals81 : List Val :=
  [vEk2Pk, vCt2, vEncOut1 innerWire81Fast] ++ vBobTerms81

@[expose] def baseVals81 : List Val :=
  [vEk1Pk, vCt1, vEncOut1 innerWire81Fast, vEncOut2, vEk2Pk, vCt2, vEncOut5,
   vPt1, vPt2, vPt5] ++ vSecrets4

@[expose] def newCs81 : List CandEntry :=
  dedupCands (newVals81.flatMap Prod.snd)

@[expose] def proxyCs81 : List CandEntry :=
  (baseVals81.flatMap Prod.snd) ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1Cks vSid1 1
    vSpqrSt0_s1 vSpkBPk vCk1 1 ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1'Cks vSid1 1
    vSpqrSt1_s1 vSpkBPk vCk1 1 ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1''Cks vSid1 1
    vSpqrSt2_s1 vSpkBPk vCk1 1 ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA2Rk vDhs2 vStA2Cks vSid2 1
    vSpqrSt0_s2 vSpkBPk vCk2 1 ++
  singleRecvTrStateCands true false vSerIkA vSerIkB vStA2Rk vDhs2 vStA2'Cks vSid2 1
    vSpqrSt1_s2 vSpkBPk vCk2 1 ++
  singleRecvTrStateCands false true vSerIkB vSerIkA vBobRk2 vDhsBob vBobCks vSid1 2
    vSpqrBob1_s1 vDhs1Pk vStA1''Cks 2

@[expose] def anchorSfxs81 : List HwBytes :=
  singleRecvAnchorSfxs 1 vCk1.1 ++
  singleRecvAnchorSfxs 1 vCk2.1 ++
  singleRecvAnchorSfxs 2 vStA1''Cks.1

@[expose] def withBsc81Cands (k : List CandEntry → List CandEntry → List HwBytes → Bool) : Bool :=
  withS1Prefix innerWire81Fast fun s =>
  let dhsBob := vDhsBob
  withVal (vAgreeDhPkKnown 64 63 22 dhsBob vDhs1 dhsBobPkCert dhs1PkCert dhBobCert) fun dhBob =>
  withKdfRk 65 s.stA1Rk dhBob chainBobCert fun bobRk2 bobCks =>
  withVal (vSpqrInitKnown s.pqr1 vSpqrB2A st0BobCert_s1) fun spqrBob0_s1 =>
  withVal (vSpqrRecvStateKnown spqrBob0_s1 s.pqMsg2_s1 stBCert_s1) fun spqrBob1_s1 =>
  let ek2Sk := vEk2Sk
  withVal (vDhPkKnown 69 ek2Sk ek2PkCert) fun ek2Pk =>
  let ent2 := vEnt2
  withVal (vKemEncapFstKnown 71 s.pqpk ent2 compKyberCt2) fun ct2 =>
  withHandshakeKeysKnown 72 vIkA vIkB vSpkB s.pqpk ek2Sk ent2
    ikAPkCert ikBPkCert spkBPkCert ek2PkCert dh1Cert dh2_s2Cert dh3_s2Cert compKyberSs2 hk2Cert
    5 6 7 69 8 fun rk2 ck2 pqr2 =>
  let dhs2 := vDhs2
  withVal (vDhPkKnown 80 dhs2 dhs2PkCert) fun dhs2Pk =>
  withVal (vAgreeDhPkKnown 81 80 7 dhs2 vSpkB dhs2PkCert spkBPkCert dhS2Cert) fun dhS2 =>
  withKdfRk 82 rk2 dhS2 chain2Cert fun stA2Rk stA2Cks =>
  withVal (vConcat dhs2Pk rk2) fun sid2 =>
  withKdfCk 85 86 stA2Cks step5Cert fun stA2'Cks seed5 =>
  withVal (vSpqrInitKnown pqr2 vSpqrA2B st0Cert_s2) fun spqrSt0_s2 =>
  withVal (vSpqrChainKeyKnown pqr2 vSpqrA2B vSpqrIdx1 ck1Cert_s2) fun salt5_s2 =>
  let pt5 := vPt5
  let coins5 := vCoins5
  withVal (vSpqrSendStateKnown spqrSt0_s2 coins5 st1Cert_s2) fun spqrSt1_s2 =>
  withVal (vSpqrSendMsgKnown spqrSt0_s2 coins5 pqMsg1Cert_s2) fun pqMsg1_s2 =>
  withTrMsgKeys 89 salt5_s2 seed5 mk5Cert fun mk5_ck mk5_mk mk5_iv =>
  withVal (vSymEncKnown 93 mk5_ck mk5_iv pt5 sym5Cert) fun sym5 =>
  withVal (vTrWireKnown dhs2Pk sym5 pqMsg1_s2 innerWire80Fast) fun wire5 =>
  withComputeMac 94 95 mk5_mk s.serIkA s.serIkB wire5 mac5HmacCert fun mac5 =>
  withVal (vConcat wire5 mac5) fun encOut5 =>
  withKdfRk 96 rk2 s.dhS1 chain81Cert fun _ c81Ck =>
  withKdfCk 99 100 c81Ck step81Cert fun c81'Ck seed81 =>
  withTrialFour 101 vZeroKey seed81 s.serIkA s.serIkB s.wire1 trZ81Cert fun trZ =>
  withTrialFour 107 s.salt1_s1 seed81 s.serIkA s.serIkB s.wire1 trS1_81Cert fun trS1 =>
  withTrialFour 113 s.salt2_s1 seed81 s.serIkA s.serIkB s.wire1 trS2_81Cert fun trS2 =>
  withTrialFour 119 salt5_s2 seed81 s.serIkA s.serIkB s.wire1 trS5_81Cert fun trS5 =>
  let bobTerms :=
    [rk2, ck2, pqr2, c81Ck, c81'Ck, vPt1] ++ trZ ++ trS1 ++ trS2 ++ trS5
  let newVals := [ek2Pk, ct2, s.encOut1] ++ bobTerms
  let baseVals :=
    [s.ek1Pk, s.ct1, s.encOut1, s.encOut2, ek2Pk, ct2, encOut5, vPt1, vPt2, pt5] ++ s.sec4
  withSingleRecvTrStateCands true false s.serIkA s.serIkB stA2Rk dhs2 stA2Cks sid2 1
    spqrSt0_s2 s.spkBPk ck2 1 fun stC4 =>
  withSingleRecvTrStateCands true false s.serIkA s.serIkB stA2Rk dhs2 stA2'Cks sid2 1
    spqrSt1_s2 s.spkBPk ck2 1 fun stC5 =>
  withSingleRecvTrStateCands false true s.serIkB s.serIkA bobRk2 dhsBob bobCks s.sid1 2
    spqrBob1_s1 s.dhs1Pk s.stA1''Cks 2 fun stC6 =>
  withDedupCands (newVals.flatMap Prod.snd) [] fun newCs =>
    k newCs
      ((baseVals.flatMap Prod.snd) ++ s.stC1 ++ s.stC2 ++ s.stC3 ++ stC4 ++ stC5 ++ stC6)
      (singleRecvAnchorSfxs 1 s.ck1.1 ++
       singleRecvAnchorSfxs 1 ck2.1 ++
       singleRecvAnchorSfxs 2 s.stA1''Cks.1)

private def bsc81FastBool : Bool :=
  withBsc81Cands noCandCollisionHsBool

private theorem bsc81FastBool_true : bsc81FastBool = true := by
  decide +kernel

section
attribute [local irreducible]
  Symbolic.BugInjection.hexBytes dedupCands dedupCandsAcc noCandCollisionHsBool
  singleRecvTrStateCands

theorem withBsc81Cands_eq (k : List CandEntry → List CandEntry → List HwBytes → Bool) :
    withBsc81Cands k = k newCs81 proxyCs81 anchorSfxs81 := by
  unfold withBsc81Cands newCs81 proxyCs81 anchorSfxs81 dedupCands
  rw [withS1Prefix_eq]; dsimp only [s1CpsVal]
  rw [step_withVal (v := vDhBob) rfl]
  rw [step_withKdfRk (b1 := vBobRk2) (b2 := vBobCks) rfl]
  rw [step_withVal (v := vSpqrBob0_s1) rfl]
  rw [step_withVal (v := vSpqrBob1_s1) rfl]
  rw [step_withVal (v := vEk2Pk) rfl]
  rw [step_withVal (v := vCt2) rfl]
  rw [step_withHandshakeKeysKnown (rk := vRk2) (ck := vCk2) (pqr := vPqr2) rfl]
  rw [step_withVal (v := vDhs2Pk) rfl]
  rw [step_withVal (v := vDhS2) rfl]
  rw [step_withKdfRk (b1 := vStA2Rk) (b2 := vStA2Cks) rfl]
  rw [step_withVal (v := vSid2) rfl]
  rw [step_withKdfCk (c1 := vStA2'Cks) (c2 := vSeed5) rfl]
  rw [step_withVal (v := vSpqrSt0_s2) rfl]
  rw [step_withVal (v := vSalt5_s2) rfl]
  rw [step_withVal (v := vSpqrSt1_s2) rfl]
  rw [step_withVal (v := vPqMsg1_s2) rfl]
  rw [step_withTrMsgKeys (ck := vMk5.1) (mk := vMk5.2.1) (iv := vMk5.2.2) rfl]
  rw [step_withVal (v := vSym5) rfl]
  rw [step_withVal (v := vWire5) rfl]
  rw [step_withComputeMac (m := vMac5) rfl]
  rw [step_withVal (v := vEncOut5) rfl]
  rw [step_withKdfRk (b1 := vChain81.1) (b2 := vC81Ck) rfl]
  rw [step_withKdfCk (c1 := vC81'Ck) (c2 := vSeed81) rfl]
  rw [withTrialFour_eq, withTrialFour_eq, withTrialFour_eq, withTrialFour_eq]
  rw [withSingleRecvTrStateCands_eq, withSingleRecvTrStateCands_eq, withSingleRecvTrStateCands_eq]
  rw [withDedupCands_eq]
  rfl

theorem noCandCollision_81_cert :
    noCandCollisionHsBool newCs81 proxyCs81 anchorSfxs81 = true :=
  (withBsc81Cands_eq noCandCollisionHsBool) ▸ bsc81FastBool_true

end

attribute [local irreducible]
  Symbolic.BugInjection.hexBytes dedupCands dedupCandsAcc singleRecvTrStateCands

private theorem census_encWire_eq : @Census443Defs.encWire = @CompPrefixInvEnc.encWire := rfl

theorem noBsc_x81_real {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms' : List Move}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat}
    {spqrMsgIdx₂ : UInt32} {spqr₂' : DY.Bytes} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hc : Compat i r S g)
    (hreach : (runTraceMoves r ms').Reachable DY.Libsignal.Composed.reachability)
    (hns_moves : ∀ m ∈ ms', m.isSetup = false)
    (hp : parsePreKeyWire (wireAt 81) = some p)
    (w : Split81RealWitness i r S g ms' tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
      spqrMsgIdx₂ spqr₂' p) :
    ¬ BobStartCollision i r S g ms' p (x81Idx1 r tr₁ tr₂ tr₄ cl₁) := by
  have hReal := hfit.1.2.2
  obtain ⟨halice, hbob, hopk, hNe, _⟩ := setup_secret_gamma_pins hfit hc
  obtain ⟨hp_none, hp_idx, hp_wire, _⟩ := wireAt81_fields hp
  refine CompExcuse.not_bobStartCollision_of_parts
    (not_kyberMismatchOn_x81_real hfit hc w.hent₂) ?_ ?_
  · -- Obligation 2: `¬ MemoCollisionOn`
    let o₁ := rawOut tr₁
    let stA₁ := rawSt0 tr₁
    let stA₁' := encSt tr₂ stA₁ cl₁
    let stA₁'' := encSt tr₃ stA₁' cl₂
    let o₂ := rawOut tr₄
    let stA₂ := rawSt0 tr₄
    let stA₂' := encSt tr₅ stA₂ cl₅
    let salt₁ := DY.Spqr.spqrChainKey o₁.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
    let salt₂ := (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.1
    let salt₅ := DY.Spqr.spqrChainKey o₂.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
    let wire₁ := rawEncWire tr₂ stA₁ cl₁
    let dh_s1 := agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA₁.dhs
    let c81Ck := (kdfRk o₂.keys.rk dh_s1).2
    let c81'Ck := (kdfCk c81Ck).1
    let seed₈₁ := (kdfCk c81Ck).2
    let mkZ := trMsgKeys DY.Spqr.zeroKey seed₈₁
    let mkS1 := trMsgKeys salt₁ seed₈₁
    let mkS2 := trMsgKeys salt₂ seed₈₁
    let mkS5 := trMsgKeys salt₅ seed₈₁
    let pts := plaintextTerms (runVis r ms') ++ ([] : List DY.Bytes)
    let shapeFn := bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
    have hwire₁ : gamma i S g wire₁ = innerWire81Fast := by
      have hw := w.hwire₁
      rw [← census_encWire_eq, ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
          iniAliceStartState_eq_rawSt0 hNe hbob, encWire_self_eq_raw] at hw
      exact hw.trans hp_wire
    obtain ⟨q₂, hq₂⟩ := wireAt40_parses
    have hwire₂ : gamma i S g (rawEncWire tr₃ stA₁' cl₂) = innerWire40Fast := by
      have hw := w.hwire₂ q₂ hq₂
      rw [← census_encWire_eq, ← WsIdx1Prefix40Enum.census_encSt_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
          iniAliceStartState_eq_rawSt0 hNe hbob, encWire_self_eq_raw] at hw
      have hq₂_fast : parsePreKeyWire TraceFacts.wire40Fast = some q₂ := by
        rwa [← wireAt40_eq_fast]
      unfold innerWire40Fast parseTake8; rw [hq₂_fast]; exact hw
    obtain ⟨q₅, hq₅⟩ := sendAt80_parses
    have hwire₅ : gamma i S g (rawEncWire tr₅ stA₂ cl₅) = innerWire80Fast := by
      have hw := w.hwire₅ q₅ hq₅
      rw [← census_encWire_eq, ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
          iniAliceStartState_eq_rawSt0 hNe hbob, encWire_self_eq_raw] at hw
      have hq₅_fast : parsePreKeyWire Wire80.wire80Fast = some q₅ := by
        rwa [← sendAt80_eq_fast]
      unfold innerWire80Fast parseTake8; rw [hq₅_fast]; exact hw
    have hpq₁_ne : gamma i S g
        (DY.Spqr.spqrSend stA₁.spqr (randTerm (tr₂.length + 1) cl₁)).2.2 ≠ [] := by
      have hpq := w.hpq₁_ne
      rwa [← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
           ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
           iniAliceStartState_eq_rawSt0 hNe hbob] at hpq
    have hpq₅_ne : gamma i S g
        (DY.Spqr.spqrSend stA₂.spqr (randTerm (tr₅.length + 1) cl₅)).2.2 ≠ [] := by
      have hpq := w.hpq₅_ne
      rwa [← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
           ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
           iniAliceStartState_eq_rawSt0 hNe hbob] at hpq
    have hbob_spqr_raw : (DY.Spqr.spqrRecv (DY.Spqr.spqrInit o₁.keys.pqr spqrB2A)
        (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.2 spqrMsgIdx₂).map Prod.fst =
        some spqr₂' := by
      have h := w.hbob_spqr
      rwa [← WsIdx1Prefix40Enum.census_encSt_eq,
           ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
           ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
           iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe] at h
    have hs1 := build_s1Covers (pts := pts)
      (tr_bob := tr_bob) (tr₄ := tr₄) (tr₅ := tr₅) (cl₅ := cl₅)
      hfit hSpqr hc
      (w.hek₁.trans rngAt1_eq_fast) w.hent₁ (w.hdhs₁.trans rngAt34_eq_fast)
      (w.hpt₁.trans ptAt35_eq_fast) (List.mem_append_left _ w.hpts_sub.1)
      (by simpa [rngAt36_eq_fast] using w.hcoins₁) hpq₁_ne hwire₁ innerWire81Fast_eq_cert
      (w.hpt₂.trans ptAt38_eq_fast) (List.mem_append_left _ w.hpts_sub.2.1)
      w.hcoins₂ hwire₂
    have hs2 := build_s2Covers (pts := pts) hfit hSpqr hc hs1
      (w.hbob_rng.trans bobRng41_eq_fast) hbob_spqr_raw
      (w.hek₂.trans rngAt44_eq_fast) w.hent₂ (w.hdhs₂.trans rngAt77_eq_fast)
      (w.hpt₅.trans ptAt78_eq_fast) (List.mem_append_left _ w.hpts_sub.2.2)
      (by simpa [rngAt79_eq_fast] using w.hcoins₅) hpq₅_ne hwire₅
    let stBob := bobSt81 r o₁ tr_bob (DY.DiffieHellman.dhPk stA₁.dhs) spqr₂' 1
    have hsub_new : [ (x81Idx1 r tr₁ tr₂ tr₄ cl₁).ek,
                      (x81Idx1 r tr₁ tr₂ tr₄ cl₁).ct,
                      (x81Idx1 r tr₁ tr₂ tr₄ cl₁).msg ] ++
        bobTerms r (honestSalts r ms') p (x81Idx1 r tr₁ tr₂ tr₄ cl₁) ⊆
        newTerms81Of tr₁ tr₂ tr₃ tr₄ cl₁ cl₂ := by
      have hx_eq : x81Idx1 r tr₁ tr₂ tr₄ cl₁ = ⟨o₂.ek, o₂.ct, rawEncOut tr₂ stA₁ cl₁⟩ := by
        unfold x81Idx1; dsimp only
        rw [iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe, encOut_self_eq_raw]
      have hbkeys : bobKeys r p ⟨o₂.ek, o₂.ct, rawEncOut tr₂ stA₁ cl₁⟩ = some o₂.keys := by
        have hk := bobKeys_iniAliceOut_eq (tr := tr₄) (msgTerm := rawEncOut tr₂ stA₁ cl₁) hNe hp_none
        rwa [iniAliceOut_eq_rawOut hNe] at hk
      have hcc : (createChain o₂.keys.rk (DY.DiffieHellman.dhPk stA₁.dhs) (setupSecret r 2)).2 =
          c81Ck := by
        rw [CompMemoInjGt.setupSecret_2 hNe,
            Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o₂.keys.rk stA₁.dhs
              (randTerm 10 32)]; rfl
      rw [hx_eq, bobTerms_rawEncOut_ns0_eq hNe hbkeys hcc rfl rfl rfl]
      intro u hu
      simp only [bobTermsFlatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at hu
      rcases hu with (rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) | (rfl | ⟨salt, hs_mem, hs_u⟩))
      all_goals try simp [newTerms81Of, o₂, stA₁, c81Ck, dh_s1]
      have hs_cases := w.hsalts salt hs_mem
      rw [← WsIdx1Prefix40Enum.census_encSt_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
          iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe,
          iniAliceOut_eq_rawOut hNe] at hs_cases
      rcases hs_u with h4 | hdec
      · rcases hs_cases with rfl | rfl | rfl | rfl
        · rcases h4 with rfl | rfl | rfl | rfl <;> simp [o₂, stA₁, c81Ck, dh_s1]
        · rcases h4 with rfl | rfl | rfl | rfl <;> simp [o₂, stA₁, c81Ck, dh_s1, DY.Spqr.spqrIdx]
        · rcases h4 with rfl | rfl | rfl | rfl <;> simp [o₂, stA₁, c81Ck, dh_s1]
        · rcases h4 with rfl | rfl | rfl | rfl <;> simp [o₂, stA₁, c81Ck, dh_s1, DY.Spqr.spqrIdx]
      · rw [List.mem_singleton.mp (symDec_symEnc_toList_sub _ _ _ _ _ hdec)]; simp
    have hstBob_cov :
        ((gamma i S g (stateAnchorPair ⟨"bob", stBob⟩).1 ++
          gamma i S g (stateAnchorPair ⟨"bob", stBob⟩).2) ∈
          singleRecvAnchorSfxs 2 vStA1''Cks.1) ∧
        Symbolic.BugInjection.Proofs.RealPrims.NoCollision.ListCovers pts shapeFn
          (singleRecvTrStateCands false true vSerIkB vSerIkA vBobRk2 vDhsBob vBobCks vSid1 2
            vSpqrBob1_s1 vDhs1Pk vStA1''Cks 2)
          ((trStateProxyRoots ⟨"bob", stBob⟩).flatMap fun t => (gamma' i S g t).memo) := by
      have hcc1 : createChain o₁.keys.rk (DY.DiffieHellman.dhPk stA₁.dhs) (setupSecret r 2) =
          (stA₁.rk, stA₁.cks) := by
        rw [CompMemoInjGt.setupSecret_2 hNe,
            Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o₁.keys.rk stA₁.dhs (randTerm 10 32)]
        rfl
      have hsid_bob : stBob.sid = stA₁.sid := by
        dsimp only [stBob, bobSt81]
        change DY.Concat.concat (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk stA₁.dhs))
          o₁.keys.rk = _
        rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq]; rfl
      refine covers_singleRecvTrStateProxyRoots (ls := ⟨"bob", stBob⟩)
        (cLast := { ratchetKey := DY.DiffieHellman.dhPk stA₁.dhs
                    chainKey := (kdfCk (kdfCk stA₁.cks).1).1, index := 2, rIdx := 2 })
        (partIsAlice := false) (peerIsAlice := true)
        rfl (by dsimp only [stBob, bobSt81]; exact halice)
        (by dsimp only [stBob, bobSt81]; rw [hcc1]; rfl)
        (.inl rfl) (.inl rfl) (.inr (.inr rfl))
        (by dsimp only [stBob, bobSt81]; rw [CompMemoInjGt.setupPublic_2 hNe]; exact hs1.serIkB)
        (by dsimp only [stBob, bobSt81]; rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.setupPublic_0_bridge r hNe]; exact hs1.serIkA)
        (by dsimp only [stBob, bobSt81]; rw [hcc1]; exact hs2.bobRk2)
        hs2.dhsBob (by dsimp only [stBob, bobSt81]; rw [hcc1]; exact hs2.bobCks)
        (by rw [hsid_bob]; exact hs1.sid1) hs2.spqrBob1 hs1.dhs1Pk hs1.stA1''Cks
    obtain ⟨hls1, hls2, hls3⟩ := s1AliceStates_covers hs1
    obtain ⟨hls4, hls5⟩ := s2AliceStates_covers hs1 hs2
    refine fun hmc => ?_
    refine not_memoCollisionOn_of_enum_candHsBool
      (baseTerms := [o₁.ek, o₁.ct, rawEncOut tr₂ stA₁ cl₁, rawEncOut tr₃ stA₁' cl₂,
                     o₂.ek, o₂.ct, rawEncOut tr₅ stA₂ cl₅,
                     randTerm tr₂.length 32, randTerm tr₃.length 32, randTerm tr₅.length 32] ++
                    setupSecrets4)
      (sts := [⟨"alice", stA₁⟩, ⟨"alice", stA₁'⟩, ⟨"alice", stA₁''⟩,
               ⟨"alice", stA₂⟩, ⟨"alice", stA₂'⟩, ⟨"bob", stBob⟩])
      (shapeFn := shapeFn) (newCs := newCs81) (proxyCs := proxyCs81) (anchorSfxs := anchorSfxs81)
      ?_ ?_ ?_ ?_ noCandCollision_81_cert
      (CompExcuse.memoCollisionOn_mono_new hsub_new hmc)
    · -- `henum`
      intro u hu
      rcases w.henum u hu with hA | hsec
      · unfold WsIdx1Prefix81Enum.Split81PrefixAtomGen WsIdx1Prefix81EnumDefs.serAlice
          WsIdx1Prefix81EnumDefs.serBob at hA
        dsimp only at hA
        simp only [← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
            ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
            iniAliceOut_eq_rawOut hNe, encOut_self_eq_raw, halice, hbob] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [o₁])
        · exact Or.inl (by simp [o₁])
        · exact Or.inl (by simp [stA₁, rawSt0])
        · exact Or.inl (by simp [stA₁, stA₁', rawSt0])
        · exact Or.inl (by simp [o₂])
        · exact Or.inl (by simp [o₂])
        · exact Or.inl (by simp [stA₂, rawSt0])
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨⟨"alice", stA₁⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₁'⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₁''⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₂⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₂'⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"bob", stBob⟩, by simp [stBob, o₁, stA₁], rfl⟩
      · exact Or.inl (List.mem_append_right _
          (storedSecrets_sub_setupSecrets4 hNe halice hbob hopk hns_moves hreach u hsec))
    · -- `hNew`
      exact covers_newVals81 hReal hs1 hs2
    · -- `hProxy`
      refine listCovers_proxy_of_sts
        (RealBscPrefix.forall2_append
          (.cons hs1.ek1Pk (.cons hs1.ct1 (.cons hs1.encOut1 (.cons hs1.encOut2
            (.cons hs2.ek2Pk (.cons hs2.ct2 (.cons hs2.encOut5
              (.cons hs1.pt1 (.cons hs1.pt2 (.cons hs2.pt5 .nil)))))))))) hs1.secrets4)
        (.cons hls1.2 (.cons hls2.2 (.cons hls3.2 (.cons hls4.2 (.cons hls5.2 (.cons hstBob_cov.2 .nil))))))
        (fun _ hc => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))))))
        (fun cs hcs _ hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
          rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_right _ hc))))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ hc)))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))
          · exact List.mem_append_left _ (List.mem_append_right _ hc)
          · exact List.mem_append_right _ hc)
    · -- `hAnchors`
      intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ hls1.1)
      · exact List.mem_append_left _ (List.mem_append_left _ hls2.1)
      · exact List.mem_append_left _ (List.mem_append_left _ hls3.1)
      · exact List.mem_append_left _ (List.mem_append_right _ hls4.1)
      · exact List.mem_append_left _ (List.mem_append_right _ hls5.1)
      · exact List.mem_append_right _ hstBob_cov.1
  · -- Obligation 3: `¬ BobOwnKeyMacGuess` (Call 5 already published `own` in `honestSalts`!)
    rintro ⟨keys, msg, seed, c', own, st', hkeys, _, _, _, hrecv, _, hne_all⟩
    let o₂ := rawOut tr₄
    let stA₂ := rawSt0 tr₄
    have hkeys0 : bobKeys r p (x81Idx1 r tr₁ tr₂ tr₄ cl₁) = some o₂.keys := by
      have hx_eq : x81Idx1 r tr₁ tr₂ tr₄ cl₁ =
          ⟨o₂.ek, o₂.ct, (x81Idx1 r tr₁ tr₂ tr₄ cl₁).msg⟩ := by
        unfold x81Idx1; dsimp only; rw [iniAliceOut_eq_rawOut hNe]
      rw [hx_eq]
      have hk := bobKeys_iniAliceOut_eq (r := r) (p := p) (tr := tr₄)
        (msgTerm := (x81Idx1 r tr₁ tr₂ tr₄ cl₁).msg) hNe hp_none
      rwa [iniAliceOut_eq_rawOut hNe] at hk
    have hkeys_eq : keys = o₂.keys := Option.some.inj (hkeys.symm.trans hkeys0)
    subst hkeys_eq
    have hspqrIdx_eq : spqrIdx p = 1 := hp_idx.trans spqrIdx81Fast_eq
    rw [hspqrIdx_eq] at hrecv
    have hown_eq := spqrRecv_init_b2a_snd (by decide) hrecv
    subst hown_eq
    obtain ⟨_, _, _, _, k₅, _, _, _, _, _, _, s₅, _, _, _, _, _, _, _, _, _, _, _, _,
      htr₅_take, hget₅, _, _, _, _, henc₅⟩ := w.links.2
    rw [iniAliceStartState_eq_rawSt0 hNe hbob] at henc₅
    have hown_mem :
        (DY.Spqr.spqrSend stA₂.spqr (randTerm (tr₅.length + 1) cl₅)).2.1 ∈ honestSalts r ms' :=
      WsIdx1Split40OwnSalt.spqrSend_mem_honestSalts_of_getElem? htr₅_take hget₅ henc₅
    change (DY.Spqr.spqrSend (DY.Spqr.spqrInit o₂.keys.pqr spqrA2B)
      (randTerm (tr₅.length + 1) cl₅)).2.1 ∈ honestSalts r ms' at hown_mem
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq] at hown_mem
    exact hne_all _ hown_mem rfl

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81
