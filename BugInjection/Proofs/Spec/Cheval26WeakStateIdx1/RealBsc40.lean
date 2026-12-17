/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscPrefix

/-!
# Real-Primitive & Real-SPQR `¬ BobStartCollision` at Split 40 (`Call 3`)
-/

public section
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc40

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
open DY (ExecTrace Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (serializedIk)
open DY.Libsignal.TripleRatchet
  (RecvChain TRState chainKeyAt computeMac consumeMessageKey createChain kdfCk maxForwardJumps
   parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trMsgKeys u32Max)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (BobStartCollision Compat Ghost Move OpaqueSymbolSemantics PreKeyFields ProtocolSetup bobChain
   bobKeys bobTerms gamma gamma' honestSalts ofByteArray parsePreKeyWire plaintextTerms prefixTerms
   randTerm runTraceMoves runVis setupPublic setupSecret spqrIdx spqrKeyBytes)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberE1 compKyberPk compKyberSs1)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics gamma_spqrChainKey_real)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry listCovers_append listCovers_mono noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.Census443Defs (encSt)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs (x40Idx1)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40 (sendAt37_eq_fast sendAt37_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts (wireAt)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40 (Split40RealWitness)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair trStateProxyRoots)

@[expose] def newVals40 : List Val :=
  [vEk1Pk, vCt1, vEncOut2] ++ vBobTerms40

@[expose] def baseVals40 : List Val :=
  [vEk1Pk, vCt1, vEncOut1 innerWire37Fast, vEncOut2, vPt1, vPt2] ++ vSecrets4

@[expose] def newCs40 : List CandEntry :=
  dedupCands (newVals40.flatMap Prod.snd)

@[expose] def proxyCs40 : List CandEntry :=
  dedupCands
    ((baseVals40.flatMap Prod.snd) ++
     singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1Cks vSid1 1
       vSpqrSt0_s1 vSpkBPk vCk1 1 ++
     singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1'Cks vSid1 1
       vSpqrSt1_s1 vSpkBPk vCk1 1 ++
     singleRecvTrStateCands true false vSerIkA vSerIkB vStA1Rk vDhs1 vStA1''Cks vSid1 1
       vSpqrSt2_s1 vSpkBPk vCk1 1)

@[expose] def anchorSfxs40 : List HwBytes :=
  singleRecvAnchorSfxs 1 vCk1.1

private def bsc40FastBool : Bool :=
  withS1Prefix innerWire37Fast fun s =>
  withTrialFour 50 vZeroKey s.seed2 s.serIkA s.serIkB s.wire2 trZ40Cert fun trZ =>
  withTrialFour 56 s.salt1_s1 s.seed2 s.serIkA s.serIkB s.wire2 trS1_40Cert fun trS1 =>
  let bobTerms :=
    [s.rk1, s.ck1, s.pqr1, s.stA1Cks, s.stA1''Cks, s.seed1, vPt2] ++ trZ ++ trS1 ++
    [s.mk2_ck, s.mk2_mk, s.mk2_iv, s.mac2]
  let newVals := [s.ek1Pk, s.ct1, s.encOut2] ++ bobTerms
  let baseVals := [s.ek1Pk, s.ct1, s.encOut1, s.encOut2, vPt1, vPt2] ++ s.sec4
  withDedupCands (newVals.flatMap Prod.snd) [] fun newCs =>
  withDedupCands ((baseVals.flatMap Prod.snd) ++ s.stC1 ++ s.stC2 ++ s.stC3) [] fun proxyCs =>
    noCandCollisionHsBool newCs proxyCs (singleRecvAnchorSfxs 1 s.ck1.1)

private theorem bsc40FastBool_true : bsc40FastBool = true := by
  decide +kernel

section
attribute [local irreducible]
  Symbolic.BugInjection.hexBytes dedupCands dedupCandsAcc noCandCollisionHsBool
  singleRecvTrStateCands

private theorem bsc40FastBool_eq :
    bsc40FastBool = noCandCollisionHsBool newCs40 proxyCs40 anchorSfxs40 := by
  unfold bsc40FastBool newCs40 proxyCs40 anchorSfxs40 dedupCands
  rw [withS1Prefix_eq]; dsimp only [s1CpsVal]
  rw [withTrialFour_eq, withTrialFour_eq, withDedupCands_eq, withDedupCands_eq]
  rfl

theorem noCandCollision_40_cert :
    noCandCollisionHsBool newCs40 proxyCs40 anchorSfxs40 = true :=
  bsc40FastBool_eq ▸ bsc40FastBool_true

end

attribute [local irreducible]
  Symbolic.BugInjection.hexBytes dedupCands dedupCandsAcc singleRecvTrStateCands

private theorem census_encWire_eq : @Census443Defs.encWire = @CompPrefixInvEnc.encWire := rfl

theorem noBsc_x40_real {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms' : List Move}
    {tr₁ tr₂ tr₃ : ExecTrace} {cl₁ cl₂ : Nat} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hc : Compat i r S g)
    (hreach : (runTraceMoves r ms').Reachable DY.Libsignal.Composed.reachability)
    (hns_moves : ∀ m ∈ ms', m.isSetup = false)
    (hp : parsePreKeyWire (wireAt 40) = some p)
    (w : Split40RealWitness i r S g ms' tr₁ tr₂ tr₃ cl₁ cl₂ p) :
    ¬ BobStartCollision i r S g ms' p (x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂) := by
  have hReal := hfit.1.2.2
  obtain ⟨halice, hbob, hopk, hNe, _⟩ := setup_secret_gamma_pins hfit hc
  obtain ⟨hp_none, hp_idx, hp_wire, _⟩ := wireAt40_fields hp
  let o₁ := rawOut tr₁
  let stA₁ := rawSt0 tr₁
  let stA₁' := encSt tr₂ stA₁ cl₁
  let stA₁'' := encSt tr₃ stA₁' cl₂
  let salt₁ := DY.Spqr.spqrChainKey o₁.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let salt₂ := (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.1
  let seed₁ := (kdfCk stA₁.cks).2
  let seed₂ := (kdfCk stA₁'.cks).2
  let wire₂ := rawEncWire tr₃ stA₁' cl₂
  let mkZ := trMsgKeys DY.Spqr.zeroKey seed₂
  let mkS1 := trMsgKeys salt₁ seed₂
  let mkS2 := trMsgKeys salt₂ seed₂
  let pts := plaintextTerms (runVis r ms') ++ ([] : List DY.Bytes)
  let shapeFn := bscShapeFn i S g tr₁ tr₂ tr₃ Trace.nil Trace.nil Trace.nil cl₁ cl₂ 0
  obtain ⟨q₁, hq₁⟩ := sendAt37_parses
  have hwire₁ : gamma i S g (rawEncWire tr₂ stA₁ cl₁) = innerWire37Fast := by
    have hw := w.hwire₁ q₁ hq₁
    rw [← census_encWire_eq, ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
        ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
        iniAliceStartState_eq_rawSt0 hNe hbob, encWire_self_eq_raw] at hw
    have hq₁_fast : parsePreKeyWire WsIdx1Decomp40.send37Fast = some q₁ := by
      rwa [← sendAt37_eq_fast]
    unfold innerWire37Fast parseTake8; rw [hq₁_fast]; exact hw
  have hwire₂ : gamma i S g wire₂ = innerWire40Fast := by
    have hw := w.hwire₂
    rw [← census_encWire_eq, ← WsIdx1Prefix40Enum.census_encSt_eq,
        ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
        ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
        iniAliceStartState_eq_rawSt0 hNe hbob, encWire_self_eq_raw] at hw
    exact hw.trans hp_wire
  have hpq₁_ne : gamma i S g
      (DY.Spqr.spqrSend stA₁.spqr (randTerm (tr₂.length + 1) cl₁)).2.2 ≠ [] := by
    have hpq := w.hpq₁_ne
    rwa [← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
         ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
         iniAliceStartState_eq_rawSt0 hNe hbob] at hpq
  have hs1 := build_s1Covers (pts := pts) (tr_bob := Trace.nil) (tr₄ := Trace.nil) (tr₅ := Trace.nil)
    (cl₅ := 0) hfit hSpqr hc
    (w.hek₁.trans rngAt1_eq_fast) w.hent₁ (w.hdhs₁.trans rngAt34_eq_fast)
    (w.hpt₁.trans ptAt35_eq_fast) (List.mem_append_left _ w.hpts_sub.1)
    (by simpa [rngAt36_eq_fast] using w.hcoins₁) hpq₁_ne hwire₁ innerWire37Fast_eq_cert
    (w.hpt₂.trans ptAt38_eq_fast) (List.mem_append_left _ w.hpts_sub.2)
    w.hcoins₂ hwire₂
  have hx_eq : x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂ = ⟨o₁.ek, o₁.ct, rawEncOut tr₃ stA₁' cl₂⟩ := by
    unfold x40Idx1; dsimp only
    rw [iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe, encOut_self_eq_raw]
  have hbkeys : bobKeys r p ⟨o₁.ek, o₁.ct, rawEncOut tr₃ stA₁' cl₂⟩ = some o₁.keys := by
    have hk := bobKeys_iniAliceOut_eq (tr := tr₁) (msgTerm := rawEncOut tr₃ stA₁' cl₂) hNe hp_none
    rwa [iniAliceOut_eq_rawOut hNe] at hk
  refine CompExcuse.not_bobStartCollision_of_parts
    (not_kyberMismatchOn_x40_real hfit hc w.hent₁) ?_ ?_
  · -- Obligation 2: `¬ MemoCollisionOn`
    let newTerms40 : List DY.Bytes :=
      [o₁.ek, o₁.ct, rawEncOut tr₃ stA₁' cl₂] ++
      ([o₁.keys.rk, o₁.keys.ck, o₁.keys.pqr, stA₁.cks, (kdfCk stA₁'.cks).1, seed₁,
        randTerm tr₃.length 32] ++
       [mkZ.cipherKey, mkZ.macKey, mkZ.iv, computeMac mkZ.macKey stA₁.myIk stA₁.peerIk wire₂] ++
       [mkS1.cipherKey, mkS1.macKey, mkS1.iv, computeMac mkS1.macKey stA₁.myIk stA₁.peerIk wire₂] ++
       [mkS2.cipherKey, mkS2.macKey, mkS2.iv, computeMac mkS2.macKey stA₁.myIk stA₁.peerIk wire₂])
    have hsub_new : [ (x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂).ek,
                      (x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂).ct,
                      (x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂).msg ] ++
        bobTerms r (honestSalts r ms') p (x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂) ⊆ newTerms40 := by
      rw [hx_eq]
      have hcc : (createChain o₁.keys.rk (DY.DiffieHellman.dhPk stA₁'.dhs) (setupSecret r 2)).2 =
          stA₁.cks := by
        rw [CompMemoInjGt.setupSecret_2 hNe,
            Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o₁.keys.rk stA₁'.dhs
              (randTerm 10 32)]; rfl
      rw [bobTerms_rawEncOut_ns1_eq hNe hbkeys hcc rfl rfl rfl]
      intro u hu
      simp only [bobTermsFlatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at hu
      rcases hu with (rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) | ((rfl | rfl) | ⟨salt, hs_mem, hs_u⟩))
      all_goals try simp [newTerms40, seed₁, stA₁', encSt]
      have hs_cases := w.hsalts salt hs_mem
      rw [← WsIdx1Prefix40Enum.census_encSt_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceStartState_eq,
          ← WsIdx1Prefix40Enum.census_iniAliceOut_eq,
          iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe] at hs_cases
      rcases hs_u with h4 | hdec
      · rcases hs_cases with rfl | rfl | rfl
        · rcases h4 with rfl | rfl | rfl | rfl <;> simp [mkZ, seed₂, stA₁', wire₂, encSt]
        · rcases h4 with rfl | rfl | rfl | rfl <;>
            simp [mkS1, salt₁, seed₂, o₁, stA₁', wire₂, encSt, DY.Spqr.spqrIdx]
        · rcases h4 with rfl | rfl | rfl | rfl <;> simp [mkS2, salt₂, seed₂, stA₁, stA₁', wire₂, encSt]
      · rw [List.mem_singleton.mp (symDec_symEnc_toList_sub _ _ _ _ _ hdec)]; simp
    obtain ⟨hls1, hls2, hls3⟩ := s1AliceStates_covers hs1
    refine fun hmc => ?_
    refine not_memoCollisionOn_of_enum_candHsBool
      (baseTerms := [o₁.ek, o₁.ct, rawEncOut tr₂ stA₁ cl₁, rawEncOut tr₃ stA₁' cl₂,
                     randTerm tr₂.length 32, randTerm tr₃.length 32] ++ setupSecrets4)
      (sts := [⟨"alice", stA₁⟩, ⟨"alice", stA₁'⟩, ⟨"alice", stA₁''⟩])
      (shapeFn := shapeFn) (newCs := newCs40) (proxyCs := proxyCs40) (anchorSfxs := anchorSfxs40)
      ?_ ?_ ?_ ?_ noCandCollision_40_cert
      (CompExcuse.memoCollisionOn_mono_new hsub_new hmc)
    · -- `henum`
      intro u hu
      rcases w.henum u hu with hA | hsec
      · unfold WsIdx1Prefix40EnumDefs.Split40PrefixAtom WsIdx1Prefix40EnumDefs.serAlice at hA
        dsimp only at hA
        rw [iniAliceStartState_eq_rawSt0 hNe hbob, iniAliceOut_eq_rawOut hNe,
            encOut_self_eq_raw, encOut_self_eq_raw, halice] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [o₁])
        · exact Or.inl (by simp [o₁])
        · exact Or.inl (by simp [stA₁])
        · exact Or.inl (by simp [stA₁, stA₁'])
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨⟨"alice", stA₁⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₁'⟩, by simp, rfl⟩
        · exact Or.inr ⟨⟨"alice", stA₁''⟩, by simp, rfl⟩
      · exact Or.inl (List.mem_append_right _
          (storedSecrets_sub_setupSecrets4 hNe halice hbob hopk hns_moves hreach u hsec))
    · -- `hNew`
      have htZ := covers_vTrialFour (baseTag := 50) hReal hs1.zeroKey hs1.seed2
        hs1.serIkA hs1.serIkB hs1.wire2
        rfl vSeed2_fst vSerIkA_fst vSerIkB_fst vWire2_fst trZ40Cert_ok
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      have htS1 := covers_vTrialFour (baseTag := 56) hReal hs1.salt1 hs1.seed2
        hs1.serIkA hs1.serIkB hs1.wire2
        vSalt1_s1_fst vSeed2_fst vSerIkA_fst vSerIkB_fst vWire2_fst trS1_40Cert_ok
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      exact valCovers_list (RealBscPrefix.forall2_append
        (.cons hs1.ek1Pk (.cons hs1.ct1 (.cons hs1.encOut2 .nil)))
        (RealBscPrefix.forall2_append (RealBscPrefix.forall2_append
          (RealBscPrefix.forall2_append
            (.cons hs1.rk1 (.cons hs1.ck1 (.cons hs1.pqr1 (.cons hs1.stA1Cks
              (.cons hs1.stA1''Cks (.cons hs1.seed1 (.cons hs1.pt2 .nil))))))) htZ) htS1)
          (.cons hs1.mk2_ck (.cons hs1.mk2_mk (.cons hs1.mk2_iv (.cons hs1.mac2 .nil))))))
    · -- `hProxy`
      refine listCovers_proxy_of_sts
        (RealBscPrefix.forall2_append
          (.cons hs1.ek1Pk (.cons hs1.ct1 (.cons hs1.encOut1
            (.cons hs1.encOut2 (.cons hs1.pt1 (.cons hs1.pt2 .nil)))))) hs1.secrets4)
        (.cons hls1.2 (.cons hls2.2 (.cons hls3.2 .nil)))
        (fun _ hc => mem_dedupCands
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))))
        (fun cs hcs _ hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
          rcases hcs with rfl | rfl | rfl
          · exact mem_dedupCands (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))
          · exact mem_dedupCands (List.mem_append_left _ (List.mem_append_right _ hc))
          · exact mem_dedupCands (List.mem_append_right _ hc))
    · -- `hAnchors`
      intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl
      exacts [hls1.1, hls2.1, hls3.1]
  · -- Obligation 3: `¬ BobOwnKeyMacGuess`
    rintro ⟨keys, msg, seed, c', own, st', hkeys, _, _, _, hrecv, _, hne_all⟩
    rw [hx_eq] at hkeys
    have hkeys_eq : keys = o₁.keys := Option.some.inj (hkeys.symm.trans hbkeys)
    subst hkeys_eq
    have hspqrIdx_eq : spqrIdx p = 2 := hp_idx.trans spqrIdx40Fast_eq
    rw [hspqrIdx_eq] at hrecv
    have hown_eq := spqrRecv_init_b2a_snd (by decide) hrecv
    subst hown_eq
    obtain ⟨_, _, k₃, _, _, _, s₂, _, _, _, _, _, _, htr₃_take, hget₃, _, _, henc₂⟩ := w.links
    rw [iniAliceStartState_eq_rawSt0 hNe hbob] at henc₂
    have hsalt₂_mem : salt₂ ∈ honestSalts r ms' :=
      WsIdx1Split40OwnSalt.spqrSend_mem_honestSalts_of_getElem? htr₃_take hget₃ henc₂
    have hγ_own : gamma i S g
        (DY.Spqr.spqrChainKey o₁.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 2)) =
        spqrKeyBytes ck2Cert_s1 := by
      rw [gamma_spqrChainKey_real i g hSpqr, hs1.pqr1.1, pqr1Cert_eq_vPqr1]
      have ha2b : gamma i S g spqrA2B = [0#8] :=
        (covers_vLitBytes (pts := []) (shapeFn := fun _ => Comparse.BytesLike.empty)
          (b := ⟨#[DY.Spqr.Direction.a2b.toByte]⟩) (bs := [0#8]) (by decide +kernel)).1
      have hidx2 : gamma i S g (DY.Spqr.encodeSpqrIndexTerm 2) = [2#8, 0#8, 0#8, 0#8] :=
        (covers_vLitBytes (pts := []) (shapeFn := fun _ => Comparse.BytesLike.empty)
          (b := ⟨#[2, 0, 0, 0]⟩) (bs := [2#8, 0#8, 0#8, 0#8]) (by decide +kernel)).1
      rw [ha2b, hidx2, ck2Cert_s1_eq]
    have hγ_salt₂ : gamma i S g salt₂ = spqrKeyBytes ck2Cert_s1 := by
      have hs := hs1.salt2.1
      dsimp only [vSalt2_s1, vDedup] at hs
      rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq, id_eq,
          salt2Raw_eq_ck2_s1] at hs
      exact hs
    exact hne_all salt₂ hsalt₂_mem
      (WsIdx1Split40OwnSalt.trMsgKeys_gamma_congr_salt seed (hγ_salt₂.trans hγ_own.symm))

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc40
