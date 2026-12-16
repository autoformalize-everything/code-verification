/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Delta.KeyInd.CorrAt
import Computational.Proofs.SignalPqxdh.Delta.KeyIndDefs
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c3
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC6c5
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrapBase
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_AuthG0G3
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyHybrid -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# One-key `G3 → G3.5_send` authentication hop with imperfect KEM correctness

Defines the one-key KEM correctness bad event `hasBadAuthKemCorr1Key`, proves unified
`.recvOPK`/`.recvNoOPK` step couplings, bad-event monotonicity/transfer/per-index reduction,
and combines them into `auth_hop_G3_G3_5_leδ1Key_of_bound`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

/-! ## KEM correctness bad event & secret agreement -/

private def isAuthKemCorrPair1Key {S : Setup} (P : Primitives)
    (i : _root_.SignalPqxdh.Security.InitKemRecord S)
    (r : _root_.SignalPqxdh.Security.RecvKemRecord) : Bool :=
  decide (r.pqspkPk = i.pqspkPk) && decide (r.kemCt = i.kemCt) &&
    decide (P.kemDecaps r.pqspkSk r.kemCt ≠ some i.kemSs)

private def hasBadAuthKemCorr1Key {S : Setup} (P : Primitives)
    (h : AuthHybridState S) : Bool :=
  h.initKemRecs.any (fun i => h.recvKemRecs.any (isAuthKemCorrPair1Key P i))

private def badSendδ1Key {S : Setup} (P : Primitives) (maxRo : ℕ)
    (s : AuthSendLatchedState S) : Bool :=
  (badAuthFgDh3AnyMono P maxRo s.toFg || s.respEkCollLatched) ||
    hasBadAuthKemCorr1Key P s.hyb

private theorem x25519_pair_eq (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (a b pkB pkA : Bytes)
    (hB : P.pow8 pkB = P.pow8 (P.x25519Base b))
    (hA : P.pow8 pkA = P.pow8 (P.x25519Base a)) :
    P.x25519 a pkB = P.x25519 b pkA := by
  rw [x25519_comm_of_pow8_eq_auth P hP a b pkB hB]
  exact (hP.x25519_pow8_congr b pkA (P.x25519Base a)
    (hP.pow8_base_len pkA a hA) (hP.x25519Base_len a) hA).symm

private theorem matchIdealAuthHandshake_imp_secrets_eqδ1Key {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (hst : AuthHybridState S)
    (hKS : ValidAuthKeyStores S P hst.base)
    (hNoCorr : hasBadAuthKemCorr1Key P hst = false)
    {s : IdealAuthSession S} {sessEntry : AuthInitiatorEntry S}
    {u : Nat} {uEntry : PrincipalEntry} {kemCoins ss_s : Bytes}
    {initRec : _root_.SignalPqxdh.Security.InitKemRecord S}
    (hs : ValidIdealAuthSession S P hst s sessEntry u uEntry kemCoins ss_s initRec)
    {k : Fin S.N_id} {j : Fin S.N_recv}
    {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {opkPk? dh4? : Option Bytes} {ss_r : Bytes}
    {recEntry : _root_.SignalPqxdh.Security.RecvKemRecord} {hdr : HandshakeHdr}
    (hr : ValidAuthRespHandshake S P hst k j kEntry bEntry opkPk? dh4? ss_r recEntry hdr)
    (hMatch : matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk hdr s = true) :
    idealSessionSecrets P uEntry sessEntry.ekASk ss_s s =
      recvHandshakeSecrets P kEntry bEntry dh4? ss_r hdr := by
  rcases hKS with ⟨_, _, _, hPrins, hSpks, hOpks, _⟩
  rcases hs with ⟨_, _, _, hekPk, _, _, _, _, huMem, _, hsIkPk, _, hInitMem, hInitPk, hInitCt,
    hInitSs, _, _, _⟩
  rcases hr with ⟨hkMem, hbMem, _, _, _, hDec, hRecMem, hRecPk, hRecSk, hRecCt, _, hrOpkCases⟩
  unfold matchIdealAuthHandshake at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨⟨⟨⟨⟨hPowIkA, hPowIkB⟩, hPowSpk⟩, hOpkMatch⟩, hPowEk⟩, hPqEq⟩, hCtEq⟩
  have huIk := hPrins (u, uEntry) huMem
  have hkIk := hPrins (k.val, kEntry) hkMem
  rcases hSpks ((k.val, j.val), bEntry) hbMem with ⟨_, hbSpkPk, _⟩
  have hSsEq : ss_s = ss_r := by
    have hPair := Bool.eq_false_iff.mpr (List.any_eq_false.mp
      (Bool.eq_false_iff.mpr (List.any_eq_false.mp hNoCorr initRec hInitMem)) recEntry hRecMem)
    have hDecS : P.kemDecaps recEntry.pqspkSk recEntry.kemCt = some initRec.kemSs := by
      by_contra hNe
      have hT : isAuthKemCorrPair1Key P initRec recEntry = true := by
        unfold isAuthKemCorrPair1Key
        simp only [Bool.and_eq_true, decide_eq_true_iff]
        exact ⟨⟨hRecPk.trans (hPqEq.trans hInitPk.symm), hRecCt.trans (hCtEq.trans hInitCt.symm)⟩, hNe⟩
      rw [hT] at hPair; cases hPair
    rw [hRecSk, hRecCt, hInitSs, hDec] at hDecS; exact (Option.some.inj hDecS).symm
  have hEkPow : P.pow8 hdr.ekAPk = P.pow8 (P.x25519Base sessEntry.ekASk) := hPowEk.trans (congrArg P.pow8 hekPk)
  have hSpkPow : P.pow8 s.peerSpkPk = P.pow8 (P.x25519Base bEntry.spkSk) := hPowSpk.symm.trans (congrArg P.pow8 hbSpkPk)
  have hDh1 := x25519_pair_eq P hP uEntry.secIKA0 bEntry.spkSk s.peerSpkPk hdr.ikAPk
    hSpkPow (hPowIkA.trans (congrArg P.pow8 (hsIkPk.trans huIk.2)))
  have hDh2 := x25519_pair_eq P hP sessEntry.ekASk kEntry.secIKA0 s.peerIkPk hdr.ekAPk
    (hPowIkB.symm.trans (congrArg P.pow8 hkIk.2)) hEkPow
  have hDh3 := x25519_pair_eq P hP sessEntry.ekASk bEntry.spkSk s.peerSpkPk hdr.ekAPk hSpkPow hEkPow
  unfold idealSessionSecrets recvHandshakeSecrets
  rcases hrOpkCases with ⟨hrOpkNone, hrDh4None⟩ | ⟨o, oEntry, hoMem, hrOpkSome, hrDh4Some⟩
  · rw [hrOpkNone] at hOpkMatch
    cases hsOpk : s.peerOpkPk? with
    | none => rw [hrDh4None, Option.map_none, hDh1, hDh2, hDh3, hSsEq]
    | some _ => rw [hsOpk] at hOpkMatch; nomatch hOpkMatch
  · rw [hrOpkSome] at hOpkMatch
    cases hsOpk : s.peerOpkPk? with
    | none => rw [hsOpk] at hOpkMatch; nomatch hOpkMatch
    | some sOpkPk =>
      rw [hsOpk] at hOpkMatch
      have hDh4 := x25519_pair_eq P hP sessEntry.ekASk oEntry.opkSk sOpkPk hdr.ekAPk
        ((beq_iff_eq.mp hOpkMatch).symm.trans (congrArg P.pow8 (hOpks ((k.val, j.val, o), oEntry) hoMem).2)) hEkPow
      rw [hrDh4Some, Option.map_some, hDh1, hDh2, hDh3, hDh4, hSsEq]

/-! ## Unified `.recvOPK`/`.recvNoOPK` step coupling -/

private theorem ar_hasBadAuthKemCorr_finishRecv {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (s : AuthAdvLatchedState S) (hstDec : AuthHybridState S) (schedRes : AuthRecvScheduleRes) :
    hasBadAuthKemCorr1Key P
      (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg s hstDec schedRes).2.hyb =
    hasBadAuthKemCorr1Key P hstDec := by
  rcases arm with o | l <;> rcases oEntry? with _ | oEntry <;>
    rcases schedRes with ⟨_ | ⟨dk, rk1, ck1_1, pt⟩, _, _⟩
  all_goals try rfl
  all_goals (
    unfold finishLatchedRecv wrapAuthAdvLatchedRecv AuthAdvLatchedState.hyb
    dsimp only
    first | unfold finishAuthHybridRecvOPKM5 | unfold finishAuthHybridRecvNoOPKM5
    dsimp only; rcases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with _ | ⟨_, _⟩
    · rfl
    · dsimp only; split_ifs <;> rfl)

private theorem authRecvδ1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S) (msg : PreKeyMsg)
    (s35 s3 : AuthSendLatchedState S) (hInv : AuthSendWinGuardedCoupledInv P s35 s3) :
    RelProbUpToBad
      (fun y35 y3 => (y35.1 = y3.1 ∧ AuthSendWinGuardedCoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badSendδ1Key P maxRo y3.2)
      ((pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P (arm.toQuery k j msg)).run s35)
      ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P (arm.toQuery k j msg)).run s3) := by
  let q := arm.toQuery k j msg
  let mkRec := fun (bEntry : SpkBundleEntry) (ss : Bytes) =>
    ({ k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk,
       kemCt := msg.hdr.kemCt, kemSs := ss } : _root_.SignalPqxdh.Security.RecvKemRecord)
  have hSendRun : ∀ stg (st : AuthSendLatchedState S),
      (pqxdhAuthSendLatchedStageImpl1Key stg S P q).run st =
      ((pqxdhAuthAdvLatchedStageImpl1Key stg S P q).run st.toAuthAdvLatchedState >>=
        fun p => pure (p.1, { st with toAuthAdvLatchedState := p.2 })) := fun _ _ => by cases arm <;> rfl
  by_cases hBadDec : ∃ kEntry bEntry oEntry? usedTriples' ss,
      parseAuthRecvPre P k j arm msg s3.hyb.base = some (kEntry, bEntry, oEntry?, usedTriples', ss) ∧
      hasBadAuthKemCorr1Key P { s3.hyb with recvKemRecs := mkRec bEntry ss :: s3.hyb.recvKemRecs } = true
  · rcases hBadDec with ⟨kEntry, bEntry, oEntry?, usedTriples', ss, hPre, hCorr⟩
    refine RelProbUpToBad.bad6 _ _ fun y3 hy3 => ?_
    rw [hSendRun .g3 s3, pqxdhAuthAdvLatchedStageImpl_recv_run_eq1Key, hPre] at hy3; dsimp only at hy3
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hy3
    rcases hy3 with ⟨_, ⟨res?, _, rfl⟩, rfl⟩
    exact Bool.or_eq_true_iff.mpr (.inr ((ar_hasBadAuthKemCorr_finishRecv P k j arm
      kEntry bEntry oEntry? usedTriples' msg s3.toAuthAdvLatchedState _ res?).trans hCorr))
  · rw [hSendRun .g3_5 s35, hSendRun .g3 s3]
    rcases hInv.1 with ⟨hAg, hRunInv, hOrig, hRcOrWon⟩
    have hInner := relProbUpToBad_of_imp_support_right (RelProbUpToBad.mono
      (fgAuthStepCoupling_cutoff_latched_recv1Key P hP maxRo k j arm msg
        s35.toAuthAdvLatchedState s3.toAuthAdvLatchedState hAg hRunInv.1.1 hRcOrWon
        (fun kEntry bEntry oEntry? usedTriples' ss _ hPre {_ _ _ _ _ _} hVi hRespV hMatch =>
          matchIdealAuthHandshake_imp_secrets_eqδ1Key P hP
            { s3.hyb with recvKemRecs := mkRec bEntry ss :: s3.hyb.recvKemRecs } hRunInv.1.1
            (Bool.eq_false_iff.mpr fun hT => hBadDec ⟨kEntry, bEntry, oEntry?, usedTriples', ss, hPre, hT⟩)
            hVi hRespV hMatch))
      (fun _ _ hRel _ hy3 => hRel.imp (fun ⟨hEq, hAg', hRcW⟩ =>
        (⟨hEq, hAg', validAuthHybridRunInv_pqxdhAuthAdvLatchedStageImpl1Key .g3 P _ _ hRunInv hy3,
          authRecvOriginInv_of_recv1Key P hP k j arm msg _ hOrig hy3, hRcW⟩ :
          _ ∧ AuthWinGuardedG3G3_5CoupledInv P _ _)) id)
      (fun _ h => h))
    refine RelProbUpToBad.map_bind_pure
      (fun x : AuthResponse × AuthAdvLatchedState S => (x.1, { s35 with toAuthAdvLatchedState := x.2 }))
      (fun y : AuthResponse × AuthAdvLatchedState S => (y.1, { s3 with toAuthAdvLatchedState := y.2 }))
      hInner ?_ ?_
    · exact fun _ _ hRel => hRel.imp (fun ⟨hEq, hW⟩ => ⟨hEq, hW, hInv.2⟩) id
    · exact fun _ hy => by unfold badSendδ1Key; rw [hy, Bool.true_or, Bool.true_or]

/-! ## KEM correctness monotonicity, transfer, and per-index reduction -/

private theorem authCorrMono1Key (S : Setup) (P : Primitives) (q : AuthQuery S)
    (s : AuthSendLatchedState S) (hBad : hasBadAuthKemCorr1Key P s.hyb = true)
    (y : AuthResponse × AuthSendLatchedState S)
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P q).run s)) :
    hasBadAuthKemCorr1Key P y.2.hyb = true := by
  by_cases hWon : s.hyb.base.hasWonAuth = true
  · rwa [hyb_eq_of_mem_support_pqxdhAuthSendLatchedStageImpl_of_hasWonAuth1Key .g3 P q s hWon y hy]
  · have hWonF : s.hyb.base.hasWonAuth = false := Bool.eq_false_iff.mpr hWon
    have hyHyb := mem_support_hyb_of_mem_support_advLatched1Key .g3 P q s.toAuthAdvLatchedState
      (mem_support_toAuthAdvLatchedState_of_mem_support_pqxdhAuthSendLatchedStageImpl1Key .g3 P q s y hy)
    rw [pqxdhAuthHybridKoskImpl_g3_eq_freeze1Key S P q s.hyb] at hyHyb
    simp only [freezeImpl, StateT.run_bind, StateT.run_get, hWonF, Bool.false_eq_true,
      ↓reduceIte, pure_bind] at hyHyb
    exact hasBadRecPair_of_sub (isAuthKemCorrPair1Key P)
      (authHybridKoskUnfrozen_recsSub1Key S P q s.hyb (y.1, y.2.hyb) hyHyb) hBad

private theorem at_hasBadAuthKemCorr1Key_imp_hasBadKemCorrRecords {S : Setup} (P : Primitives)
    (hst : AuthHybridShCrState S) (hV : ValidHybridShCr S hst)
    (hSend : hst.sendCount ≤ S.N_send_tot)
    (hBad : hasBadAuthKemCorr1Key P hst.base = true) :
    hasBadKemCorrRecords S P hst.initKemRecs hst.recvKemRecs = true := by
  unfold hasBadAuthKemCorr1Key at hBad
  rw [List.any_eq_true] at hBad; rcases hBad with ⟨i, hi, hBadR⟩; rw [List.any_eq_true] at hBadR
  rcases hBadR with ⟨r, hr, hPred⟩; rcases hV.1 i hi with ⟨i', hi', rfl, hiLt⟩
  rcases hV.2 r hr with ⟨r', hr', rfl, hrLt⟩
  have hPred' : isKemCorrPair P i' r' = true := hPred
  have hiTot : i'.sendIdx < S.N_send_tot := Nat.lt_of_lt_of_le hiLt hSend
  have hPos : 0 < S.N_send_tot := Nat.pos_of_ne_zero (by omega)
  let idx := r'.bIdx * S.N_send_tot + i'.sendIdx
  have hIdxLt : idx < S.N_spk_tot * S.N_send_tot :=
    lt_of_lt_of_le (Nat.add_lt_add_left hiTot _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrLt)
  unfold hasBadKemCorrRecords hasBadKemCorrRecordsAt; rw [List.any_eq_true]
  refine ⟨idx, List.mem_range.mpr hIdxLt, ?_⟩
  rw [show idx / S.N_send_tot = r'.bIdx by
        dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div hPos, Nat.div_eq_of_lt hiTot, Nat.add_zero],
      show idx % S.N_send_tot = i'.sendIdx by
        dsimp [idx]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiTot],
      List.any_eq_true]
  exact ⟨i', hi', by simp [List.any_eq_true]; exact ⟨r', hr', rfl, hPred'⟩⟩

private theorem authCorrTransfer1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthSendLatchedSim1Key .g3 S P A.1 >>= fun x =>
        pure (hasBadAuthKemCorr1Key P x.2.2.hyb)] {true}).toReal ≤
      (𝒟[runAuthShCrSim1Key S P A.1 >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal := by
  have hRunEq : (runAuthSendLatchedSim1Key .g3 S P A.1 >>= fun x =>
        pure (hasBadAuthKemCorr1Key P x.2.2.hyb)) =
      (runAuthKoskG3_1Key S P A.1 >>= fun (_, _, finalSt) =>
        pure (hasBadAuthKemCorr1Key P finalSt)) := by
    unfold runAuthSendLatchedSim1Key runAuthKoskG3_1Key
    simp only [bind_assoc, pure_bind]; congr 1; funext secb
    have h1 := simulateQ_map_toAuthAdvLatchedState_fullAuthSendLatchedStageImpl1Key
      .g3 S P A.1.run (AuthSendLatchedState.empty S secb)
    have h2 := simulateQ_map_adv_fullAuthAdvLatchedStageImpl1Key
      .g3 S P A.1.run (AuthAdvLatchedState.empty S secb)
    dsimp only [AuthSendLatchedState.toAuthAdvLatchedState,
      AuthSendLatchedState.empty, AuthAdvLatchedState.empty, AuthAdvLatchedState.adv] at h1 h2
    have h3 := simulateQ_map_hyb_fullAuthAdvStageImpl1Key
      .g3 S P A.1.run (AuthAdvCutoffState.empty S secb)
    dsimp only [AuthAdvCutoffState.hyb_empty] at h3
    rw [← h3, ← h2, ← h1]; simp only [bind_map_left, Prod.map]; rfl
  rw [hRunEq]
  exact prob_runAuthKoskG3_le_shCrSim1Key S P hP b A (hasBadAuthKemCorr1Key P)
    (hasBadKemCorrRecords S P) (fun _ _ hSub => hasBadRecPair_of_sub (isAuthKemCorrPair1Key P) hSub)
    (at_hasBadAuthKemCorr1Key_imp_hasBadKemCorrRecords P)

private theorem prob_hasBadKemCorrRecords_auth_le1Key (S : Setup)
    (P : Primitives) (δ : ℝ) (hδ : KemDeltaCorrectReal P δ) (A : AuthAdversary S) :
    (𝒟[runAuthShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ := by
  have hU := _root_.SignalPqxdh.Security.toReal_any_range_le_sum (runAuthShCrSim1Key S P A)
    (S.N_spk_tot * S.N_send_tot)
    (fun idx x => hasBadKemCorrRecordsAt S P idx x.2.2.initKemRecs x.2.2.recvKemRecs)
  refine hU.trans (le_trans (Finset.sum_le_sum (g := fun _ => δ) fun idx _ => ?_) ?_)
  · refine le_trans ?_ (kemCorrExpProb_le P δ hδ
      (fun pk sk => Prod.fst <$> shcrChoosePkAuthAt1Key S P (idx / S.N_send_tot) (idx % S.N_send_tot) A pk sk))
    unfold shcrChoosePkAuthAt1Key
    rw [runAuthShCrSim1Key_eq_bind_empty S P A (fun fh =>
      pure (hasBadKemCorrRecordsAt S P idx fh.initKemRecs fh.recvKemRecs))]
    exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
      (KICorrAt.badKemCorrProbGenericAt_le_kemCorr P
        ($ᵗ Bool >>= fun secb => pure (AuthState.empty S secb))
        AuthState.spkBundles (pqxdhAuthShCrSimImpl1Key false S P)
        (pqxdhAuthShCrSimImpl1Key true S P) (tryPauseAuthQuery1Key S P) idx
        (fun _ hb0 => by
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hb0
          rcases hb0 with ⟨_, _, rfl⟩; rfl)
        (pqxdhAuthShCrSimImpl_clearFalse1Key S P)
        (pqxdhAuthShCrSimImpl_afterGen1Key S P (idx / S.N_send_tot))
        (pqxdhAuthShCrSimImpl_beforeGen1Key S P (idx / S.N_send_tot))
        (pqxdhAuthShCrSimImpl_validStep1Key S P (idx / S.N_send_tot))
        (pqxdhAuthShCrSimImpl_sendStep1Key S P)
        (pqxdhAuthShCrSimImpl_pauseNone1Key S P (idx % S.N_send_tot))
        (pqxdhAuthShCrSimImpl_pauseSome1Key S P (idx / S.N_send_tot) (idx % S.N_send_tot)) A.run)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl

/-! ## Cutoff glue & one-key `G3 → G3.5_send` hop -/

private theorem relProbUpToBad_weaken_badSendδ1Key {S : Setup} (P : Primitives) (maxRo : ℕ)
    {R : AuthResponse × AuthSendLatchedState S → AuthResponse × AuthSendLatchedState S → Prop}
    {m35 m3 : ProbComp (AuthResponse × AuthSendLatchedState S)}
    (h : RelProbUpToBad R
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || y3.2.respEkCollLatched) m35 m3) :
    RelProbUpToBad R (fun y3 => badSendδ1Key P maxRo y3.2) m35 m3 :=
  RelProbUpToBad.mono h (fun _ _ hR _ => hR) (fun y3 hb => by
    unfold badSendδ1Key; rw [hb, Bool.true_or])

private theorem fgAuthStepCoupling_sendLatched_winGuardedδ1Key
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (q : AuthQuery S) (s35 s3 : AuthSendLatchedState S)
    (hInv : AuthSendWinGuardedCoupledInv P s35 s3)
    (_hRunInv : ValidAuthHybridRunInv S P s3.hyb)
    (hAbF : isAuthG3Abort P s3.hyb = false)
    (hWonF : s3.hyb.base.hasWonAuth = false)
    (_hbF : badSendδ1Key P maxRo s3 = false)
    (hRoStep : s3.adv.advRoLog.length + authRoStepInc q ≤ maxRo)
    (hRecvStep : s3.adv.respRecs.length + authRecvStepInc q ≤ S.N_recv_tot) :
    RelProbUpToBad
      (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthSendWinGuardedCoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badSendδ1Key P maxRo y3.2)
      ((pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P q).run s35)
      ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P q).run s3) := by
  have hFull := authFullG3G3_5CoupledInv_of_winGuarded_not_won P hInv.1 hWonF
  have hSend : ∀ u (arm : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk) bundle m0 m1,
      s3.adv.advRoLog.length + 0 ≤ maxRo → s3.adv.respRecs.length + 0 ≤ S.N_recv_tot →
      RelProbUpToBad
        (fun y35 y3 => (y35.1 = y3.1 ∧ AuthSendWinGuardedCoupledInv P y35.2 y3.2) ∨
          (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
        (fun y3 => badSendδ1Key P maxRo y3.2)
        ((pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P
          (arm.elim (fun i => .sendOPK u i bundle m0 m1) (fun i => .sendNoOPK u i bundle m0 m1))).run s35)
        ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P
          (arm.elim (fun i => .sendOPK u i bundle m0 m1) (fun i => .sendNoOPK u i bundle m0 m1))).run s3) :=
    fun u arm bundle m0 m1 hRo _ => by
      have h := relProbUpToBad_weaken_badSendδ1Key P maxRo (relProbUpToBad_wrapSendLatched_full P maxRo
        hFull hInv.2 (fgAuthStepCoupling_cutoff_latched_send_or_respEkColl_full1Key S P hP maxRo u arm
          bundle m0 m1 _ _ hFull hAbF (by omega) (by unfold Setup.N_sess_tot; omega)))
      cases arm <;> exact h
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roRootQuery _ _ | revealDhSecrets =>
    exact relProbUpToBad_weaken_badSendδ1Key P maxRo (relProbUpToBad_liftSendLatched_full P maxRo hInv.2
      (fgAuthStepCoupling_nonRo_full1Key P maxRo _ rfl _ _ hFull))
  | roQuery secrets =>
    dsimp only [authRoStepInc, authRecvStepInc, Nat.add_zero] at hRoStep hRecvStep
    exact relProbUpToBad_weaken_badSendδ1Key P maxRo (relProbUpToBad_liftSendLatched_full P maxRo hInv.2
      (fgAuthStepCoupling_cutoff_latched_roQuery_full1Key S P hP maxRo secrets _ _ hFull hAbF hRoStep))
  | sendOPK u i bundle m0 m1 => exact hSend u (.inl i) bundle m0 m1 hRoStep hRecvStep
  | sendNoOPK u i bundle m0 m1 => exact hSend u (.inr i) bundle m0 m1 hRoStep hRecvStep
  | recvOPK k j o msg => exact authRecvδ1Key S P hP maxRo k j (.inl o) msg s35 s3 hInv
  | recvNoOPK k j l msg => exact authRecvδ1Key S P hP maxRo k j (.inr l) msg s35 s3 hInv

theorem auth_hop_G3_G3_5_leδ1Key_of_bound (S : Setup)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (δ : ℝ) (hδ : KemDeltaCorrectReal P δ)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) (ε : ℝ)
    (hDh3 : (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
      pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true}).toReal ≤ ε) :
    |authFixedAdvG3_1Key S P A.1 - authFixedAdvG3_5_1Key S P A.1| ≤
      2 * ε + 2 * (S.N_send_tot : ℝ) * (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 250 +
        kemDecapsFailureTermReal S δ := by
  let emptyS := AuthSendLatchedState.empty S
  let badFg := @badAuthFgDh3AnyMono S P b.q_ro
  let mkM := fun (impl : QueryImpl (authSpec S) (StateT (AuthSendLatchedState S) ProbComp)) (secb : Bool) =>
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (AuthSendLatchedState S) ProbComp) + impl) A.1.run).run (emptyS secb)
  let m35 := mkM (pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P)
  let m3 := mkM (pqxdhAuthSendLatchedStageImpl1Key .g3 S P)
  let mFr := mkM (pqxdhAuthSendLatchedFrozenG3Impl1Key S P)
  let badSend : AuthSendLatchedState S → Bool := badSendδ1Key P b.q_ro
  have hMonoBad : ∀ q s3, ValidAuthHybridRunInv S P s3.hyb →
      s3.adv.advRoLog.length + authRoStepInc q ≤ b.q_ro →
      s3.adv.respRecs.length + authRecvStepInc q ≤ S.N_recv_tot →
      badSend s3 = true →
      ∀ y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P q).run s3),
        badSend y.2 = true := fun q s3 hRunInv hRo hRecv hBad y hy => by
    unfold badSend badSendδ1Key at hBad ⊢
    rcases Bool.or_eq_true_iff.mp hBad with h1 | h2
    · rw [badFg_or_respEkCollLatched_mono_pqxdhAuthSendLatchedStageImpl1Key .g3 P b.q_ro S.N_recv_tot
        badFg (badAuthFgDh3AnyMono_mono_advLatched_g3_1Key P b.q_ro) q s3 hRunInv hRo hRecv h1 y hy, Bool.true_or]
    · rw [authCorrMono1Key S P q s3 h2 y hy, Bool.or_true]
  have hOuter := evalDist_outer_bind_abs_sub_le_three ($ᵗ Bool)
    (fun secb => m35 secb >>= fun p => finalizeAuthKosk S P secb p.1 p.2.hyb)
    (fun secb => m3 secb >>= fun p => finalizeAuthKosk S P secb p.1 p.2.hyb)
    (fun secb => mFr secb >>= fun p => pure (badSend p.2))
    (fun secb => evalDist_simulateQ_sendLatchedStage_qb_runInv_le_of_step_or_abort_or_won1Key
      S P secb b.q_ro S.N_recv_tot (AuthSendWinGuardedCoupledInv P) badSend (fun _ _ h => h.1.1)
      hMonoBad (fgAuthStepCoupling_sendLatched_winGuardedδ1Key S P hP b.q_ro)
      A.1.run b.q_ro S.N_recv_tot (QueryBounded.auth_ro A.2) (QueryBounded.auth_recv A.2)
      (emptyS secb) (emptyS secb) ⟨authWinGuardedG3G3_5CoupledInv_empty S P secb, rfl⟩
      (validAuthHybridRunInv_empty S P secb)
      (by simp [emptyS, AuthSendLatchedState.empty, AuthAdvLatchedState.empty, AuthAdvCutoffState.empty])
      (by simp [emptyS, AuthSendLatchedState.empty, AuthAdvLatchedState.empty, AuthAdvCutoffState.empty]))
  rw [(authKoskExpAtStage_eq_sendLatchedStage1Key .g3_5 S P A.1).symm,
      (authKoskExpAtStage_eq_sendLatchedStage1Key .g3 S P A.1).symm] at hOuter
  have hBias := authFixedAdvG3_sub_G3_5_le_two_mul_abs_sub1Key S P A.1
  let runFr := ($ᵗ Bool : ProbComp Bool) >>= fun secb => mFr secb
  have hOr1 := toReal_evalDist_bind_or_le_add runFr
    (fun p => badFg p.2.toFg || p.2.respEkCollLatched) (fun p => hasBadAuthKemCorr1Key P p.2.hyb)
  have hOr2 := toReal_evalDist_bind_or_le_add runFr (fun p => badFg p.2.toFg) (fun p => p.2.respEkCollLatched)
  simp only [runFr, bind_assoc] at hOr1 hOr2
  have hFg := prob_badAuthFgDh3AnyMono_sendLatchedFrozen_le_fgLatched1Key S P hP b A
  have hColl := prob_respEkCollLatched_sendLatchedFrozen_le1Key S P hP b A
  have hCorr : (𝒟[($ᵗ Bool : ProbComp Bool) >>= fun secb =>
      mFr secb >>= fun p => pure (hasBadAuthKemCorr1Key P p.2.hyb)] {true}).toReal ≤
      (𝒟[runAuthSendLatchedSim1Key .g3 S P A.1 >>= fun x =>
        pure (hasBadAuthKemCorr1Key P x.2.2.hyb)] {true}).toReal := by
    refine (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)).mpr ?_
    unfold runAuthSendLatchedSim1Key; simp only [bind_assoc, pure_bind]
    exact evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ =>
      evalDist_simulateQ_bad_freeze_le_unfrozen
        (fun s : AuthSendLatchedState S => s.hyb.base.hasWonAuth) (fun _ => AuthResponse.noneResp)
        (pqxdhAuthSendLatchedStageImpl1Key .g3 S P) (fun s => hasBadAuthKemCorr1Key P s.hyb)
        (fun q st x hx hB => authCorrMono1Key S P q st hB x hx) A.1.run (emptyS secb)
  have hT := authCorrTransfer1Key S P hP b A
  have hU := prob_hasBadKemCorrRecords_auth_le1Key S P δ hδ A.1
  dsimp only [badSend, badSendδ1Key, badFg] at hOuter hOr1 hOr2
  rw [show kemDecapsFailureTermReal S δ = 2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ) by
    unfold kemDecapsFailureTermReal; ring]
  linarith

end Proofs.SignalPqxdh.Security.PqxdhDelta
