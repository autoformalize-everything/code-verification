/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhF -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhB -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhC -- proof-setup: allow-public-import

public section

/-!
# Fiedler–Günther Cases A and C: `GapDH` Bounds

Step-by-step coupling between the pre-sampled Case A game and the `GapDH` simulator, bounding the
Fiedler–Günther `KeyInd` bad event by `GapDH` advantage.
-/

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh

open _root_.SignalPqxdh.Security.FgGapDh

theorem lookupSpkSkTake_eraseSpk_dichotomy
    (S : Setup) (P : Primitives) (bIdx : ℕ) (vSk : Bytes)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows advKeys : List (Bytes × Bytes)) (pk : Bytes)
    (hSpks : ∀ kv ∈ spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk))
    (hS : spkBundles.length ≤ S.N_dh)
    (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk') => (sk, P.pow8 pk')))
    (hAdvSkLen : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hSpkReg : (isGameSpk P spkBundles pk || isAdvRegistered P advKeys pk) = true) :
    let spkBSk := lookupSpkSkTake S P (eraseSpkBundlesFg S bIdx spkBundles) advKeyPows pk
    (spkBSk = [] ∧ vSk.length = 32 ∧ P.pow8 pk = P.pow8 (P.x25519Base vSk)) ∨
    (spkBSk.length = 32 ∧ P.pow8 pk = P.pow8 (P.x25519Base spkBSk)) :=
  (lookupSpkSkTake_optErase_dichotomy S P (some bIdx) vSk spkBundles advKeyPows advKeys pk
    (invToSome hSpks) hS hAdvPows hAdvSkLen hSpkReg).elim (fun h => Or.inl ⟨h.1, h.2.2⟩) Or.inr

theorem computeTwoSideOrPairPosPure_erasePrin_lookupSpkSkTake_fgPosRightRep
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (advKeyPows advKeys : List (Bytes × Bytes))
    (u : Nat) (uEntry : PrincipalEntry) (pk : Bytes)
    (hu : uEntry.secIKA0.length = 32 ∧ uEntry.ikAPk = P.x25519Base uEntry.secIKA0 ∧ ((u == uIdx) = true → uEntry.secIKA0 = uSk))
    (hSpks : ∀ kv ∈ spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk))
    (hS : spkBundles.length ≤ S.N_dh) (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk') => (sk, P.pow8 pk')))
    (hAdvSkLen : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hSpkReg : (isGameSpk P spkBundles pk || isAdvRegistered P advKeys pk) = true) :
    FgPosRightRep P vSk
      (computeTwoSideOrPairPosPure P (erasePrincipalEntryFg uIdx u uEntry).secIKA0
        (lookupSpkSkTake S P (eraseSpkBundlesFg S bIdx spkBundles) advKeyPows pk) uEntry.ikAPk pk)
      (P.x25519 uEntry.secIKA0 pk) := by
  dsimp only [erasePrincipalEntryFg]
  by_cases hIdx : (u == uIdx) = true
  · have hSk := hu.2.2 hIdx; simp only [hIdx, ↓reduceIte, hu.2.1, hSk]
    rcases lookupSpkSkTake_eraseSpk_dichotomy S P bIdx vSk spkBundles advKeyPows advKeys pk
      hSpks hS hAdvPows hAdvSkLen hSpkReg with ⟨hEmpty, hvLen, hPow⟩ | ⟨hLen, hPow⟩
    · rw [hEmpty, computeTwoSideOrPairPosPure_nil_nil]
      exact fgPosRightRep_mkPair_left_of_pow8 P hP.toWellFormedPrimitivesδ uSk vSk pk
        (hSk ▸ hu.1) hvLen (hP.pow8_base_len pk vSk hPow) hPow
    · rw [computeTwoSideOrPairPosPure_nil_right_len32 P _ (P.x25519Base uSk) pk hLen,
          ← hP.toWellFormedPrimitivesδ.x25519_comm uSk,
          ← hP.toWellFormedPrimitivesδ.x25519_pow8_congr uSk pk _ (hP.pow8_base_len pk _ hPow) (hP.x25519Base_len _) hPow]
      exact fgPosRightRep_mkSecret P vSk _ (hP.x25519_len _ _)
  · simp only [Bool.eq_false_iff.mpr hIdx, Bool.false_eq_true, ↓reduceIte,
      computeTwoSideOrPairPosPure_left_len32 P uEntry.secIKA0 _ uEntry.ikAPk pk hu.1]
    exact fgPosRightRep_mkSecret P vSk _ (hP.x25519_len _ _)

theorem initDh1Cand_eq_of_ne_target (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (bIdx : ℕ) (vSk : Bytes)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (advKeyPows advKeys : List (Bytes × Bytes))
    (s : KeyIndInitiatorEntry S) (uSk2 : Bytes) (_huSk2 : uSk2.length = 32)
    (hIk : s.hdr.ikAPk = P.x25519Base uSk2)
    (hSpks : ∀ kv ∈ spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk))
    (hS : spkBundles.length ≤ S.N_dh) (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk') => (sk, P.pow8 pk')))
    (hAdvSkLen : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hSpkReg : (isGameSpk P spkBundles s.peerSpkPk || isAdvRegistered P advKeys s.peerSpkPk) = true)
    (hNeV : P.pow8 s.peerSpkPk ≠ P.pow8 (P.x25519Base vSk)) :
    initDh1Cand S P (eraseSpkBundlesFg S bIdx spkBundles) advKeyPows s = P.x25519 uSk2 s.peerSpkPk := by
  unfold initDh1Cand
  rcases lookupSpkSkTake_eraseSpk_dichotomy S P bIdx vSk spkBundles advKeyPows advKeys s.peerSpkPk
    hSpks hS hAdvPows hAdvSkLen hSpkReg with ⟨_, _, hPow⟩ | ⟨_, hPow⟩
  · exact (hNeV hPow).elim
  · rw [hIk, ← hP.toWellFormedPrimitivesδ.x25519_comm uSk2,
        ← hP.toWellFormedPrimitivesδ.x25519_pow8_congr uSk2 s.peerSpkPk _ (hP.pow8_base_len s.peerSpkPk _ hPow) (hP.x25519Base_len _) hPow]

theorem respDh1Cand_eq_of_ne_target (S : Setup) (P : Primitives) (bIdx : ℕ)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (r : KeyIndRespEntry S) (k2 : Nat × Nat)
    (b2 : SpkBundleEntry) (hS : spkBundles.length ≤ S.N_dh)
    (hFind : spkBundles.find? (fun (idx, _) => idx == respBundleKey r.sid) = some (k2, b2))
    (hNeB : (spkBundleFlatIdxVal S k2 == bIdx) = false) :
    respDh1Cand S P (eraseSpkBundlesFg S bIdx spkBundles) r = P.x25519 b2.spkSk r.hdr.ikAPk := by
  unfold respDh1Cand
  rw [List.take_of_length_le (by rw [eraseSpkBundlesFg_length]; exact hS),
      find?_idx_eraseSpkBundlesFg S bIdx (respBundleKey r.sid) spkBundles, hFind]
  simp [eraseSpkBundleEntryFg, beq_eq_false_iff_ne.mp hNeB]

theorem fgStepCoupling_dh1 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (hDeadFull : deadDh1Full uIdx bIdx hst = false)
    (hInv : FgSimInvDh1 S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) uIdx bIdx uSk vSk (rem + 1) hst st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyIndSimState S → ProbComp Bool)
    (hContFull : ∀ r hst' st', deadDh1Full uIdx bIdx hst' = false →
      FgSimInvDh1 S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) uIdx bIdx uSk vSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadContFull : ∀ r hst', deadDh1Full uIdx bIdx hst' = true → 𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl true uIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyIndSimImpl P P.isValidDhTriple true uIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  simp only [fgKeyIndSimImpl, StateT_run_mk, simulateQ_gapDhFullImpl_fgKeyIndStep]
  have hDead : deadDh1 uIdx hst = false := (Bool.or_eq_false_iff.mp hDeadFull).1
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine fgStepCoupling_cfg S b P hP R true uIdx bIdx uSk (some vSk) (P.x25519Base vSk)
    (some uIdx) (some bIdx) none none uSk vSk [] [] huSk (fun _ _ => huSk) (fun _ h => by cases h; exact hvSk)
    (fun h => nomatch h) (fun _ h => by cases h; exact ⟨rfl, rfl, rfl⟩) (fun h => nomatch h)
    (deadDh1 uIdx) q rem ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (fun _ _ _ _ => rfl) hst st hDead
    ⟨h1, h2, h3, h4, h5, h6, invToSome h8, invToSome h9, invToNone h10, invToNone h11⟩
    _ _ (by cases q <;> rfl) (by cases q <;> rfl) k1 k2
    (fun r hst' st' hD1 ⟨a1, a2, a3, a4, a5, a6, a8, a9, a10, a11⟩ => by
      by_cases hRev : spkTargetRevealed bIdx hst' = true
      · rw [hDeadContFull r hst' (by unfold deadDh1Full; simp [hRev])]; exact zero_le
      · exact hContFull r hst' st' (by unfold deadDh1Full; simp [hD1, Bool.eq_false_iff.mpr hRev])
          ⟨a1, a2, a3, a4, a5, a6, spkTargetIsV_of_inv (invOfSome a9),
            invOfSome a8, invOfSome a9, invOfNone a10, invOfNone a11⟩)
    (fun _ => True)
    ⟨fun _ _ => by rw [deadDh1_eq_of_principals uIdx rfl]; exact hDead,
     fun _ hPrin _ _ _ => by rw [deadDh1_eq_of_principals uIdx hPrin]; exact hDead,
     fun u e _ he _ => by unfold deadDh1 at hDead ⊢; dsimp only [List.find?]; by_cases hI : (u.val == uIdx) = true <;> simp [hI, he, hDead],
     fun u u0 entry hF => by
       by_cases hTgt : (u.val == uIdx) = true
       · have hE : (some uIdx == some u.val) = true := by simp [beq_iff_eq.mp hTgt]
         simp only [hE, ↓reduceIte]
         exact fun r => hDeadContFull r _ (Bool.or_eq_true_iff.mpr (Or.inl (deadDh1_map_corrupted_eq_true_of_eq uIdx u.val hTgt hst u0 entry hF)))
       · have hNe : (some uIdx == some u.val) = false := by simp [show uIdx ≠ u.val from fun h => hTgt (beq_iff_eq.mpr h.symm)]
         simp only [hNe, Bool.false_eq_true, ↓reduceIte]
         rw [deadDh1_map_corrupted_of_ne uIdx u.val (Bool.eq_false_iff.mpr hTgt) hst]; exact hDead,
     fun u j k0 bEntry hFB hEq r => hDeadContFull r _ (Bool.or_eq_true_iff.mpr (Or.inr
       (spkTargetRevealed_map_revealed_of_eq bIdx u j (by cases hEq; simp) hst h6.2.1 k0 bEntry hFB))),
     fun _ _ _ _ _ _ => by rw [deadDh1_eq_of_principals uIdx rfl]; exact hDead,
     fun _ _ _ _ _ _ _ _ => ⟨(fun h => by simp at h), (fun _ => by rw [deadDh1_eq_of_principals uIdx rfl]; exact hDead)⟩⟩
    (fun u0 uEntry bundle huMem hKosk =>
      computeTwoSideOrPairPosPure_erasePrin_lookupSpkSkTake_fgPosRightRep S P hP uIdx bIdx
        uSk vSk hst.base.spkBundles st.advKeyPows hst.base.advKeys u0 uEntry bundle.spkB
        (h8 (u0, uEntry) huMem) h9 (validKeyIndEc_lengths_le_fg S P hst.base h6).2.1 h2.2.1 h2.2.2
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2)
    (fun ekASk ekAPk opkB? hEkLen => computeOptPosPure_left_len32_fgOptRightRep P hP.toWellFormedPrimitivesδ vSk ekASk ekAPk hEkLen opkB?)
    (fun h => nomatch h)
    (fun hdr k0 kEntry kb0 bEntry hkMem hbMem hIkOn hEkOn =>
      ⟨computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry hdr.ikAPk (h9 (kb0, bEntry) hbMem) hIkOn,
       computeTwoSideOrPairPosPure_erasePrin_fgPosRightRep P hP uIdx uSk k0 kEntry hdr.ekAPk (h8 (k0, kEntry) hkMem) hEkOn,
       computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry hdr.ekAPk (h9 (kb0, bEntry) hbMem) hEkOn⟩)
    (fun _ _ _ _ _ => R.sec4 (some _) fun _ hd => by cases hd; exact hP.toWellFormedPrimitivesδ.x25519_len _ _)

end Proofs.SignalPqxdh.Security.FgGapDh

namespace SignalPqxdh.Security
export _root_.Proofs.SignalPqxdh.Security.FgGapDh (GdhBounded gapDhDdhImpl gapDhFullImpl
  fgEntryMatchesPure fgPatchPure pureExtractCdhFromAdvRoLog
  pureExtractCdhFromAdvRoLog_wins_of_mem gapDhExp_fgKeyIndGapDhAdvAt_eq
  choosePartnerDrKeyRandPure mkSecretPosPure mkPairPosPure computeTwoSideOrPairPosPure
  computeOptPosPure fgRoQueryPure fgRunInitiatePure fgRunAcceptOPKPure fgRunAcceptNoOPKPure
  fgKeyIndStepPure simulateQ_gapDhFullImpl_fgRoQueryGdh simulateQ_gapDhFullImpl_fgRunInitiateGdh
  simulateQ_gapDhFullImpl_fgRunAcceptOPKGdh simulateQ_gapDhFullImpl_fgRunAcceptNoOPKGdh
  simulateQ_gapDhFullImpl_fgKeyIndStep RelProbUpToBad simulateQ_relProbUpToBad
  evalDist_simulateQ_eq_uniformBool_of_bad_preserved evalDist_simulateQ_eq_of_step_or_bad
  KeyIndFgCutoffState pqxdhKeyIndFgImpl runKeyIndFgSim badKeyIndFgDh1At badKeyIndFgDh3At
  badKeyIndFgAny prob_or_le_add_fg prob_badKeyIndFgAny_le_sum x25519_eq_iff_pow8_eq
  ddhEqPure_pair_pair_same_right_iff ddhEqPure_pair_pair_same_left_iff
  evalDist_simulateQ_preSample_slot_eq_of_hasFired evalDist_simulateQ_preSample_slot_eq
  evalDist_simulateQ_preSample_slot_eq_c0 initSessionSlotIdx_sendOPK_lt
  initSessionSlotIdx_sendNoOPK_lt initSessionSlotIdx_inj_of_lt spkBundleFlatIdx_inj hasFiredSpk
  spkBundles_any_of_hasFiredSpk hasFiredPrin hasFiredSess sessions_any_of_hasFiredSess liftFgBase
  fgPreInitPrin fgPreGenSPK fgPreInitiate pqxdhKeyIndFgPreImpl pqxdhKeyIndFgPreImpl_none_none_eq
  mem_support_liftFgBase mem_support_recordKeyIndResp pqxdhKeyIndFgPreImpl_preserves_hasFired
  evalDist_preSample_V_pqxdhKeyIndFgPreImpl evalDist_preSample_U_dh1_pqxdhKeyIndFgPreImpl
  fgPreInitiateAfterCoins fgPreInitiate_run_eq_afterCoins fgPreInitiate_before_c0
  evalDist_preSample_U_dh3_pqxdhKeyIndFgPreImpl evalDist_runKeyIndFgSim_eq_preSample_dh3
  evalDist_runKeyIndFgSim_eq_preSample_dh1 prob_badKeyIndFgDh3At_le_gapDh initDh1Cand respDh1Cand
  eraseSpkBundleEntryFg eraseSpkBundlesFg initDh1Cand_eq_of_ne_target respDh1Cand_eq_of_ne_target)
end SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security
export _root_.Proofs.SignalPqxdh.Security.FgGapDh (GdhBounded FgPoS FgPatchEntry FgKeyIndSimState
  fgEntryMatches fgPatch fgRoQueryGdh fgRunInitiateGdh fgRunAcceptOPKGdh fgRunAcceptNoOPKGdh
  fgKeyIndStep fgKeyIndGapDhRunAt fgKeyIndGapDhAdv gapDhDdhImpl gapDhFullImpl fgEntryMatchesPure
  fgPatchPure pureExtractCdhFromAdvRoLog pureExtractCdhFromAdvRoLog_wins_of_mem fgKeyIndGapDhAdvAt
  gapDhExp_fgKeyIndGapDhAdvAt_eq choosePartnerDrKeyRandPure mkSecretPosPure mkPairPosPure
  computeTwoSideOrPairPosPure computeOptPosPure fgRoQueryPure fgRunInitiatePure
  fgRunAcceptOPKPure fgRunAcceptNoOPKPure fgKeyIndStepPure simulateQ_gapDhFullImpl_fgRoQueryGdh
  simulateQ_gapDhFullImpl_fgRunInitiateGdh simulateQ_gapDhFullImpl_fgRunAcceptOPKGdh
  simulateQ_gapDhFullImpl_fgRunAcceptNoOPKGdh simulateQ_gapDhFullImpl_fgKeyIndStep RelProbUpToBad
  simulateQ_relProbUpToBad evalDist_simulateQ_eq_uniformBool_of_bad_preserved
  evalDist_simulateQ_eq_of_step_or_bad KeyIndFgCutoffState pqxdhKeyIndFgImpl runKeyIndFgSim
  badKeyIndFgDh1At badKeyIndFgDh3At badKeyIndFgAny prob_or_le_add_fg prob_badKeyIndFgAny_le_sum
  x25519_eq_iff_pow8_eq ddhEqPure_pair_pair_same_right_iff ddhEqPure_pair_pair_same_left_iff
  evalDist_simulateQ_preSample_slot_eq_of_hasFired evalDist_simulateQ_preSample_slot_eq
  evalDist_simulateQ_preSample_slot_eq_c0 initSessionSlotIdx_sendOPK_lt
  initSessionSlotIdx_sendNoOPK_lt initSessionSlotIdx_inj_of_lt spkBundleFlatIdx_inj hasFiredSpk
  spkBundles_any_of_hasFiredSpk hasFiredPrin hasFiredSess sessions_any_of_hasFiredSess liftFgBase
  fgPreInitPrin fgPreGenSPK fgPreInitiate pqxdhKeyIndFgPreImpl pqxdhKeyIndFgPreImpl_none_none_eq
  mem_support_liftFgBase mem_support_recordKeyIndResp pqxdhKeyIndFgPreImpl_preserves_hasFired
  evalDist_preSample_V_pqxdhKeyIndFgPreImpl evalDist_preSample_U_dh1_pqxdhKeyIndFgPreImpl
  fgPreInitiateAfterCoins fgPreInitiate_run_eq_afterCoins fgPreInitiate_before_c0
  evalDist_preSample_U_dh3_pqxdhKeyIndFgPreImpl evalDist_runKeyIndFgSim_eq_preSample_dh3
  evalDist_runKeyIndFgSim_eq_preSample_dh1 prob_badKeyIndFgDh3At_le_gapDh respBundleKey initDh1Cand
  respDh1Cand eraseSpkBundleEntryFg eraseSpkBundlesFg initDh1Cand_eq_of_ne_target
  respDh1Cand_eq_of_ne_target)
end Proofs.SignalPqxdh.Security
