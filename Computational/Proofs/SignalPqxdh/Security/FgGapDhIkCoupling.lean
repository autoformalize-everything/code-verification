/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import ProofLib.Solvers

/-!
# Cases B (`DH2`) and D (`DH4`) Step Couplings

Per-query couplings between the pre-sampled games and `GapDH` simulators under `FgSimInvDh2`
(`DH2 = CDH(ek_U*, ik_V*)`) and `FgSimInvDh4` (`DH4 = CDH(ek_U*, opk_V*)`).
-/

public section

set_option autoImplicit false

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

/-! ## Case B (`DH2`) -/

namespace Proofs.SignalPqxdh.Security.FgGapDh.Ik

open Proofs.SignalPqxdh.Security.FgGapDh

private theorem deadDh2_sess_map_eq {S : Setup} (P : Primitives) (sIdx kIdx : ℕ) (V : Bytes)
    {hst1 hst2 : KeyIndFgCutoffState S} (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hfSid : ∀ s, (f s).sid = s.sid) (hfPeer : ∀ s, (f s).peerIkPk = s.peerIkPk)
    (hPrin : hst2.base.principals = hst1.base.principals)
    (hSessEq : hst2.base.sessions = hst1.base.sessions.map f) :
    deadDh2 P sIdx kIdx V hst2 = deadDh2 P sIdx kIdx V hst1 := by
  rw [deadDh2_eq_of_prin_sess P sIdx kIdx V hPrin]
  rw [hSessEq, List.find?_map]; simp only [Function.comp_def, hfSid, Option.map_map]
  exact congrArg (Option.map · _) (funext fun s => by simp [hfPeer])

theorem deadDh2_prin_cons_eq {S : Setup} (P : Primitives) (sIdx kIdx : ℕ) (V : Bytes)
    {hst1 hst2 : KeyIndFgCutoffState S} (u : ℕ) (e : PrincipalEntry)
    (hPrin : hst2.base.principals = (u, e) :: hst1.base.principals)
    (hSess : hst2.base.sessions = hst1.base.sessions)
    (hAny : hst1.base.principals.any (fun (idx, _) => idx == u) = false)
    (hTgt : (u == kIdx) = true → e.ikAPk = V ∧ e.corrupted = false) :
    deadDh2 P sIdx kIdx V hst2 = deadDh2 P sIdx kIdx V hst1 := by
  have hSD := sessDeadIk_eq_of_sess P sIdx V (hst1 := hst1) (hst2 := hst2) (by rw [hSess])
  unfold deadDh2; rw [hSD]; unfold prinTargetIsV deadDh1; rw [hPrin]
  by_cases hU : (u == kIdx) = true
  · obtain ⟨hV, hC⟩ := hTgt hU
    have hNone : hst1.base.principals.find? (fun (idx, _) => idx == kIdx) = none := by
      rw [← beq_iff_eq.mp hU, List.find?_eq_none]
      intro x hx; simpa using List.any_eq_false.mp hAny x hx
    simp [hU, hV, hC, hNone]
  · simp [Bool.eq_false_iff.mpr hU]

theorem deadDh2_map_corrupted_of_ne {S : Setup} (P : Primitives) (sIdx kIdx u : ℕ) (V : Bytes)
    (hNe : (u == kIdx) = false) (hst : KeyIndFgCutoffState S) :
    deadDh2 P sIdx kIdx V { hst with base := { hst.base with
      principals := hst.base.principals.map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e)) } } =
      deadDh2 P sIdx kIdx V hst := by
  unfold deadDh2
  rw [prinTargetIsV_map_corrupted kIdx u V (hst1 := hst) rfl, deadDh1_map_corrupted_of_ne kIdx u hNe hst]; rfl

theorem deadDh2_map_corrupted_eq_true_of_eq {S : Setup} (P : Primitives) (sIdx kIdx u : ℕ)
    (V : Bytes) (hEq : (u == kIdx) = true) (hst : KeyIndFgCutoffState S)
    (hT : prinTargetIsV kIdx V hst = true) (u0 : ℕ) (uEntry : PrincipalEntry)
    (hF : hst.base.principals.find? (fun (idx, _) => idx == u) = some (u0, uEntry)) :
    deadDh2 P sIdx kIdx V { hst with base := { hst.base with
      principals := hst.base.principals.map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e)) } } = true := by
  unfold deadDh2
  rw [prinTargetIsV_map_corrupted kIdx u V (hst1 := hst) rfl, hT,
    deadDh1_map_corrupted_eq_true_of_eq kIdx u hEq hst u0 uEntry hF]; rfl

private theorem computeTwoSideOrPairPosPure_erasePrin_lookupSpkSkTake_secret
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (kIdx : ℕ)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows advKeys : List (Bytes × Bytes))
    (u : Nat) (uEntry : PrincipalEntry) (pk : Bytes)
    (huLen : uEntry.secIKA0.length = 32) (huPk : uEntry.ikAPk = P.x25519Base uEntry.secIKA0)
    (hSpks : ∀ kv ∈ spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk)
    (hS : spkBundles.length ≤ S.N_dh)
    (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk') => (sk, P.pow8 pk')))
    (hAdvSkLen : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hSpkReg : (isGameSpk P spkBundles pk || isAdvRegistered P advKeys pk) = true) :
    computeTwoSideOrPairPosPure P (erasePrincipalEntryFg kIdx u uEntry).secIKA0
        (lookupSpkSkTake S P spkBundles advKeyPows pk) uEntry.ikAPk pk =
      mkSecretPosPure P (P.x25519 uEntry.secIKA0 pk) := by
  dsimp only [erasePrincipalEntryFg]
  by_cases hIdx : (u == kIdx) = true
  · simp only [hIdx, ↓reduceIte]
    rcases lookupSpkSkTake_optErase_dichotomy S P none [] spkBundles advKeyPows advKeys pk
      (invToNone hSpks) hS hAdvPows hAdvSkLen hSpkReg with ⟨_, hN, _⟩ | ⟨hLen, hPow⟩
    · cases hN
    · dsimp only [Option.elim_none] at hLen hPow
      rw [computeTwoSideOrPairPosPure_nil_right_len32 P _ uEntry.ikAPk pk hLen, huPk,
        ← hP.toWellFormedPrimitivesδ.x25519_comm uEntry.secIKA0,
        ← hP.toWellFormedPrimitivesδ.x25519_pow8_congr uEntry.secIKA0 pk _
            (hP.pow8_base_len pk _ hPow) (hP.x25519Base_len _) hPow]
  · simp only [Bool.eq_false_iff.mpr hIdx, Bool.false_eq_true, ↓reduceIte]
    exact computeTwoSideOrPairPosPure_left_len32 P uEntry.secIKA0 _ uEntry.ikAPk pk huLen

private theorem prinTargetIsV_of_inv {S : Setup} {P : Primitives} {kIdx : ℕ} {vSk : Bytes}
    {hst : KeyIndFgCutoffState S}
    (hPrins : ∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧
      ((kv.1 == kIdx) = true → kv.2.secIKA0 = vSk)) :
    prinTargetIsV kIdx (P.x25519Base vSk) hst = true :=
  List.all_eq_true.mpr fun ⟨k, e⟩ hM => by
    by_cases hI : (k == kIdx) = true
    · simp only [hI, Bool.not_true, Bool.false_or, beq_iff_eq]
      rw [(hPrins (k, e) hM).2.1, (hPrins (k, e) hM).2.2 hI]
    · simp [Bool.eq_false_iff.mpr hI]

theorem fgStepCoupling_dh2 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx kIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (hDead : deadDh2 P sIdx kIdx (P.x25519Base vSk) hst = false)
    (hInv : FgSimInvDh2 S b P hP sIdx kIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyIndSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadDh2 P sIdx kIdx (P.x25519Base vSk) hst' = false →
      FgSimInvDh2 S b P hP sIdx kIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadDh2 P sIdx kIdx (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImplIk sIdx kIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyIndSimImplIk P P.isValidDhTriple sIdx kIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  let R := FgSlotReps.ofDh2 P hP uSk vSk huSk hvSk
  rw [fgKeyIndSimImplIk_run]
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact fgStepCoupling_cfg S b P hP R false sIdx (noSpkIdx S) uSk none (P.x25519Base vSk)
    (some kIdx) none none (some sIdx) vSk [] [] uSk huSk (fun _ _ => hvSk) (fun _ h => nomatch h)
    (fun _ => ⟨rfl, rfl⟩) (fun _ h => nomatch h) (fun _ => ⟨rfl, spkBundleFlatIdx_ne_noSpkIdx S⟩)
    (deadDh2 P sIdx kIdx (P.x25519Base vSk)) q rem
    ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩ (fun _ _ _ _ => rfl) hst st hDead
    ⟨h1, h2, h3, h4, h5, h6, invToSome h8, invToNone h9, invToNone h10, invToSome h11⟩
    _ _ (by cases q <;> rfl) (by cases q <;> rfl) k1 k2
    (fun r hst' st' hD ⟨a1, a2, a3, a4, a5, a6, a8, a9, a10, a11⟩ =>
      hCont r hst' st' hD ⟨a1, a2, a3, a4, a5, a6, prinTargetIsV_of_inv (invOfSome a8),
        invOfSome a8, invOfNone a9, invOfNone a10, invOfSome a11⟩)
    (fun bundle => P.pow8 bundle.ikB = P.pow8 (P.x25519Base vSk))
    ⟨fun _ _ => by rw [deadDh2_eq_of_prin_sess P sIdx kIdx _ rfl rfl]; exact hDead,
     fun _ hP _ hSe _ => by rw [deadDh2_eq_of_prin_sess P sIdx kIdx _ hP (by rw [hSe])]; exact hDead,
     fun u e hAny hC hTgt => (deadDh2_prin_cons_eq P sIdx kIdx _ (hst1 := hst)
       (hst2 := { hst with base := { hst.base with principals := (u.val, e) :: hst.base.principals } })
       u.val e rfl rfl hAny fun hU => ⟨hTgt kIdx rfl hU, hC⟩).trans hDead,
     fun u u0 entry hF => by
       by_cases hTgt : (u.val == kIdx) = true
       · have hE : (some kIdx == some u.val) = true := by simp [beq_iff_eq.mp hTgt]
         simp only [hE, ↓reduceIte]
         exact fun r => hDeadCont r _ (deadDh2_map_corrupted_eq_true_of_eq P sIdx kIdx u.val _ hTgt hst h7 u0 entry hF)
       · have hNe : (some kIdx == some u.val) = false := by simp [show kIdx ≠ u.val from fun h => hTgt (beq_iff_eq.mpr h.symm)]
         simp only [hNe, Bool.false_eq_true, ↓reduceIte]
         rw [deadDh2_map_corrupted_of_ne P sIdx kIdx u.val _ (Bool.eq_false_iff.mpr hTgt) hst]; exact hDead,
     (fun _ _ _ _ _ h => nomatch h),
     fun sid f hfSid hfIk _ _ =>
       (deadDh2_sess_map_eq P sIdx kIdx _ (hst1 := hst)
         (hst2 := { hst with base := { hst.base with sessions := hst.base.sessions.map (fun s => if s.sid == sid then f s else s) } })
         (fun s => if s.sid == sid then f s else s)
         (fun s => by split_ifs <;> simp [hfSid]) (fun s => by split_ifs <;> simp [hfIk]) rfl rfl).trans hDead,
     fun bundle sid s roCache' hs1 hs2 _ _ =>
       ⟨fun hTgt hNe r => hDeadCont r _ (by
           have hSlot : initSessionSlotIdx sid = sIdx := by simpa using hTgt
           unfold deadDh2 sessDeadIk; unfold prinTargetIsV at h7 ⊢; simp [h7, hs1, hSlot, hs2, hNe]),
        fun hAl => by
           by_cases hT : (initSessionSlotIdx sid == sIdx) = true
           · unfold deadDh2 at hDead ⊢
             have hD1 : deadDh1 kIdx hst = false := by simp only [h7, Bool.true_and, Bool.or_eq_false_iff] at hDead; exact hDead.1
             change (prinTargetIsV kIdx (P.x25519Base vSk) hst && (deadDh1 kIdx hst || sessDeadIk P sIdx (P.x25519Base vSk) _)) = false
             rw [h7, hD1]; unfold sessDeadIk; simp [hs1, hT, hs2, hAl (by simpa using hT)]
           · exact (deadDh2_eq_of_prin_sess P sIdx kIdx _ (hst1 := hst)
               (hst2 := { hst with base := { hst.base with sessions := s :: hst.base.sessions, roCache := roCache' } })
               rfl (by simp [hs1, Bool.eq_false_iff.mpr hT])).trans hDead⟩⟩
    (fun u0 uEntry bundle huMem hKoskT => by
      dsimp only [Option.elim_some, Option.elim_none]
      rcases h8 (u0, uEntry) huMem with ⟨huLen, huPk, _⟩
      have hSpkReg : (isGameSpk P hst.base.spkBundles bundle.spkB || isAdvRegistered P hst.base.advKeys bundle.spkB) = true := by
        unfold koskBundleOk at hKoskT; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKoskT).1).2
      rw [computeTwoSideOrPairPosPure_erasePrin_lookupSpkSkTake_secret S P hP kIdx
        hst.base.spkBundles st.advKeyPows hst.base.advKeys u0 uEntry bundle.spkB huLen huPk
        h9 (validKeyIndEc_lengths_le_fg S P hst.base h6).2.1 h2.2.1 h2.2.2 hSpkReg]
      exact R.sec1 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _))
    (fun ekASk ekAPk opkB? hEkLen => computeOptPosPure_left_len32_fgOptLeftRep P hP.toWellFormedPrimitivesδ uSk ekASk ekAPk hEkLen opkB?)
    (fun _ bundle hPow hKoskT _ hOpkOn =>
      ⟨fgPosRightRep_mkPair_left_of_pow8 P hP.toWellFormedPrimitivesδ uSk vSk bundle.ikB huSk hvSk (hP.pow8_base_len bundle.ikB vSk hPow) hPow,
       fgPosLeftRep_mkPair_left P hP.toWellFormedPrimitivesδ uSk bundle.spkB (onCurveKeyLocal_spk_of_koskBundleOk P _ _ _ _ bundle h9 h2.2.2 hKoskT),
       computeOptPosPure_nil_uSk_fgOptLeftRep P hP.toWellFormedPrimitivesδ uSk bundle.opkB? hOpkOn⟩)
    (fun hdr k0 kEntry kb0 bEntry hkMem hbMem _ hEkOn =>
      ⟨by dsimp only [Option.elim_none]; rw [computeTwoSideOrPairPosPure_nil_right_len32 P _ _ _ (h9 (kb0, bEntry) hbMem).1]; exact R.sec1 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
       computeTwoSideOrPairPosPure_erasePrin_fgPosRightRep P hP kIdx vSk k0 kEntry hdr.ekAPk (h8 (k0, kEntry) hkMem) hEkOn,
       by dsimp only [Option.elim_none]; rw [computeTwoSideOrPairPosPure_nil_right_len32 P _ _ _ (h9 (kb0, bEntry) hbMem).1]; exact R.sec3 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _)⟩)
    (fun _ _ _ _ _ => R.sec4 (some _) fun _ hd => by cases hd; exact hP.toWellFormedPrimitivesδ.x25519_len _ _)

end Proofs.SignalPqxdh.Security.FgGapDh.Ik

/-! ## Case D (`DH4`) -/

namespace Proofs.SignalPqxdh.Security.FgGapDh.Opk

open Proofs.SignalPqxdh.Security.FgGapDh

theorem koskBundleOkTake_eq_of_le (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeyPows advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput)
    (hP : principals.length ≤ S.N_dh) (hS : spkBundles.length ≤ S.N_dh)
    (hO : opkEntries.length ≤ S.N_dh)
    (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) :
    koskBundleOkTake S P principals spkBundles opkEntries advKeyPows bundle =
    koskBundleOk P principals spkBundles opkEntries advKeys bundle :=
  FgGapDh.koskBundleOkTake_eq_of_le S P principals spkBundles opkEntries advKeyPows advKeys bundle hP hS hO hAdvPows

theorem computeOptPosPure_left_len32_fgOptRightRep (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (vSk ekASk ekAPk : Bytes) (hLen : ekASk.length = 32)
    (opkB? : Option (UInt32 × Bytes)) :
    FgOptRightRep P vSk
      (computeOptPosPure P ekASk ekAPk (opkB?.map (fun (_, opkPk) => ([], opkPk))))
      (opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) :=
  FgGapDh.computeOptPosPure_left_len32_fgOptRightRep P hWF vSk ekASk ekAPk hLen opkB?

private theorem deadDh4_map_sessions {S : Setup} (P : Primitives) (sIdx oIdx : ℕ) (V : Bytes)
    (sid : SessionId S) (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hSid : ∀ s, (f s).sid = s.sid) (hOpk : ∀ s, (f s).peerOpkPk? = s.peerOpkPk?)
    (hst : KeyIndFgCutoffState S) :
    deadDh4 P sIdx oIdx V { hst with base := { hst.base with
      sessions := hst.base.sessions.map (fun s => if s.sid == sid then f s else s) } } =
      deadDh4 P sIdx oIdx V hst := by
  unfold deadDh4 opkTargetIsV
  have hF : (hst.base.sessions.map (fun s => if s.sid == sid then f s else s)).find?
        (fun s => initSessionSlotIdx s.sid == sIdx) =
      (hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map
        (fun s => if s.sid == sid then f s else s) := by
    rw [List.find?_map]; congr 1; congr 1; funext s; dsimp only [Function.comp_def]; cases s.sid == sid <;> simp [hSid]
  rw [hF]; cases hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | none => rfl
  | some s => dsimp only [Option.map]; cases s.sid == sid <;> simp [hOpk]

private theorem computeTwoSideOrPairPosPure_eraseOpk_fgPosRightRep
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (oIdx : ℕ)
    (vSk : Bytes) (k : ℕ × ℕ × ℕ) (oEntry : OpkEntry) (pk : Bytes)
    (ho : oEntry.opkSk.length = 32 ∧ oEntry.opkPk = P.x25519Base oEntry.opkSk ∧
      ((opkSlotFlatIdx S k == oIdx) = true → oEntry.opkSk = vSk))
    (hpk : onCurveKeyLocal P pk) :
    FgPosRightRep P vSk
      (computeTwoSideOrPairPosPure P [] (eraseOpkEntryFg S oIdx k oEntry).opkSk pk oEntry.opkPk)
      (P.x25519 oEntry.opkSk pk) := by
  dsimp only [eraseOpkEntryFg]
  by_cases hIdx : (opkSlotFlatIdx S k == oIdx) = true
  · have hSk := ho.2.2 hIdx; have hPk : oEntry.opkPk = P.x25519Base vSk := by rw [ho.2.1, hSk]
    simp only [hIdx, ↓reduceIte, computeTwoSideOrPairPosPure_nil_nil, hPk, hSk]
    exact fgPosRightRep_mkPair_right P hP.toWellFormedPrimitivesδ vSk pk hpk
  · simp only [Bool.eq_false_iff.mpr hIdx, Bool.false_eq_true, ↓reduceIte,
      computeTwoSideOrPairPosPure_nil_right_len32 P oEntry.opkSk pk oEntry.opkPk ho.1]
    exact fgPosRightRep_mkSecret P vSk _ (hP.x25519_len _ _)

private theorem opkTargetIsV_of_inv {S : Setup} {P : Primitives} {oIdx : ℕ} {vSk : Bytes}
    {hst : KeyIndFgCutoffState S}
    (hOpks : ∀ kv ∈ hst.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk ∧
      ((opkSlotFlatIdx S kv.1 == oIdx) = true → kv.2.opkSk = vSk)) :
    opkTargetIsV oIdx (P.x25519Base vSk) hst = true :=
  List.all_eq_true.mpr fun ⟨k, e⟩ hM => by
    by_cases hI : (opkSlotFlatIdx S k == oIdx) = true
    · simp only [hI, Bool.not_true, Bool.false_or, beq_iff_eq]
      rw [(hOpks (k, e) hM).2.1, (hOpks (k, e) hM).2.2 hI]
    · simp [Bool.eq_false_iff.mpr hI]

theorem fgStepCoupling_dh4 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx oIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (hDead : deadDh4 P sIdx oIdx (P.x25519Base vSk) hst = false)
    (hInv : FgSimInvDh4 S b P hP sIdx oIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyIndSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadDh4 P sIdx oIdx (P.x25519Base vSk) hst' = false →
      FgSimInvDh4 S b P hP sIdx oIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadDh4 P sIdx oIdx (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImplOpk sIdx oIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyIndSimImplOpk P P.isValidDhTriple sIdx oIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  let R := FgSlotReps.ofDh4 P hP uSk vSk huSk hvSk
  rw [fgKeyIndSimImplOpk_run]
  rcases hInv with ⟨hBaseEq, hAdvEq, hCache, hFgLen, hAdvLen, hValidEc, hOpkV, hPrins, hSpks, hOpks, hSess⟩
  have hUnch : 𝒟[k1 (.noneResp, hst)] {true} ≤ 𝒟[k2 (.noneResp, st)] {true} :=
    hCont .noneResp hst st hDead ⟨hBaseEq, hAdvEq, hCache, by bound_solve, by bound_solve,
      hValidEc, hOpkV, hPrins, hSpks, hOpks, hSess⟩
  have hRest (q' : KeyIndQuery S) (hq : ∀ u j o, q' ≠ .genOPK u j o) :
      𝒟[(pqxdhKeyIndFgPreImplOpk sIdx oIdx (some uSk) (some vSk) S P q').run hst >>= k1] {true} ≤
        𝒟[fgKeyIndStepPureOpk P P.isValidDhTriple sIdx oIdx S b.q_total
            (P.x25519Base uSk) (P.x25519Base vSk) q' st >>= k2] {true} :=
    fgStepCoupling_cfg S b P hP R false sIdx (noSpkIdx S) uSk none (P.x25519Base vSk)
      none none (some oIdx) (some sIdx) [] [] vSk uSk huSk (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun _ => ⟨rfl, rfl⟩) (fun _ h => nomatch h) (fun _ => ⟨rfl, spkBundleFlatIdx_ne_noSpkIdx S⟩)
      (deadDh4 P sIdx oIdx (P.x25519Base vSk)) q' rem
      ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩ (fun u j o h => absurd h (hq u j o))
      hst st hDead
      ⟨hBaseEq, hAdvEq, hCache, hFgLen, hAdvLen, hValidEc,
        invToNone hPrins, invToNone hSpks, invToSome hOpks, invToSome hSess⟩
      _ _
      (by cases q' with
          | initPrin u => exact congrArg liftFgBase (fgPreInitPrin_false_eq sIdx (some uSk) P u)
          | genOPK u j o => exact absurd rfl (hq u j o)
          | _ => rfl)
      (by cases q' with
          | initPrin u => unfold fgKeyIndStepPureOpk fgKeyIndStepPure; simp
          | genOPK u j o => exact absurd rfl (hq u j o)
          | _ => rfl)
      k1 k2
      (fun r hst' st' hD ⟨a1, a2, a3, a4, a5, a6, a8, a9, a10, a11⟩ =>
        hCont r hst' st' hD ⟨a1, a2, a3, a4, a5, a6, opkTargetIsV_of_inv (invOfSome a10),
          invOfNone a8, invOfNone a9, invOfSome a10, invOfSome a11⟩)
      (fun bundle => ∃ opkId opkPk, bundle.opkB? = some (opkId, opkPk) ∧ P.pow8 opkPk = P.pow8 (P.x25519Base vSk))
      ⟨fun _ _ => by rw [deadDh4_eq_of_opk_sess P sIdx oIdx _ rfl rfl]; exact hDead,
       fun hst' _ _ hSe hO => by
         unfold deadDh4 at hDead ⊢; rw [hSe]
         have hTV : opkTargetIsV oIdx (P.x25519Base vSk) hst' = opkTargetIsV oIdx (P.x25519Base vSk) hst := by
           unfold opkTargetIsV
           simpa only [List.all_map, Function.comp_def] using
             congrArg (List.all · (fun (k, pk) => !(opkSlotFlatIdx S k == oIdx) || (pk == P.x25519Base vSk))) (hO oIdx rfl)
         rw [hTV]; exact hDead,
       fun _ _ _ _ _ => by rw [deadDh4_eq_of_opk_sess P sIdx oIdx _ rfl rfl]; exact hDead,
       fun _ _ _ _ => by dsimp only; rw [deadDh4_eq_of_opk_sess P sIdx oIdx _ rfl rfl]; exact hDead,
       (fun _ _ _ _ _ h => nomatch h),
       fun sid f hSid _ _ hOpk => by rw [deadDh4_map_sessions P sIdx oIdx _ sid f hSid hOpk]; exact hDead,
       fun bundle sid s roCache' hs1 _ _ hs4 =>
         ⟨fun hTgt hNe r => hDeadCont r _ (by
             have hSlot : initSessionSlotIdx sid = sIdx := by simpa using hTgt
             unfold deadDh4; unfold opkTargetIsV at hOpkV ⊢
             rcases Option.eq_none_or_eq_some bundle.opkB? with hOB | ⟨⟨opkId, opkPk⟩, hOB⟩
             · simp [hOpkV, hs1, hSlot, hs4, hOB]
             · have hPowNe : P.pow8 opkPk ≠ P.pow8 (P.x25519Base vSk) := fun h => hNe ⟨opkId, opkPk, hOB, h⟩
               simp [hOpkV, hs1, hSlot, hs4, hOB, hPowNe]),
          fun hAl => by
             by_cases hT : (initSessionSlotIdx sid == sIdx) = true
             · rcases hAl (by simpa using hT) with ⟨opkId, opkPk, hOB, hPow⟩
               unfold deadDh4; unfold opkTargetIsV at hOpkV ⊢; simp [hOpkV, hs1, hT, hs4, hOB, hPow]
             · unfold deadDh4 opkTargetIsV; dsimp only [List.find?]; rw [hs1, Bool.eq_false_iff.mpr hT]; exact hDead⟩⟩
      (fun u0 uEntry bundle huMem _ => by
        dsimp only [Option.elim_none]
        rw [computeTwoSideOrPairPosPure_left_len32 P _ _ _ _ (hPrins (u0, uEntry) huMem).1]
        exact R.sec1 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _))
      (fun ekASk ekAPk opkB? hEkLen => computeOptPosPure_left_len32_fgOptRightRep P hP.toWellFormedPrimitivesδ vSk ekASk ekAPk hEkLen opkB?)
      (fun _ bundle ⟨opkId, opkPk, hOB, hPow⟩ hKoskT hIkOn _ =>
        ⟨fgPosLeftRep_mkPair_left P hP.toWellFormedPrimitivesδ uSk bundle.ikB hIkOn,
         fgPosLeftRep_mkPair_left P hP.toWellFormedPrimitivesδ uSk bundle.spkB (onCurveKeyLocal_spk_of_koskBundleOk P _ _ _ _ bundle hSpks hAdvEq.2.2 hKoskT),
         by rw [hOB]; exact fgPosRightRep_mkPair_left_of_pow8 P hP.toWellFormedPrimitivesδ uSk vSk opkPk huSk hvSk (hP.pow8_base_len opkPk vSk hPow) hPow⟩)
      (fun hdr k0 kEntry kb0 bEntry hkMem hbMem _ _ =>
        ⟨by dsimp only [Option.elim_none]; rw [computeTwoSideOrPairPosPure_nil_right_len32 P _ _ _ (hSpks (kb0, bEntry) hbMem).1]; exact R.sec1 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
         by dsimp only [Option.elim_none]; rw [computeTwoSideOrPairPosPure_nil_right_len32 P _ _ _ (hPrins (k0, kEntry) hkMem).1]; exact R.sec2 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
         by dsimp only [Option.elim_none]; rw [computeTwoSideOrPairPosPure_nil_right_len32 P _ _ _ (hSpks (kb0, bEntry) hbMem).1]; exact R.sec3 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _)⟩)
      (fun hdr ko0 oEntry hoMem hEkOn =>
        computeTwoSideOrPairPosPure_eraseOpk_fgPosRightRep P hP S oIdx vSk ko0 oEntry hdr.ekAPk (hOpks (ko0, oEntry) hoMem) hEkOn)
  cases q with
  | genOPK u j o =>
    have hOpkAnyEq : st.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) =
        hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) := by
      rw [hBaseEq]; exact any_idx_eraseOpkEntriesFg S oIdx (u.val, j.val, o.val) hst.base.opkEntries
    unfold pqxdhKeyIndFgPreImplOpk fgPreGenOPK liftFgBase fgKeyIndStepPureOpk fgGenOPKPureOpk
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hOpkAnyEq, bind_assoc, pure_bind]
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    swap; · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    refine evalDist_bind_preSim_optScalar P (opkFlatIdx S u j o == oIdx) (some vSk) (P.x25519Base vSk)
      (fun _ h => by cases h; exact ⟨hvSk, rfl⟩) (fun h => nomatch h) fun _ opkSk _ hLen hPkEq hSimEq hEqV => ?_
    rw [hPkEq, hSimEq]
    let oEntry : OpkEntry := { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false }
    have hOpks' : ∀ kv ∈ ((u.val, j.val, o.val), oEntry) :: hst.base.opkEntries,
        kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk ∧
        ((opkSlotFlatIdx S kv.1 == oIdx) = true → kv.2.opkSk = vSk) :=
      fun kv hkv => (List.mem_cons.mp hkv).elim
        (fun h => h ▸ ⟨hLen, rfl, fun hI => hEqV vSk rfl hI⟩) (hOpks kv)
    have hOpkV' := opkTargetIsV_of_inv (hst := { hst with base := { hst.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: hst.base.opkEntries } }) hOpks'
    refine hCont (.pkResp _) _ _ (by unfold deadDh4 at hDead ⊢; rw [hOpkV']; rw [hOpkV] at hDead; exact hDead)
      ⟨?_, hAdvEq, hCache, by dsimp; bound_solve, by dsimp; bound_solve,
        ⟨hValidEc.1, hValidEc.2.1, (validOpkEntries_cons S u j o _ hst.base.opkEntries hValidEc.2.2.1 hAny).1, hValidEc.2.2.2⟩,
        hOpkV', hPrins, hSpks, hOpks', hSess⟩
    rw [hBaseEq]; simp only [eraseStateFgOpk, eraseOpkEntriesFg, eraseOpkEntryFg, List.map]
    by_cases hI : opkFlatIdx S u j o = oIdx <;>
      simp [show opkSlotFlatIdx S (u.val, j.val, o.val) = opkFlatIdx S u j o from rfl, hI]
  | _ => exact hRest _ fun _ _ _ h => by cases h

end Proofs.SignalPqxdh.Security.FgGapDh.Opk
