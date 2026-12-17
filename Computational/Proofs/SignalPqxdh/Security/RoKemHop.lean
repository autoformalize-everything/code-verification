/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.RoKemHopB -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ProbabilityTheory ENNReal
open scoped BigOperators
open SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure support_map
  Set.mem_singleton_iff Set.mem_image pure_bind bind_assoc

theorem map_base_runKeyIndShCrInitiate_false (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (hst : KeyIndShCrState S) :
    (Prod.map id ShCrState.base <$> (runKeyIndShCrInitiate false S P sid u bundle).run hst) =
      (runKeyIndInitiate true S P sid u bundle).run hst.base := by
  change (Prod.map id ShCrState.base <$>
    runShCrInitiate2 P KeyIndState.principals KeyIndResponse.noneResp
      (preCheckKeyInd S P sid u bundle) sid bundle (finishKeyIndBase S P sid bundle) hst) = _
  unfold runShCrInitiate2 preCheckKeyInd checkBundleSigs finishKeyIndBase applyShCrFinish runKeyIndInitiate
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hst.base.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases List.find? (fun x => x.1 == u.val) hst.base.principals with
    | none => simp [StateT.run_pure, Prod.map]
    | some uPair =>
      rcases uPair with ⟨_, uEntry⟩; dsimp only
      cases (!koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle)
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, map_bind, bind_assoc, pure_bind]
        refine bind_congr fun _ => bind_congr fun kemCoins => ?_
        cases (P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp [StateT.run_pure, Prod.map]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases P.kemEncaps bundle.pqspkB kemCoins with
          | none => simp [StateT.run_pure, Prod.map]
          | some kp =>
            rcases kp with ⟨_, _⟩; dsimp only
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
            refine bind_congr fun roOut => ?_
            rcases roOut with ⟨_, _⟩; dsimp only
            cases keyIndPartnerRandKey? P hst.base.respSessions _ with
            | some _ =>
              dsimp only; simp only [StateT.run_bind, map_pure]
              cases findHonestPrincipal P hst.base.principals bundle.ikB <;>
                simp [StateT.run_set, StateT.run_pure, Prod.map]
            | none =>
              dsimp only
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
              exact bind_congr fun _ => by
                cases findHonestPrincipal P hst.base.principals bundle.ikB <;>
                  simp [StateT.run_set, StateT.run_pure, Prod.map]
      · simp [StateT.run_pure, Prod.map]
  · simp [StateT.run_pure, Prod.map]

theorem map_base_pqxdhKeyIndShCrImpl_false (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    (Prod.map id ShCrState.base <$> (pqxdhKeyIndShCrImpl false S P q).run hst) =
      (pqxdhKeyIndImpl true S P q).run hst.base := by
  cases q with
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndShCrImpl pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact map_base_runKeyIndShCrInitiate_false S P (.sendOPK u i) u bundle hst
    · simp [StateT.run_pure, Prod.map]
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndShCrImpl pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact map_base_runKeyIndShCrInitiate_false S P (.sendNoOPK u i) u bundle hst
    · simp [StateT.run_pure, Prod.map]
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    exact map_base_runShCrAcceptGeneric P KeyIndState.spkBundles isNoneKeyIndResp _ k j hdr hst
  | _ => exact map_base_liftShCrBase (pqxdhKeyIndImpl true S P _) hst

/-! ## Slot index and black-box `KemShCr` reduction -/

@[expose] def bundleSlotIndex (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) : Nat :=
  u.val * S.N_recv + j.val

theorem bundleSlotIndex_lt (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) :
    bundleSlotIndex S u j < S.N_spk_tot :=
  pair_flat_lt u.isLt j.isLt

theorem finishKeyIndBase_validKeyIndEc (S : Setup) (P : Primitives)
    (sid : SessionId S) (hSend : IsSendSessionId S sid)
    (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt : Bytes) (st : KeyIndState S)
    (hV : ValidKeyIndEcC S P st) (hFresh : st.sessions.any (fun e => e.sid == sid) = false)
    (out : KeyIndResponse × Option (KeyIndState S))
    (hout : out ∈ support (finishKeyIndBase S P sid bundle uEntry ekASk ss kemCt st)) :
    ∀ base', out.2 = some base' → ValidKeyIndEcC S P base' := by
  intro base' hbase
  rcases hV with ⟨⟨hVP, hVS, hVO, hVSess⟩, hAdv, hR⟩
  have hFresh' : ((sessPksKeyInd S st).map Prod.fst).any (fun s => s == sid) = false := by
    simpa [sessPksKeyInd, List.any_map, Function.comp_def] using hFresh
  have hCons := (validSessionIds_cons S sid ((sessPksKeyInd S st).map Prod.fst) hSend hVSess hFresh').1
  unfold finishKeyIndBase at hout; dsimp only at hout
  simp only [MonadAttach.mem_support_bind] at hout
  rcases hout with ⟨⟨_, _⟩, _, hout⟩; dsimp only at hout
  split at hout <;> (supp_norm; exact ⟨⟨hVP, hVS, hVO, by simpa [sessPksKeyInd] using hCons⟩, hAdv, hR⟩)

theorem postKem2_validKeyIndEc_and_recvKemRecs (S : Setup) (P : Primitives)
    (sid : SessionId S) (hSend : IsSendSessionId S sid)
    (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (hst : KeyIndShCrState S) (ss kemCt : Bytes)
    (hV : ValidKeyIndEcC S P hst.base) (hFresh : hst.base.sessions.any (fun e => e.sid == sid) = false) :
    ∀ y ∈ support (postKem2 sid bundle uEntry (finishKeyIndBase S P sid bundle) hst ss kemCt),
      ValidKeyIndEcC S P y.2.base ∧ y.2.recvKemRecs = hst.recvKemRecs := fun y hy => by
  unfold postKem2 at hy; simp only [MonadAttach.mem_support_bind, support_map, Set.mem_image] at hy
  rcases hy with ⟨ekASk, _, ⟨resp, none | base'⟩, hout, rfl⟩
  · exact ⟨hV, rfl⟩
  · exact ⟨finishKeyIndBase_validKeyIndEc S P sid hSend bundle uEntry ekASk ss kemCt hst.base hV hFresh
      (resp, some base') hout base' rfl, rfl⟩

private theorem preCheckKeyInd_sessions_fresh {S : Setup} {P : Primitives} {sid : SessionId S}
    {u : Fin S.N_id} {bundle : PreKeyBundleInput} {st : KeyIndState S} {uEntry : PrincipalEntry}
    (hPre : preCheckKeyInd S P sid u bundle st = some uEntry) :
    st.sessions.any (fun e => e.sid == sid) = false := by
  unfold preCheckKeyInd at hPre
  cases h : st.sessions.any (fun e => e.sid == sid)
  · rfl
  · rw [h] at hPre; simp at hPre

private theorem runKeyIndShCrInitiate_validKeyIndEc_and_recvKemRecs (embedTarget : Bool)
    (S : Setup) (P : Primitives) (sid : SessionId S) (hSend : IsSendSessionId S sid)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (hst : KeyIndShCrState S)
    (hV : ValidKeyIndEcC S P hst.base) :
    ∀ x ∈ support ((runKeyIndShCrInitiate embedTarget S P sid u bundle).run hst),
      ValidKeyIndEcC S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := fun x hx => by
  rcases mem_support_runShCrInitiate2 P KeyIndState.principals KeyIndResponse.noneResp
      (preCheckKeyInd S P sid u bundle) sid bundle (finishKeyIndBase S P sid bundle) hst x hx with
    ⟨rfl, _⟩ | ⟨uEntry, hPre, _, rfl | ⟨ekASk, ss, kemCt, ⟨resp, none | base'⟩, hout, rfl⟩⟩
  · exact ⟨hV, by bound_solve⟩
  · exact ⟨hV, by bound_solve⟩
  · exact ⟨hV, by dsimp only [applyShCrFinish]; bound_solve⟩
  · exact ⟨finishKeyIndBase_validKeyIndEc S P sid hSend bundle uEntry ekASk ss kemCt hst.base hV
      (preCheckKeyInd_sessions_fresh hPre) (resp, some base') hout base' rfl,
      by dsimp only [applyShCrFinish]; bound_solve⟩

theorem pqxdhKeyIndShCrCachedImpl_validKeyIndEc_and_recvKemRecs (embedTarget : Bool)
    (S : Setup) (P : Primitives) (gq : KeyIndQuery S) (hst : KeyIndShCrState S)
    (hV : ValidKeyIndEcC S P hst.base) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl embedTarget S P gq).run hst),
      ValidKeyIndEcC S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := by
  intro x hx
  cases gq with
  | genSPK u j =>
    dsimp only [pqxdhKeyIndShCrCachedImpl, runKeyIndShCrGenSPK, runShCrGenSPKGeneric, StateT.run] at hx
    have hVcons : ∀ bEntry, hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false →
        ValidKeyIndEcC S P { hst.base with spkBundles := ((u.val, j.val), bEntry) :: hst.base.spkBundles } :=
      fun _ hF => ⟨⟨hV.1.1, (validSpkBundles_cons S u j _ hst.base.spkBundles hV.1.2.1 hF).1, hV.1.2.2.1, hV.1.2.2.2⟩, hV.2⟩
    let setB : KeyIndState S → _ → KeyIndState S := fun st bs => { st with spkBundles := bs }
    have hBase : ∀ x ∈ support ((liftShCrBase (genSpkBaseGeneric P KeyIndState.principals KeyIndState.spkBundles
        setB KeyIndResponse.noneResp KeyIndResponse.bundleResp u j)).run hst),
        ValidKeyIndEcC S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := fun x hx => by
      unfold liftShCrBase StateT.run at hx; supp_norm; refine ⟨?_, by bound_solve⟩
      rcases mem_support_genSpkBaseGeneric P _ _ _ _ _ u j hst.base _ ‹_› with heq | ⟨_, _, _, _, _, _, hF, heq⟩
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩; exact hV
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩; exact hVcons _ hF
    have hTarget : ∀ x ∈ support ((genSpkTargetGeneric P KeyIndState.principals KeyIndState.spkBundles
        setB KeyIndResponse.noneResp KeyIndResponse.bundleResp u j).run hst),
        ValidKeyIndEcC S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := fun x hx => by
      rcases mem_support_genSpkTargetGeneric P _ _ _ _ _ u j hst x hx with rfl | ⟨_, _, _, _, hF, rfl⟩
      · exact ⟨hV, by bound_solve⟩
      · exact ⟨hVcons _ hF, by bound_solve⟩
    revert hx; cases embedTarget
    · exact hBase x
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hst.targetBIdx? with
      | none => exact hBase x
      | some _ => dsimp only; split_ifs; exact hTarget x; exact hBase x
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl] at hx; split_ifs at hx
    · supp_norm; exact ⟨hV, by bound_solve⟩
    · exact runKeyIndShCrInitiate_validKeyIndEc_and_recvKemRecs embedTarget S P (.sendOPK u i) trivial u bundle hst hV x hx
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl] at hx; split_ifs at hx
    · supp_norm; exact ⟨hV, by bound_solve⟩
    · exact runKeyIndShCrInitiate_validKeyIndEc_and_recvKemRecs embedTarget S P (.sendNoOPK u i) trivial u bundle hst hV x hx
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    dsimp only [pqxdhKeyIndShCrCachedImpl] at hx; unfold runShCrAcceptGeneric at hx
    simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
    unfold liftShCrBase StateT.run at hy; supp_norm
    have hVz := pqxdhKeyIndCachedImpl_validKeyIndEcC_step true S P _ hst.base hV _ ‹_›
    rcases mem_support_recordAcceptKemGeneric P KeyIndState.spkBundles isNoneKeyIndResp k j hdr _ _ x hx with
      rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨hVz, by list_solve⟩
  | _ =>
    dsimp only [pqxdhKeyIndShCrCachedImpl, liftKeyIndShCrBase, liftShCrBase, StateT.run] at hx; supp_norm
    exact ⟨pqxdhKeyIndCachedImpl_validKeyIndEcC_step true S P _ hst.base hV _ ‹_›, by bound_solve⟩

theorem simulateQ_liftShCrBasePrim {S : Setup} {Base α : Type} (P : Primitives)
    (m : StateT Base (OracleComp PrimBaseSpec) α) (mP : StateT Base ProbComp α) (hst : ShCrState S Base)
    (hm : simulateQ (primBaseImpl P) (m.run hst.base) = mP.run hst.base) :
    simulateQ (primBaseImpl P) ((liftShCrBasePrim m).run hst) = (liftShCrBase mP).run hst := by
  unfold liftShCrBasePrim liftShCrBase StateT.run; simp only [simulateQ_bind, simulateQ_pure, hm]

theorem simulateQ_recordAcceptKemGenericPrim {S : Setup} {Base Resp : Type} (P : Primitives)
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry)) (isNoneResp : Resp → Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr) (out : Resp) (hst : ShCrState S Base) :
    simulateQ (primBaseImpl P) ((recordAcceptKemGenericPrim getBundles isNoneResp k j hdr out).run hst) =
      (recordAcceptKemGeneric P getBundles isNoneResp k j hdr out).run hst := by
  dsimp only [recordAcceptKemGenericPrim, recordAcceptKemGeneric, StateT.run]; split_ifs
  · rfl
  · cases (getBundles hst.base).find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some bp =>
      rcases bp with ⟨_, bEntry⟩; dsimp only
      rw [simulateQ_bind, simulateQ_primQ_kemDecaps, pure_bind]
      cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> rfl

theorem simulateQ_runKeyIndShCrAcceptPrim (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr) (gq : KeyIndQuery S)
    (hst : KeyIndShCrState S) (hV : ValidKeyIndEcC S P hst.base) :
    simulateQ (primBaseImpl P) ((runKeyIndShCrAcceptPrim S k j hdr gq).run hst) =
      (runShCrAcceptGeneric P KeyIndState.spkBundles isNoneKeyIndResp
        (pqxdhKeyIndCachedImpl true S P gq) k j hdr).run hst := by
  rcases validKeyIndEc_lengths_le S P hst.base hV.1 with ⟨hPrin, hSpk, hOpk, hSess⟩
  unfold runKeyIndShCrAcceptPrim runShCrAcceptGeneric
  simp only [StateT.run_bind, simulateQ_bind,
    simulateQ_liftShCrBasePrim P _ _ hst
      (simulateQ_pqxdhKeyIndImplPrim true S P hP gq hst.base hPrin hSpk hOpk hSess
        (validKeyIndResp_length_le S hst.base hV.2.2) hV.2.1)]
  exact bind_congr fun x => simulateQ_recordAcceptKemGenericPrim P KeyIndState.spkBundles isNoneKeyIndResp k j hdr x.1 x.2

theorem simulateQ_genSpkTargetKeyIndPrim (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hst : KeyIndShCrState S) :
    simulateQ (primBaseImpl P) ((genSpkTargetKeyIndPrim S u j).run hst) =
      (genSpkTargetGeneric P KeyIndState.principals KeyIndState.spkBundles
        (fun st bs => { st with spkBundles := bs })
        KeyIndResponse.noneResp KeyIndResponse.bundleResp u j).run hst := by
  dsimp only [genSpkTargetKeyIndPrim, genSpkTargetGeneric, StateT.run]; split_ifs
  · rfl
  · cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rfl
    | some p =>
      rcases p with ⟨_, _⟩; dsimp only
      simp only [simulateQ_bind, simulateQ_embedUnif, mkSpkBundlePair]; congr 1

theorem simulateQ_runKeyIndShCrGenSPKPrim (embedTarget : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hst : KeyIndShCrState S) (hV : ValidKeyIndEcC S P hst.base) :
    simulateQ (primBaseImpl P) ((runKeyIndShCrGenSPKPrim embedTarget S u j).run hst) =
      (runKeyIndShCrGenSPK embedTarget S P u j).run hst := by
  rcases validKeyIndEc_lengths_le S P hst.base hV.1 with ⟨hPrin, hSpk, hOpk, hSess⟩
  dsimp only [runKeyIndShCrGenSPKPrim, runKeyIndShCrGenSPK, runShCrGenSPKGeneric, StateT.run]
  have hBase := simulateQ_liftShCrBasePrim P _ _ hst
    (simulateQ_pqxdhKeyIndImplPrim true S P hP (.genSPK u j) hst.base hPrin hSpk hOpk hSess
      (validKeyIndResp_length_le S hst.base hV.2.2) hV.2.1)
  split_ifs
  · exact hBase
  · cases hst.targetBIdx? with
    | none => exact hBase
    | some _ => dsimp only; split_ifs; exact simulateQ_genSpkTargetKeyIndPrim S P u j hst; exact hBase

theorem simulateQ_preCheckKeyIndPrim (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : KeyIndState S)
    (hV : ValidKeyIndEcC S P st) :
    simulateQ (primBaseImpl P) (preCheckKeyIndPrim S sid u bundle st) =
      pure (preCheckKeyInd S P sid u bundle st) := by
  rcases validKeyIndEc_lengths_le S P st hV.1 with ⟨hPrin, hSpk, hOpk, _⟩
  unfold preCheckKeyIndPrim preCheckKeyInd
  cases st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rfl
    | some p =>
      rcases p with ⟨_, _⟩; dsimp only
      rw [simulateQ_bind, simulateQ_koskBundleOkPrim S P st.principals st.spkBundles st.opkEntries st.advKeys bundle
        hPrin hSpk hOpk hV.2.1, pure_bind]
      split_ifs <;> rfl
  · rfl

theorem simulateQ_checkBundleSigsPrim (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (bundle : PreKeyBundleInput) (hPrin : principals.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (checkBundleSigsPrim S principals bundle) =
      pure (checkBundleSigs P principals bundle) := by
  unfold checkBundleSigsPrim checkBundleSigs
  rw [simulateQ_bind, simulateQ_resolveSigPkPrim S P principals bundle.ikB hPrin, pure_bind]; rfl

theorem simulateQ_finishKeyIndBasePrim (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt : Bytes) (st : KeyIndState S) (hV : ValidKeyIndEcC S P st) :
    simulateQ (primBaseImpl P) (finishKeyIndBasePrim S sid bundle uEntry ekASk ss kemCt st) =
      finishKeyIndBase S P sid bundle uEntry ekASk ss kemCt st := by
  rcases validKeyIndEc_lengths_le S P st hV.1 with ⟨hPrin, hSpk, hOpk, _⟩
  have hResp := validKeyIndResp_length_le S st hV.2.2
  unfold finishKeyIndBasePrim finishKeyIndBase; simp only [simulateQ_bind]
  rw [simulateQ_primQ_x25519Base, pure_bind, simulateQ_primQ_x25519, pure_bind,
      simulateQ_primQ_x25519, pure_bind, simulateQ_primQ_x25519, pure_bind,
      simulateQ_primQ_x25519, pure_bind]
  have h_dh4 : (bundle.opkB?.map (fun _ => P.x25519 ekASk (bundle.opkB?.map Prod.snd |>.getD []))) =
      bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk) := by cases bundle.opkB? <;> rfl
  rw [h_dh4, simulateQ_evalHkdfOrRoPrim]
  refine bind_congr fun ⟨_, _⟩ => ?_
  rw [simulateQ_isHonestUncorruptedPeerPrim S P st.principals bundle.ikB hPrin, pure_bind,
      simulateQ_checkBundleProvenancePrim S P st.principals st.spkBundles st.opkEntries bundle hPrin hSpk hOpk,
      pure_bind, List.take_of_length_le hResp,
      simulateQ_findMPrim P _ (fun r => keyIndPartner P _ r) (fun r => simulateQ_keyIndPartnerPrim P _ r) st.respSessions,
      pure_bind]
  unfold keyIndPartnerRandKey?
  cases st.respSessions.find? (fun r => keyIndPartner P _ r) with
  | some _ =>
    dsimp only [Option.map]; simp only [pure_bind, simulateQ_bind, simulateQ_pure]
    rw [simulateQ_findHonestPrincipalPrim S P st.principals bundle.ikB hPrin, pure_bind]; rfl
  | none =>
    dsimp only [Option.map]; simp only [simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]
    exact bind_congr fun _ => by rw [simulateQ_findHonestPrincipalPrim S P st.principals bundle.ikB hPrin, pure_bind]; rfl

theorem simulateQ_postKemKeyIndPrim (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (hst : KeyIndShCrState S) (ss kemCt : Bytes) (hV : ValidKeyIndEcC S P hst.base) :
    simulateQ (primBaseImpl P) (postKemKeyIndPrim S sid bundle uEntry hst ss kemCt) =
      postKem2 sid bundle uEntry (finishKeyIndBase S P sid bundle) hst ss kemCt := by
  unfold postKemKeyIndPrim postKem2
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_embedUnif,
    simulateQ_finishKeyIndBasePrim S P sid bundle uEntry _ ss kemCt hst.base hV, map_eq_bind_pure_comp]; rfl

theorem simulateQ_runKeyIndShCrInitiatePrim (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hst : KeyIndShCrState S) (hV : ValidKeyIndEcC S P hst.base) :
    simulateQ (primBaseImpl P) ((runKeyIndShCrInitiatePrim S sid u bundle).run hst) =
      (runKeyIndShCrInitiate true S P sid u bundle).run hst := by
  rcases validKeyIndEc_lengths_le S P hst.base hV.1 with ⟨hPrin, _, _, _⟩
  dsimp only [runKeyIndShCrInitiatePrim, runKeyIndShCrInitiate, runShCrInitiate2, StateT.run]
  rw [simulateQ_bind, simulateQ_preCheckKeyIndPrim S P sid u bundle hst.base hV, pure_bind]
  cases preCheckKeyInd S P sid u bundle hst.base with
  | none => rfl
  | some uEntry =>
    dsimp only; simp only [simulateQ_bind, simulateQ_embedUnif]
    refine bind_congr fun ekASk => bind_congr fun kemCoins => ?_
    rw [simulateQ_checkBundleSigsPrim S P hst.base.principals bundle hPrin, pure_bind]
    split_ifs
    · rfl
    · rw [simulateQ_bind, simulateQ_primQ_kemEncaps, pure_bind]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => rfl
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩; dsimp only
        rw [simulateQ_bind, simulateQ_finishKeyIndBasePrim S P sid bundle uEntry ekASk ss kemCt hst.base hV,
          map_eq_bind_pure_comp]; rfl

theorem simulateQ_pqxdhKeyIndShCrPrimImpl (embedTarget : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (gq : KeyIndQuery S) (hst : KeyIndShCrState S)
    (hV : ValidKeyIndEcC S P hst.base) :
    simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrPrimImpl embedTarget S gq).run hst) =
      (pqxdhKeyIndShCrCachedImpl embedTarget S P gq).run hst := by
  rcases validKeyIndEc_lengths_le S P hst.base hV.1 with ⟨hPrin, hSpk, hOpk, hSess⟩
  cases gq with
  | genSPK u j => exact simulateQ_runKeyIndShCrGenSPKPrim embedTarget S P hP u j hst hV
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrPrimImpl, pqxdhKeyIndShCrCachedImpl]; split_ifs
    · rfl
    · exact simulateQ_runKeyIndShCrInitiatePrim S P (.sendOPK u i) u bundle hst hV
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrPrimImpl, pqxdhKeyIndShCrCachedImpl]; split_ifs
    · rfl
    · exact simulateQ_runKeyIndShCrInitiatePrim S P (.sendNoOPK u i) u bundle hst hV
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr => exact simulateQ_runKeyIndShCrAcceptPrim S P hP k j hdr _ hst hV
  | _ =>
    exact simulateQ_liftShCrBasePrim P _ _ hst
      (simulateQ_pqxdhKeyIndImplPrim true S P hP _ hst.base hPrin hSpk hOpk hSess
        (validKeyIndResp_length_le S hst.base hV.2.2) hV.2.1)

theorem simulateQ_extractCollidingKemCtPrim (N : ℕ) (P : Primitives)
    (pk sk chosenPk ct ss : Bytes) (recvRecs : List RecvKemRecord) (hLen : recvRecs.length ≤ N) :
    simulateQ (primBaseImpl P) (extractCollidingKemCtPrim N pk sk chosenPk ct ss recvRecs) =
      pure (extractCollidingKemCt P pk sk chosenPk ct ss recvRecs) := by
  unfold extractCollidingKemCtPrim extractCollidingKemCt
  rw [List.take_of_length_le hLen, simulateQ_bind,
      simulateQ_findMPrim P _ (fun r => isWinningKemShCrCt P pk sk chosenPk ct ss r.kemCt) (fun _ => rfl) recvRecs,
      pure_bind]
  cases recvRecs.find? (fun r => isWinningKemShCrCt P pk sk chosenPk ct ss r.kemCt) <;> rfl

@[expose] def PausedShCrData.toPaused {S : Setup} (P : Primitives)
    (d : PausedShCrData S) : PausedShCrKem S (KeyIndState S) where
  bundle := d.bundle
  resume := fun ss kemCt =>
    postKem2 d.sid d.bundle d.uEntry (finishKeyIndBase S P d.sid d.bundle) d.hst ss kemCt >>= fun y =>
      (simulateQ (liftUnifImpl (pqxdhKeyIndShCrCachedImpl true S P)) (d.cont y.1)).run y.2

abbrev _root_.SignalPqxdh.Security.RoKem.PausedShCrData.toPaused {S : Setup} (P : Primitives)
    (d : PausedShCrData S) : PausedShCrKem S (KeyIndState S) :=
  PausedShCrData.toPaused P d

@[simp] theorem PausedShCrData.toPaused_bundle {S : Setup} (P : Primitives)
    (d : PausedShCrData S) : (PausedShCrData.toPaused P d).bundle = d.bundle := rfl

abbrev tryPauseKeyIndBranch (S : Setup) (P : Primitives) (sIdx : Nat) (sid : SessionId S)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (cont : KeyIndResponse → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) : Option (PausedShCrData S) :=
  match preCheckKeyInd S P sid u bundle hst.base with
  | none => none
  | some uEntry =>
    if !checkBundleSigs P hst.base.principals bundle then none
    else if hst.sendCount == sIdx then
      some { sid := sid, bundle := bundle, uEntry := uEntry, hst := hst, cont := cont }
    else none

@[expose] def tryPauseKeyIndQueryData (S : Setup) (P : Primitives) (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) : Option (PausedShCrData S) :=
  match gq, cont with
  | .initiateOPK u i bundle, cont =>
    if bundle.opkB?.isNone then none else tryPauseKeyIndBranch S P sIdx (.sendOPK u i) u bundle cont hst
  | .initiateNoOPK u i bundle, cont =>
    if bundle.opkB?.isSome then none else tryPauseKeyIndBranch S P sIdx (.sendNoOPK u i) u bundle cont hst
  | _, _ => none

theorem simulateQ_tryPauseKeyIndQueryPrim (S : Setup) (P : Primitives) (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (hV : ValidKeyIndEcC S P hst.base) :
    simulateQ (primBaseImpl P) (tryPauseKeyIndQueryPrim S sIdx gq cont hst) =
      pure (tryPauseKeyIndQueryData S P sIdx gq cont hst) := by
  rcases validKeyIndEc_lengths_le S P hst.base hV.1 with ⟨hPrin, _, _, _⟩
  have hStep : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (c),
      simulateQ (primBaseImpl P) (do
        match ← preCheckKeyIndPrim S sid u bundle hst.base with
        | none => return none
        | some uEntry =>
          let sigOk ← checkBundleSigsPrim S hst.base.principals bundle
          if !sigOk then return none
          else if hst.sendCount == sIdx then
            return some { sid := sid, bundle := bundle, uEntry := uEntry, hst := hst, cont := c }
          else return none) =
      pure (tryPauseKeyIndBranch S P sIdx sid u bundle c hst) := fun sid u bundle c => by
    rw [simulateQ_bind, simulateQ_preCheckKeyIndPrim S P sid u bundle hst.base hV, pure_bind]
    unfold tryPauseKeyIndBranch
    cases preCheckKeyInd S P sid u bundle hst.base with
    | none => rfl
    | some _ => dsimp only; rw [simulateQ_bind, simulateQ_checkBundleSigsPrim S P hst.base.principals bundle hPrin, pure_bind]; split_ifs <;> rfl
  cases gq with
  | initiateOPK u i bundle =>
    dsimp only [tryPauseKeyIndQueryPrim, tryPauseKeyIndQueryData]
    cases bundle.opkB?.isNone <;> [exact hStep (.sendOPK u i) u bundle cont; rfl]
  | initiateNoOPK u i bundle =>
    dsimp only [tryPauseKeyIndQueryPrim, tryPauseKeyIndQueryData]
    cases bundle.opkB?.isSome <;> [exact hStep (.sendNoOPK u i) u bundle cont; rfl]
  | _ => rfl

theorem tryPauseKeyIndQueryData_some_props (S : Setup) (P : Primitives) (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (d : PausedShCrData S)
    (hSome : tryPauseKeyIndQueryData S P sIdx gq cont hst = some d) :
    d.hst = hst ∧ IsSendSessionId S d.sid ∧
    d.hst.base.sessions.any (fun e => e.sid == d.sid) = false ∧
    (∀ f, (∀ out, IsQueryBoundP (cont out) (fun q => isGameQuery q = true) f) →
      ∀ out, IsQueryBoundP (d.cont out) (fun q => isGameQuery q = true) f) := by
  have hBranch : ∀ sid (hSend : IsSendSessionId S sid) u bundle (b : Bool) c,
      (if b then none else tryPauseKeyIndBranch S P sIdx sid u bundle c hst) = some d →
      d.hst = hst ∧ IsSendSessionId S d.sid ∧ d.hst.base.sessions.any (fun e => e.sid == d.sid) = false ∧
      (∀ f, (∀ out, IsQueryBoundP (c out) (fun q => isGameQuery q = true) f) →
        ∀ out, IsQueryBoundP (d.cont out) (fun q => isGameQuery q = true) f) := fun sid hSend u bundle b c h => by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, tryPauseKeyIndBranch] at h
      cases hPre : preCheckKeyInd S P sid u bundle hst.base <;> rw [hPre] at h
      · cases h
      · dsimp only at h; split_ifs at h; injection h with hd; subst hd
        exact ⟨rfl, hSend, preCheckKeyInd_sessions_fresh hPre, fun _ hf => hf⟩
    · simp at h
  cases gq with
  | initiateOPK u i bundle => exact hBranch (.sendOPK u i) trivial u bundle _ cont hSome
  | initiateNoOPK u i bundle => exact hBranch (.sendNoOPK u i) trivial u bundle _ cont hSome
  | _ => cases hSome

@[expose] def ValidPausedShCrData (S : Setup) (P : Primitives) (N : ℕ) (d : PausedShCrData S) : Prop :=
  ValidKeyIndEcC S P d.hst.base ∧ IsSendSessionId S d.sid ∧
  d.hst.base.sessions.any (fun e => e.sid == d.sid) = false ∧
  ∃ f, d.hst.recvKemRecs.length + f ≤ N ∧
    ∀ out, IsQueryBoundP (d.cont out) (fun q => isGameQuery q = true) f

theorem mul_toReal_sampleIndexRange_bind_eq_sum (N : ℕ) (f : ℕ → ProbComp Bool) :
    (N : ℝ) * (𝒟[sampleIndexRange N >>= f] {true}).toReal =
      ∑ k ∈ Finset.range N, (𝒟[f k] {true}).toReal := by
  unfold sampleIndexRange
  split_ifs with h
  · let : NeZero N := ⟨Nat.ne_of_gt h⟩
    let : MeasurableSpace (Fin N) := ⊤
    simp only [bind_assoc, pure_bind]
    have hDist : 𝒟[($ᵗ (Fin N) : ProbComp (Fin N)) >>= fun k => f k.val] {true} =
        ∑ k ∈ Finset.range N, 𝒟[f k] {true} * (N : ℝ≥0∞)⁻¹ := by
      rw [evalDist_bind_of_discrete,
        MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true) (Measurable.of_discrete).aemeasurable,
        MeasureTheory.lintegral_fintype]
      simp_rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range (fun k => 𝒟[f k] {true} * (N : ℝ≥0∞)⁻¹) N
    have hfin : ∀ k ∈ Finset.range N, 𝒟[f k] {true} * (N : ℝ≥0∞)⁻¹ ≠ ⊤ := fun k _ =>
      ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ {true})
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    rw [hDist, ENNReal.toReal_sum hfin,
      Finset.sum_congr rfl fun k _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast],
      ← Finset.sum_mul, ← mul_assoc, mul_comm (N : ℝ), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), mul_one]
  · have h0 : N = 0 := by bound_solve
    subst h0; simp

end Proofs.SignalPqxdh.Security
