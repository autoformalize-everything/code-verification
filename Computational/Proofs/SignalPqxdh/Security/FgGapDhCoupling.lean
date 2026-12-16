/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingF -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Reductions
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkCoupling
import Computational.Proofs.SpecLemmas.Assumptions.KemCorrect
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Hop 4 (`G3 → G3.5`): Fiedler–Günther `GapDH` Coupling
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory OracleSpec OracleComp SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh.Ik
open Proofs.SignalPqxdh.Security.FgGapDh.Opk

namespace Proofs.SignalPqxdh.Security

private theorem isHonestUncorruptedPeer_some_imp (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) (v : ℕ)
    (h : isHonestUncorruptedPeer P principals ikB = some v) :
    ∃ vEntry, (v, vEntry) ∈ principals ∧ P.pow8 ikB = P.pow8 vEntry.ikAPk := by
  unfold isHonestUncorruptedPeer at h
  cases hFind : findHonestPrincipal P principals ikB with
  | none => rw [hFind] at h; nomatch h
  | some p =>
    rcases p with ⟨k, kEntry⟩; rw [hFind] at h; dsimp only at h; split_ifs at h
    injection h with hk; subst hk
    exact ⟨kEntry, List.mem_of_find?_eq_some hFind,
      beq_iff_eq.mp (List.find?_some (p := fun x : ℕ × PrincipalEntry => P.pow8 ikB == P.pow8 x.2.ikAPk) hFind)⟩

private theorem checkBundleProvenance_imp (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput) :
    let (spkHon, opkHon, pqspkHon) := checkBundleProvenance P principals spkBundles opkEntries bundle
    (spkHon = true → ∃ k j bEntry, ((k, j), bEntry) ∈ spkBundles ∧ P.pow8 bEntry.spkPk = P.pow8 bundle.spkB) ∧
    (opkHon = true → ∃ k j o oEntry opkPk, ((k, j, o), oEntry) ∈ opkEntries ∧
      bundle.opkB? = some opkPk ∧ P.pow8 oEntry.opkPk = P.pow8 opkPk.2) ∧
    (pqspkHon = true → ∃ k j kEntry bEntry, (k, kEntry) ∈ principals ∧
      ((k, j), bEntry) ∈ spkBundles ∧ P.pow8 bundle.ikB = P.pow8 kEntry.ikAPk ∧
      bEntry.pqspkPk = bundle.pqspkB) := by
  unfold checkBundleProvenance
  cases hFind : findHonestPrincipal P principals bundle.ikB with
  | none => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | some p =>
    rcases p with ⟨k, kEntry⟩
    have hkMem := List.mem_of_find?_eq_some hFind
    have hkPow : P.pow8 bundle.ikB = P.pow8 kEntry.ikAPk :=
      beq_iff_eq.mp (List.find?_some (p := fun x : ℕ × PrincipalEntry => P.pow8 bundle.ikB == P.pow8 x.2.ikAPk) hFind)
    dsimp only; refine ⟨?_, ?_, ?_⟩
    · intro hSpk; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hSpk
      rcases hSpk with ⟨⟨⟨u, j⟩, bE⟩, hbM, rfl, hP⟩; exact ⟨u, j, bE, hbM, hP⟩
    · intro hOpk
      cases hOpt : bundle.opkB? with
      | none => rw [hOpt] at hOpk; nomatch hOpk
      | some pair =>
        rcases pair with ⟨opkId, opkPk⟩; rw [hOpt] at hOpk
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hOpk
        rcases hOpk with ⟨⟨⟨u, j, o⟩, oE⟩, hoM, rfl, hP⟩; exact ⟨u, j, o, oE, (opkId, opkPk), hoM, rfl, hP⟩
    · intro hPq; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPq
      rcases hPq with ⟨⟨⟨u, j⟩, bE⟩, hbM, rfl, hPqE⟩; exact ⟨u, j, kEntry, bE, hkMem, hbM, hkPow, hPqE⟩

@[expose] def ValidTagStateCore {S : Setup} (P : Primitives) (adv : KeyIndAdvCutoffState S) : Prop :=
  ValidKeyStores S P adv.shCr.base ∧
  ValidLazyRand S P adv.shCr.base ∧
  (∀ s ∈ adv.shCr.base.sessions,
    ValidInitSession S P adv.shCr s ∧
    (isGameSpk P adv.shCr.base.spkBundles s.peerSpkPk || isAdvRegistered P adv.shCr.base.advKeys s.peerSpkPk) = true) ∧
  (∀ r ∈ adv.shCr.base.respSessions, ValidRespSession S P adv.shCr r)

theorem validTagStateCore_empty (S : Setup) (P : Primitives) (secb : Bool) :
    ValidTagStateCore P { shCr := { base := KeyIndState.empty S secb }, advRoLog := [] } := by
  refine ⟨?_, validLazyRand_empty S P secb, ?_, ?_⟩ <;>
    simp [ValidKeyStores, ValidPrincipals, ValidSpkBundles, ValidOpkEntries, KeyIndState.empty]

private theorem validTagStateCore_of_map_flags {S : Setup} (P : Primitives)
    {adv adv' : KeyIndAdvCutoffState S} (hCore : ValidTagStateCore P adv)
    (fS : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (fR : KeyIndRespEntry S → KeyIndRespEntry S)
    (hAdv : adv'.shCr = { adv.shCr with base := { adv.shCr.base with
      sessions := adv.shCr.base.sessions.map fS,
      respSessions := adv.shCr.base.respSessions.map fR } })
    (hfS : ∀ s, fS s = s ∨ fS s = { s with revealed := true } ∨ fS s = { s with tested := true })
    (hfR : ∀ r, fR r = r ∨ fR r = { r with revealed := true } ∨ fR r = { r with tested := true }) :
    ValidTagStateCore P adv' := by
  rcases hCore with ⟨hKS, hRand, hSess, hResp⟩
  refine ⟨by rw [hAdv]; exact hKS, ?_, ?_, ?_⟩
  · refine validLazyRand_of_map_flags P hRand fS fR
      (by rw [hAdv]) (by rw [hAdv]) (by rw [hAdv]) (by rw [hAdv]) (by rw [hAdv])
      (fun s => by rcases hfS s with h | h | h <;> rw [h])
      (fun s => by rcases hfS s with h | h | h <;> rw [h])
      (fun r => by rcases hfR r with h | h | h <;> rw [h])
      (fun r => by rcases hfR r with h | h | h <;> rw [h])
      (fun r => by rcases hfR r with h | h | h <;> rw [h])
      (fun s r => by rcases hfS s with hs | hs | hs <;> rcases hfR r with hr | hr | hr <;> rw [hs, hr] <;> rfl)
  · intro s' hs'; rw [hAdv] at hs' ⊢
    rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
    have hV := hSess s hs; rcases hfS s with h | h | h <;> rw [h] <;> exact hV
  · intro r' hr'; rw [hAdv] at hr' ⊢
    rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
    have hV := hResp r hr; rcases hfR r with h | h | h <;> rw [h] <;> exact hV

theorem validTagStateCore_of_shCrExtends_eq_sessions {S : Setup} (P : Primitives)
    {adv adv' : KeyIndAdvCutoffState S} (hCore : ValidTagStateCore P adv)
    (hKS' : ValidKeyStores S P adv'.shCr.base) (hExt : ShCrExtends adv.shCr adv'.shCr)
    (hSess : adv'.shCr.base.sessions = adv.shCr.base.sessions)
    (hResp : adv'.shCr.base.respSessions = adv.shCr.base.respSessions)
    (hOpk : ∀ x ∈ adv.shCr.base.usedRecvOPK, x ∈ adv'.shCr.base.usedRecvOPK)
    (hNoOpk : ∀ x ∈ adv.shCr.base.usedRecvNoOPK, x ∈ adv'.shCr.base.usedRecvNoOPK) :
    ValidTagStateCore P adv' := by
  rcases hCore with ⟨_, hRand, hSessV, hRespV⟩
  exact ⟨hKS', validLazyRand_of_eq_fields P hRand hSess hResp hExt.2.2.2.2 hOpk hNoOpk,
    fun s hs => let ⟨hV, hReg⟩ := hSessV s (hSess ▸ hs)
      ⟨ValidInitSession.mono_shCrExtends P hExt hV, isGameSpk_or_isAdvRegistered_mono P hExt.1 hReg⟩,
    fun r hr => ValidRespSession.mono_shCrExtends P hExt (hRespV r (hResp ▸ hr))⟩

private theorem tagStep_pure_self {S : Setup} (P : Primitives) {adv adv' : KeyIndAdvCutoffState S}
    (hCore : ValidTagStateCore P adv) {post p0 : LazyPost}
    (h : (post, adv') ∈ support (pure (p0, adv) : ProbComp _)) :
    ValidTagStateCore P adv' ∧ adv'.advRoLog = adv.advRoLog ∧ adv'.shCr.sendCount = adv.shCr.sendCount := by
  supp_norm; rcases h with ⟨_, rfl⟩; exact ⟨hCore, rfl, rfl⟩

private theorem validTagStateCore_of_tagStepView_flags {S : Setup} (P : Primitives)
    (adv : KeyIndAdvCutoffState S) (hCore : ValidTagStateCore P adv)
    (sid : SessionId S) {post : LazyPost} {adv' : KeyIndAdvCutoffState S}
    (hCases : (post, adv') ∈ support (tagStepRevealSessionKey S sid adv) ∨
      ∃ testReal, (post, adv') ∈ support (tagStepTestSession testReal S sid adv)) :
    ValidTagStateCore P adv' ∧ adv'.advRoLog = adv.advRoLog ∧ adv'.shCr.sendCount = adv.shCr.sendCount := by
  have hS : ∀ (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S),
      (∀ s, f s = s ∨ f s = { s with revealed := true } ∨ f s = { s with tested := true }) →
      ValidTagStateCore P { adv with shCr := { adv.shCr with base := { adv.shCr.base with sessions := adv.shCr.base.sessions.map f } } } :=
    fun f hf => validTagStateCore_of_map_flags P hCore f id (by simp) hf (fun _ => Or.inl rfl)
  have hR : ∀ (f : KeyIndRespEntry S → KeyIndRespEntry S),
      (∀ r, f r = r ∨ f r = { r with revealed := true } ∨ f r = { r with tested := true }) →
      ValidTagStateCore P { adv with shCr := { adv.shCr with base := { adv.shCr.base with respSessions := adv.shCr.base.respSessions.map f } } } :=
    fun f hf => validTagStateCore_of_map_flags P hCore id f (by simp) (fun _ => Or.inl rfl) hf
  rcases hCases with hMem | ⟨testReal, hMem⟩
  · unfold tagStepRevealSessionKey at hMem; dsimp only at hMem
    cases h1 : adv.shCr.base.sessions.find? (fun e => e.sid == sid) <;> rw [h1] at hMem <;> dsimp only at hMem
    · cases h2 : adv.shCr.base.respSessions.find? (fun r => r.sid == sid) <;> rw [h2] at hMem <;> dsimp only at hMem
      · exact tagStep_pure_self P hCore hMem
      · split_ifs at hMem; · exact tagStep_pure_self P hCore hMem
        supp_norm; rcases hMem with ⟨_, rfl⟩; exact ⟨hR _ (fun _ => by split_ifs <;> simp), rfl, rfl⟩
    · split_ifs at hMem; · exact tagStep_pure_self P hCore hMem
      supp_norm; rcases hMem with ⟨_, rfl⟩; exact ⟨hS _ (fun _ => by split_ifs <;> simp), rfl, rfl⟩
  · unfold tagStepTestSession at hMem; dsimp only at hMem
    rcases Bool.eq_false_or_eq_true (!isKeyIndSessionTestable adv.shCr.base sid) with hT | hT <;>
      simp only [hT, ↓reduceIte, Bool.false_eq_true] at hMem
    · exact tagStep_pure_self P hCore hMem
    · cases h1 : adv.shCr.base.sessions.find? (fun e => e.sid == sid) <;> simp only [h1] at hMem
      · cases h2 : adv.shCr.base.respSessions.find? (fun r => r.sid == sid) <;> simp only [h2] at hMem
        · exact tagStep_pure_self P hCore hMem
        · cases testReal <;>
            (simp only [↓reduceIte, Bool.false_eq_true, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hMem
             rw [hMem.2]; exact ⟨hR _ (fun _ => by split_ifs <;> simp), rfl, rfl⟩)
      · cases testReal <;>
          (simp only [↓reduceIte, Bool.false_eq_true, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hMem
           rw [hMem.2]; exact ⟨hS _ (fun _ => by split_ifs <;> simp), rfl, rfl⟩)

private theorem accept_find_mem {α : Type} [DecidableEq α] {β : Type}
    {l : List (α × β)} {k : α} {p : α × β} (h : l.find? (fun (idx, _) => idx == k) = some p) :
    p.1 = k ∧ (k, p.2) ∈ l :=
  let hEq : p.1 = k := beq_iff_eq.mp (List.find?_some (p := fun x : α × β => x.1 == k) h)
  ⟨hEq, hEq ▸ List.mem_of_find?_eq_some h⟩

private theorem preCheckKeyInd_eq_some_imp {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : KeyIndState S)
    {uEntry : PrincipalEntry} (h : preCheckKeyInd S P sid u bundle st = some uEntry) :
    sid ∉ st.sessions.map KeyIndInitiatorEntry.sid ∧ (u.val, uEntry) ∈ st.principals ∧
    (isGameIdKey P st.principals bundle.ikB || isAdvRegistered P st.advKeys bundle.ikB) = true ∧
    (isGameSpk P st.spkBundles bundle.spkB || isAdvRegistered P st.advKeys bundle.spkB) = true ∧
    (match bundle.opkB? with
     | none => true
     | some (_, opkPk) => isGameOpk P st.opkEntries opkPk || isAdvRegistered P st.advKeys opkPk) = true := by
  unfold preCheckKeyInd at h
  cases hAny : st.sessions.any (fun e => e.sid == sid) with
  | true => rw [hAny] at h; nomatch h
  | false =>
    rw [hAny] at h; dsimp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rw [hFind] at h; nomatch h
    | some p =>
      rcases p with ⟨idx, e⟩; rw [hFind] at h; dsimp only at h
      cases hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle <;> rw [hKosk] at h
      · nomatch h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        unfold koskBundleOk at hKosk; simp only [Bool.and_eq_true] at hKosk
        refine ⟨fun hMem => ?_, (accept_find_mem hFind).2, hKosk.1.1, hKosk.1.2, hKosk.2⟩
        rcases List.mem_map.mp hMem with ⟨s, hs, hEq⟩
        exact (List.any_eq_false.mp hAny s hs) (beq_iff_eq.mpr hEq)

private theorem validTagStateCore_of_tagStepInitiate {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (adv : KeyIndAdvCutoffState S) (hCore : ValidTagStateCore P adv)
    (hSlot : initSessionSlotIdx sid < S.N_send_tot)
    (hSlotOpk : bundle.opkB?.isSome = true → initSessionSlotIdx sid < S.N_send_opk_tot)
    {post : LazyPost} {adv' : KeyIndAdvCutoffState S}
    (hMem : (post, adv') ∈ support (tagStepInitiate S P sid u bundle adv)) :
    ValidTagStateCore P adv' ∧ adv'.advRoLog = adv.advRoLog ∧ adv'.shCr.sendCount ≤ adv.shCr.sendCount + 1 := by
  unfold tagStepInitiate at hMem; dsimp only at hMem
  cases hPre : preCheckKeyInd S P sid u bundle adv.shCr.base with
  | none => rw [hPre] at hMem; supp_norm; rcases hMem with ⟨_, rfl⟩; exact ⟨hCore, rfl, Nat.le_succ _⟩
  | some uEntry =>
    rw [hPre] at hMem; simp only [MonadAttach.mem_support_bind] at hMem
    rcases hMem with ⟨ekASk, hekASk, kemCoins, _, hMem⟩
    have hekLen := length_of_mem_support_sampleScalar32_coll hekASk
    split_ifs at hMem
    · supp_norm; rcases hMem with ⟨_, rfl⟩; exact ⟨hCore, rfl, Nat.le_succ _⟩
    · cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
      | none =>
        rw [hEnc] at hMem; supp_norm; rcases hMem with ⟨_, rfl⟩
        exact ⟨validTagStateCore_of_shCrExtends_eq_sessions P hCore hCore.1
          ⟨KeyStoreExtends.refl _, Nat.le_succ _, fun _ h => h, fun _ h => h, fun _ h => h⟩
          rfl rfl (fun _ h => h) (fun _ h => h), rfl, Nat.le_refl _⟩
      | some p =>
        rcases p with ⟨ss, kemCt⟩; simp only [hEnc, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hMem
        rcases hMem with ⟨_, hAdvEq⟩
        rcases preCheckKeyInd_eq_some_imp P sid u bundle adv.shCr.base hPre with
          ⟨hSidFresh, huMem, hKoskIk, hKoskSpk, hKoskOpk⟩
        rcases hCore with ⟨hKS, hRand, hSessV, hRespV⟩
        have hExt : ShCrExtends adv.shCr adv'.shCr := hAdvEq ▸
          ⟨KeyStoreExtends.refl _, Nat.le_succ _, fun _ h => List.mem_cons_of_mem _ h,
            fun _ h => h, fun _ h => h⟩
        rw [hAdvEq]; refine ⟨⟨hKS, ?_, ?_, ?_⟩, rfl, Nat.le_refl _⟩
        · refine validLazyRand_cons_session P hRand _ rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) hSidFresh ?_
          cases hFindPart : adv.shCr.base.respSessions.find? (fun r => keyIndPartner P _ r) with
          | some r0 =>
            exact Or.inl ⟨r0, List.mem_of_find?_eq_some hFindPart,
              List.find?_some (p := fun r => keyIndPartner P _ r) hFindPart, rfl⟩
          | none => exact Or.inr ⟨fun r hr => Bool.eq_false_iff.mpr (List.find?_eq_none.mp hFindPart r hr),
              freshPidBytes_length adv.shCr.base⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hsOld
          · have hProv := checkBundleProvenance_imp P adv.shCr.base.principals adv.shCr.base.spkBundles
              adv.shCr.base.opkEntries bundle
            refine ⟨⟨hSlot, hekLen, rfl, rfl, fun v hv => isHonestUncorruptedPeer_some_imp P _ _ v hv,
              hProv.1, ?_, hProv.2.2,
              exists_sk_of_isGameIdKey_or_isAdvRegistered P hKS hKoskIk,
              exists_sk_of_isGameSpk_or_isAdvRegistered P hKS hKoskSpk, ?_, ?_⟩, hKoskSpk⟩
            · intro hOpkHon
              rcases hProv.2.1 hOpkHon with ⟨k, j, o, oE, opkPair, hoM, hOpt, hPow⟩
              exact ⟨hSlotOpk (by simp [hOpt]), k, j, o, oE, opkPair.2, hoM, by simp [hOpt], hPow⟩
            · intro opkPk hOptEq
              cases hOpt : bundle.opkB? with
              | none => simp [hOpt] at hOptEq
              | some pair =>
                rcases pair with ⟨_, opkPk0⟩; rw [hOpt] at hKoskOpk hOptEq
                injection hOptEq with hPkEq; subst hPkEq
                exact exists_sk_of_isGameOpk_or_isAdvRegistered P hKS hKoskOpk
            · exact ⟨u.val, uEntry, kemCoins, ss,
                { sendIdx := adv.shCr.sendCount, sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss },
                huMem, rfl, hEnc, List.mem_cons_self, Nat.lt_succ_self _, rfl, rfl, rfl, rfl,
                by dsimp only [tagDRKey_rootKey]; congr 1; cases bundle.opkB? <;> rfl⟩
          · have ⟨hV, hReg⟩ := hSessV s hsOld; rw [← hAdvEq]
            exact ⟨ValidInitSession.mono_shCrExtends P hExt hV, isGameSpk_or_isAdvRegistered_mono P hExt.1 hReg⟩
        · intro r hr; rw [← hAdvEq]; exact ValidRespSession.mono_shCrExtends P hExt (hRespV r hr)

private theorem validTagStateCore_of_tagStepAcceptCore {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S) (hdr : HandshakeHdr)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkSk? opkPk? : Option Bytes)
    (opkEntries' : List ((Nat × Nat × Nat) × OpkEntry)) (usedOPK' usedNoOPK' : List (Nat × Nat × Nat))
    (adv : KeyIndAdvCutoffState S) (hCore : ValidTagStateCore P adv)
    {post : LazyPost} {adv' : KeyIndAdvCutoffState S}
    (hMem : (post, adv') ∈ support (tagStepAcceptCore S P k j sid hdr kEntry bEntry opkSk? opkPk? opkEntries' usedOPK' usedNoOPK' adv))
    (hkMem : (k.val, kEntry) ∈ adv.shCr.base.principals) (hbMem : ((k.val, j.val), bEntry) ∈ adv.shCr.base.spkBundles)
    (hSpkId : hdr.spkId = UInt32.ofNat j.val) (hPqId : hdr.pqspkId = UInt32.ofNat j.val)
    (hIkLen : hdr.ikAPk.length = 32) (hEkLen : hdr.ekAPk.length = 32)
    (hKosk : koskSenderOk P adv.shCr.base.principals adv.shCr.base.advKeys hdr.ikAPk = true)
    (hKS' : ValidKeyStores S P { adv.shCr.base with opkEntries := opkEntries' })
    (hKSExt : KeyStoreExtends adv.shCr.base { adv.shCr.base with opkEntries := opkEntries' })
    (hOpkMono : ∀ x ∈ adv.shCr.base.usedRecvOPK, x ∈ usedOPK')
    (hNoOpkMono : ∀ x ∈ adv.shCr.base.usedRecvNoOPK, x ∈ usedNoOPK')
    (hBundleIdx : respBundleIdx sid = some (k.val, j.val))
    (hNotInSid : sid ∉ adv.shCr.base.respSessions.map KeyIndRespEntry.sid)
    (hUsedOpk : ∀ k0 j0 o0, sid = .recvOPK k0 j0 o0 → (k0.val, j0.val, o0.val) ∈ usedOPK')
    (hUsedNoOpk : ∀ k0 j0 l0, sid = .recvNoOPK k0 j0 l0 → (k0.val, j0.val, l0.val) ∈ usedNoOPK')
    (hOpkBranch : (opkPk? = none ∧ hdr.opkId? = none ∧ opkSk? = none) ∨
      (∃ (o : ℕ) (oEntry : OpkEntry), ((k.val, j.val, o), oEntry) ∈ opkEntries' ∧
        opkPk? = some oEntry.opkPk ∧ hdr.opkId? = some (UInt32.ofNat o) ∧ opkSk? = some oEntry.opkSk)) :
    ValidTagStateCore P adv' ∧ adv'.advRoLog = adv.advRoLog ∧ adv'.shCr.sendCount = adv.shCr.sendCount := by
  unfold tagStepAcceptCore at hMem; dsimp only at hMem
  cases hAcc : Model.acceptKeys P _ <;> rw [hAcc] at hMem; · exact tagStep_pure_self P hCore hMem
  dsimp only at hMem
  cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> rw [hDec] at hMem; · exact tagStep_pure_self P hCore hMem
  rename_i ss; simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hMem; rcases hMem with ⟨_, rfl⟩
  have ⟨hReplayOk, hEkCanon⟩ := acceptKeys_eq_some_imp P _ hAcc
  have ⟨hNotKyber, hTriplesEq⟩ :
      (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ adv.shCr.base.seenKyberBaseKeys ∧
      (checkAndMarkKyberBaseKeySeen adv.shCr.base.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 =
        (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: adv.shCr.base.seenKyberBaseKeys :=
    checkAndMarkKyberUsed_eq_imp adv.shCr.base.seenKyberBaseKeys k.val
      hdr.pqspkId hdr.spkId hdr.ekAPk (Prod.ext rfl rfl) hReplayOk
  have hSeenMem : ∀ x ∈ adv.shCr.base.seenKyberBaseKeys,
      x ∈ (checkAndMarkKyberBaseKeySeen adv.shCr.base.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 :=
    fun _ h => by rw [hTriplesEq]; exact List.mem_cons_of_mem _ h
  rcases hCore with ⟨hKS0, hRand, hSessV, hRespV⟩
  refine ⟨⟨hKS', ?_, ?_, ?_⟩, rfl, rfl⟩
  · refine validLazyRand_cons_respSession P hRand _ rfl rfl hSeenMem hOpkMono hNoOpkMono hNotInSid ?_ ?_
      hUsedOpk hUsedNoOpk ?_
    · intro hInBundle; rcases List.mem_map.mp hInBundle with ⟨r', hr', hPairEq⟩
      injection hPairEq with hIdxEq hEk'
      have hInKyber := hRand.resp_kyber_mem r' hr' k.val j.val (hIdxEq.trans hBundleIdx)
      rw [hEk'] at hInKyber; rw [hPqId, hSpkId] at hNotKyber; exact hNotKyber hInKyber
    · intro k0 j0 hIdx0; rw [hBundleIdx] at hIdx0
      injection hIdx0 with hPair0; injection hPair0 with hk0 hj0; subst hk0; subst hj0
      change _ ∈ (checkAndMarkKyberBaseKeySeen _ _ _ _ _).2; rw [hTriplesEq, hPqId, hSpkId]; exact List.mem_cons_self
    · cases hFind : adv.shCr.base.sessions.find? (fun s => keyIndPartner P s _) with
      | some s0 => exact Or.inl ⟨s0, List.mem_of_find?_eq_some hFind,
          List.find?_some (p := fun s => keyIndPartner P s _) hFind, rfl⟩
      | none => exact Or.inr ⟨fun s hs => Bool.eq_false_iff.mpr (List.find?_eq_none.mp hFind s hs),
          freshPidBytes_length adv.shCr.base⟩
  · intro s hs; have ⟨hV, hReg⟩ := hSessV s hs
    refine ⟨ValidInitSession.mono_shCrExtends P ?_ hV, isGameSpk_or_isAdvRegistered_mono P hKSExt hReg⟩
    exact ⟨hKSExt, Nat.le_refl _, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, hSeenMem⟩
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hOld
    · exact ⟨k, j, kEntry, bEntry, ss,
        { bIdx := spkBundleFlatIdx S k j, k := k.val, j := j.val,
          pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := hdr.kemCt, kemSs := ss },
        hBundleIdx, hkMem, hbMem,
        by change _ ∈ (checkAndMarkKyberBaseKeySeen _ _ _ _ _).2; rw [hTriplesEq, hPqId, hSpkId]; exact List.mem_cons_self,
        rfl, rfl, rfl, hSpkId, hPqId, hIkLen, hEkLen, hEkCanon,
        exists_sk_of_isGameIdKey_or_isAdvRegistered P hKS0 hKosk,
        hDec, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl,
        hOpkBranch.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by dsimp only [tagDRKey_rootKey]; rw [h3]; rfl⟩)
          (fun ⟨o, oE, hoM, h1, h2, h3⟩ => ⟨o, oE, hoM, h1, h2, by dsimp only [tagDRKey_rootKey]; rw [h3]; rfl⟩)⟩
    · refine ValidRespSession.mono_shCrExtends P ?_ (hRespV r hOld)
      exact ⟨hKSExt, Nat.le_refl _, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, hSeenMem⟩

private theorem validTagStateCore_of_baseKeyStore {S : Setup} (P : Primitives)
    {adv : KeyIndAdvCutoffState S} (hCore : ValidTagStateCore P adv) {base' : KeyIndState S}
    (hKS' : ValidKeyStores S P base') (hExtKS : KeyStoreExtends adv.shCr.base base')
    (hSess : base'.sessions = adv.shCr.base.sessions := by rfl)
    (hResp : base'.respSessions = adv.shCr.base.respSessions := by rfl)
    (hOpk : base'.usedRecvOPK = adv.shCr.base.usedRecvOPK := by rfl)
    (hNoOpk : base'.usedRecvNoOPK = adv.shCr.base.usedRecvNoOPK := by rfl)
    (hSeen : base'.seenKyberBaseKeys = adv.shCr.base.seenKyberBaseKeys := by rfl) :
    ValidTagStateCore P { adv with shCr := { adv.shCr with base := base' } } :=
  validTagStateCore_of_shCrExtends_eq_sessions P hCore hKS'
    ⟨hExtKS, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => hSeen.symm ▸ h⟩
    hSess hResp (fun _ h => hOpk.symm ▸ h) (fun _ h => hNoOpk.symm ▸ h)

theorem validTagStateCore_of_tagStepView {S : Setup} (P : Primitives)
    (testReal : Bool) (q : KeyIndQuery S) (adv : KeyIndAdvCutoffState S)
    (hCore : ValidTagStateCore P adv) {post : LazyPost} {adv' : KeyIndAdvCutoffState S}
    (hMem : (post, adv') ∈ support (tagStepView testReal S P q adv)) :
    ValidTagStateCore P adv' ∧
    adv'.advRoLog.length ≤ adv.advRoLog.length + (if isKeyIndRoQuery (.inr q) then 1 else 0) ∧
    adv'.shCr.sendCount ≤ adv.shCr.sendCount + (if isKeyIndSendQuery (.inr q) then 1 else 0) := by
  have hEqRC : ∀ (h : ValidTagStateCore P adv' ∧ adv'.advRoLog = adv.advRoLog ∧ adv'.shCr.sendCount = adv.shCr.sendCount),
      ValidTagStateCore P adv' ∧ adv'.advRoLog.length ≤ adv.advRoLog.length + 0 ∧ adv'.shCr.sendCount ≤ adv.shCr.sendCount + 0 :=
    fun ⟨hC, hR, hS⟩ => ⟨hC, by rw [hR]; omega, by rw [hS]; omega⟩
  have hBaseLift : ∀ (q0 : KeyIndQuery S), IsSimpleKeyIndQuery q0 →
      (post, adv') ∈ support ((pqxdhKeyIndAdvG3Impl S P q0).run adv >>= fun (r, adv1) => pure (LazyPost.done r, adv1)) →
      (∀ r base', (r, base') ∈ support ((pqxdhKeyIndImpl true S P q0).run adv.shCr.base) →
        ValidTagStateCore P { adv with shCr := { adv.shCr with base := base' } }) →
      ValidTagStateCore P adv' ∧
      adv'.advRoLog.length ≤ adv.advRoLog.length + (if isKeyIndRoQuery (.inr q0) then 1 else 0) ∧
      adv'.shCr.sendCount ≤ adv.shCr.sendCount + (if isKeyIndSendQuery (.inr q0) then 1 else 0) :=
    fun q0 hSimp hM hC => by
      have hNotFlags : ¬isKeyIndRoQuery (.inr q0) ∧ ¬isKeyIndSendQuery (.inr q0) := by
        rcases hSimp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          simp [isKeyIndRoQuery, isKeyIndSendQuery]
      simp only [hNotFlags.1, hNotFlags.2, ↓reduceIte, Nat.add_zero]
      have hRun : (pqxdhKeyIndAdvG3Impl S P q0).run adv =
          (pqxdhKeyIndImpl true S P q0).run adv.shCr.base >>= fun (r, base') =>
            pure (r, { adv with shCr := { adv.shCr with base := base' } }) := by
        rcases hSimp with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, o, rfl⟩ | rfl | ⟨sk, rfl⟩ | ⟨u, j, rfl⟩ <;>
          (simp [pqxdhKeyIndAdvG3Impl, liftKeyIndAdvShCr, pqxdhKeyIndShCrImpl,
            liftKeyIndShCrBase, liftShCrBase, runKeyIndShCrGenSPK, runShCrGenSPKGeneric,
            genSpkBaseGeneric, pqxdhKeyIndImpl, StateT.run]; rfl)
      rw [hRun] at hM; simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hM
      rcases hM with ⟨⟨r1, st1⟩, hSt1, _, rfl⟩; exact ⟨hC r1 st1 hSt1, Nat.le_refl _, Nat.le_refl _⟩
  have hPureSt : ∀ {r1 : KeyIndResponse} {st1 : KeyIndState S} {r0 : KeyIndResponse},
      (r1, st1) ∈ support ((pure r0 : StateT (KeyIndState S) ProbComp KeyIndResponse).run adv.shCr.base) →
      ValidTagStateCore P { adv with shCr := { adv.shCr with base := st1 } } := fun h => by
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hCore
  have hSetPure : ∀ {r1 : KeyIndResponse} {st1 b' : KeyIndState S} {r0 : KeyIndResponse},
      (r1, st1) ∈ support ((set b' >>= fun _ => pure r0 : StateT (KeyIndState S) ProbComp KeyIndResponse).run adv.shCr.base) →
      st1 = b' := fun h => by
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h; exact h.2
  have hPure := @tagStep_pure_self S P adv adv' hCore post
  have hBase := @validTagStateCore_of_baseKeyStore S P adv hCore
  have hKSR := KeyStoreExtends.refl adv.shCr.base
  rcases hCore.1 with ⟨hVP, hVS, hVO, hPrinV, hSpkV, hOpkV, hAdvV⟩
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [tagStepView] at hMem; simp only [isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte, Nat.add_zero]
    split_ifs at hMem
    · rcases hPure hMem with ⟨hC, hR, hS⟩; exact ⟨hC, by rw [hR], by bound_solve⟩
    · rcases validTagStateCore_of_tagStepInitiate P (.sendOPK u i) u bundle adv hCore
        (Nat.lt_of_lt_of_le (initSessionSlotIdx_sendOPK_lt u i) (Nat.le_add_right _ _))
        (fun _ => initSessionSlotIdx_sendOPK_lt u i) hMem with ⟨hC, hR, hS⟩
      exact ⟨hC, by rw [hR], hS⟩
  | initiateNoOPK u i bundle =>
    dsimp only [tagStepView] at hMem; simp only [isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte, Nat.add_zero]
    split_ifs at hMem with hOpkSome
    · rcases hPure hMem with ⟨hC, hR, hS⟩; exact ⟨hC, by rw [hR], by bound_solve⟩
    · rcases validTagStateCore_of_tagStepInitiate P (.sendNoOPK u i) u bundle adv hCore
        (initSessionSlotIdx_sendNoOPK_lt u i) (fun h => False.elim (hOpkSome h)) hMem with ⟨hC, hR, hS⟩
      exact ⟨hC, by rw [hR], hS⟩
  | acceptOPK k j o hdr =>
    simp only [tagStepView, isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte] at hMem ⊢
    refine hEqRC ?_; unfold tagStepAcceptOPK at hMem; dsimp only at hMem
    split_ifs at hMem with hHdr hUsed hKosk <;> try exact hPure hMem
    cases hkFind : adv.shCr.base.principals.find? (fun (idx, _) => idx == k.val) <;> rw [hkFind] at hMem; · exact hPure hMem
    rename_i pkPair; rcases pkPair with ⟨_, kEntry⟩; dsimp only at hMem
    cases hbFind : adv.shCr.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) <;> rw [hbFind] at hMem; · exact hPure hMem
    rename_i pbPair; rcases pbPair with ⟨_, bEntry⟩; dsimp only at hMem
    cases hoFind : adv.shCr.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) <;> rw [hoFind] at hMem; · exact hPure hMem
    rename_i poPair; rcases poPair with ⟨_, oEntry⟩; dsimp only at hMem
    split_ifs at hMem; · exact hPure hMem
    rcases (by simpa [Bool.not_eq_true] using hHdr) with ⟨⟨⟨⟨hSpkId, hPqId⟩, hOpkId⟩, hIkLen⟩, hEkLen⟩
    have hUsed' := Bool.eq_false_iff.mpr hUsed
    exact validTagStateCore_of_tagStepAcceptCore P k j (.recvOPK k j o) hdr kEntry bEntry
      (some oEntry.opkSk) (some oEntry.opkPk) _ _ _ adv hCore hMem
      (accept_find_mem hkFind).2 (accept_find_mem hbFind).2 hSpkId hPqId hIkLen hEkLen
      (Bool.eq_true_of_not_eq_false (by simpa [Bool.not_eq_true] using hKosk))
      ⟨hVP, hVS, (validOpkEntries_map_consumed S P (k.val, j.val, o.val) adv.shCr.base.opkEntries hVO).1,
       hPrinV, hSpkV, fun kv hkv => by
         rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heM, hEq⟩; dsimp only at hEq
         split_ifs at hEq <;> (subst hEq; exact hOpkV (idx, e) heM), hAdvV⟩
      ⟨hKSR.1, hKSR.2.1, fun idx o0 h => ⟨if idx == (k.val, j.val, o.val) then { o0 with consumed := true } else o0,
        List.mem_map.mpr ⟨(idx, o0), h, by dsimp only; cases idx == (k.val, j.val, o.val) <;> rfl⟩,
        by cases idx == (k.val, j.val, o.val) <;> rfl, by cases idx == (k.val, j.val, o.val) <;> rfl⟩, hKSR.2.2.2⟩
      (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) rfl
      (fun hIn => by rcases List.mem_map.mp hIn with ⟨r', hr', hS⟩
                     rw [List.contains_iff_mem.mpr (hCore.2.1.resp_used_opk r' hr' k j o hS)] at hUsed'; nomatch hUsed')
      (fun k0 j0 o0 hS => by injection hS with hk hj ho; cases hk; cases hj; cases ho; exact List.mem_cons_self)
      (fun _ _ _ h => nomatch h)
      (Or.inr ⟨o.val, { oEntry with consumed := true },
        List.mem_map.mpr ⟨((k.val, j.val, o.val), oEntry), (accept_find_mem hoFind).2, by simp⟩, rfl, hOpkId, rfl⟩)
  | acceptNoOPK k j l hdr =>
    simp only [tagStepView, isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte] at hMem ⊢
    refine hEqRC ?_; unfold tagStepAcceptNoOPK at hMem; dsimp only at hMem
    split_ifs at hMem with hHdr hUsed hKosk <;> try exact hPure hMem
    cases hkFind : adv.shCr.base.principals.find? (fun (idx, _) => idx == k.val) <;> rw [hkFind] at hMem; · exact hPure hMem
    rename_i pkPair; rcases pkPair with ⟨_, kEntry⟩; dsimp only at hMem
    cases hbFind : adv.shCr.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) <;> rw [hbFind] at hMem; · exact hPure hMem
    rename_i pbPair; rcases pbPair with ⟨_, bEntry⟩; dsimp only at hMem
    rcases (by simpa [Bool.not_eq_true] using hHdr) with ⟨⟨⟨⟨hSpkId, hPqId⟩, hOpkId⟩, hIkLen⟩, hEkLen⟩
    have hUsed' := Bool.eq_false_iff.mpr hUsed
    exact validTagStateCore_of_tagStepAcceptCore P k j (.recvNoOPK k j l) hdr kEntry bEntry
      none none _ _ _ adv hCore hMem (accept_find_mem hkFind).2 (accept_find_mem hbFind).2
      hSpkId hPqId hIkLen hEkLen (Bool.eq_true_of_not_eq_false (by simpa [Bool.not_eq_true] using hKosk))
      hCore.1 hKSR (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) rfl
      (fun hIn => by rcases List.mem_map.mp hIn with ⟨r', hr', hS⟩
                     rw [List.contains_iff_mem.mpr (hCore.2.1.resp_used_no_opk r' hr' k j l hS)] at hUsed'; nomatch hUsed')
      (fun _ _ _ h => nomatch h)
      (fun k0 j0 l0 hS => by injection hS with hk hj hl; cases hk; cases hj; cases hl; exact List.mem_cons_self)
      (Or.inl ⟨rfl, hOpkId, rfl⟩)
  | revealSessionKey sid =>
    simp only [tagStepView, isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte] at hMem ⊢
    exact hEqRC (validTagStateCore_of_tagStepView_flags P adv hCore sid (Or.inl hMem))
  | testSession sid =>
    simp only [tagStepView, isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte] at hMem ⊢
    exact hEqRC (validTagStateCore_of_tagStepView_flags P adv hCore sid (Or.inr ⟨testReal, hMem⟩))
  | roQuery sec =>
    simp only [tagStepView] at hMem; supp_norm; rcases hMem with ⟨_, rfl⟩
    simp only [isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte, List.length_cons, Nat.add_zero]
    exact ⟨hCore, Nat.le_refl _, Nat.le_refl _⟩
  | revealDhSecrets => exact hBaseLift _ (by simp [IsSimpleKeyIndQuery]) hMem fun _ _ h => hPureSt h
  | initPrin u =>
    refine hBaseLift _ (by simp [IsSimpleKeyIndQuery]) hMem fun _ _ hSt1 => ?_
    unfold pqxdhKeyIndImpl at hSt1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hSt1
    cases hFresh : adv.shCr.base.principals.any (fun (idx, _) => idx == u.val) <;> rw [hFresh] at hSt1
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hSt1
      rcases hSt1 with ⟨sec0, hSec0, _, _, _, rfl⟩
      exact hBase ⟨(validPrincipals_cons S u _ adv.shCr.base.principals hVP hFresh).1, hVS, hVO,
          fun kv hkv => (List.mem_cons.mp hkv).elim
            (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32_coll hSec0, rfl⟩) (hPrinV kv),
          fun kv hkv => let ⟨h1, h2, ⟨uE, huE⟩, h4⟩ := hSpkV kv hkv; ⟨h1, h2, ⟨uE, List.mem_cons_of_mem _ huE⟩, h4⟩,
          hOpkV, hAdvV⟩
        ⟨fun _ e h => ⟨e, List.mem_cons_of_mem _ h, rfl, rfl⟩, hKSR.2⟩
    · exact hPureSt (by simpa only [↓reduceIte] using hSt1)
  | corruptIK u =>
    refine hBaseLift _ (by simp [IsSimpleKeyIndQuery]) hMem fun _ _ hSt1 => ?_
    unfold pqxdhKeyIndImpl at hSt1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hSt1
    cases hFind : adv.shCr.base.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hFind] at hSt1
    · exact hPureSt hSt1
    · rcases hSetPure hSt1 with rfl
      exact hBase ⟨(validPrincipals_map_corrupted S P u.val adv.shCr.base.principals hVP).1, hVS, hVO,
          fun kv hkv => by rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heM, hEq⟩; dsimp only at hEq
                           split_ifs at hEq <;> (subst hEq; exact hPrinV (idx, e) heM),
          fun kv hkv => let ⟨h1, h2, ⟨uE, huE⟩, h4⟩ := hSpkV kv hkv
            ⟨h1, h2, ⟨if kv.1.1 == u.val then { uE with corrupted := true } else uE,
              List.mem_map.mpr ⟨(kv.1.1, uE), huE, by dsimp only; cases kv.1.1 == u.val <;> rfl⟩⟩, h4⟩,
          hOpkV, hAdvV⟩
        ⟨fun idx e he => ⟨if idx == u.val then { e with corrupted := true } else e,
            List.mem_map.mpr ⟨(idx, e), he, by dsimp only; cases idx == u.val <;> rfl⟩,
            by cases idx == u.val <;> rfl, by cases idx == u.val <;> rfl⟩, hKSR.2⟩
  | genSPK u j =>
    refine hBaseLift _ (by simp [IsSimpleKeyIndQuery]) hMem fun _ _ hSt1 => ?_
    unfold pqxdhKeyIndImpl at hSt1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hSt1
    cases hFresh : adv.shCr.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) <;> rw [hFresh] at hSt1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSt1
      cases huFind : adv.shCr.base.principals.find? (fun (idx, _) => idx == u.val) <;> rw [huFind] at hSt1
      · exact hPureSt hSt1
      · rename_i puPair; rcases puPair with ⟨_, uEntry⟩; dsimp only at hSt1; unfold sampleKemKeyGen at hSt1
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hSt1
        rcases hSt1 with ⟨spkSk, hSpkSk, _, _, kpCoins, _, _, _, _, rfl⟩
        exact hBase ⟨hVP, (validSpkBundles_cons S u j _ adv.shCr.base.spkBundles hVS hFresh).1, hVO, hPrinV,
            fun kv hkv => (List.mem_cons.mp hkv).elim
              (fun h => by subst h; exact ⟨length_of_mem_support_sampleScalar32_coll hSpkSk, rfl, ⟨uEntry, (accept_find_mem huFind).2⟩, kpCoins, rfl, rfl⟩)
              (hSpkV kv), hOpkV, hAdvV⟩
          ⟨hKSR.1, fun _ b h => ⟨b, List.mem_cons_of_mem _ h, rfl, rfl, rfl, rfl⟩, hKSR.2.2⟩
    · exact hPureSt (by simpa only [↓reduceIte] using hSt1)
  | genOPK u j o =>
    refine hBaseLift _ (by simp [IsSimpleKeyIndQuery]) hMem fun _ _ hSt1 => ?_
    unfold pqxdhKeyIndImpl at hSt1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hSt1
    cases hFresh : adv.shCr.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) <;> rw [hFresh] at hSt1
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hSt1
      rcases hSt1 with ⟨opkSk, hOpkSk, _, rfl⟩
      exact hBase ⟨hVP, hVS, (validOpkEntries_cons S u j o _ adv.shCr.base.opkEntries hVO hFresh).1, hPrinV, hSpkV,
          fun kv hkv => (List.mem_cons.mp hkv).elim
            (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32_coll hOpkSk, rfl⟩) (hOpkV kv), hAdvV⟩
        ⟨hKSR.1, hKSR.2.1, fun _ o h => ⟨o, List.mem_cons_of_mem _ h, rfl, rfl⟩, hKSR.2.2.2⟩
    · exact hPureSt (by simpa only [↓reduceIte] using hSt1)
  | revealSpkSk u j =>
    refine hBaseLift _ (by simp [IsSimpleKeyIndQuery]) hMem fun _ _ hSt1 => ?_
    unfold pqxdhKeyIndImpl at hSt1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hSt1
    cases hFind : adv.shCr.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;> rw [hFind] at hSt1
    · exact hPureSt hSt1
    · rcases hSetPure hSt1 with rfl
      exact hBase ⟨hVP, (validSpkBundles_map_revealed S P (u.val, j.val) adv.shCr.base.spkBundles hVS).1, hVO, hPrinV,
          fun kv hkv => by rcases List.mem_map.mp hkv with ⟨⟨idx, b⟩, hbM, hEq⟩; dsimp only at hEq
                           split_ifs at hEq <;> (subst hEq; exact hSpkV (idx, b) hbM),
          hOpkV, hAdvV⟩
        ⟨hKSR.1, fun idx b hb => ⟨if idx == (u.val, j.val) then { b with revealed := true } else b,
            List.mem_map.mpr ⟨(idx, b), hb, by dsimp only; cases idx == (u.val, j.val) <;> rfl⟩,
            by cases idx == (u.val, j.val) <;> rfl, by cases idx == (u.val, j.val) <;> rfl,
            by cases idx == (u.val, j.val) <;> rfl, by cases idx == (u.val, j.val) <;> rfl⟩, hKSR.2.2⟩
  | registerKey sk =>
    refine hBaseLift _ (by simp [IsSimpleKeyIndQuery]) hMem fun _ _ hSt1 => ?_
    unfold pqxdhKeyIndImpl registerAdvKey at hSt1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hSt1
    cases hLen : (sk.length != 32) <;> rw [hLen] at hSt1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSt1; rcases hSetPure hSt1 with rfl
      exact hBase ⟨hVP, hVS, hVO, hPrinV, hSpkV, hOpkV,
          fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨bne_eq_false_iff_eq.mp hLen, rfl⟩) (hAdvV kv)⟩
        ⟨hKSR.1, hKSR.2.1, hKSR.2.2.1, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact hPureSt (by simpa only [↓reduceIte] using hSt1)

theorem validTagStateCore_of_withAdvRoCache {S : Setup} (P : Primitives)
    (c : List (Bytes × DRKey)) {adv : KeyIndAdvCutoffState S} (hCore : ValidTagStateCore P adv) :
    ValidTagStateCore P (withAdvRoCache c adv) :=
  ⟨hCore.1, validLazyRand_of_eq_fields P hCore.2.1 rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h),
   hCore.2.2.1, hCore.2.2.2⟩

theorem validTagStateCore_of_runLazyPost {S : Setup} (P : Primitives)
    (eagerRoHonest eagerRand : Bool) (post : LazyPost) (lst : KeyIndLazyState S)
    (hCore : ValidTagStateCore P lst.adv) {y : KeyIndResponse × KeyIndLazyState S}
    (hy : y ∈ support (runLazyPost eagerRoHonest eagerRand S post lst)) :
    ValidTagStateCore P y.2.adv ∧ y.2.adv.advRoLog = lst.adv.advRoLog ∧
      y.2.adv.shCr.sendCount = lst.adv.shCr.sendCount := by
  let Inv (a0 a1 : KeyIndAdvCutoffState S) : Prop :=
    ValidTagStateCore P a1 ∧ a1.advRoLog = a0.advRoLog ∧ a1.shCr.sendCount = a0.shCr.sendCount
  have hRo : ∀ l1 sec z, ValidTagStateCore P l1.adv → z ∈ support ((roLens S).eval l1 sec) → Inv l1.adv z.2.adv :=
    fun _ _ _ hC hz => by
      unfold CacheLens.eval at hz; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨_, c'⟩, _, rfl⟩; exact ⟨validTagStateCore_of_withAdvRoCache P c' hC, rfl, rfl⟩
  have hRand : ∀ l1 pid z, ValidTagStateCore P l1.adv → z ∈ support ((randLens S).eval l1 pid) → Inv l1.adv z.2.adv :=
    fun _ _ _ hC hz => by
      unfold CacheLens.eval at hz; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨_, _⟩, _, rfl⟩; exact ⟨hC, rfl, rfl⟩
  have hRandIf : ∀ pid l1 resp, ValidTagStateCore P l1.adv →
      y ∈ support (evalRandIf eagerRand pid l1 fun l2 => pure (resp, l2)) → Inv l1.adv y.2.adv :=
    fun pid l1 _ hC1 hy1 => by
      unfold evalRandIf at hy1; split_ifs at hy1
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy1
        rcases hy1 with ⟨⟨_, _⟩, h2, rfl⟩; exact hRand l1 (pid l1) _ hC1 h2
      · supp_norm; subst hy1; exact ⟨hC1, rfl, rfl⟩
  cases post with
  | done _ => unfold runLazyPost at hy; supp_norm; subst hy; exact ⟨hCore, rfl, rfl⟩
  | evalRo sec _ =>
    unfold runLazyPost at hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨⟨_, _⟩, h1, rfl⟩; exact hRo lst sec _ hCore h1
  | evalRand pid _ =>
    unfold runLazyPost at hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨⟨_, _⟩, h1, rfl⟩; exact hRand lst pid _ hCore h1
  | handshake isHonest _ _ secrets pid? =>
    unfold runLazyPost evalRoIf at hy; dsimp only at hy
    cases hR : !isHonest || eagerRoHonest <;> simp only [hR, ↓reduceIte, Bool.false_eq_true] at hy
    · cases pid? with
      | none => supp_norm; subst hy; exact ⟨hCore, rfl, rfl⟩
      | some pid => exact hRandIf (fun _ => pid) lst _ hCore hy
    · simp only [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨⟨_, lst1⟩, h1, hy1⟩
      rcases hRo lst secrets _ hCore h1 with ⟨hC1, hLog1, hSend1⟩
      cases pid? with
      | none => supp_norm; subst hy1; exact ⟨hC1, hLog1, hSend1⟩
      | some pid =>
        rcases hRandIf (fun _ => pid) lst1 _ hC1 hy1 with ⟨hC2, hLog2, hSend2⟩
        exact ⟨hC2, hLog2.trans hLog1, hSend2.trans hSend1⟩

theorem prob_badKeyIndFgAny4_le_sum {S : Setup} (P : Primitives) (maxLen : ℕ)
    {α : Type} (mx : ProbComp α) (projSt : α → KeyIndState S) (projLog : α → List Bytes) :
    (𝒟[mx >>= fun x => pure (badKeyIndFgAny4 P maxLen (projSt x) (projLog x))] {true}).toReal ≤
      (∑ uIdx ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[mx >>= fun x => pure (badKeyIndFgDh1At P maxLen uIdx bIdx (projSt x) (projLog x))] {true}).toReal) +
      (∑ sIdx ∈ Finset.range S.N_send_tot, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[mx >>= fun x => pure (badKeyIndFgDh3At P maxLen sIdx bIdx (projSt x) (projLog x))] {true}).toReal) +
      (∑ sIdx ∈ Finset.range S.N_send_tot, ∑ kIdx ∈ Finset.range S.N_id,
        (𝒟[mx >>= fun x => pure (badKeyIndFgDh2At P maxLen sIdx kIdx (projSt x) (projLog x))] {true}).toReal) +
      (∑ sIdx ∈ Finset.range S.N_send_opk_tot, ∑ oIdx ∈ Finset.range S.N_opk_tot,
        (𝒟[mx >>= fun x => pure (badKeyIndFgDh4At P maxLen sIdx oIdx (projSt x) (projLog x))] {true}).toReal) := by
  let g1 x := badKeyIndFgAny P maxLen (projSt x) (projLog x)
  let g2 x := (List.range S.N_send_tot).any fun sIdx => (List.range S.N_id).any fun kIdx =>
    badKeyIndFgDh2At P maxLen sIdx kIdx (projSt x) (projLog x)
  let g4 x := (List.range S.N_send_opk_tot).any fun sIdx => (List.range S.N_opk_tot).any fun oIdx =>
    badKeyIndFgDh4At P maxLen sIdx oIdx (projSt x) (projLog x)
  change (𝒟[mx >>= fun x => pure ((g1 x || g2 x) || g4 x)] {true}).toReal ≤ _
  linarith [prob_or_le_add_fg mx (fun x => g1 x || g2 x) g4, prob_or_le_add_fg mx g1 g2,
    prob_badKeyIndFgAny_le_sum P maxLen mx projSt projLog,
    toReal_any_double_range_le_sum2 mx S.N_send_tot S.N_id (fun i j x => badKeyIndFgDh2At P maxLen i j (projSt x) (projLog x)),
    toReal_any_double_range_le_sum2 mx S.N_send_opk_tot S.N_opk_tot (fun i j x => badKeyIndFgDh4At P maxLen i j (projSt x) (projLog x))]

theorem sum_range_mul_div_mod (M N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range (M * N), f (k / N) (k % N) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, f i j := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    have hjLt : j < N := Finset.mem_range.mp hj
    have hDiv : (m * N + j) / N = m := by nat_divmod
    have hMod : (m * N + j) % N = j := by nat_divmod
    rw [hDiv, hMod]

end Proofs.SignalPqxdh.Security
