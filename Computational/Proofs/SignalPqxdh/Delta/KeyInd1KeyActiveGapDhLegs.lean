/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1Key -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHopB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyA
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkCoupling

/-!
# Active Creation-Order `GapDhWithSign` Pre-Sampling, Unified Core, and Leg `DH2`

Consolidates creation-order slot lookup maps, ordinal pre-sampling equivalences, unified step
shapes (`FgStepShape`), `SlotRetarget` / `step*Slot` combinators, direct simulation bridges from
`fgKeyInd1KeyActiveStep` to static steps, the generic per-ordinal `GapDhWithSign` wrapper, and the
active creation-order `DH2` (`Ik`) bound.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory (measure_ne_top)
open OracleSpec OracleComp
open SignalPqxdh (Setup Bytes PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput SessionId
  KeyIndQuery KeyIndResponse KeyIndState KeyIndInitiatorEntry KeyIndAdversary keyIndSpec
  QueryBudget BoundedAdv isGameQuery Primitives CryptoWellFormedPrimitivesδ GapDhWithSignAdv
  GapDhWithSign gapDhWithSignExp GapDhWithSignReal sampleScalar32 sampleCoins32 sampleRandom64
  encodeEC encodeKEM activeIdCount activeSendCount pqxdhKeyIndImpl resolveSigPk koskBundleOk)
open SignalPqxdh.Security (IsSendSessionId spkSlotFlatIdx_lt opkSlotFlatIdx opkSlotFlatIdx_lt
  opkSlotFlatIdx_inj bundleSignedMessages)
open SignalPqxdh.Security.FgGapDh (FgKeyIndSimState spkBundleFlatIdx initSessionSlotIdx)
open SignalPqxdh.Security.FgGapDh.Opk (opkFlatIdx)
open SignalPqxdh.Security.FgGapDh1Key (FgKeyInd1KeySimState)
open Proofs.SignalPqxdh.Security.FgGapDh (KeyIndFgCutoffState spkBundleFlatIdxVal
  badKeyIndFgDh1At badKeyIndFgDh3At initSessionSlotIdx_sendOPK_lt initSessionSlotIdx_sendNoOPK_lt
  initSessionSlotIdx_inj_of_lt spkBundleFlatIdx_inj StateT_run_mk liftFgBase pqxdhKeyIndFgImpl
  fgPreGenSPK fgPreInitiate fgPreInitiateAfterCoins fgPreInitiate_run_eq_afterCoins
  pqxdhKeyIndFgPreImpl mem_support_liftFgBase mem_support_pqxdhKeyIndFgPreImpl_elim
  evalDist_simulateQ_preSample_slot_eq evalDist_simulateQ_preSample_slot_eq_c0
  evalDist_bind_true_mono_of_support evalDist_bind_true_eq_zero_of_support
  length_of_mem_support_sampleScalar32 erasePrincipalsFg eraseSpkBundlesFg eraseSessionsFg
  erasePrincipalEntryFg eraseSpkBundleEntryFg eraseSessionEntryFg deadDh1
  deadDh1_eq_of_principals fgRunInitiatePure fgKeyIndStepPure gapDhFullImpl
  simulateQ_primBaseImpl_koskBundleOkPrim simulateQ_primBaseImpl_resolveSigPkPrim
  simulateQ_primBaseImpl_lookupSpkSkPrim simulateQ_primBaseImpl_isHonestUncorruptedPeerPrim
  simulateQ_primBaseImpl_checkBundleProvenancePrim simulateQ_primBaseImpl_findHonestPrincipalPrim
  simulateQ_gapDhFullImpl_unifGdh simulateQ_gapDhFullImpl_embedPrim
  simulateQ_gapDhFullImpl_primGdhQ_x25519Base simulateQ_gapDhFullImpl_primGdhQ_sigSign
  simulateQ_gapDhFullImpl_primGdhQ_sigVerify simulateQ_gapDhFullImpl_primGdhQ_kemKeyGen
  simulateQ_gapDhFullImpl_primGdhQ_kemEncaps simulateQ_gapDhFullImpl_computeTwoSideOrPairPos
  simulateQ_gapDhFullImpl_computeOptPos simulateQ_gapDhFullImpl_fgPatch
  simulateQ_gapDhFullImpl_chooseInitPartnerDrKeyRandGdh simulateQ_gapDhFullImpl_fgRunAcceptOPKGdh
  simulateQ_gapDhFullImpl_fgKeyIndStep simulateQ_gapDhFullImpl_extractCdhFromSimState
  simulateQ_run_query_inl simulateQ_run_query_inr)
open Proofs.SignalPqxdh.Security.FgGapDh.Ik (badKeyIndFgDh2At eraseStateFgIk prinTargetIsV
  sessDeadIk deadDh2 deadDh2_eq_of_prin_sess deadDh2_prin_cons_eq deadDh1_mono_map_corrupted
  pqxdhKeyIndFgPreImpl_preserves_deadDh2 badKeyIndFgDh2At_eq_false_of_deadDh2
  simulateQ_gapDhFullImpl_extractCdh2FromAdvRoLog pureExtractCdh2FromAdvRoLog)
open Proofs.SignalPqxdh.Security.FgGapDh.Opk (badKeyIndFgDh4At eraseOpkEntryFg eraseOpkEntriesFg
  spkBundleFlatIdx_ne_noSpkIdx fgPreGenOPK pqxdhKeyIndFgPreImplOpk
  simulateQ_gapDhFullImpl_fgRunAcceptOPKGdhOpk simulateQ_gapDhFullImpl_extractCdh4FromAdvRoLog)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (pqxdhKeyIndFgImpl1Key runKeyIndFgSim1Key
  gapDhWithSignFullImpl fgPreInitPrin1Key fgPreInitPrin1Key_false_eq pqxdhKeyIndFgPreImpl1Key
  pqxdhKeyIndFgPreImpl1Key_none_none_eq pqxdhKeyIndFgPreImpl1KeyIk
  pqxdhKeyIndFgPreImpl1KeyIk_none_eq pqxdhKeyIndFgPreImpl1KeyIk_eq_of_ne_initPrin
  pqxdhKeyIndFgPreImpl1KeyIk_eq_fgPreImpl_of_ne_initPrin pqxdhKeyIndFgPreImpl1KeyOpk
  pqxdhKeyIndFgPreImpl1KeyOpk_none_eq clearTargetPrinSecSign clearTargetSecIKAsign
  clearTargetSecIKAsignBase clearTargetSecIKAsign_base_principals
  clearTargetSecIKAsign_base_spkBundles clearTargetSecIKAsign_base_sessions
  simulateQ_gapDhWithSignFullImpl_unifGdhSign simulateQ_gapDhWithSignFullImpl_liftGdhToSign
  simulateQ_gapDhWithSignFullImpl_primGdhSignQ_x25519Base
  simulateQ_gapDhWithSignFullImpl_primGdhSignQ_kemKeyGen simulateQ_gapDhWithSignFullImpl_sigChalQ
  simulateQ_gapDhWithSignFullImpl_runWithGdhSignStep fgInitPrin1KeyPure fgGenSPK1KeyPure
  fgKeyInd1KeyStepPureIk fgKeyInd1KeySimImplIk FgSimInvDh2_1Key fgSimInvDh2_1Key_empty
  fgSimInvDh2_1Key_terminal_le fgStepCoupling_dh2_1Key)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (FgActiveParams activeParamsDh2
  FgKeyInd1KeyActiveSimState optNatMatches optNatMatches_none liftSimStep1KeyActive
  fgInitPrin1KeyActiveGdh fgGenSpkActiveGdh fgGenSPK1KeyActiveGdh fgGenOPKActiveGdh
  fgRunInitiateActiveGdh fgInitiateActiveGdh fgKeyInd1KeyActiveStep fgKeyInd1KeyActiveFinish
  fgKeyInd1KeyActiveRunWithParams fgKeyInd1KeyGapDhActiveAdvAtIk)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths (PqxdhStepShape
  mem_support_pqxdhKeyIndImpl)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs

public section

/-! ## Creation-order slot maps, `ordLookup`, and bad-event predicates -/

@[expose] def ordLookup {α β : Type} (proj : α → β) (dflt : β) (xs : List α) (ord : Nat) : β :=
  match xs.reverse[ord]? with | some a => proj a | none => dflt

@[expose] def prinSlotAtOrd (S : Setup) (st : KeyIndState S) (pOrd : Nat) : Nat :=
  ordLookup Prod.fst S.N_id st.principals pOrd

@[expose] def spkSlotAtOrd (S : Setup) (st : KeyIndState S) (spkOrd : Nat) : Nat :=
  ordLookup (fun kv => spkBundleFlatIdxVal S kv.1) S.N_spk_tot st.spkBundles spkOrd

@[expose] def opkSlotAtOrd (S : Setup) (st : KeyIndState S) (opkOrd : Nat) : Nat :=
  ordLookup (fun kv => opkSlotFlatIdx S kv.1) S.N_opk_tot st.opkEntries opkOrd

@[expose] def sessSlotAtOrd (S : Setup) (st : KeyIndState S) (sOrd : Nat) : Nat :=
  ordLookup (fun s => initSessionSlotIdx s.sid) S.N_send_tot st.sessions sOrd

@[expose] def isOpkInitSession {S : Setup} (s : KeyIndInitiatorEntry S) : Bool :=
  match s.sid with | .sendOPK _ _ => true | _ => false

@[expose] def opkSessions {S : Setup} (st : KeyIndState S) : List (KeyIndInitiatorEntry S) :=
  st.sessions.filter isOpkInitSession

@[expose] def sessOpkSlotAtOrd (S : Setup) (st : KeyIndState S) (sOpkOrd : Nat) : Nat :=
  ordLookup (fun s => initSessionSlotIdx s.sid) S.N_send_tot (opkSessions st) sOpkOrd

@[expose] def badKeyIndFgDh1OrdAt {S : Setup} (P : Primitives) (maxLen pOrd spkOrd : Nat)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  badKeyIndFgDh1At P maxLen (prinSlotAtOrd S st pOrd) (spkSlotAtOrd S st spkOrd) st advRoLog

@[expose] def badKeyIndFgDh3OrdAt {S : Setup} (P : Primitives) (maxLen sOrd spkOrd : Nat)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  badKeyIndFgDh3At P maxLen (sessSlotAtOrd S st sOrd) (spkSlotAtOrd S st spkOrd) st advRoLog

@[expose] def badKeyIndFgDh2OrdAt {S : Setup} (P : Primitives) (maxLen sOrd pOrd : Nat)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  badKeyIndFgDh2At P maxLen (sessSlotAtOrd S st sOrd) (prinSlotAtOrd S st pOrd) st advRoLog

@[expose] def badKeyIndFgDh4OrdAt {S : Setup} (P : Primitives) (maxLen sOpkOrd opkOrd : Nat)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  badKeyIndFgDh4At P maxLen (sessOpkSlotAtOrd S st sOpkOrd) (opkSlotAtOrd S st opkOrd) st advRoLog

theorem ordLookup_of_ge {α β : Type} {proj : α → β} {dflt : β} {xs : List α} {ord : Nat}
    (h : xs.length ≤ ord) : ordLookup proj dflt xs ord = dflt := by
  unfold ordLookup; rw [List.getElem?_eq_none (by simpa using h)]

theorem ordLookup_cons_eq {α β : Type} (proj : α → β) (dflt : β) (x : α) (xs : List α) :
    ordLookup proj dflt (x :: xs) xs.length = proj x := by
  unfold ordLookup; rw [List.reverse_cons, List.getElem?_append_right (by simp)]; simp

theorem ordLookup_cons_of_lt {α β : Type} (proj : α → β) (dflt : β) (x : α) {xs : List α}
    {ord : Nat} (h : ord < xs.length) :
    ordLookup proj dflt (x :: xs) ord = ordLookup proj dflt xs ord := by
  unfold ordLookup; rw [List.reverse_cons, List.getElem?_append_left (by simpa using h)]

theorem ordLookup_cons_cases {α β : Type} (proj : α → β) (dflt : β) (x : α) (xs : List α)
    (ord : Nat) :
    ordLookup proj dflt (x :: xs) ord =
      if ord < xs.length then ordLookup proj dflt xs ord
      else if xs.length == ord then proj x else dflt := by
  rcases lt_trichotomy ord xs.length with hLt | rfl | hGt
  · simp [hLt, ordLookup_cons_of_lt _ _ _ hLt]
  · simp [ordLookup_cons_eq]
  · rw [ordLookup_of_ge (by simp only [List.length_cons]; omega)]
    simp [Nat.not_lt.mpr (Nat.le_of_lt hGt), beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hGt)]

theorem ordLookup_eq_ite {α β : Type} (proj : α → β) (dflt : β) (xs : List α) (ord : Nat) :
    (if ord < xs.length then ordLookup proj dflt xs ord else dflt) =
      ordLookup proj dflt xs ord := by
  split_ifs with h <;> [rfl; exact (ordLookup_of_ge (Nat.le_of_not_lt h)).symm]

theorem ordLookup_mem_of_lt {α β : Type} {proj : α → β} {dflt : β} {xs : List α} {ord : Nat}
    (h : ord < xs.length) : ∃ a ∈ xs, ordLookup proj dflt xs ord = proj a := by
  have hRev : ord < xs.reverse.length := by simpa using h
  refine ⟨xs.reverse[ord], List.mem_reverse.mp (List.getElem_mem hRev), ?_⟩
  unfold ordLookup; rw [List.getElem?_eq_getElem hRev]

theorem ordLookup_exists_of_mem {α β : Type} {proj : α → β} {dflt : β} {xs : List α} {a : α}
    (ha : a ∈ xs) : ∃ ord < xs.length, ordLookup proj dflt xs ord = proj a := by
  obtain ⟨ord, hOrdLt, hGet⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr ha)
  refine ⟨ord, by simpa using hOrdLt, ?_⟩
  unfold ordLookup; rw [List.getElem?_eq_getElem hOrdLt, hGet]

theorem ordLookup_eq_of_map {α β γ : Type} (g : β → γ) (f : α → β) (dflt : γ)
    {xs ys : List α} (h : xs.map f = ys.map f) (ord : Nat) :
    ordLookup (g ∘ f) dflt xs ord = ordLookup (g ∘ f) dflt ys ord := by
  have mp : ∀ l : List α, ordLookup g dflt (l.map f) ord = ordLookup (g ∘ f) dflt l ord :=
    fun l => by unfold ordLookup; rw [← List.map_reverse, List.getElem?_map]; cases l.reverse[ord]? <;> rfl
  rw [← mp, h, mp]

theorem opkSessions_cons {S : Setup} {st1 st2 : KeyIndState S} (s : KeyIndInitiatorEntry S)
    (h : st2.sessions = s :: st1.sessions) :
    opkSessions st2 = if isOpkInitSession s then s :: opkSessions st1 else opkSessions st1 := by
  unfold opkSessions; rw [h, List.filter_cons]

theorem opkSessions_map_sid_of_map_sid {S : Setup} {st1 st2 : KeyIndState S}
    (hSess : st2.sessions.map KeyIndInitiatorEntry.sid = st1.sessions.map KeyIndInitiatorEntry.sid) :
    (opkSessions st2).map KeyIndInitiatorEntry.sid =
      (opkSessions st1).map KeyIndInitiatorEntry.sid := by
  have hf : ∀ L : List (KeyIndInitiatorEntry S),
      (L.filter isOpkInitSession).map KeyIndInitiatorEntry.sid =
        (L.map KeyIndInitiatorEntry.sid).filter
          (fun sid => match sid with | .sendOPK _ _ => true | _ => false) := by
    intro L; induction L with
    | nil => rfl
    | cons s _ ih =>
      rw [List.filter_cons, List.map_cons, List.filter_cons]
      change (if match s.sid with | .sendOPK _ _ => true | _ => false then s :: _ else _).map _ = _
      cases h : s.sid <;> simp [h, ih]
  unfold opkSessions; rw [hf, hf, hSess]

theorem opkSessions_length_eq_of_map_sid {S : Setup} {st1 st2 : KeyIndState S}
    (hSess : st2.sessions.map KeyIndInitiatorEntry.sid = st1.sessions.map KeyIndInitiatorEntry.sid) :
    (opkSessions st2).length = (opkSessions st1).length := by
  simpa using congrArg List.length (opkSessions_map_sid_of_map_sid hSess)

theorem any_map_eq {α β : Type*} [BEq β] (f : α → β) (a : β) {l1 l2 : List α}
    (h : l1.map f = l2.map f) :
    l1.any (fun x => f x == a) = l2.any (fun x => f x == a) := by
  simpa only [List.any_map, Function.comp_def] using congrArg (fun L => L.any (· == a)) h

theorem initSessionSlotIdx_lt_of_isSendSessionId {S : Setup} (sid : SessionId S)
    (hSend : IsSendSessionId S sid) : initSessionSlotIdx sid < S.N_send_tot := by
  cases sid with
  | sendOPK u i => have := initSessionSlotIdx_sendOPK_lt u i; unfold Setup.N_send_tot; omega
  | sendNoOPK u i => exact initSessionSlotIdx_sendNoOPK_lt u i
  | recvOPK _ _ _ | recvNoOPK _ _ => cases hSend

theorem mem_support_pqxdhKeyIndFgImpl_base {S : Setup} (P : Primitives) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgImpl S P q).run hst)) :
    (x.1, x.2.base) ∈ support ((pqxdhKeyIndImpl true S P q).run hst.base) := by
  cases q <;> (
    dsimp only [pqxdhKeyIndFgImpl, StateT_run_mk] at hx
    rcases MonadAttach.mem_support_bind.mp hx with ⟨⟨r, b'⟩, hb, hEq⟩
    rw [support_pure, Set.mem_singleton_iff] at hEq; cases hEq; exact hb)

/-! ## Unified pre-sampling step shape and bounds -/

structure BaseBounds (S : Setup) (st : KeyIndState S) : Prop where
  prin : ∀ kv ∈ st.principals, kv.1 < S.N_id
  spk  : ∀ kb ∈ st.spkBundles, kb.1.1 < S.N_id ∧ kb.1.2 < S.N_recv
  opk  : ∀ kv ∈ st.opkEntries, kv.1.1 < S.N_id ∧ kv.1.2.1 < S.N_recv ∧ kv.1.2.2 < S.N_opk
  sess : ∀ s ∈ st.sessions, IsSendSessionId S s.sid

theorem baseBounds_empty (S : Setup) (secb : Bool) :
    BaseBounds S (KeyIndFgCutoffState.empty S secb).base :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem fgPreInitPrin1Key_elim {S : Setup} (useDh1 : Bool) (kIdx : ℕ)
    (optSk : Option Bytes) (P : Primitives) (u : Fin S.N_id) (hst : KeyIndFgCutoffState S)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((liftFgBase (fgPreInitPrin1Key useDh1 kIdx optSk S P u)).run hst)) :
    (hst.base.principals.any (fun (idx, _) => idx == u.val) = true ∧ x.2.base = hst.base) ∨
    (hst.base.principals.any (fun (idx, _) => idx == u.val) = false ∧
      ∃ (sk : Bytes),
        sk ∈ support (match optSk with
          | some tSk => if useDh1 && (u.val == kIdx) then pure tSk else sampleScalar32
          | none => sampleScalar32) ∧
        x.2.base = { hst.base with principals := (u.val,
          { secIKA0 := sk, ikAPk := P.x25519Base sk, secIKAsign := sk,
            ikSignPk := P.x25519Base sk, corrupted := false }) :: hst.base.principals }) := by
  unfold fgPreInitPrin1Key at hx
  rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
  cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
  · simp only [hAny, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hb
    rcases hb with ⟨sk, hSk, hEq⟩
    exact Or.inr ⟨rfl, sk, hSk, (Prod.mk.inj hEq).2⟩
  · simp only [hAny, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
    exact Or.inl ⟨rfl, (Prod.mk.inj hb).2⟩

theorem fgPreGenSPK_elim {S : Setup} (spkIdx : ℕ) (optVsk : Option Bytes) (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hst : KeyIndFgCutoffState S)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((liftFgBase (fgPreGenSPK spkIdx optVsk S P u j)).run hst)) :
    x.2.base = hst.base ∨
    (hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false ∧
      ∃ (bEntry : SpkBundleEntry),
        (∀ vSk, optVsk = some vSk → (spkBundleFlatIdx S u j == spkIdx) = true →
          bEntry.spkPk = P.x25519Base vSk) ∧
        x.2.base = { hst.base with spkBundles := ((u.val, j.val), bEntry) :: hst.base.spkBundles }) := by
  unfold fgPreGenSPK at hx
  rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
  cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
  · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hb
    cases hF : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
      exact Or.inl (Prod.mk.inj hb).2
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hb
      rcases hb with ⟨sk, hSk, _, _, _, _, _, _, hEq⟩
      refine Or.inr ⟨rfl, _, fun vSk hOpt hTgt => ?_, (Prod.mk.inj hEq).2⟩
      simp only [hOpt, hTgt, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSk; rw [hSk]
  · simp only [hAny, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
    exact Or.inl (Prod.mk.inj hb).2

theorem fgPreInitiate_elim_sid {S : Setup} (useDh1 : Bool) (sIdx : ℕ) (optUsk : Option Bytes)
    (P : Primitives) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) (x : KeyIndResponse × KeyIndState S)
    (hx : x ∈ support ((fgPreInitiate useDh1 sIdx optUsk S P sid u bundle).run st)) :
    x.2 = st ∨ ∃ s roCache', s.sid = sid ∧ st.sessions.any (fun e => e.sid == sid) = false ∧
      x.2 = { st with roCache := roCache', sessions := s :: st.sessions } := by
  unfold fgPreInitiate at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  cases hAny : st.sessions.any (fun e => e.sid == sid)
  · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hx
    cases hP : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hP, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      exact Or.inl (Prod.mk.inj hx).2
    | some p =>
      rcases p with ⟨_, _⟩
      cases hK : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp only [hP, hK, Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hx
        exact Or.inl (Prod.mk.inj hx).2
      · simp only [hP, hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
          MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨_, _, _, _, hb⟩; revert hb; split_ifs
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff]
          intro hEq; exact Or.inl (Prod.mk.inj hEq).2
        · cases P.kemEncaps bundle.pqspkB _ with
          | none =>
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff]
            intro hEq; exact Or.inl (Prod.mk.inj hEq).2
          | some sc =>
            rcases sc with ⟨_, _⟩; dsimp only
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              bind_assoc, pure_bind, MonadAttach.mem_support_bind]
            rintro ⟨⟨_, ro'⟩, _, _, _, hb⟩
            revert hb; cases SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;> (
              intro hb; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
              exact Or.inr ⟨_, ro', rfl, by simp, (Prod.mk.inj hb).2⟩)
  · simp only [hAny, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    exact Or.inl (Prod.mk.inj hx).2

/-- Unified list-key transition shape shared by all one-key pre-sampling implementations. -/
structure FgStepShape {S : Setup} (q : KeyIndQuery S) (st st' : KeyIndState S) : Prop where
  prin : (st'.principals.map Prod.fst = st.principals.map Prod.fst ∧
      ∀ u, q = .initPrin u → st.principals.any (fun (idx, _) => idx == u.val) = true) ∨
    ∃ u e, q = .initPrin u ∧ st.principals.any (fun (idx, _) => idx == u.val) = false ∧
      st'.principals = (u.val, e) :: st.principals
  spk : st'.spkBundles.map Prod.fst = st.spkBundles.map Prod.fst ∨
    ∃ u j b, q = .genSPK u j ∧ st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false ∧
      st'.spkBundles = ((u.val, j.val), b) :: st.spkBundles
  opk : st'.opkEntries.map Prod.fst = st.opkEntries.map Prod.fst ∨
    ∃ u j o e, q = .genOPK u j o ∧
      st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false ∧
      st'.opkEntries = ((u.val, j.val, o.val), e) :: st.opkEntries
  sess : st'.sessions.map KeyIndInitiatorEntry.sid = st.sessions.map KeyIndInitiatorEntry.sid ∨
    (∃ u i bdl s, q = .initiateOPK u i bdl ∧ bdl.opkB?.isSome = true ∧
      st.sessions.any (fun e => e.sid == .sendOPK u i) = false ∧ s.sid = .sendOPK u i ∧
      st'.sessions = s :: st.sessions) ∨
    (∃ u i bdl s, q = .initiateNoOPK u i bdl ∧ bdl.opkB?.isNone = true ∧
      st.sessions.any (fun e => e.sid == .sendNoOPK u i) = false ∧ s.sid = .sendNoOPK u i ∧
      st'.sessions = s :: st.sessions)

private theorem fgStepShape_of_eq {S : Setup} {q : KeyIndQuery S} {st st' : KeyIndState S}
    (hEq : st' = st)
    (hNoP : ∀ u, q = .initPrin u → st.principals.any (fun (idx, _) => idx == u.val) = true) :
    FgStepShape q st st' :=
  ⟨Or.inl ⟨by rw [hEq], hNoP⟩, Or.inl (by rw [hEq]), Or.inl (by rw [hEq]), Or.inl (by rw [hEq])⟩

theorem fgStepShape_of_preImpl1Key {S : Setup} (useDh1 : Bool) (uSlot spkSlot : ℕ)
    (optUsk optVsk : Option Bytes) (P : Primitives) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhKeyIndFgPreImpl1Key useDh1 uSlot spkSlot optUsk optVsk S P q).run hst)) :
    FgStepShape q hst.base x.2.base := by
  have hNP : (∀ u, q ≠ .initPrin u) →
      ∀ u, q = .initPrin u → hst.base.principals.any (fun (idx, _) => idx == u.val) = true :=
    fun h u hq => absurd hq (h u)
  cases q with
  | initPrin u =>
    rcases fgPreInitPrin1Key_elim useDh1 uSlot optUsk P u hst x hx with ⟨hAny, hB⟩ | ⟨hAny, _, _, hB⟩
    · exact fgStepShape_of_eq hB (fun _ h => by cases h; exact hAny)
    · exact ⟨Or.inr ⟨u, _, rfl, hAny, by rw [hB]⟩, Or.inl (by rw [hB]),
        Or.inl (by rw [hB]), Or.inl (by rw [hB])⟩
  | genSPK u j =>
    rcases fgPreGenSPK_elim spkSlot optVsk P u j hst x hx with hB | ⟨hAny, _, _, hB⟩
    · exact fgStepShape_of_eq hB (fun _ h => by cases h)
    · exact ⟨Or.inl ⟨by rw [hB], fun _ h => by cases h⟩, Or.inr ⟨u, j, _, rfl, hAny, by rw [hB]⟩,
        Or.inl (by rw [hB]), Or.inl (by rw [hB])⟩
  | initiateOPK u i bdl =>
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    cases hOpt : bdl.opkB? with
    | none =>
      simp only [hOpt, Option.isNone_none, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hb
      exact fgStepShape_of_eq (Prod.mk.inj hb).2 (fun _ h => by cases h)
    | some _ =>
      simp only [hOpt, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hb
      rcases fgPreInitiate_elim_sid useDh1 uSlot optUsk P (.sendOPK u i) u bdl hst.base
          (x.1, x.2.base) hb with hB | ⟨s, _, hSid, hAny, hB⟩
      · exact fgStepShape_of_eq hB (fun _ h => by cases h)
      · dsimp only at hB
        exact ⟨Or.inl ⟨by rw [hB], fun _ h => by cases h⟩, Or.inl (by rw [hB]),
          Or.inl (by rw [hB]), Or.inr (Or.inl ⟨u, i, bdl, s, rfl, by simp [hOpt], hAny, hSid, by rw [hB]⟩)⟩
  | initiateNoOPK u i bdl =>
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    cases hOpt : bdl.opkB? with
    | some _ =>
      simp only [hOpt, Option.isSome_some, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hb
      exact fgStepShape_of_eq (Prod.mk.inj hb).2 (fun _ h => by cases h)
    | none =>
      simp only [hOpt, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb
      rcases fgPreInitiate_elim_sid useDh1 uSlot optUsk P (.sendNoOPK u i) u bdl hst.base
          (x.1, x.2.base) hb with hB | ⟨s, _, hSid, hAny, hB⟩
      · exact fgStepShape_of_eq hB (fun _ h => by cases h)
      · dsimp only at hB
        exact ⟨Or.inl ⟨by rw [hB], fun _ h => by cases h⟩, Or.inl (by rw [hB]),
          Or.inl (by rw [hB]), Or.inr (Or.inr ⟨u, i, bdl, s, rfl, by simp [hOpt], hAny, hSid, by rw [hB]⟩)⟩
  | genOPK u j o =>
    have hS := mem_support_pqxdhKeyIndImpl true S P (.genOPK u j o) hst.base (x.1, x.2.base)
      (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [PqxdhStepShape] at hS
    rcases hS with hB | ⟨hAny, _, hB⟩
    · exact fgStepShape_of_eq hB (fun _ h => by cases h)
    · exact ⟨Or.inl ⟨by rw [hB], fun _ h => by cases h⟩, Or.inl (by rw [hB]),
        Or.inr ⟨u, j, o, _, rfl, hAny, by rw [hB]⟩, Or.inl (by rw [hB])⟩
  | corruptIK u =>
    have hS := mem_support_pqxdhKeyIndImpl true S P (.corruptIK u) hst.base (x.1, x.2.base)
      (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [PqxdhStepShape] at hS
    rcases hS with hB | hB
    · exact fgStepShape_of_eq hB (fun _ h => by cases h)
    · exact ⟨Or.inl ⟨by rw [hB]; simp [List.map_map, Function.comp_def]; intro a b _; split_ifs <;> rfl,
        fun _ h => by cases h⟩, Or.inl (by rw [hB]), Or.inl (by rw [hB]), Or.inl (by rw [hB])⟩
  | revealSpkSk u j =>
    have hS := mem_support_pqxdhKeyIndImpl true S P (.revealSpkSk u j) hst.base (x.1, x.2.base)
      (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [PqxdhStepShape] at hS
    rcases hS with hB | hB
    · exact fgStepShape_of_eq hB (fun _ h => by cases h)
    · exact ⟨Or.inl ⟨by rw [hB], fun _ h => by cases h⟩,
        Or.inl (by rw [hB]; simp [List.map_map, Function.comp_def]; intro a b c _; split_ifs <;> rfl),
        Or.inl (by rw [hB]), Or.inl (by rw [hB])⟩
  | acceptOPK _ _ _ _ =>
    rcases mem_support_pqxdhKeyIndImpl true S P _ hst.base (x.1, x.2.base)
        (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx) with ⟨hP, hS, hSe, hO⟩
    exact ⟨Or.inl ⟨by rw [hP], hNP (fun _ h => by cases h)⟩, Or.inl (by rw [hS]),
      Or.inl (by simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hO),
      Or.inl (by rw [hSe])⟩
  | testSession _ | revealSessionKey _ =>
    rcases mem_support_pqxdhKeyIndImpl true S P _ hst.base (x.1, x.2.base)
        (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx) with ⟨hP, hS, hO, hSe⟩
    exact ⟨Or.inl ⟨by rw [hP], hNP (fun _ h => by cases h)⟩, Or.inl (by rw [hS]),
      Or.inl (by rw [hO]),
      Or.inl (by simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hSe)⟩
  | acceptNoOPK _ _ _ _ | roQuery _ | registerKey _ | revealDhSecrets =>
    rcases mem_support_pqxdhKeyIndImpl true S P _ hst.base (x.1, x.2.base)
        (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx) with ⟨hP, hS, hO, hSe⟩
    exact ⟨Or.inl ⟨by rw [hP], hNP (fun _ h => by cases h)⟩, Or.inl (by rw [hS]),
      Or.inl (by rw [hO]), Or.inl (by rw [hSe])⟩

theorem fgStepShape_of_preImpl1KeyIk {S : Setup} (sSlot pSlot : ℕ) (optIk optEk : Option Bytes)
    (P : Primitives) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyIk sSlot pSlot optIk optEk S P q).run hst)) :
    FgStepShape q hst.base x.2.base := by
  cases q with
  | initPrin u =>
    rcases fgPreInitPrin1Key_elim true pSlot optIk P u hst x hx with ⟨hAny, hB⟩ | ⟨hAny, _, _, hB⟩
    · exact fgStepShape_of_eq hB (fun _ h => by cases h; exact hAny)
    · exact ⟨Or.inr ⟨u, _, rfl, hAny, by rw [hB]⟩, Or.inl (by rw [hB]),
        Or.inl (by rw [hB]), Or.inl (by rw [hB])⟩
  | _ => exact fgStepShape_of_preImpl1Key false sSlot S.N_spk_tot optEk none P _ hst x hx

theorem fgStepShape_of_preImpl1KeyOpk {S : Setup} (sOpkSlot opkSlot : ℕ)
    (optUsk optVsk : Option Bytes) (P : Primitives) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOpk sOpkSlot opkSlot optUsk optVsk S P q).run hst)) :
    FgStepShape q hst.base x.2.base := by
  cases q with
  | initPrin u =>
    rcases fgPreInitPrin1Key_elim false S.N_id none P u hst x hx with ⟨hAny, hB⟩ | ⟨hAny, _, _, hB⟩
    · exact fgStepShape_of_eq hB (fun _ h => by cases h; exact hAny)
    · exact ⟨Or.inr ⟨u, _, rfl, hAny, by rw [hB]⟩, Or.inl (by rw [hB]),
        Or.inl (by rw [hB]), Or.inl (by rw [hB])⟩
  | genOPK u j o =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk pqxdhKeyIndFgPreImplOpk fgPreGenOPK at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hb
      rcases hb with ⟨_, _, hEq⟩; have hB := (Prod.mk.inj hEq).2
      exact ⟨Or.inl ⟨by rw [hB], fun _ h => by cases h⟩, Or.inl (by rw [hB]),
        Or.inr ⟨u, j, o, _, rfl, hAny, by rw [hB]⟩, Or.inl (by rw [hB])⟩
    · simp only [hAny, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
      exact fgStepShape_of_eq (Prod.mk.inj hb).2 (fun _ h => by cases h)
  | _ => exact fgStepShape_of_preImpl1Key false sOpkSlot S.N_spk_tot optUsk none P _ hst x hx

theorem FgStepShape.preserves_baseBounds {S : Setup} {q : KeyIndQuery S} {st st' : KeyIndState S}
    (hSh : FgStepShape q st st') (hV : BaseBounds S st) : BaseBounds S st' := by
  refine ⟨fun kv hm => ?_, fun kb hm => ?_, fun kv hm => ?_, fun s hm => ?_⟩
  · rcases hSh.prin with ⟨hM, _⟩ | ⟨u, _, _, _, hC⟩
    · rcases List.mem_map.mp (hM ▸ List.mem_map_of_mem hm) with ⟨kv0, hm0, hEq⟩
      exact hEq ▸ hV.prin kv0 hm0
    · rw [hC] at hm; exact (List.mem_cons.mp hm).elim (fun h => h ▸ u.isLt) (hV.prin kv)
  · rcases hSh.spk with hM | ⟨u, j, _, _, _, hC⟩
    · rcases List.mem_map.mp (hM ▸ List.mem_map_of_mem hm) with ⟨kb0, hm0, hEq⟩
      exact hEq ▸ hV.spk kb0 hm0
    · rw [hC] at hm; exact (List.mem_cons.mp hm).elim (fun h => h ▸ ⟨u.isLt, j.isLt⟩) (hV.spk kb)
  · rcases hSh.opk with hM | ⟨u, j, o, _, _, _, hC⟩
    · rcases List.mem_map.mp (hM ▸ List.mem_map_of_mem hm) with ⟨kv0, hm0, hEq⟩
      exact hEq ▸ hV.opk kv0 hm0
    · rw [hC] at hm
      exact (List.mem_cons.mp hm).elim (fun h => h ▸ ⟨u.isLt, j.isLt, o.isLt⟩) (hV.opk kv)
  · rcases hSh.sess with hM | ⟨_, _, _, _, _, _, _, hSid, hC⟩ | ⟨_, _, _, _, _, _, _, hSid, hC⟩
    · rcases List.mem_map.mp (hM ▸ List.mem_map_of_mem hm) with ⟨s0, hm0, hEq⟩
      exact hEq ▸ hV.sess s0 hm0
    · rw [hC] at hm; exact (List.mem_cons.mp hm).elim (fun h => h ▸ hSid ▸ trivial) (hV.sess s)
    · rw [hC] at hm; exact (List.mem_cons.mp hm).elim (fun h => h ▸ hSid ▸ trivial) (hV.sess s)

theorem FgStepShape.lengths_mono {S : Setup} {q : KeyIndQuery S} {st st' : KeyIndState S}
    (hSh : FgStepShape q st st') :
    st.principals.length ≤ st'.principals.length ∧
    st.spkBundles.length ≤ st'.spkBundles.length ∧
    st'.spkBundles.length ≤ st.spkBundles.length + 1 ∧
    st.opkEntries.length ≤ st'.opkEntries.length ∧
    st.sessions.length ≤ st'.sessions.length ∧
    (opkSessions st).length ≤ (opkSessions st').length := by
  have hP : st.principals.length ≤ st'.principals.length := by
    rcases hSh.prin with ⟨hM, _⟩ | ⟨_, _, _, _, hC⟩
    · have := congrArg List.length hM; simp at this; omega
    · rw [hC]; simp
  have hSp : st.spkBundles.length ≤ st'.spkBundles.length ∧
      st'.spkBundles.length ≤ st.spkBundles.length + 1 := by
    rcases hSh.spk with hM | ⟨_, _, _, _, _, hC⟩
    · have := congrArg List.length hM; simp at this; omega
    · rw [hC]; simp
  have hO : st.opkEntries.length ≤ st'.opkEntries.length := by
    rcases hSh.opk with hM | ⟨_, _, _, _, _, _, hC⟩
    · have := congrArg List.length hM; simp at this; omega
    · rw [hC]; simp
  have hSe : st.sessions.length ≤ st'.sessions.length ∧
      (opkSessions st).length ≤ (opkSessions st').length := by
    rcases hSh.sess with hM | ⟨_, _, _, s, _, _, _, _, hC⟩ | ⟨_, _, _, s, _, _, _, _, hC⟩
    · have := congrArg List.length hM; simp at this
      have := opkSessions_length_eq_of_map_sid hM; omega
    · rw [opkSessions_cons s hC, hC]; cases isOpkInitSession s <;> simp
    · rw [opkSessions_cons s hC, hC]; cases isOpkInitSession s <;> simp
  exact ⟨hP, hSp.1, hSp.2, hO, hSe.1, hSe.2⟩

/-! ## Ordinal pre-sampling implementations and equivalences -/

@[expose] def curPrinSlot {S : Setup} (pOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  match q with
  | .initPrin u => if hst.base.principals.length == pOrd then u.val else S.N_id
  | _ => S.N_id

@[expose] def curSpkSlot {S : Setup} (spkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  match q with
  | .genSPK u j =>
    if hst.base.spkBundles.length == spkOrd then spkBundleFlatIdx S u j else S.N_spk_tot
  | _ => S.N_spk_tot

@[expose] def curOpkSlot {S : Setup} (opkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  match q with
  | .genOPK u j o =>
    if hst.base.opkEntries.length == opkOrd then opkFlatIdx S u j o else S.N_opk_tot
  | _ => S.N_opk_tot

@[expose] def curSessSlot {S : Setup} (sOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  match q with
  | .initiateOPK u i _ =>
    if hst.base.sessions.length == sOrd then initSessionSlotIdx (.sendOPK u i) else S.N_send_tot
  | .initiateNoOPK u i _ =>
    if hst.base.sessions.length == sOrd then initSessionSlotIdx (.sendNoOPK u i) else S.N_send_tot
  | _ => S.N_send_tot

@[expose] def curSessOpkSlot {S : Setup} (sOpkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  match q with
  | .initiateOPK u i _ =>
    if (opkSessions hst.base).length == sOpkOrd then initSessionSlotIdx (.sendOPK u i) else S.N_send_tot
  | _ => S.N_send_tot

@[expose] def pqxdhKeyIndFgPreImpl1KeyOrd (useDh1 : Bool) (uOrd spkOrd : Nat)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp) :=
  fun q => StateT.mk fun hst =>
    (pqxdhKeyIndFgPreImpl1Key useDh1
      (if useDh1 then curPrinSlot uOrd q hst else curSessSlot uOrd q hst)
      (curSpkSlot spkOrd q hst) optUsk optVsk S P q).run hst

@[expose] def pqxdhKeyIndFgPreImpl1KeyOrdIk (sOrd pOrd : Nat)
    (optIkSk optEkSk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp) :=
  fun q => StateT.mk fun hst =>
    (pqxdhKeyIndFgPreImpl1KeyIk (curSessSlot sOrd q hst) (curPrinSlot pOrd q hst)
      optIkSk optEkSk S P q).run hst

@[expose] def pqxdhKeyIndFgPreImpl1KeyOrdOpk (sOpkOrd opkOrd : Nat)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp) :=
  fun q => StateT.mk fun hst =>
    (pqxdhKeyIndFgPreImpl1KeyOpk (curSessOpkSlot sOpkOrd q hst) (curOpkSlot opkOrd q hst)
      optUsk optVsk S P q).run hst

private theorem stateT_run_mk {m : Type → Type} {σ α : Type} (f : σ → m (α × σ)) (s : σ) :
    (StateT.mk f).run s = f s := rfl

theorem pqxdhKeyIndFgPreImpl1KeyOrd_none_none_eq {S : Setup} (useDh1 : Bool)
    (uOrd spkOrd : Nat) (P : Primitives) :
    pqxdhKeyIndFgPreImpl1KeyOrd useDh1 uOrd spkOrd none none S P = pqxdhKeyIndFgImpl1Key S P := by
  funext q; apply StateT.ext; intro hst
  rw [pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk]
  exact congrArg (fun impl => (impl q).run hst)
    (pqxdhKeyIndFgPreImpl1Key_none_none_eq (S := S) useDh1 _ _ P)

theorem pqxdhKeyIndFgPreImpl1KeyOrdIk_none_eq {S : Setup} (sOrd pOrd spkOrd : Nat)
    (optEkSk : Option Bytes) (P : Primitives) :
    pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd none optEkSk S P =
      pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd optEkSk none S P := by
  funext q; apply StateT.ext; intro hst
  rw [pqxdhKeyIndFgPreImpl1KeyOrdIk, pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk, stateT_run_mk]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [congrArg (fun impl => (impl q).run hst)
      (pqxdhKeyIndFgPreImpl1KeyIk_none_eq (curSessSlot sOrd q hst) (curPrinSlot pOrd q hst) optEkSk P)]
  cases q <;> rfl

private theorem evalDist_preSample_prinOrd_1Key {S : Setup} {α : Type} (pOrd : Nat)
    (P : Primitives) (implLazy : QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (implPre : Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hInit : ∀ (u : Fin S.N_id) (s : KeyIndFgCutoffState S) (opt : Option Bytes),
      ((match opt with | some sk => implPre sk | none => implLazy) (.initPrin u)).run s =
      (liftFgBase (fgPreInitPrin1Key true (curPrinSlot pOrd (.initPrin u) s) opt S P u)).run s)
    (hOther : ∀ q s sk, (∀ u, q ≠ .initPrin u) → (implPre sk q).run s = (implLazy q).run s)
    (hMono : ∀ q s x, x ∈ support ((implLazy q).run s) →
      s.base.principals.length ≤ x.2.base.principals.length)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (uSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) + implPre uSk
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) + implLazy
    𝒟[sampleScalar32 >>= fun uSk => (simulateQ (fullPre uSk) oa).run hst >>= obs] =
    𝒟[(simulateQ fullLazy oa).run hst >>= obs] := by
  have hAfter : ∀ (u : Fin S.N_id) (s : KeyIndFgCutoffState S),
      (s.base.principals.length == pOrd) = false → ∀ uSk,
      (implPre uSk (.initPrin u)).run s = (implLazy (.initPrin u)).run s := fun u s hNe uSk => by
    rw [hInit u s (some uSk), hInit u s none]
    have hSlot : (u.val == S.N_id) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt u.isLt)
    unfold curPrinSlot fgPreInitPrin1Key liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hNe,
      Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases s.base.principals.any (fun (idx, _) => idx == u.val) <;> simp [hSlot]
  refine evalDist_simulateQ_preSample_slot_eq sampleScalar32 (fun s => pOrd < s.base.principals.length)
    implLazy implPre (fun q s hFired => ⟨fun uSk => ?_, fun x hx => Nat.lt_of_lt_of_le hFired (hMono q s x hx)⟩)
    (fun q s _ => ?_) oa hst obs
  · cases q with
    | initPrin u => exact hAfter u s (beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hFired)) uSk
    | _ => exact hOther _ s uSk (fun _ h => by cases h)
  · cases q with
    | initPrin u =>
      by_cases hLen : (s.base.principals.length == pOrd) = true
      · simp_rw [fun uSk => hInit u s (some uSk), hInit u s none]
        unfold curPrinSlot fgPreInitPrin1Key liftFgBase
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hLen, ↓reduceIte,
          Bool.true_and, beq_self_eq_true]
        cases s.base.principals.any (fun (idx, _) => idx == u.val)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ⟨fun _ => by
            simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
              StateT.run_set, pure_bind, bind_assoc], fun uSk x hx => ?_⟩
          simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
            StateT.run_set, pure_bind, support_pure, Set.mem_singleton_iff] at hx
          rw [(Prod.mk.inj hx).2]; simp [beq_iff_eq.mp hLen]
        · exact Or.inl (fun _ => rfl)
      · exact Or.inl (hAfter u s (Bool.eq_false_iff.mpr hLen))
    | _ => exact Or.inl (fun uSk => hOther _ s uSk (fun _ h => by cases h))

private theorem evalDist_preSample_spkOrd_1Key {S : Setup} {α : Type}
    (useDh1 : Bool) (targetOrd spkOrd : Nat) (optUsk : Option Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk (some vSk) S P
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk none S P
    𝒟[sampleScalar32 >>= fun vSk => (simulateQ (fullPre vSk) oa).run hst >>= obs] =
    𝒟[(simulateQ fullLazy oa).run hst >>= obs] := by
  have hAfter : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (s : KeyIndFgCutoffState S),
      (s.base.spkBundles.length == spkOrd) = false → ∀ vSk,
      (pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk (some vSk) S P (.genSPK u j)).run s =
      (pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk none S P (.genSPK u j)).run s := by
    intro u j s hNe vSk
    have hSlot : (spkBundleFlatIdx S u j == S.N_spk_tot) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (spkSlotFlatIdx_lt S u.isLt j.isLt))
    unfold pqxdhKeyIndFgPreImpl1KeyOrd curSpkSlot pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl
      fgPreGenSPK liftFgBase
    simp only [StateT_run_mk, hNe, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind]
    cases s.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases s.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rfl | some p => rcases p with ⟨_, _⟩; simp [hSlot]
    · rfl
  refine evalDist_simulateQ_preSample_slot_eq sampleScalar32 (fun s => spkOrd < s.base.spkBundles.length)
    (pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk none S P)
    (fun vSk => pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk (some vSk) S P)
    (fun q s hFired => ⟨fun vSk => ?_, fun x hx => ?_⟩) (fun q s _ => ?_) oa hst obs
  · cases q with
    | genSPK u j => exact hAfter u j s (beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hFired)) vSk
    | _ =>
      rw [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk, stateT_run_mk]
      rfl
  · rw [pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk] at hx
    exact Nat.lt_of_lt_of_le hFired
      (fgStepShape_of_preImpl1Key useDh1 _ _ optUsk none P q s x hx).lengths_mono.2.1
  · cases q with
    | genSPK u j =>
      by_cases hLen : (s.base.spkBundles.length == spkOrd) = true
      · unfold pqxdhKeyIndFgPreImpl1KeyOrd curSpkSlot pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl
          fgPreGenSPK liftFgBase
        simp only [StateT_run_mk, hLen, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
          beq_self_eq_true]
        cases s.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases s.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => exact Or.inl (fun _ => rfl)
          | some p =>
            rcases p with ⟨_, _⟩; dsimp only
            refine Or.inr ⟨fun _ => by
              simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
                StateT.run_set, pure_bind, bind_assoc], fun vSk x hx => ?_⟩
            simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
              StateT.run_set, pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure,
              Set.mem_singleton_iff] at hx
            rcases hx with ⟨_, _, _, _, _, _, hEq⟩
            rw [(Prod.mk.inj hEq).2, ← beq_iff_eq.mp hLen]; simp
        · exact Or.inl (fun _ => rfl)
      · exact Or.inl (hAfter u j s (Bool.eq_false_iff.mpr hLen))
    | _ =>
      exact Or.inl (fun _ => by
        rw [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk, stateT_run_mk]
        rfl)

private theorem evalDist_preSample_opkOrd_1Key {S : Setup} {α : Type}
    (sOpkOrd opkOrd : Nat) (optUsk : Option Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd optUsk (some vSk) S P
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd optUsk none S P
    𝒟[sampleScalar32 >>= fun vSk => (simulateQ (fullPre vSk) oa).run hst >>= obs] =
    𝒟[(simulateQ fullLazy oa).run hst >>= obs] := by
  have hAfter : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (s : KeyIndFgCutoffState S),
      (s.base.opkEntries.length == opkOrd) = false → ∀ vSk,
      (pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd optUsk (some vSk) S P (.genOPK u j o)).run s =
      (pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd optUsk none S P (.genOPK u j o)).run s := by
    intro u j o s hNe vSk
    have hSlot : (opkFlatIdx S u j o == S.N_opk_tot) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (opkSlotFlatIdx_lt S u.isLt j.isLt o.isLt))
    rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk, pqxdhKeyIndFgPreImpl1KeyOrdOpk, stateT_run_mk, stateT_run_mk]
    unfold curOpkSlot pqxdhKeyIndFgPreImpl1KeyOpk pqxdhKeyIndFgPreImplOpk fgPreGenOPK liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hNe,
      Bool.false_eq_true, ↓reduceIte]
    cases s.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) <;> simp [hSlot]
  refine evalDist_simulateQ_preSample_slot_eq sampleScalar32 (fun s => opkOrd < s.base.opkEntries.length)
    (pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd optUsk none S P)
    (fun vSk => pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd optUsk (some vSk) S P)
    (fun q s hFired => ⟨fun vSk => ?_, fun x hx => ?_⟩) (fun q s _ => ?_) oa hst obs
  · cases q with
    | genOPK u j o => exact hAfter u j o s (beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hFired)) vSk
    | _ =>
      rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk, pqxdhKeyIndFgPreImpl1KeyOrdOpk, stateT_run_mk, stateT_run_mk]
      rfl
  · rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk, stateT_run_mk] at hx
    exact Nat.lt_of_lt_of_le hFired
      (fgStepShape_of_preImpl1KeyOpk _ _ optUsk none P q s x hx).lengths_mono.2.2.2.1
  · cases q with
    | genOPK u j o =>
      by_cases hLen : (s.base.opkEntries.length == opkOrd) = true
      · unfold pqxdhKeyIndFgPreImpl1KeyOrdOpk curOpkSlot pqxdhKeyIndFgPreImpl1KeyOpk
          pqxdhKeyIndFgPreImplOpk fgPreGenOPK liftFgBase
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hLen, ↓reduceIte,
          beq_self_eq_true]
        cases s.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ⟨fun _ => by
            simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
              StateT.run_set, pure_bind, bind_assoc], fun vSk x hx => ?_⟩
          simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
            StateT.run_set, pure_bind, support_pure, Set.mem_singleton_iff] at hx
          rw [(Prod.mk.inj hx).2]; simp [beq_iff_eq.mp hLen]
        · exact Or.inl (fun _ => rfl)
      · exact Or.inl (hAfter u j o s (Bool.eq_false_iff.mpr hLen))
    | _ =>
      exact Or.inl (fun _ => by
        rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk, pqxdhKeyIndFgPreImpl1KeyOrdOpk, stateT_run_mk, stateT_run_mk]
        rfl)

private theorem fgPreInitiate_guard_before_c0 {S : Setup} (q : KeyIndQuery S) (tIdx : Nat)
    (P : Primitives) (guard : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hst : KeyIndFgCutoffState S) (hasFired : KeyIndFgCutoffState S → Prop)
    (hFireCons : (initSessionSlotIdx sid == tIdx) = true →
      ∀ (entry : KeyIndInitiatorEntry S) (roCache' : List (Bytes × SignalPqxdh.DRKey)),
        entry.sid = sid →
        hasFired { hst with base := { hst.base with
          roCache := roCache', sessions := entry :: hst.base.sessions } }) :
    let step (optU : Option Bytes) := (liftFgBase (do
      let _ ← get; if guard then return .noneResp
      fgPreInitiate false tIdx optU S P sid u bundle)).run hst
    (∀ uSk, step (some uSk) = step none) ∨
    ∃ (fPre : Bytes → Bytes → ProbComp ((keyIndSpec S).Range q × KeyIndFgCutoffState S)),
      (∀ uSk, step (some uSk) = (sampleCoins32 >>= fPre uSk)) ∧
      (∀ obs : (keyIndSpec S).Range q × KeyIndFgCutoffState S → ProbComp Bool,
        𝒟[step none >>= obs] =
        𝒟[sampleCoins32 >>= fun kemCoins => sampleScalar32 >>= fun uSk =>
          fPre uSk kemCoins >>= obs]) ∧
      (∀ kemCoins,
        (∃ x0, ∀ uSk, fPre uSk kemCoins = pure x0) ∨
        (∀ uSk, ∀ x ∈ support (fPre uSk kemCoins), hasFired x.2)) := by
  intro step
  cases guard
  · have hEq : ∀ optU, step optU = (liftFgBase (fgPreInitiate false tIdx optU S P sid u bundle)).run hst :=
      fun _ => by unfold step liftFgBase; simp
    simp_rw [hEq]
    by_cases hSlot : (initSessionSlotIdx sid == tIdx) = true
    · cases hSid : hst.base.sessions.any (fun e => e.sid == sid)
      · cases hP : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          refine Or.inl (fun _ => ?_); unfold liftFgBase fgPreInitiate
          simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hSid, hP,
            Bool.false_eq_true, ↓reduceIte]
        | some p =>
          rcases p with ⟨idx0, uEntry⟩
          by_cases hKosk : koskBundleOk P hst.base.principals hst.base.spkBundles
              hst.base.opkEntries hst.base.advKeys bundle = true
          · refine Or.inr ⟨fgPreInitiateAfterCoins P sid uEntry bundle hst,
              fun uSk => by
                rw [fgPreInitiate_run_eq_afterCoins tIdx (some uSk) P sid u bundle hst hSid uEntry
                  (Or.inr ⟨idx0, hP⟩) hKosk]; simp [hSlot],
              fun obs => by
                rw [fgPreInitiate_run_eq_afterCoins tIdx none P sid u bundle hst hSid uEntry
                  (Or.inr ⟨idx0, hP⟩) hKosk]; simp only [bind_assoc]
                exact evalDist_bind_bind_swap sampleScalar32 sampleCoins32 _,
              fun kemCoins => ?_⟩
            unfold fgPreInitiateAfterCoins; dsimp only
            by_cases hSig : (!(P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB)
                  (encodeEC bundle.spkB) bundle.spkSig &&
                P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB)
                  (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
            · exact Or.inl ⟨(.noneResp, hst), fun _ => by simp [hSig]⟩
            · simp only [hSig, Bool.false_eq_true, ↓reduceIte]
              cases P.kemEncaps bundle.pqspkB kemCoins with
              | none => exact Or.inl ⟨(.noneResp, hst), fun _ => rfl⟩
              | some sc =>
                rcases sc with ⟨_, _⟩; dsimp only
                refine Or.inr (fun uSk x hx => ?_)
                simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                rcases hx with ⟨⟨_, roCache'⟩, _, _, _, hEq⟩
                rcases x with ⟨_, _⟩; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
                exact hFireCons hSlot _ roCache' rfl
          · refine Or.inl (fun _ => ?_); unfold liftFgBase fgPreInitiate
            simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hSid, hP,
              Bool.eq_false_iff.mpr hKosk, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · refine Or.inl (fun _ => ?_); unfold liftFgBase fgPreInitiate
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hSid, ↓reduceIte]
    · refine Or.inl (fun _ => ?_)
      have hSlotF : (!false && (initSessionSlotIdx sid == tIdx)) = false := by simp [hSlot]
      unfold fgPreInitiate; simp only [hSlotF, Bool.false_eq_true, ↓reduceIte]
  · exact Or.inl (fun _ => by unfold step liftFgBase; simp)

private theorem evalDist_preSample_sessGeneric_1Key {S : Setup} {α : Type}
    (sOrd spkOrd : Nat) (opkOnly : Bool) (optVsk : Option Bytes) (P : Primitives)
    (impl : Option Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hImpl : ∀ optU q s, (impl optU q).run s =
      (pqxdhKeyIndFgPreImpl1Key false
        (if opkOnly then curSessOpkSlot sOrd q s else curSessSlot sOrd q s)
        (curSpkSlot spkOrd q s) optU optVsk S P q).run s)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let full (optU : Option Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) + impl optU
    𝒟[sampleScalar32 >>= fun uSk => (simulateQ (full (some uSk)) oa).run hst >>= obs] =
    𝒟[(simulateQ (full none) oa).run hst >>= obs] := by
  intro full
  let cnt (st : KeyIndState S) : Nat := if opkOnly then (opkSessions st).length else st.sessions.length
  refine evalDist_simulateQ_preSample_slot_eq_c0 sampleScalar32 sampleCoins32
    (fun s => sOrd < cnt s.base) (impl none) (fun uSk => impl (some uSk))
    (fun q s hFired => ⟨fun uSk => ?_, fun x hx => ?_⟩) (fun q s _ => ?_) oa hst obs
  · rw [hImpl (some uSk) q s, hImpl none q s]
    have hNe : (cnt s.base == sOrd) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hFired)
    cases q with
    | initPrin u => simp [pqxdhKeyIndFgPreImpl1Key, fgPreInitPrin1Key_false_eq]
    | initiateOPK u i bundle =>
      have hSlot : (initSessionSlotIdx (.sendOPK u i) == S.N_send_tot) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial))
      have hMk : (if opkOnly then curSessOpkSlot sOrd (.initiateOPK u i bundle) s
          else curSessSlot sOrd (.initiateOPK u i bundle) s) = S.N_send_tot := by
        cases opkOnly <;> simp [cnt, curSessOpkSlot, curSessSlot] at hNe ⊢ <;> simp [hNe]
      rw [hMk]; unfold pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl fgPreInitiate liftFgBase
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
      cases bundle.opkB?.isNone <;> simp [hSlot]
    | initiateNoOPK u i bundle =>
      have hSlot : (initSessionSlotIdx (.sendNoOPK u i) == S.N_send_tot) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i))
      have hMk : (if opkOnly then curSessOpkSlot sOrd (.initiateNoOPK u i bundle) s
          else curSessSlot sOrd (.initiateNoOPK u i bundle) s) = S.N_send_tot := by
        cases opkOnly
        · simp [cnt, curSessSlot] at hNe ⊢; simp [hNe]
        · simp [curSessOpkSlot]
      rw [hMk]; unfold pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl fgPreInitiate liftFgBase
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
      cases bundle.opkB?.isSome <;> simp [hSlot]
    | _ => rfl
  · rw [hImpl none q s] at hx
    have hM := (fgStepShape_of_preImpl1Key false _ _ none optVsk P q s x hx).lengths_mono
    cases opkOnly
    · exact Nat.lt_of_lt_of_le hFired hM.2.2.2.2.1
    · exact Nat.lt_of_lt_of_le hFired hM.2.2.2.2.2
  · simp_rw [hImpl (some _) q s, hImpl none q s]
    cases q with
    | initPrin u =>
      exact Or.inl (fun _ => by simp [pqxdhKeyIndFgPreImpl1Key, fgPreInitPrin1Key_false_eq])
    | initiateOPK u i bundle =>
      refine fgPreInitiate_guard_before_c0 (.initiateOPK u i bundle) _ P bundle.opkB?.isNone
        (.sendOPK u i) u bundle s (fun h => sOrd < cnt h.base) (fun hSlot entry _ hSidEq => ?_)
      have hLen : cnt s.base = sOrd := by
        by_contra hNe
        have hF : (cnt s.base == sOrd) = false := beq_eq_false_iff_ne.mpr hNe
        have hMk : (if opkOnly then curSessOpkSlot sOrd (.initiateOPK u i bundle) s
            else curSessSlot sOrd (.initiateOPK u i bundle) s) = S.N_send_tot := by
          cases opkOnly <;> simp [cnt, curSessOpkSlot, curSessSlot] at hF ⊢ <;> simp [hF]
        rw [hMk, beq_iff_eq] at hSlot
        exact Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial) hSlot
      cases opkOnly
      · simp only [cnt, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hLen ⊢; omega
      · have hIsOpk : isOpkInitSession entry = true := by unfold isOpkInitSession; rw [hSidEq]
        simp only [cnt, ↓reduceIte] at hLen ⊢
        rw [opkSessions_cons (st1 := s.base) entry rfl]
        simp only [hIsOpk, ↓reduceIte, List.length_cons]; omega
    | initiateNoOPK u i bundle =>
      cases opkOnly
      · refine fgPreInitiate_guard_before_c0 (.initiateNoOPK u i bundle) _ P bundle.opkB?.isSome
          (.sendNoOPK u i) u bundle s (fun h => sOrd < cnt h.base) (fun hSlot _ _ _ => ?_)
        have hLen : s.base.sessions.length = sOrd := by
          by_contra hNe
          simp [curSessSlot, beq_eq_false_iff_ne.mpr hNe, beq_iff_eq] at hSlot
          exact Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i) hSlot
        dsimp only [cnt]; simp [hLen]
      · refine Or.inl (fun _ => ?_)
        have hSlot : (initSessionSlotIdx (.sendNoOPK u i) == S.N_send_tot) = false :=
          beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i))
        unfold curSessOpkSlot pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl fgPreInitiate liftFgBase
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
        cases bundle.opkB?.isSome <;> simp [hSlot]
    | _ => exact Or.inl (fun _ => rfl)

private theorem evalDist_runKeyIndFgSim1Key_eq_preSample_pair {S : Setup} (P : Primitives)
    (A : KeyIndAdversary S) (obs : Bool × Bool × KeyIndFgCutoffState S → ProbComp Bool)
    (swapFirst : Bool)
    (implBoth : Bytes → Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (implMid : Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hInner : ∀ (secb : Bool) (a : Bytes),
      let lift := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp)
      𝒟[sampleScalar32 >>= fun b =>
          (simulateQ (lift + (if swapFirst then implBoth b a else implBoth a b)) A.run).run
            (KeyIndFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ (lift + implMid a) A.run).run
          (KeyIndFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)])
    (hOuter : ∀ (secb : Bool),
      let lift := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp)
      𝒟[sampleScalar32 >>= fun a =>
          (simulateQ (lift + implMid a) A.run).run
            (KeyIndFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ (lift + pqxdhKeyIndFgImpl1Key S P) A.run).run
          (KeyIndFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)]) :
    let fullPre (uSk vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) + implBoth uSk vSk
    𝒟[do
        let uSk ← sampleScalar32; let vSk ← sampleScalar32; let secb ← $ᵗ Bool
        let (b', finalHst) ← (simulateQ (fullPre uSk vSk) A.run).run (KeyIndFgCutoffState.empty S secb)
        obs (secb, b', finalHst)] =
    𝒟[runKeyIndFgSim1Key S P A >>= obs] := by
  intro fullPre
  let lift := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (KeyIndFgCutoffState S) ProbComp)
  have hSwap : 𝒟[sampleScalar32 >>= fun uSk => sampleScalar32 >>= fun vSk =>
      ($ᵗ Bool) >>= fun secb => (simulateQ (fullPre uSk vSk) A.run).run
        (KeyIndFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] =
    𝒟[sampleScalar32 >>= fun a => sampleScalar32 >>= fun b =>
      ($ᵗ Bool) >>= fun secb => (simulateQ (lift + (if swapFirst then implBoth b a else implBoth a b))
        A.run).run (KeyIndFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] := by
    cases swapFirst
    · rfl
    · exact evalDist_bind_bind_swap sampleScalar32 sampleScalar32 _
  unfold runKeyIndFgSim1Key; simp only [bind_assoc]
  rw [hSwap, evalDist_bind_congr_of_support sampleScalar32 _ _ (fun _ _ =>
        evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _),
      evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _]
  refine evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  rw [evalDist_bind_congr_of_support sampleScalar32 _ _ (fun a _ => hInner secb a), hOuter secb]
  simp only [pure_bind]

theorem evalDist_runKeyIndFgSim1Key_eq_preSample_ord {S : Setup} (useDh1 : Bool)
    (tOrd spkOrd : Nat) (P : Primitives) (A : KeyIndAdversary S)
    (obs : Bool × Bool × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (uSk vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P
    𝒟[do
        let uSk ← sampleScalar32; let vSk ← sampleScalar32; let secb ← $ᵗ Bool
        let (b', finalHst) ← (simulateQ (fullPre uSk vSk) A.run).run (KeyIndFgCutoffState.empty S secb)
        obs (secb, b', finalHst)] =
    𝒟[runKeyIndFgSim1Key S P A >>= obs] :=
  evalDist_runKeyIndFgSim1Key_eq_preSample_pair P A obs false
    (fun uSk vSk => pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P)
    (fun uSk => pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) none S P)
    (fun secb uSk => evalDist_preSample_spkOrd_1Key useDh1 tOrd spkOrd (some uSk) P A.run
      (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)))
    (fun secb => by
      cases useDh1
      · rw [← pqxdhKeyIndFgPreImpl1KeyOrd_none_none_eq false tOrd spkOrd P]
        exact evalDist_preSample_sessGeneric_1Key tOrd spkOrd false none P
          (fun optU => pqxdhKeyIndFgPreImpl1KeyOrd false tOrd spkOrd optU none S P)
          (fun _ _ _ => by rw [pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk]; rfl)
          A.run (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2))
      · rw [← pqxdhKeyIndFgPreImpl1KeyOrd_none_none_eq true tOrd spkOrd P]
        exact evalDist_preSample_prinOrd_1Key tOrd P
          (pqxdhKeyIndFgPreImpl1KeyOrd true tOrd spkOrd none none S P)
          (fun uSk => pqxdhKeyIndFgPreImpl1KeyOrd true tOrd spkOrd (some uSk) none S P)
          (fun _ _ opt => by
            cases opt <;> (dsimp only; rw [pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk]; rfl))
          (fun q _ _ hNe => by
            rw [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk, stateT_run_mk]
            cases q with | initPrin u => exact absurd rfl (hNe u) | _ => rfl)
          (fun q s x hx => by
            rw [pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk] at hx
            exact (fgStepShape_of_preImpl1Key true _ _ none none P q s x hx).lengths_mono.1)
          A.run (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)))

theorem evalDist_runKeyIndFgSim1Key_eq_preSample_ord_dh2 {S : Setup}
    (sOrd pOrd : Nat) (P : Primitives) (A : KeyIndAdversary S)
    (obs : Bool × Bool × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (ikSk ekSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd (some ikSk) (some ekSk) S P
    𝒟[do
        let ikSk ← sampleScalar32; let ekSk ← sampleScalar32; let secb ← $ᵗ Bool
        let (b', finalHst) ← (simulateQ (fullPre ikSk ekSk) A.run).run (KeyIndFgCutoffState.empty S secb)
        obs (secb, b', finalHst)] =
    𝒟[runKeyIndFgSim1Key S P A >>= obs] :=
  evalDist_runKeyIndFgSim1Key_eq_preSample_pair P A obs true
    (fun ikSk ekSk => pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd (some ikSk) (some ekSk) S P)
    (fun ekSk => pqxdhKeyIndFgPreImpl1KeyOrd false sOrd 0 (some ekSk) none S P)
    (fun secb ekSk => by
      rw [← pqxdhKeyIndFgPreImpl1KeyOrdIk_none_eq sOrd pOrd 0 (some ekSk) P]
      exact evalDist_preSample_prinOrd_1Key pOrd P
        (pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd none (some ekSk) S P)
        (fun ikSk => pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd (some ikSk) (some ekSk) S P)
        (fun _ _ opt => by
          cases opt <;> (dsimp only; rw [pqxdhKeyIndFgPreImpl1KeyOrdIk, stateT_run_mk]; rfl))
        (fun q _ _ hNe => by
          rw [pqxdhKeyIndFgPreImpl1KeyOrdIk, pqxdhKeyIndFgPreImpl1KeyOrdIk, stateT_run_mk, stateT_run_mk]
          cases q with | initPrin u => exact absurd rfl (hNe u) | _ => rfl)
        (fun q s x hx => by
          rw [pqxdhKeyIndFgPreImpl1KeyOrdIk, stateT_run_mk] at hx
          exact (fgStepShape_of_preImpl1KeyIk _ _ none (some ekSk) P q s x hx).lengths_mono.1)
        A.run (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)))
    (fun secb => by
      rw [← pqxdhKeyIndFgPreImpl1KeyOrd_none_none_eq false sOrd 0 P]
      exact evalDist_preSample_sessGeneric_1Key sOrd 0 false none P
        (fun optU => pqxdhKeyIndFgPreImpl1KeyOrd false sOrd 0 optU none S P)
        (fun _ _ _ => by rw [pqxdhKeyIndFgPreImpl1KeyOrd, stateT_run_mk]; rfl)
        A.run (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)))

theorem evalDist_runKeyIndFgSim1Key_eq_preSample_ord_dh4 {S : Setup}
    (sOpkOrd opkOrd : Nat) (P : Primitives) (A : KeyIndAdversary S)
    (obs : Bool × Bool × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (uSk vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P
    𝒟[do
        let uSk ← sampleScalar32; let vSk ← sampleScalar32; let secb ← $ᵗ Bool
        let (b', finalHst) ← (simulateQ (fullPre uSk vSk) A.run).run (KeyIndFgCutoffState.empty S secb)
        obs (secb, b', finalHst)] =
    𝒟[runKeyIndFgSim1Key S P A >>= obs] :=
  evalDist_runKeyIndFgSim1Key_eq_preSample_pair P A obs false
    (fun uSk vSk => pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P)
    (fun uSk => pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) none S P)
    (fun secb uSk => evalDist_preSample_opkOrd_1Key sOpkOrd opkOrd (some uSk) P A.run
      (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)))
    (fun secb => by
      have hNone : pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd none none S P =
          pqxdhKeyIndFgImpl1Key S P := by
        funext q; apply StateT.ext; intro s
        rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk, stateT_run_mk]
        rw [congrArg (fun impl => (impl q).run s) (pqxdhKeyIndFgPreImpl1KeyOpk_none_eq _ _ none P),
          congrArg (fun impl => (impl q).run s) (pqxdhKeyIndFgPreImpl1Key_none_none_eq false _ _ P)]
      rw [← hNone]
      exact evalDist_preSample_sessGeneric_1Key sOpkOrd 0 true none P
        (fun optU => pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd optU none S P)
        (fun optU q s => by
          rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk, stateT_run_mk]
          simp only [↓reduceIte]
          rw [congrArg (fun impl => (impl q).run s) (pqxdhKeyIndFgPreImpl1KeyOpk_none_eq _ _ optU P)]
          cases q <;> rfl)
        A.run (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)))

/-! ## Direct `GapDhWithSign` simulation wrapper and generic coupling combinators -/

@[expose] def fgKeyInd1KeyActiveSimImpl (pa : FgActiveParams) (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (S : Setup) (maxLen : Nat) :
    QueryImpl (keyIndSpec S) (StateT (FgKeyInd1KeyActiveSimState S) ProbComp) :=
  fun q => StateT.mk fun stA =>
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (fgKeyInd1KeyActiveStep pa S maxLen q stA)

@[expose] def fgKeyInd1KeyActiveFinishPure (pa : FgActiveParams) (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : Nat) (stA : FgKeyInd1KeyActiveSimState S) : Bytes :=
  if pa.mode == 0 then
    Proofs.SignalPqxdh.Security.FgGapDh.pureExtractCdhFromSimState S P ddh true maxLen pa.U pa.V
      stA.st1.sim
  else if pa.mode == 1 then
    Proofs.SignalPqxdh.Security.FgGapDh.pureExtractCdhFromSimState S P ddh false maxLen pa.U pa.V
      stA.st1.sim
  else if pa.mode == 2 then pureExtractCdh2FromAdvRoLog ddh maxLen pa.U pa.V stA.st1.sim.advRoLog
  else Proofs.SignalPqxdh.Security.FgGapDh.Opk.pureExtractCdh4FromAdvRoLog ddh maxLen pa.U pa.V
    stA.st1.sim.advRoLog

theorem gapDhWithSignExp_fgKeyInd1KeyActiveRunWithParams_eq (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (mkPa : Bytes → Bytes → FgActiveParams) (adv : GapDhWithSignAdv)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (hRun : ∀ U V, adv.run U V = fgKeyInd1KeyActiveRunWithParams (mkPa U V) S b A) :
    gapDhWithSignExp P ddh pow8 adv =
    (do
      let u ← sampleScalar32; let v ← sampleScalar32
      let pa := mkPa (P.x25519Base u) (P.x25519Base v)
      let secb ← $ᵗ Bool
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (FgKeyInd1KeyActiveSimState S) ProbComp) + fgKeyInd1KeyActiveSimImpl pa P u ddh S b.q_total
      let (_, finalSt) ← (simulateQ impl A.1.run).run (FgKeyInd1KeyActiveSimState.empty S b secb)
      return (pow8 (fgKeyInd1KeyActiveFinishPure pa S P ddh b.q_total finalSt) ==
        pow8 (P.x25519 u (P.x25519Base v)))) := by
  unfold gapDhWithSignExp; congr 1; funext u; congr 1; funext v
  change (simulateQ (gapDhWithSignFullImpl P u ddh) (adv.run (P.x25519Base u) (P.x25519Base v)) >>=
    fun Z => pure (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) = _
  rw [hRun]; unfold fgKeyInd1KeyActiveRunWithParams; dsimp only
  rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  congr 1; funext secb
  rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_runWithGdhSignStep P u ddh _ _ (fun _ _ => rfl),
    bind_assoc]
  congr 1; funext ⟨_, finalSt⟩
  unfold fgKeyInd1KeyActiveFinish fgKeyInd1KeyActiveFinishPure
  split_ifs <;> simp [simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
    simulateQ_gapDhFullImpl_extractCdhFromSimState,
    simulateQ_gapDhFullImpl_extractCdh2FromAdvRoLog,
    simulateQ_gapDhFullImpl_extractCdh4FromAdvRoLog]

theorem evalDist_simulateQ_eq_zero_of_dead_preserved_inv {ι α St : Type}
    {QSpec : OracleSpec.{0, 0} ι} (Inv : St → Prop) (Dead : St → Bool)
    (impl : QueryImpl QSpec (StateT St ProbComp))
    (hInvPres : ∀ q st, Inv st → ∀ x ∈ support ((impl q).run st), Inv x.2)
    (hPres : ∀ q st, Inv st → Dead st = true → ∀ x ∈ support ((impl q).run st), Dead x.2 = true)
    (obs : α × St → ProbComp Bool)
    (hObs : ∀ a st, Inv st → Dead st = true → 𝒟[obs (a, st)] {true} = 0)
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (hInv : Inv st) (hDead : Dead st = true) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    𝒟[(simulateQ full oa).run st >>= obs] {true} = 0 := by
  intro full
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hObs a st hInv hDead
  | query_bind q mx ih =>
    rcases q with uq | gq
    · dsimp only [full]; rw [simulateQ_run_query_inl, bind_assoc]
      exact evalDist_bind_true_eq_zero_of_support _ _ (fun u _ => ih u st hInv hDead)
    · dsimp only [full]; rw [simulateQ_run_query_inr, bind_assoc]
      exact evalDist_bind_true_eq_zero_of_support _ _ (fun x hx =>
        ih x.1 x.2 (hInvPres gq st hInv x hx) (hPres gq st hInv hDead x hx))

theorem evalDist_simulateQ_le_of_step_or_dead_inv {ι α St1 St2 : Type}
    {QSpec : OracleSpec.{0, 0} ι} (Inv1 : St1 → Prop) (Dead : St1 → Bool)
    (Rel : ℕ → St1 → St2 → Prop) (impl1 : QueryImpl QSpec (StateT St1 ProbComp))
    (impl2 : QueryImpl QSpec (StateT St2 ProbComp))
    (hInvPres : ∀ q s1, Inv1 s1 → ∀ x ∈ support ((impl1 q).run s1), Inv1 x.2)
    (hDeadPres : ∀ q s1, Inv1 s1 → Dead s1 = true → ∀ x ∈ support ((impl1 q).run s1), Dead x.2 = true)
    (hStep : ∀ (q : ι) (rem : ℕ) (s1 : St1) (s2 : St2),
      Inv1 s1 → Dead s1 = false → Rel (rem + 1) s1 s2 →
      ∀ (k1 : QSpec.Range q × St1 → ProbComp Bool) (k2 : QSpec.Range q × St2 → ProbComp Bool),
        (∀ r s1' s2', Inv1 s1' → Dead s1' = false → Rel rem s1' s2' →
          𝒟[k1 (r, s1')] {true} ≤ 𝒟[k2 (r, s2')] {true}) →
        (∀ r s1', Inv1 s1' → Dead s1' = true → 𝒟[k1 (r, s1')] {true} = 0) →
        𝒟[(impl1 q).run s1 >>= k1] {true} ≤ 𝒟[(impl2 q).run s2 >>= k2] {true})
    (obs1 : α × St1 → ProbComp Bool) (obs2 : α × St2 → ProbComp Bool)
    (hDeadObs : ∀ a s1, Inv1 s1 → Dead s1 = true → 𝒟[obs1 (a, s1)] {true} = 0)
    (hObs : ∀ a rem s1 s2, Inv1 s1 → Dead s1 = false → Rel rem s1 s2 →
      𝒟[obs1 (a, s1)] {true} ≤ 𝒟[obs2 (a, s2)] {true})
    (oa : OracleComp (unifSpec + QSpec) α) (rem : ℕ)
    (hQb : IsQueryBoundP oa (fun q : ℕ ⊕ ι => isGameQuery q = true) rem)
    (s1 : St1) (s2 : St2) (hInv1 : Inv1 s1) (hRel : Rel rem s1 s2) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2
    𝒟[(simulateQ full1 oa).run s1 >>= obs1] {true} ≤
      𝒟[(simulateQ full2 oa).run s2 >>= obs2] {true} := by
  intro full1 full2
  induction oa using OracleComp.inductionOn generalizing rem s1 s2 with
  | pure a =>
    by_cases hD : Dead s1 = true
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind, hDeadObs a s1 hInv1 hD, zero_le]
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hObs a rem s1 s2 hInv1 (Bool.eq_false_iff.mpr hD) hRel
  | query_bind q mx ih =>
    by_cases hD : Dead s1 = true
    · rw [evalDist_simulateQ_eq_zero_of_dead_preserved_inv Inv1 Dead impl1 hInvPres hDeadPres obs1
        hDeadObs _ s1 hInv1 hD]; exact zero_le
    · have hDF : Dead s1 = false := Bool.eq_false_iff.mpr hD
      rw [isQueryBoundP_query_bind_iff] at hQb
      rcases q with uq | gq
      · rcases hQb with ⟨_, hCont⟩
        simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hCont
        dsimp only [full1, full2]
        rw [simulateQ_run_query_inl, simulateQ_run_query_inl, bind_assoc, bind_assoc]
        exact evalDist_bind_true_mono_of_support _ _ _ (fun u _ => ih u rem (hCont u) s1 s2 hInv1 hRel)
      · rcases hQb with ⟨hAbs | hPos, hCont⟩
        · exact absurd rfl hAbs
        · obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
          simp only [isGameQuery, ↓reduceIte, Nat.add_sub_cancel] at hCont
          dsimp only [full1, full2]
          rw [simulateQ_run_query_inr, simulateQ_run_query_inr, bind_assoc, bind_assoc]
          let k1' : QSpec.Range gq × St1 → ProbComp Bool := open scoped Classical in
            fun x => if Inv1 x.2 then (simulateQ full1 (mx x.1)).run x.2 >>= obs1 else pure false
          have hLhsEq : 𝒟[(impl1 gq).run s1 >>= fun x =>
              (simulateQ full1 (mx x.1)).run x.2 >>= obs1] = 𝒟[(impl1 gq).run s1 >>= k1'] :=
            OracleComp.evalDist_bind_congr_of_support _ _ k1' (fun x hx => by
              simp only [k1', hInvPres gq s1 hInv1 x hx, ↓reduceIte])
          rw [hLhsEq]
          exact hStep gq rem' s1 s2 hInv1 hDF hRel k1'
            (fun x => (simulateQ full2 (mx x.1)).run x.2 >>= obs2)
            (fun r s1' s2' hI' _ hR => by
              simp only [k1', hI', ↓reduceIte]; exact ih r rem' (hCont r) s1' s2' hI' hR)
            (fun r s1' hI' hD' => by
              simp only [k1', hI', ↓reduceIte]
              exact evalDist_simulateQ_eq_zero_of_dead_preserved_inv Inv1 Dead impl1 hInvPres
                hDeadPres obs1 hDeadObs (mx r) s1' hI' hD')

theorem prob_badKeyIndFgOrd_le_gapDhWithSign_active
    (S : Setup) (b : QueryBudget) (P : Primitives) (A : BoundedAdv (KeyIndAdversary S) b)
    (mkPa : Bytes → Bytes → FgActiveParams) (adv : GapDhWithSignAdv)
    (hRun : ∀ U V, adv.run U V = fgKeyInd1KeyActiveRunWithParams (mkPa U V) S b A)
    (bad : KeyIndFgCutoffState S → Bool)
    (preImpl : Bytes → Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hPreSample : ∀ (obs : Bool × Bool × KeyIndFgCutoffState S → ProbComp Bool),
      let fullPre (uSk vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (KeyIndFgCutoffState S) ProbComp) + preImpl uSk vSk
      𝒟[do
          let uSk ← sampleScalar32; let vSk ← sampleScalar32; let secb ← $ᵗ Bool
          let (b', finalHst) ← (simulateQ (fullPre uSk vSk) A.1.run).run (KeyIndFgCutoffState.empty S secb)
          obs (secb, b', finalHst)] =
      𝒟[runKeyIndFgSim1Key S P A.1 >>= obs])
    (Inv : Bytes → Bytes → KeyIndFgCutoffState S → Prop)
    (Dead : Bytes → Bytes → KeyIndFgCutoffState S → Bool)
    (Rel : ∀ uSk vSk, uSk.length = 32 → vSk.length = 32 →
      ℕ → KeyIndFgCutoffState S → FgKeyInd1KeyActiveSimState S → Prop)
    (hInvPres : ∀ uSk vSk, uSk.length = 32 → vSk.length = 32 →
      ∀ q s1, Inv uSk vSk s1 → ∀ x ∈ support ((preImpl uSk vSk q).run s1), Inv uSk vSk x.2)
    (hDeadPres : ∀ uSk vSk, uSk.length = 32 → vSk.length = 32 →
      ∀ q s1, Inv uSk vSk s1 → Dead uSk vSk s1 = true →
      ∀ x ∈ support ((preImpl uSk vSk q).run s1), Dead uSk vSk x.2 = true)
    (hStep : ∀ uSk vSk (hu : uSk.length = 32) (hv : vSk.length = 32) q rem s1 s2,
      Inv uSk vSk s1 → Dead uSk vSk s1 = false → Rel uSk vSk hu hv (rem + 1) s1 s2 →
      ∀ (k1 : (keyIndSpec S).Range q × KeyIndFgCutoffState S → ProbComp Bool)
        (k2 : (keyIndSpec S).Range q × FgKeyInd1KeyActiveSimState S → ProbComp Bool),
        (∀ r s1' s2', Inv uSk vSk s1' → Dead uSk vSk s1' = false → Rel uSk vSk hu hv rem s1' s2' →
          𝒟[k1 (r, s1')] {true} ≤ 𝒟[k2 (r, s2')] {true}) →
        (∀ r s1', Inv uSk vSk s1' → Dead uSk vSk s1' = true → 𝒟[k1 (r, s1')] {true} = 0) →
        𝒟[(preImpl uSk vSk q).run s1 >>= k1] {true} ≤
          𝒟[(fgKeyInd1KeyActiveSimImpl (mkPa (P.x25519Base uSk) (P.x25519Base vSk)) P uSk
              P.isValidDhTriple S b.q_total q).run s2 >>= k2] {true})
    (hDeadObs : ∀ uSk vSk, uSk.length = 32 → vSk.length = 32 →
      ∀ s1, Inv uSk vSk s1 → Dead uSk vSk s1 = true → bad s1 = false)
    (hTerm : ∀ uSk vSk (hu : uSk.length = 32) (hv : vSk.length = 32) (_ : Bool) rem s1 s2,
      Inv uSk vSk s1 → Dead uSk vSk s1 = false → Rel uSk vSk hu hv rem s1 s2 →
      𝒟[(pure (bad s1) : ProbComp Bool)] {true} ≤
        𝒟[(pure (P.pow8 (fgKeyInd1KeyActiveFinishPure (mkPa (P.x25519Base uSk) (P.x25519Base vSk))
            S P P.isValidDhTriple b.q_total s2) ==
          P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true})
    (hInit : ∀ uSk vSk (hu : uSk.length = 32) (hv : vSk.length = 32) secb,
      Inv uSk vSk (KeyIndFgCutoffState.empty S secb) ∧
      Rel uSk vSk hu hv b.q_total (KeyIndFgCutoffState.empty S secb)
        (FgKeyInd1KeyActiveSimState.empty S b secb)) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x => pure (bad x.2.2)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 adv := by
  unfold GapDhWithSignReal GapDhWithSign
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← hPreSample (fun x => pure (bad x.2.2)),
      gapDhWithSignExp_fgKeyInd1KeyActiveRunWithParams_eq P P.isValidDhTriple P.pow8 mkPa adv S b A hRun]
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun uSk huSk =>
    evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun vSk hvSk =>
    evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  have hu := length_of_mem_support_sampleScalar32 huSk
  have hv := length_of_mem_support_sampleScalar32 hvSk
  have h0 := hInit uSk vSk hu hv secb
  exact evalDist_simulateQ_le_of_step_or_dead_inv (Inv uSk vSk) (Dead uSk vSk) (Rel uSk vSk hu hv)
    (preImpl uSk vSk)
    (fgKeyInd1KeyActiveSimImpl (mkPa (P.x25519Base uSk) (P.x25519Base vSk)) P uSk
      P.isValidDhTriple S b.q_total)
    (hInvPres uSk vSk hu hv) (hDeadPres uSk vSk hu hv) (hStep uSk vSk hu hv)
    (fun x => pure (bad x.2))
    (fun x => pure (P.pow8 (fgKeyInd1KeyActiveFinishPure
        (mkPa (P.x25519Base uSk) (P.x25519Base vSk)) S P P.isValidDhTriple b.q_total x.2) ==
      P.pow8 (P.x25519 uSk (P.x25519Base vSk))))
    (fun _ s1 hI hD => by simp [hDeadObs uSk vSk hu hv s1 hI hD])
    (fun a rem s1 s2 hI hDF hR => hTerm uSk vSk hu hv a rem s1 s2 hI hDF hR)
    A.1.run b.q_total A.2.2.2.2.1 (KeyIndFgCutoffState.empty S secb)
    (FgKeyInd1KeyActiveSimState.empty S b secb) h0.1 h0.2

theorem stepCoupling_support_lift {Resp St1 St2 St2S : Type}
    {m1 m1S : ProbComp (Resp × St1)} {m2 : ProbComp (Resp × St2)} {m2S : ProbComp (Resp × St2S)}
    {upd : St2S → St2}
    {Inv : St1 → Prop} {Dead : St1 → Bool} {Rel : St1 → St2 → Prop}
    {DeadS : St1 → Bool} {InvS : St1 → St2S → Prop}
    (hLhs : m1 = m1S)
    (hRhs : m2 = (m2S >>= fun p => pure (p.1, upd p.2)))
    (k1 : Resp × St1 → ProbComp Bool) (k2 : Resp × St2 → ProbComp Bool)
    (hCoup : ∀ k1' k2',
      (∀ r s1' s2', DeadS s1' = false → InvS s1' s2' →
        𝒟[k1' (r, s1')] {true} ≤ 𝒟[k2' (r, s2')] {true}) →
      (∀ r s1', DeadS s1' = true → 𝒟[k1' (r, s1')] {true} = 0) →
      𝒟[m1S >>= k1'] {true} ≤ 𝒟[m2S >>= k2'] {true})
    (hCont : ∀ r s1' s2', Inv s1' → Dead s1' = false → Rel s1' s2' →
      𝒟[k1 (r, s1')] {true} ≤ 𝒟[k2 (r, s2')] {true})
    (hDeadCont : ∀ r s1', Inv s1' → Dead s1' = true → 𝒟[k1 (r, s1')] {true} = 0)
    (hPost : ∀ r s1', (r, s1') ∈ support m1 →
      Inv s1' ∧ Dead s1' = DeadS s1' ∧ ∀ s2', InvS s1' s2' → Rel s1' (upd s2')) :
    𝒟[m1 >>= k1] {true} ≤ 𝒟[m2 >>= k2] {true} := by
  let k1' : Resp × St1 → ProbComp Bool :=
    open scoped Classical in fun p => if p ∈ support m1 then k1 p else pure false
  rw [OracleComp.evalDist_bind_congr_of_support m1 k1 k1' (fun p hp => by simp only [k1', hp, ↓reduceIte]),
    hLhs, hRhs, bind_assoc]
  refine hCoup k1' (fun p => k2 (p.1, upd p.2)) (fun r s1' s2' hDF' hInv' => ?_) (fun r s1' hDT' => ?_)
  · by_cases hx : (r, s1') ∈ support m1
    · rcases hPost r s1' hx with ⟨hI', hDeq, hRel'⟩
      simp only [k1', hx, ↓reduceIte]
      exact hCont r s1' (upd s2') hI' (hDeq.trans hDF') (hRel' s2' hInv')
    · simp [k1', hx]
  · by_cases hx : (r, s1') ∈ support m1
    · rcases hPost r s1' hx with ⟨hI', hDeq, _⟩
      simp only [k1', hx, ↓reduceIte]
      exact hDeadCont r s1' hI' (hDeq.trans hDT')
    · simp [k1', hx]

/-! ## `SlotRetarget`, absence erasure, budget slack, and dynamic `step*Slot` -/

theorem list_map_eq_of_forall {α : Type} {f : α → α} {L : List α} (h : ∀ x ∈ L, f x = x) :
    L.map f = L := by
  simpa only [List.map_id] using List.map_congr_left (g := id) h

@[expose] def SlotRetarget {α : Type} (proj : α → Nat) (i1 i2 : Nat) (L : List α) : Prop :=
  i1 = i2 ∨ (∀ x ∈ L, proj x ≠ i1 ∧ proj x ≠ i2)

theorem SlotRetarget.symm {α : Type} {proj : α → Nat} {i1 i2 : Nat} {L : List α}
    (h : SlotRetarget proj i1 i2 L) : SlotRetarget proj i2 i1 L :=
  h.elim (fun e => Or.inl e.symm) (fun hA => Or.inr fun x hx => (hA x hx).symm)

theorem SlotRetarget.find?_eq {α : Type} {proj : α → Nat} {i1 i2 : Nat} {L : List α}
    (h : SlotRetarget proj i1 i2 L) :
    L.find? (fun x => proj x == i1) = L.find? (fun x => proj x == i2) :=
  h.elim (fun e => e ▸ rfl) fun hA => by
    rw [List.find?_eq_none.mpr fun x hm => by simp [(hA x hm).1],
        List.find?_eq_none.mpr fun x hm => by simp [(hA x hm).2]]

theorem SlotRetarget.all_eq {α : Type} {proj : α → Nat} {i1 i2 : Nat} {L : List α}
    (p : α → Bool) (h : SlotRetarget proj i1 i2 L) :
    L.all (fun x => !(proj x == i1) || p x) = L.all (fun x => !(proj x == i2) || p x) :=
  h.elim (fun e => e ▸ rfl) fun hA => by
    rw [List.all_eq_true.mpr fun x hm => by simp [beq_eq_false_iff_ne.mpr (hA x hm).1],
        List.all_eq_true.mpr fun x hm => by simp [beq_eq_false_iff_ne.mpr (hA x hm).2]]

theorem SlotRetarget.imp_ne {α : Type} {proj : α → Nat} {i1 i2 : Nat} {L : List α}
    {x : α} (hm : x ∈ L) {Q : Prop} (h : SlotRetarget proj i1 i2 L)
    (h1 : (proj x == i1) = true → Q) (h2 : (proj x == i2) = true) : Q :=
  h.elim (fun e => h1 (e ▸ h2)) fun hA => absurd (beq_iff_eq.mp h2) (hA x hm).2

theorem erasePrincipalsFg_of_absent (uIdx : Nat) (L : List (Nat × PrincipalEntry))
    (hAbs : ∀ kv ∈ L, kv.1 ≠ uIdx) : erasePrincipalsFg uIdx L = L :=
  list_map_eq_of_forall fun ⟨_, _⟩ h => by
    unfold erasePrincipalEntryFg; simp [beq_eq_false_iff_ne.mpr (hAbs _ h)]

theorem SlotRetarget.erasePrin {i1 i2 : Nat} {L : List (Nat × PrincipalEntry)}
    (h : SlotRetarget Prod.fst i1 i2 L) : erasePrincipalsFg i1 L = erasePrincipalsFg i2 L :=
  h.elim (fun e => e ▸ rfl) fun hA => by
    rw [erasePrincipalsFg_of_absent i1 L (fun x hm => (hA x hm).1),
        erasePrincipalsFg_of_absent i2 L (fun x hm => (hA x hm).2)]

theorem SlotRetarget.eraseSpk {S : Setup} {i1 i2 : Nat} {L : List ((Nat × Nat) × SpkBundleEntry)}
    (h : SlotRetarget (fun kb => spkBundleFlatIdxVal S kb.1) i1 i2 L) :
    eraseSpkBundlesFg S i1 L = eraseSpkBundlesFg S i2 L :=
  h.elim (fun e => e ▸ rfl) fun hA => by
    have f : ∀ b, (∀ kb ∈ L, spkBundleFlatIdxVal S kb.1 ≠ b) → eraseSpkBundlesFg S b L = L :=
      fun b hB => list_map_eq_of_forall fun ⟨_, _⟩ hm => by
        unfold eraseSpkBundleEntryFg; simp [beq_eq_false_iff_ne.mpr (hB _ hm)]
    rw [f i1 (fun x hm => (hA x hm).1), f i2 (fun x hm => (hA x hm).2)]

theorem SlotRetarget.eraseOpk {S : Setup} {i1 i2 : Nat} {L : List ((Nat × Nat × Nat) × OpkEntry)}
    (h : SlotRetarget (fun kv => opkSlotFlatIdx S kv.1) i1 i2 L) :
    eraseOpkEntriesFg S i1 L = eraseOpkEntriesFg S i2 L :=
  h.elim (fun e => e ▸ rfl) fun hA => by
    have f : ∀ o, (∀ kv ∈ L, opkSlotFlatIdx S kv.1 ≠ o) → eraseOpkEntriesFg S o L = L :=
      fun o hO => list_map_eq_of_forall fun ⟨_, _⟩ hm => by
        unfold eraseOpkEntryFg; simp [beq_eq_false_iff_ne.mpr (hO _ hm)]
    rw [f i1 (fun x hm => (hA x hm).1), f i2 (fun x hm => (hA x hm).2)]

theorem SlotRetarget.eraseSess {S : Setup} {i1 i2 : Nat} {L : List (KeyIndInitiatorEntry S)}
    (h : SlotRetarget (fun s => initSessionSlotIdx s.sid) i1 i2 L) :
    eraseSessionsFg i1 L = eraseSessionsFg i2 L :=
  h.elim (fun e => e ▸ rfl) fun hA => by
    have f : ∀ s0, (∀ s ∈ L, initSessionSlotIdx s.sid ≠ s0) → eraseSessionsFg s0 L = L :=
      fun s0 hS => list_map_eq_of_forall fun s hm => by
        unfold eraseSessionEntryFg; simp [beq_eq_false_iff_ne.mpr (hS s hm)]
    rw [f i1 (fun x hm => (hA x hm).1), f i2 (fun x hm => (hA x hm).2)]

theorem clearTargetSecIKAsign_of_absent {S : Setup} (uIdx : Nat) (st : FgKeyIndSimState S)
    (hAbs : ∀ kv ∈ st.base.principals, kv.1 ≠ uIdx) : clearTargetSecIKAsign uIdx st = st := by
  have hM : st.base.principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign uIdx idx e)) =
      st.base.principals :=
    list_map_eq_of_forall fun ⟨_, _⟩ h => by
      unfold clearTargetPrinSecSign; simp [beq_eq_false_iff_ne.mpr (hAbs _ h)]
  unfold clearTargetSecIKAsign clearTargetSecIKAsignBase
  cases st; dsimp only at hM ⊢; congr 1; cases ‹KeyIndState S›; simpa using hM

theorem bundleSignedMessages_of_absent (uIdx : Nat) (L : List ((Nat × Nat) × SpkBundleEntry))
    (hAbs : ∀ kb ∈ L, kb.1.1 ≠ uIdx) : bundleSignedMessages uIdx L = [] := by
  unfold bundleSignedMessages
  rw [List.filter_eq_nil_iff.mpr fun ⟨⟨_, _⟩, _⟩ h => by simpa [beq_iff_eq] using hAbs _ h]; rfl

theorem bundleSignedMessages_length_le (k : Nat) (xs : List ((Nat × Nat) × SpkBundleEntry)) :
    (bundleSignedMessages k xs).length ≤ 2 * xs.length := by
  have h1 : ∀ l : List ((Nat × Nat) × SpkBundleEntry),
      (l.flatMap (fun (_, b) => [encodeEC b.spkPk, encodeKEM b.pqspkPk])).length = 2 * l.length := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
  unfold bundleSignedMessages; rw [h1]
  exact Nat.mul_le_mul_left 2 (List.length_filter_le _ xs)

@[expose] def sigBudgetSlack (S : Setup) (b : QueryBudget) : ℕ :=
  min S.N_spk_tot S.N_recv - activeSigBudget S b

@[expose] def toStaticSt1 {S : Setup} (b : QueryBudget) (st1 : FgKeyInd1KeySimState S) :
    FgKeyInd1KeySimState S :=
  { sim := st1.sim, sigBudget := st1.sigBudget + sigBudgetSlack S b }

@[expose] def fromStaticSt1 {S : Setup} (b : QueryBudget) (st1 : FgKeyInd1KeySimState S) :
    FgKeyInd1KeySimState S :=
  { sim := st1.sim, sigBudget := st1.sigBudget - sigBudgetSlack S b }

@[simp] theorem toStaticSt1_sim {S : Setup} (b : QueryBudget) (st1 : FgKeyInd1KeySimState S) :
    (toStaticSt1 b st1).sim = st1.sim := rfl

@[simp] theorem fromStaticSt1_sim {S : Setup} (b : QueryBudget) (st1 : FgKeyInd1KeySimState S) :
    (fromStaticSt1 b st1).sim = st1.sim := rfl

@[simp] theorem fromStaticSt1_toStaticSt1 {S : Setup} (b : QueryBudget)
    (st1 : FgKeyInd1KeySimState S) : fromStaticSt1 b (toStaticSt1 b st1) = st1 := by
  rcases st1 with ⟨_, _⟩; simp [fromStaticSt1, toStaticSt1]

@[simp] theorem fromStaticSt1_with_sim {S : Setup} (b : QueryBudget)
    (st1 : FgKeyInd1KeySimState S) (sim' : FgKeyIndSimState S) :
    fromStaticSt1 b { toStaticSt1 b st1 with sim := sim' } = { st1 with sim := sim' } := by
  rcases st1 with ⟨_, _⟩; simp [fromStaticSt1, toStaticSt1]

theorem toStaticSt1_fromStaticSt1_of_le {S : Setup} (b : QueryBudget)
    (st1 : FgKeyInd1KeySimState S) (h : sigBudgetSlack S b ≤ st1.sigBudget) :
    toStaticSt1 b (fromStaticSt1 b st1) = st1 := by
  rcases st1 with ⟨_, _⟩
  simp only [toStaticSt1, fromStaticSt1, FgKeyInd1KeySimState.mk.injEq, true_and] at h ⊢; omega

theorem bind_fromStaticSt1_with_sim {S : Setup} (b : QueryBudget)
    (stA : FgKeyInd1KeyActiveSimState S) (m : ProbComp (KeyIndResponse × FgKeyIndSimState S)) :
    ((m >>= fun (resp, sim') => pure (resp, { toStaticSt1 b stA.st1 with sim := sim' })) >>=
      fun (resp, st1') => pure (resp, { stA with st1 := fromStaticSt1 b st1' })) =
    (m >>= fun (resp, sim') => pure (resp, { stA with st1 := { stA.st1 with sim := sim' } })) := by
  simp only [bind_assoc]; congr 1; funext ⟨_, _⟩; simp

theorem toStaticSt1_empty (S : Setup) (b : QueryBudget) (secb : Bool) :
    toStaticSt1 b (FgKeyInd1KeyActiveSimState.empty S b secb).st1 =
      FgKeyInd1KeySimState.empty S secb := by
  unfold toStaticSt1 FgKeyInd1KeyActiveSimState.empty FgKeyInd1KeySimState.empty
    sigBudgetSlack activeSigBudget; dsimp only; congr 1; omega

theorem activeSigSlack_le_of_budget {S : Setup} {b : QueryBudget} {k rem bud : ℕ}
    {spks : List ((Nat × Nat) × SpkBundleEntry)}
    (hBud : 2 * min S.N_spk_tot S.N_recv ≤ (bundleSignedMessages k spks).length + 2 * bud)
    (hLen : spks.length + rem ≤ b.q_total) : sigBudgetSlack S b ≤ bud := by
  have := bundleSignedMessages_length_le k spks; simp only [sigBudgetSlack, activeSigBudget]; omega

theorem activeSigSlack_or_pos_of_budget {S : Setup} {b : QueryBudget} {k rem bud : ℕ}
    {spks : List ((Nat × Nat) × SpkBundleEntry)}
    (hBud : 2 * min S.N_spk_tot S.N_recv ≤
      (bundleSignedMessages k spks).length + 2 * (bud + sigBudgetSlack S b))
    (hLen : spks.length + (rem + 1) ≤ b.q_total) : sigBudgetSlack S b = 0 ∨ 1 ≤ bud := by
  have := bundleSignedMessages_length_le k spks
  simp only [sigBudgetSlack, activeSigBudget] at hBud ⊢; omega

@[expose] def stepPrinSlot {S : Setup} (pOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  if pOrd < hst.base.principals.length then prinSlotAtOrd S hst.base pOrd
  else match q with
    | .initPrin u => if !hst.base.principals.any (fun (idx, _) => idx == u.val) &&
        (hst.base.principals.length == pOrd) then u.val else S.N_id
    | _ => S.N_id

@[expose] def stepSpkSlot {S : Setup} (spkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  if spkOrd < hst.base.spkBundles.length then spkSlotAtOrd S hst.base spkOrd
  else match q with
    | .genSPK u j => if !hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) &&
        (hst.base.spkBundles.length == spkOrd) then spkBundleFlatIdx S u j else S.N_spk_tot
    | _ => S.N_spk_tot

@[expose] def stepOpkSlot {S : Setup} (opkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  if opkOrd < hst.base.opkEntries.length then opkSlotAtOrd S hst.base opkOrd
  else match q with
    | .genOPK u j o => if !hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) &&
        (hst.base.opkEntries.length == opkOrd) then opkFlatIdx S u j o else S.N_opk_tot
    | _ => S.N_opk_tot

@[expose] def stepSessSlot {S : Setup} (sOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  if sOrd < hst.base.sessions.length then sessSlotAtOrd S hst.base sOrd
  else match q with
    | .initiateOPK u i _ => if !hst.base.sessions.any (fun e => e.sid == .sendOPK u i) &&
        (hst.base.sessions.length == sOrd) then initSessionSlotIdx (.sendOPK u i) else S.N_send_tot
    | .initiateNoOPK u i _ => if !hst.base.sessions.any (fun e => e.sid == .sendNoOPK u i) &&
        (hst.base.sessions.length == sOrd) then initSessionSlotIdx (.sendNoOPK u i) else S.N_send_tot
    | _ => S.N_send_tot

@[expose] def stepSessOpkSlot {S : Setup} (sOpkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) : Nat :=
  if sOpkOrd < (opkSessions hst.base).length then sessOpkSlotAtOrd S hst.base sOpkOrd
  else match q with
    | .initiateOPK u i bundle => if bundle.opkB?.isSome && !hst.base.sessions.any (fun e =>
        e.sid == .sendOPK u i) &&
        ((opkSessions hst.base).length == sOpkOrd) then initSessionSlotIdx (.sendOPK u i) else S.N_send_tot
    | _ => S.N_send_tot

@[expose] def nextActiveState (prinFlag : Bool) (pOrd : Nat) {S : Setup} (q : KeyIndQuery S)
    (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S) :
    FgKeyInd1KeyActiveSimState S :=
  match q with
  | .initPrin u =>
    let tp' := if (!stA.st1.sim.base.principals.any (fun (idx, _) => idx == u.val)) && prinFlag &&
        (stA.st1.sim.base.principals.length == pOrd) then some u.val else stA.resolvedPrin?
    { stA with st1 := st1', resolvedPrin? := tp' }
  | .initiateOPK _ _ _ =>
    let cnt' := if st1'.sim.base.sessions.length != stA.st1.sim.base.sessions.length
      then stA.sendOpkCnt + 1 else stA.sendOpkCnt
    { stA with st1 := st1', sendOpkCnt := cnt' }
  | _ => { stA with st1 := st1' }

@[simp] theorem nextActiveState_st1 (prinFlag : Bool) (pOrd : Nat) {S : Setup}
    (q : KeyIndQuery S) (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S) :
    (nextActiveState prinFlag pOrd q stA st1').st1 = st1' := by cases q <;> rfl

theorem nextActiveState_false_resolvedPrin {S : Setup} (sOrd : Nat) (q : KeyIndQuery S)
    (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S) :
    (nextActiveState false sOrd q stA st1').resolvedPrin? = stA.resolvedPrin? := by
  cases q <;> simp [nextActiveState]

/-! ### Pre-step & post-step retargeting from `BaseBounds` and `FgStepShape` -/

private theorem sess_ne_of_fresh {S : Setup} {st : KeyIndState S} (sid : SessionId S)
    (hSend : IsSendSessionId S sid) (hAny : st.sessions.any (fun e => e.sid == sid) = false)
    {s : KeyIndInitiatorEntry S} (hm : s ∈ st.sessions) :
    initSessionSlotIdx s.sid ≠ initSessionSlotIdx sid := fun hEq =>
  Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
    ⟨s, hm, beq_iff_eq.mpr (initSessionSlotIdx_inj_of_lt hEq
      (initSessionSlotIdx_lt_of_isSendSessionId sid hSend))⟩))

private theorem active_isTarget_eq_of_absent {α : Type} (proj : α → Nat) (dflt ord v : Nat)
    (L : List α) (hv : v < dflt) (hAbs : ∀ x ∈ L, proj x ≠ v) :
    (L.length == ord) =
      (v == if ord < L.length then ordLookup proj dflt L ord
            else if L.length == ord then v else dflt) := by
  by_cases hLt : ord < L.length
  · simp only [hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)]
    obtain ⟨a, hm, hEq⟩ := ordLookup_mem_of_lt (proj := proj) (dflt := dflt) hLt
    exact (beq_eq_false_iff_ne.mpr (fun h => hAbs a hm (hEq.symm.trans h.symm))).symm
  · simp only [hLt, ↓reduceIte]
    cases (L.length == ord) <;> simp [Nat.ne_of_lt hv]

theorem stepPrinSlot_retarget_pre {S : Setup} (pOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base) :
    SlotRetarget Prod.fst (prinSlotAtOrd S hst.base pOrd) (stepPrinSlot pOrd q hst)
      hst.base.principals ∧
    (prinSlotAtOrd S hst.base pOrd = stepPrinSlot pOrd q hst ∨
      ∀ kb ∈ hst.base.spkBundles, kb.1.1 ≠ prinSlotAtOrd S hst.base pOrd) := by
  by_cases hLt : pOrd < hst.base.principals.length
  · have hEq : prinSlotAtOrd S hst.base pOrd = stepPrinSlot pOrd q hst := by simp [stepPrinSlot, hLt]
    exact ⟨Or.inl hEq, Or.inl hEq⟩
  · have hCur : prinSlotAtOrd S hst.base pOrd = S.N_id := ordLookup_of_ge (Nat.le_of_not_lt hLt)
    refine ⟨Or.inr fun kv hm => ⟨hCur ▸ Nat.ne_of_lt (hV.prin kv hm), ?_⟩,
      Or.inr fun kb hm => hCur ▸ Nat.ne_of_lt (hV.spk kb hm).1⟩
    unfold stepPrinSlot; simp only [hLt, ↓reduceIte]
    cases q with
    | initPrin u =>
      dsimp only; split_ifs with hC
      · have hAny : hst.base.principals.any (fun (idx, _) => idx == u.val) = false := by
          simpa using (Bool.and_eq_true_iff.mp hC).1
        exact fun hEq => Bool.false_ne_true (hAny.symm.trans
          (List.any_eq_true.mpr ⟨kv, hm, beq_iff_eq.mpr hEq⟩))
      · exact Nat.ne_of_lt (hV.prin kv hm)
    | _ => exact Nat.ne_of_lt (hV.prin kv hm)

theorem stepSpkSlot_retarget_pre {S : Setup} (spkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base) :
    SlotRetarget (fun kb => spkBundleFlatIdxVal S kb.1)
      (spkSlotAtOrd S hst.base spkOrd) (stepSpkSlot spkOrd q hst) hst.base.spkBundles := by
  by_cases hLt : spkOrd < hst.base.spkBundles.length
  · exact Or.inl (by simp [stepSpkSlot, hLt])
  · have hCur : spkSlotAtOrd S hst.base spkOrd = S.N_spk_tot := ordLookup_of_ge (Nat.le_of_not_lt hLt)
    refine Or.inr fun kb hm => ?_
    have hkB := hV.spk kb hm; have hKbLt := spkSlotFlatIdx_lt S hkB.1 hkB.2
    refine ⟨hCur ▸ Nat.ne_of_lt hKbLt, ?_⟩
    unfold stepSpkSlot; simp only [hLt, ↓reduceIte]
    cases q with
    | genSPK u j =>
      dsimp only; split_ifs with hC
      · have hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false := by
          simpa using (Bool.and_eq_true_iff.mp hC).1
        intro hEq
        have hInj := spkBundleFlatIdx_inj S ⟨kb.1.1, hkB.1⟩ u ⟨kb.1.2, hkB.2⟩ j hEq
        exact Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
          ⟨kb, hm, beq_iff_eq.mpr (Prod.ext (congrArg Fin.val hInj.1) (congrArg Fin.val hInj.2))⟩))
      · exact Nat.ne_of_lt hKbLt
    | _ => exact Nat.ne_of_lt hKbLt

theorem stepOpkSlot_retarget_pre {S : Setup} (opkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base) :
    SlotRetarget (fun kv => opkSlotFlatIdx S kv.1)
      (opkSlotAtOrd S hst.base opkOrd) (stepOpkSlot opkOrd q hst) hst.base.opkEntries := by
  by_cases hLt : opkOrd < hst.base.opkEntries.length
  · exact Or.inl (by simp [stepOpkSlot, hLt])
  · have hCur : opkSlotAtOrd S hst.base opkOrd = S.N_opk_tot := ordLookup_of_ge (Nat.le_of_not_lt hLt)
    refine Or.inr fun kv hm => ?_
    have hb := hV.opk kv hm; have hKvLt := opkSlotFlatIdx_lt S hb.1 hb.2.1 hb.2.2
    refine ⟨hCur ▸ Nat.ne_of_lt hKvLt, ?_⟩
    unfold stepOpkSlot; simp only [hLt, ↓reduceIte]
    cases q with
    | genOPK u j o =>
      dsimp only; split_ifs with hC
      · have hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false := by
          simpa using (Bool.and_eq_true_iff.mp hC).1
        exact fun hEq => Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
          ⟨kv, hm, beq_iff_eq.mpr (opkSlotFlatIdx_inj S hb.2.1 hb.2.2 j.isLt o.isLt hEq)⟩))
      · exact Nat.ne_of_lt hKvLt
    | _ => exact Nat.ne_of_lt hKvLt

theorem stepSessSlot_retarget_pre {S : Setup} (sOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base) :
    SlotRetarget (fun s => initSessionSlotIdx s.sid)
      (sessSlotAtOrd S hst.base sOrd) (stepSessSlot sOrd q hst) hst.base.sessions := by
  by_cases hLt : sOrd < hst.base.sessions.length
  · exact Or.inl (by simp [stepSessSlot, hLt])
  · have hCur : sessSlotAtOrd S hst.base sOrd = S.N_send_tot := ordLookup_of_ge (Nat.le_of_not_lt hLt)
    refine Or.inr fun s hm => ?_
    have hsLt := initSessionSlotIdx_lt_of_isSendSessionId s.sid (hV.sess s hm)
    refine ⟨hCur ▸ Nat.ne_of_lt hsLt, ?_⟩
    unfold stepSessSlot; simp only [hLt, ↓reduceIte]
    cases q with
    | initiateOPK u i _ =>
      dsimp only; split_ifs with hC
      · exact sess_ne_of_fresh (.sendOPK u i) trivial (by simpa using (Bool.and_eq_true_iff.mp hC).1) hm
      · exact Nat.ne_of_lt hsLt
    | initiateNoOPK u i _ =>
      dsimp only; split_ifs with hC
      · exact sess_ne_of_fresh (.sendNoOPK u i) trivial (by simpa using (Bool.and_eq_true_iff.mp hC).1) hm
      · exact Nat.ne_of_lt hsLt
    | _ => exact Nat.ne_of_lt hsLt

theorem stepSessOpkSlot_retarget_pre {S : Setup} (sOpkOrd : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base) :
    SlotRetarget (fun s => initSessionSlotIdx s.sid)
      (sessOpkSlotAtOrd S hst.base sOpkOrd) (stepSessOpkSlot sOpkOrd q hst) hst.base.sessions := by
  by_cases hLt : sOpkOrd < (opkSessions hst.base).length
  · exact Or.inl (by simp [stepSessOpkSlot, hLt])
  · have hCur : sessOpkSlotAtOrd S hst.base sOpkOrd = S.N_send_tot :=
      ordLookup_of_ge (Nat.le_of_not_lt hLt)
    refine Or.inr fun s hm => ?_
    have hsLt := initSessionSlotIdx_lt_of_isSendSessionId s.sid (hV.sess s hm)
    refine ⟨hCur ▸ Nat.ne_of_lt hsLt, ?_⟩
    unfold stepSessOpkSlot; simp only [hLt, ↓reduceIte]
    cases q with
    | initiateOPK u i _ =>
      dsimp only; split_ifs with hC
      · exact sess_ne_of_fresh (.sendOPK u i) trivial
          (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hC).1).2) hm
      · exact Nat.ne_of_lt hsLt
    | _ => exact Nat.ne_of_lt hsLt

theorem FgStepShape.stepPrinSlot_post {S : Setup} {q : KeyIndQuery S}
    {hst hst' : KeyIndFgCutoffState S} (hSh : FgStepShape q hst.base hst'.base) (pOrd : Nat) :
    stepPrinSlot pOrd q hst = prinSlotAtOrd S hst'.base pOrd := by
  rcases hSh.prin with ⟨hM, hIfInit⟩ | ⟨u, e, rfl, hAny, hC⟩
  · unfold stepPrinSlot prinSlotAtOrd
    rw [show ordLookup Prod.fst S.N_id hst'.base.principals pOrd =
        ordLookup Prod.fst S.N_id hst.base.principals pOrd from
      ordLookup_eq_of_map id Prod.fst S.N_id hM pOrd]
    cases q with
    | initPrin u =>
      simp only [hIfInit u rfl, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ordLookup_eq_ite _ _ _ _
    | _ => exact ordLookup_eq_ite _ _ _ _
  · unfold stepPrinSlot prinSlotAtOrd; rw [hC, ordLookup_cons_cases]; simp [hAny]

theorem FgStepShape.resolvedPrin_post {S : Setup} {q : KeyIndQuery S}
    {hst hst' : KeyIndFgCutoffState S} (hSh : FgStepShape q hst.base hst'.base) (pOrd : Nat)
    (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S)
    (hPrinKeys : stA.st1.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst)
    (hRes : stA.resolvedPrin? =
      (if pOrd < hst.base.principals.length then some (prinSlotAtOrd S hst.base pOrd) else none)) :
    (nextActiveState true pOrd q stA st1').resolvedPrin? =
      (if pOrd < hst'.base.principals.length then some (prinSlotAtOrd S hst'.base pOrd) else none) := by
  have hLenA : stA.st1.sim.base.principals.length = hst.base.principals.length := by
    simpa using congrArg List.length hPrinKeys
  rcases hSh.prin with ⟨hM, hIfInit⟩ | ⟨u, e, rfl, hAny, hC⟩
  · have hLen' : hst'.base.principals.length = hst.base.principals.length := by
      simpa using congrArg List.length hM
    unfold prinSlotAtOrd at hRes ⊢
    rw [hLen', show ordLookup Prod.fst S.N_id hst'.base.principals pOrd =
        ordLookup Prod.fst S.N_id hst.base.principals pOrd from
      ordLookup_eq_of_map id Prod.fst S.N_id hM pOrd, ← hRes]
    cases q with
    | initPrin u =>
      simp [nextActiveState, (any_map_eq Prod.fst u.val hPrinKeys).trans (hIfInit u rfl)]
    | _ => rfl
  · unfold nextActiveState prinSlotAtOrd; dsimp only
    rw [(any_map_eq Prod.fst u.val hPrinKeys).trans hAny, hLenA, hRes, hC]; dsimp only [List.length_cons]
    rcases lt_trichotomy pOrd hst.base.principals.length with hLt | rfl | hGt
    · simp only [hLt, Nat.lt_succ_of_lt hLt, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt),
        Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [ordLookup_cons_of_lt _ _ _ hLt]; rfl
    · simp only [Nat.lt_succ_self, beq_self_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      rw [ordLookup_cons_eq]
    · simp [Nat.not_lt.mpr (Nat.le_of_lt hGt), Nat.not_lt.mpr hGt,
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hGt)]

private theorem slotRetarget_of_map {α β : Type} (g : β → Nat) (f : α → β)
    {i1 i2 : Nat} {xs ys : List α} (hM : ys.map f = xs.map f)
    (hRet : SlotRetarget (g ∘ f) i1 i2 xs) : SlotRetarget (g ∘ f) i1 i2 ys :=
  hRet.elim Or.inl fun hA => Or.inr fun y hy => by
    rcases List.mem_map.mp (hM ▸ List.mem_map_of_mem hy) with ⟨x, hx, hEq⟩
    simpa [Function.comp_def, hEq] using hA x hx

theorem FgStepShape.stepSpkSlot_post {S : Setup} {q : KeyIndQuery S}
    {hst hst' : KeyIndFgCutoffState S} (hSh : FgStepShape q hst.base hst'.base)
    (hV : BaseBounds S hst.base) (spkOrd : Nat) :
    SlotRetarget (fun kb => spkBundleFlatIdxVal S kb.1)
      (stepSpkSlot spkOrd q hst) (spkSlotAtOrd S hst'.base spkOrd) hst'.base.spkBundles := by
  rcases hSh.spk with hM | ⟨u, j, b, rfl, hAny, hC⟩
  · rw [show spkSlotAtOrd S hst'.base spkOrd = spkSlotAtOrd S hst.base spkOrd from
      ordLookup_eq_of_map (spkBundleFlatIdxVal S) Prod.fst S.N_spk_tot hM spkOrd]
    exact slotRetarget_of_map (spkBundleFlatIdxVal S) Prod.fst hM
      (stepSpkSlot_retarget_pre spkOrd q hst hV).symm
  · refine Or.inl ?_; unfold stepSpkSlot spkSlotAtOrd; rw [hC, ordLookup_cons_cases]
    simp only [hAny, Bool.not_false, Bool.true_and]; rfl

theorem FgStepShape.stepOpkSlot_post {S : Setup} {q : KeyIndQuery S}
    {hst hst' : KeyIndFgCutoffState S} (hSh : FgStepShape q hst.base hst'.base)
    (hV : BaseBounds S hst.base) (opkOrd : Nat) :
    SlotRetarget (fun kv => opkSlotFlatIdx S kv.1)
      (stepOpkSlot opkOrd q hst) (opkSlotAtOrd S hst'.base opkOrd) hst'.base.opkEntries := by
  rcases hSh.opk with hM | ⟨u, j, o, e, rfl, hAny, hC⟩
  · rw [show opkSlotAtOrd S hst'.base opkOrd = opkSlotAtOrd S hst.base opkOrd from
      ordLookup_eq_of_map (opkSlotFlatIdx S) Prod.fst S.N_opk_tot hM opkOrd]
    exact slotRetarget_of_map (opkSlotFlatIdx S) Prod.fst hM
      (stepOpkSlot_retarget_pre opkOrd q hst hV).symm
  · refine Or.inl ?_; unfold stepOpkSlot opkSlotAtOrd; rw [hC, ordLookup_cons_cases]
    simp only [hAny, Bool.not_false, Bool.true_and]; rfl

theorem FgStepShape.stepSessSlot_post {S : Setup} {q : KeyIndQuery S}
    {hst hst' : KeyIndFgCutoffState S} (hSh : FgStepShape q hst.base hst'.base)
    (hV : BaseBounds S hst.base) (sOrd : Nat) :
    SlotRetarget (fun s => initSessionSlotIdx s.sid)
      (stepSessSlot sOrd q hst) (sessSlotAtOrd S hst'.base sOrd) hst'.base.sessions := by
  rcases hSh.sess with hM | ⟨u, i, bdl, s, rfl, _, hAny, hSid, hC⟩ | ⟨u, i, bdl, s, rfl, _, hAny, hSid, hC⟩
  · rw [show sessSlotAtOrd S hst'.base sOrd = sessSlotAtOrd S hst.base sOrd from
      ordLookup_eq_of_map initSessionSlotIdx KeyIndInitiatorEntry.sid S.N_send_tot hM sOrd]
    exact slotRetarget_of_map initSessionSlotIdx KeyIndInitiatorEntry.sid hM
      (stepSessSlot_retarget_pre sOrd q hst hV).symm
  · refine Or.inl ?_; unfold stepSessSlot sessSlotAtOrd; rw [hC, ordLookup_cons_cases]; simp [hAny, hSid]
  · refine Or.inl ?_; unfold stepSessSlot sessSlotAtOrd; rw [hC, ordLookup_cons_cases]; simp [hAny, hSid]

theorem FgStepShape.stepSessOpkSlot_post {S : Setup} {q : KeyIndQuery S}
    {hst hst' : KeyIndFgCutoffState S} (hSh : FgStepShape q hst.base hst'.base)
    (hV : BaseBounds S hst.base) (sOpkOrd : Nat) :
    SlotRetarget (fun s => initSessionSlotIdx s.sid)
      (stepSessOpkSlot sOpkOrd q hst) (sessOpkSlotAtOrd S hst'.base sOpkOrd) hst'.base.sessions ∧
    (opkSessions hst'.base).length =
      (match q with
       | .initiateOPK _ _ _ =>
         if hst'.base.sessions.length != hst.base.sessions.length
         then (opkSessions hst.base).length + 1 else (opkSessions hst.base).length
       | _ => (opkSessions hst.base).length) := by
  rcases hSh.sess with hM | ⟨u, i, bdl, s, rfl, hOpt, hAny, hSid, hC⟩ | ⟨u, i, bdl, s, rfl, _, hAny, hSid, hC⟩
  · have hOpkM := opkSessions_map_sid_of_map_sid hM
    have hLenS : hst'.base.sessions.length = hst.base.sessions.length := by
      simpa using congrArg List.length hM
    refine ⟨?_, by rw [opkSessions_length_eq_of_map_sid hM]; cases q <;> simp [hLenS]⟩
    rw [show sessOpkSlotAtOrd S hst'.base sOpkOrd = sessOpkSlotAtOrd S hst.base sOpkOrd from
      ordLookup_eq_of_map initSessionSlotIdx KeyIndInitiatorEntry.sid S.N_send_tot hOpkM sOpkOrd]
    exact slotRetarget_of_map initSessionSlotIdx KeyIndInitiatorEntry.sid hM
      (stepSessOpkSlot_retarget_pre sOpkOrd q hst hV).symm
  · have hOpkC : opkSessions hst'.base = s :: opkSessions hst.base := by
      rw [opkSessions_cons s hC]; simp [isOpkInitSession, hSid]
    refine ⟨Or.inl ?_, by rw [hOpkC, hC]; simp⟩
    unfold stepSessOpkSlot sessOpkSlotAtOrd; rw [hOpkC, ordLookup_cons_cases]; simp [hOpt, hAny, hSid]
  · have hOpkEq : opkSessions hst'.base = opkSessions hst.base := by
      rw [opkSessions_cons s hC]; simp [isOpkInitSession, hSid]
    refine ⟨Or.inl ?_, by rw [hOpkEq]⟩
    unfold stepSessOpkSlot sessOpkSlotAtOrd; rw [hOpkEq]; exact ordLookup_eq_ite _ _ _ _

/-! ### Target-match equivalences and direct active-to-static arm bridges -/

theorem active_isTargetPrin_eq {S : Setup} (pOrd : Nat) (u : Fin S.N_id)
    (hst : KeyIndFgCutoffState S)
    (hAny : hst.base.principals.any (fun (idx, _) => idx == u.val) = false) :
    (hst.base.principals.length == pOrd) = (u.val == stepPrinSlot pOrd (.initPrin u) hst) := by
  unfold stepPrinSlot prinSlotAtOrd; simp only [hAny, Bool.not_false, Bool.true_and]
  exact active_isTarget_eq_of_absent Prod.fst S.N_id pOrd u.val hst.base.principals u.isLt
    fun kv hm hEq => Bool.false_ne_true (hAny.symm.trans
      (List.any_eq_true.mpr ⟨kv, hm, beq_iff_eq.mpr hEq⟩))

theorem active_isTargetSpk_eq {S : Setup} (spkOrd : Nat) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base)
    (hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false) :
    (hst.base.spkBundles.length == spkOrd) =
      (spkBundleFlatIdx S u j == stepSpkSlot spkOrd (.genSPK u j) hst) := by
  unfold stepSpkSlot spkSlotAtOrd; simp only [hAny, Bool.not_false, Bool.true_and]
  exact active_isTarget_eq_of_absent (fun kb => spkBundleFlatIdxVal S kb.1) S.N_spk_tot spkOrd
    (spkBundleFlatIdx S u j) hst.base.spkBundles (spkSlotFlatIdx_lt S u.isLt j.isLt) fun kb hm hEq => by
      have hkB := hV.spk kb hm
      have hInj := spkBundleFlatIdx_inj S ⟨kb.1.1, hkB.1⟩ u ⟨kb.1.2, hkB.2⟩ j hEq
      exact Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
        ⟨kb, hm, beq_iff_eq.mpr (Prod.ext (congrArg Fin.val hInj.1) (congrArg Fin.val hInj.2))⟩))

theorem active_isTargetOpk_eq {S : Setup} (opkOrd : Nat) (u : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk) (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base)
    (hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false) :
    (hst.base.opkEntries.length == opkOrd) =
      (opkFlatIdx S u j o == stepOpkSlot opkOrd (.genOPK u j o) hst) := by
  unfold stepOpkSlot opkSlotAtOrd; simp only [hAny, Bool.not_false, Bool.true_and]
  exact active_isTarget_eq_of_absent (fun kv => opkSlotFlatIdx S kv.1) S.N_opk_tot opkOrd
    (opkFlatIdx S u j o) hst.base.opkEntries (opkSlotFlatIdx_lt S u.isLt j.isLt o.isLt)
    fun kv hm hEq => by
      have hb := hV.opk kv hm
      exact Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
        ⟨kv, hm, beq_iff_eq.mpr (opkSlotFlatIdx_inj S hb.2.1 hb.2.2 j.isLt o.isLt hEq)⟩))

theorem active_isTargetEph_eq {S : Setup} (sOrd : Nat) (sid : SessionId S)
    (hSend : IsSendSessionId S sid) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hAny : hst.base.sessions.any (fun e => e.sid == sid) = false)
    (hStep : stepSessSlot sOrd q hst =
      if sOrd < hst.base.sessions.length then sessSlotAtOrd S hst.base sOrd
      else if !hst.base.sessions.any (fun e => e.sid == sid) && (hst.base.sessions.length == sOrd)
      then initSessionSlotIdx sid else S.N_send_tot) :
    (hst.base.sessions.length == sOrd) = (initSessionSlotIdx sid == stepSessSlot sOrd q hst) := by
  rw [hStep]; simp only [hAny, Bool.not_false, Bool.true_and]
  exact active_isTarget_eq_of_absent (fun s => initSessionSlotIdx s.sid) S.N_send_tot sOrd
    (initSessionSlotIdx sid) hst.base.sessions (initSessionSlotIdx_lt_of_isSendSessionId sid hSend)
    fun _ hm => sess_ne_of_fresh sid hSend hAny hm

theorem active_isTargetSessOpk_eq {S : Setup} (sOpkOrd : Nat) (u : Fin S.N_id)
    (i : Fin S.N_send_opk) (bundle : PreKeyBundleInput) (hst : KeyIndFgCutoffState S)
    (hOpk : bundle.opkB?.isSome = true)
    (hAny : hst.base.sessions.any (fun e => e.sid == .sendOPK u i) = false) :
    ((opkSessions hst.base).length == sOpkOrd) =
      (initSessionSlotIdx (.sendOPK u i) == stepSessOpkSlot sOpkOrd (.initiateOPK u i bundle) hst) := by
  unfold stepSessOpkSlot sessOpkSlotAtOrd; simp only [hOpk, hAny, Bool.not_false, Bool.true_and]
  exact active_isTarget_eq_of_absent (fun s => initSessionSlotIdx s.sid) S.N_send_tot sOpkOrd
    (initSessionSlotIdx (.sendOPK u i)) (opkSessions hst.base)
    (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial)
    fun _ hm => sess_ne_of_fresh (.sendOPK u i) trivial hAny (List.mem_of_mem_filter hm)

theorem sendNoOPK_beq_stepSessOpkSlot {S : Setup} (sOpkOrd : Nat)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bundle : PreKeyBundleInput)
    (hst : KeyIndFgCutoffState S) :
    (initSessionSlotIdx (.sendNoOPK u i) == stepSessOpkSlot sOpkOrd (.initiateNoOPK u i bundle) hst) =
      false := by
  unfold stepSessOpkSlot
  by_cases hLt : sOpkOrd < (opkSessions hst.base).length
  · simp only [hLt, ↓reduceIte]
    obtain ⟨se, hm, hs⟩ := ordLookup_mem_of_lt
      (proj := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid)
      (dflt := S.N_send_tot) hLt
    change (initSessionSlotIdx (.sendNoOPK u i) == ordLookup _ _ _ _) = false; rw [hs]
    have hIsOpk := (List.mem_filter.mp hm).2
    cases hSid : se.sid with
    | sendOPK u' i' =>
      exact Bool.eq_false_iff.mpr fun hEq => by
        cases initSessionSlotIdx_inj_of_lt (beq_iff_eq.mp hEq)
          (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u' i') trivial)
    | _ => simp [isOpkInitSession, hSid] at hIsOpk
  · simp only [hLt, ↓reduceIte]
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i))

private theorem security_prim_eqs (S : Setup) (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (ikB : Bytes) (bundle : PreKeyBundleInput) :
    SignalPqxdh.Security.findHonestPrincipalPrim S principals ikB =
      SignalPqxdh.Security.FgGapDh.findHonestPrincipalPrim S principals ikB ∧
    SignalPqxdh.Security.isHonestUncorruptedPeerPrim S principals ikB =
      SignalPqxdh.Security.FgGapDh.isHonestUncorruptedPeerPrim S principals ikB ∧
    SignalPqxdh.Security.checkBundleProvenancePrim S principals spkBundles opkEntries bundle =
      SignalPqxdh.Security.FgGapDh.checkBundleProvenancePrim S principals spkBundles opkEntries bundle := by
  have hf : ∀ {α : Type} (p : α → OracleComp SignalPqxdh.PrimBaseSpec Bool) (L : List α),
      SignalPqxdh.Security.findMPrim p L = SignalPqxdh.Security.FgGapDh.findMPrim p L := by
    intro α p L; induction L with | nil => rfl | cons _ _ ih =>
      unfold SignalPqxdh.Security.findMPrim SignalPqxdh.Security.FgGapDh.findMPrim; rw [ih]
  have ha : ∀ {α : Type} (p : α → OracleComp SignalPqxdh.PrimBaseSpec Bool) (L : List α),
      SignalPqxdh.Security.anyMPrim p L = SignalPqxdh.Security.FgGapDh.anyMPrim p L := by
    intro α p L; induction L with | nil => rfl | cons _ _ ih =>
      unfold SignalPqxdh.Security.anyMPrim SignalPqxdh.Security.FgGapDh.anyMPrim; rw [ih]
  have h1 : SignalPqxdh.Security.findHonestPrincipalPrim S principals ikB =
      SignalPqxdh.Security.FgGapDh.findHonestPrincipalPrim S principals ikB := by
    unfold SignalPqxdh.Security.findHonestPrincipalPrim SignalPqxdh.Security.FgGapDh.findHonestPrincipalPrim
    simp only [show @SignalPqxdh.Security.primQ = @SignalPqxdh.Security.FgGapDh.primQ from rfl, hf]
  refine ⟨h1, (by
      unfold SignalPqxdh.Security.isHonestUncorruptedPeerPrim
        SignalPqxdh.Security.FgGapDh.isHonestUncorruptedPeerPrim
      rw [h1]; rfl), ?_⟩
  unfold SignalPqxdh.Security.checkBundleProvenancePrim
    SignalPqxdh.Security.FgGapDh.checkBundleProvenancePrim
    SignalPqxdh.Security.findHonestPrincipalPrim SignalPqxdh.Security.FgGapDh.findHonestPrincipalPrim
  simp only [hf, ha]; rfl

theorem sim_fgInitPrin1KeyActiveGdh_eq_true {S : Setup} (b : QueryBudget) (P : Primitives)
    (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (pOrd : Nat) (Up : Bytes) (u : Fin S.N_id)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hPrinKeys : stA.st1.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (fgInitPrin1KeyActiveGdh true pOrd Up u stA) =
      (fgInitPrin1KeyPure P true (stepPrinSlot pOrd (.initPrin u) hst) Up u (toStaticSt1 b stA.st1) >>=
        fun p => pure (p.1, nextActiveState true pOrd (.initPrin u) stA (fromStaticSt1 b p.2))) := by
  have hAnyEq := any_map_eq Prod.fst u.val hPrinKeys
  have hLenEq : stA.st1.sim.base.principals.length = hst.base.principals.length := by
    simpa using congrArg List.length hPrinKeys
  unfold fgInitPrin1KeyActiveGdh fgInitPrin1KeyPure nextActiveState; dsimp only
  simp only [toStaticSt1_sim]
  by_cases hAnyT : stA.st1.sim.base.principals.any (fun (idx, _) => idx == u.val) = true
  · simp [hAnyT]
  · have hAny := Bool.eq_false_iff.mpr hAnyT
    simp only [hAny, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_unifGdhSign,
      simulateQ_gapDhWithSignFullImpl_primGdhSignQ_x25519Base, simulateQ_pure, bind_assoc, pure_bind,
      hLenEq, active_isTargetPrin_eq pOrd u hst (hAnyEq.symm.trans hAny)]
    congr 1; funext sk0; simp [fromStaticSt1, toStaticSt1]

theorem sim_fgInitPrin1KeyActiveGdh_eq_false {S : Setup} (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (ord prinIdx tStep : Nat) (Up U : Bytes) (u : Fin S.N_id)
    (stA : FgKeyInd1KeyActiveSimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (fgInitPrin1KeyActiveGdh false prinIdx Up u stA) =
      (fgInitPrin1KeyPure P false tStep U u stA.st1 >>=
        fun p => pure (p.1, nextActiveState false ord (.initPrin u) stA p.2)) := by
  unfold fgInitPrin1KeyActiveGdh fgInitPrin1KeyPure nextActiveState; dsimp only
  cases stA.st1.sim.base.principals.any (fun (idx, _) => idx == u.val) <;> simp

theorem sim_fgGenSpkActiveGdh_eq {S : Setup} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (useDh1 : Bool) (tStep bStep spkIdx maxLen : Nat) (U V : Bytes)
    (u : Fin S.N_id) (j : Fin S.N_recv) (sim : FgKeyIndSimState S)
    (hSpk : sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false →
      (sim.base.spkBundles.length == spkIdx) = (spkBundleFlatIdx S u j == bStep)) :
    simulateQ (gapDhFullImpl P ddh) (fgGenSpkActiveGdh spkIdx V u j sim) =
      fgKeyIndStepPure P ddh useDh1 tStep bStep S maxLen U V (.genSPK u j) sim := by
  unfold fgGenSpkActiveGdh fgKeyIndStepPure; dsimp only
  cases hAny : sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sim.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some p =>
      rcases p with ⟨_, _⟩; dsimp only
      simp only [hSpk hAny, simulateQ_bind, simulateQ_gapDhFullImpl_unifGdh,
        simulateQ_gapDhFullImpl_primGdhQ_x25519Base, simulateQ_gapDhFullImpl_primGdhQ_sigSign,
        simulateQ_gapDhFullImpl_primGdhQ_kemKeyGen, pure_bind, simulateQ_pure]
  · simp

theorem sim_fgGenSPK1KeyActiveGdh_eq_static {S : Setup} (b : QueryBudget) (P : Primitives)
    (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool)
    (pOrd pStep tStep bStep spkIdx maxLen : Nat) (U V : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv)
    (stA : FgKeyInd1KeyActiveSimState S)
    (hMatch : optNatMatches stA.resolvedPrin? u.val = (u.val == pStep))
    (hSpk : stA.st1.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false →
      (stA.st1.sim.base.spkBundles.length == spkIdx) = (spkBundleFlatIdx S u j == bStep))
    (hBud : sigBudgetSlack S b = 0 ∨ 1 ≤ stA.st1.sigBudget) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (fgGenSPK1KeyActiveGdh spkIdx V u j stA) =
      (fgGenSPK1KeyPure P uSk ddh true pStep useDh1 tStep bStep S maxLen U V u j (toStaticSt1 b stA.st1) >>=
        fun p => pure (p.1, nextActiveState true pOrd (.genSPK u j) stA (fromStaticSt1 b p.2))) := by
  unfold fgGenSPK1KeyActiveGdh fgGenSPK1KeyPure nextActiveState; dsimp only
  rw [hMatch]; simp only [Bool.true_and, toStaticSt1_sim]
  cases (u.val == pStep)
  · simp only [Bool.false_eq_true, ↓reduceIte, liftSimStep1KeyActive, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
      sim_fgGenSpkActiveGdh_eq P ddh useDh1 tStep bStep spkIdx maxLen U V u j stA.st1.sim hSpk,
      simulateQ_pure, bind_assoc, pure_bind, fromStaticSt1_with_sim]
  · have hZeroEq : ((toStaticSt1 b stA.st1).sigBudget == 0) = (stA.st1.sigBudget == 0) := by
      cases hZ : (stA.st1.sigBudget == 0) <;>
        simp only [toStaticSt1, beq_iff_eq, beq_eq_false_iff_ne] at hZ ⊢ <;> omega
    simp only [↓reduceIte, hZeroEq]
    cases hAny : stA.st1.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases stA.st1.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp
      | some p0 =>
        rcases p0 with ⟨_, _⟩; dsimp only
        cases hZ : (stA.st1.sigBudget == 0)
        · have hSub : (toStaticSt1 b stA.st1).sigBudget - 1 - sigBudgetSlack S b =
              stA.st1.sigBudget - 1 := by
            have : stA.st1.sigBudget ≠ 0 := beq_eq_false_iff_ne.mp hZ
            unfold toStaticSt1; dsimp only; omega
          simp only [Bool.false_eq_true, ↓reduceIte, hSpk hAny, simulateQ_bind,
            simulateQ_gapDhWithSignFullImpl_unifGdhSign,
            simulateQ_gapDhWithSignFullImpl_primGdhSignQ_x25519Base,
            simulateQ_gapDhWithSignFullImpl_sigChalQ,
            simulateQ_gapDhWithSignFullImpl_primGdhSignQ_kemKeyGen,
            simulateQ_pure, pure_bind, bind_assoc, fromStaticSt1, hSub]
        · simp
    · simp

theorem sim_fgGenSPK1KeyActiveGdh_eq_none {S : Setup} (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (ord pStep tStep bStep spkIdx maxLen : Nat) (U V : Bytes)
    (u : Fin S.N_id) (j : Fin S.N_recv) (stA : FgKeyInd1KeyActiveSimState S)
    (hRes : stA.resolvedPrin? = none)
    (hSpk : stA.st1.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false →
      (stA.st1.sim.base.spkBundles.length == spkIdx) = (spkBundleFlatIdx S u j == bStep)) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (fgGenSPK1KeyActiveGdh spkIdx V u j stA) =
      (fgGenSPK1KeyPure P uSk ddh false pStep false tStep bStep S maxLen U V u j stA.st1 >>=
        fun p => pure (p.1, nextActiveState false ord (.genSPK u j) stA p.2)) := by
  unfold fgGenSPK1KeyActiveGdh fgGenSPK1KeyPure nextActiveState liftSimStep1KeyActive
  simp only [hRes, optNatMatches_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
    sim_fgGenSpkActiveGdh_eq P ddh false tStep bStep spkIdx maxLen U V u j stA.st1.sim hSpk,
    simulateQ_pure, bind_assoc, pure_bind]

theorem sim_fgGenOPKActiveGdh_eq_false {S : Setup} (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (dhFlag : Bool) (tStep bStep opkIdx maxLen : Nat)
    (U V : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (stA : FgKeyInd1KeyActiveSimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (fgGenOPKActiveGdh false opkIdx V u j o stA) =
      (fgKeyIndStepPure P ddh dhFlag tStep bStep S maxLen U V (.genOPK u j o) stA.st1.sim >>=
        fun p => pure (p.1, { stA with st1 := { stA.st1 with sim := p.2 } })) := by
  unfold fgGenOPKActiveGdh fgKeyIndStepPure; dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases stA.st1.sim.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) <;> simp

theorem sim_fgRunInitiateActiveGdh_eq_fgRunInitiatePure (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (dhFlag opkMode : Bool) (ephIdx tStep : Nat)
    (S : Setup) (maxLen : Nat) (U : Bytes) (hasOpk : Bool) (sid : SessionId S)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : FgKeyIndSimState S) (sendOpkCnt : Nat)
    (hTgt : (if hasOpk then bundle.opkB?.isNone else bundle.opkB?.isSome) = false →
      st.base.sessions.any (fun e => e.sid == sid) = false →
      (if hasOpk then (!dhFlag) && ((if opkMode then sendOpkCnt else st.base.sessions.length) == ephIdx)
       else (!dhFlag) && ((!opkMode) && (st.base.sessions.length == ephIdx))) =
      ((!dhFlag) && (initSessionSlotIdx sid == tStep))) :
    simulateQ (gapDhFullImpl P ddh)
      (fgRunInitiateActiveGdh dhFlag opkMode ephIdx S maxLen U hasOpk sid u bundle st sendOpkCnt) =
    (if (if hasOpk then bundle.opkB?.isNone else bundle.opkB?.isSome) then
      pure (.noneResp, (st, sendOpkCnt))
     else
      fgRunInitiatePure P ddh dhFlag tStep S maxLen U sid u bundle st >>= fun (r, sim') =>
        pure (r, (sim', if hasOpk && (sim'.base.sessions.length != st.base.sessions.length)
          then sendOpkCnt + 1 else sendOpkCnt))) := by
  unfold fgRunInitiateActiveGdh fgRunInitiatePure
  have hP := security_prim_eqs S st.base.principals st.base.spkBundles st.base.opkEntries bundle.ikB bundle
  change simulateQ (gapDhFullImpl P ddh) _ = _
  simp only [show @SignalPqxdh.Security.embedPrim = @SignalPqxdh.Security.FgGapDh.embedPrim from rfl,
    hP.1, hP.2.1, hP.2.2]
  have hGuardEq : (!(if hasOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome)) =
      (if hasOpk then bundle.opkB?.isNone else bundle.opkB?.isSome) := by
    cases hasOpk <;> cases bundle.opkB? <;> rfl
  rw [hGuardEq]
  cases hGuard : (if hasOpk then bundle.opkB?.isNone else bundle.opkB?.isSome)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hAny : st.base.sessions.any (fun e => e.sid == sid)
    · simp only [Bool.false_eq_true, ↓reduceIte, hTgt hGuard hAny]
      cases st.base.principals.find? (fun x => x.1 == u.val) with
      | none => simp
      | some p =>
        rcases p with ⟨_, _⟩; dsimp only
        simp only [simulateQ_bind, simulateQ_gapDhFullImpl_embedPrim,
          simulateQ_primBaseImpl_koskBundleOkPrim, pure_bind]
        cases Proofs.SignalPqxdh.Security.FgGapDh.koskBundleOkTake S P st.base.principals
            st.base.spkBundles st.base.opkEntries st.advKeyPows bundle
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            simulateQ_gapDhFullImpl_unifGdh, simulateQ_gapDhFullImpl_embedPrim,
            simulateQ_primBaseImpl_resolveSigPkPrim, simulateQ_gapDhFullImpl_primGdhQ_sigVerify,
            pure_bind, bind_assoc]
          congr 1; ext ekASkRaw; congr 1; ext kemCoins
          cases (P.sigVerify (resolveSigPk P (st.base.principals.take S.N_dh) bundle.ikB)
              (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P (st.base.principals.take S.N_dh) bundle.ikB)
              (encodeKEM bundle.pqspkB) bundle.pqspkSig)
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
              simulateQ_gapDhFullImpl_primGdhQ_kemEncaps, pure_bind]
            cases P.kemEncaps bundle.pqspkB kemCoins with
            | none => simp
            | some sc =>
              rcases sc with ⟨_, _⟩
              simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_x25519Base,
                simulateQ_gapDhFullImpl_embedPrim, simulateQ_primBaseImpl_lookupSpkSkPrim,
                simulateQ_gapDhFullImpl_computeTwoSideOrPairPos, simulateQ_gapDhFullImpl_computeOptPos,
                simulateQ_gapDhFullImpl_fgPatch, simulateQ_gapDhFullImpl_chooseInitPartnerDrKeyRandGdh,
                simulateQ_primBaseImpl_isHonestUncorruptedPeerPrim,
                simulateQ_primBaseImpl_checkBundleProvenancePrim,
                simulateQ_primBaseImpl_findHonestPrincipalPrim, pure_bind, bind_assoc]
              congr 1; ext ⟨_, _⟩; congr 1; ext _
              cases SignalPqxdh.findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB <;>
                cases hasOpk <;> simp
    · simp
  · simp

theorem sim_fgInitiateActiveGdh_to_stepPure {S : Setup} (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (ord1 ephOrd tStep bStep maxLen : Nat)
    (U V : Bytes) (hasOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (q : KeyIndQuery S) (stA : FgKeyInd1KeyActiveSimState S)
    (hStepQ : fgKeyIndStepPure P ddh useDh1 tStep bStep S maxLen U V q stA.st1.sim =
      if (if hasOpk then bundle.opkB?.isNone else bundle.opkB?.isSome) then pure (.noneResp, stA.st1.sim)
      else fgRunInitiatePure P ddh useDh1 tStep S maxLen U sid u bundle stA.st1.sim)
    (hNextQ : ∀ sim', nextActiveState useDh1 ord1 q stA ⟨sim', stA.st1.sigBudget⟩ =
      ⟨⟨sim', stA.st1.sigBudget⟩, stA.resolvedPrin?,
        if hasOpk && (sim'.base.sessions.length != stA.st1.sim.base.sessions.length)
          then stA.sendOpkCnt + 1 else stA.sendOpkCnt⟩)
    (hEphEq : stA.st1.sim.base.sessions.any (fun e => e.sid == sid) = false →
      ((!useDh1) && (stA.st1.sim.base.sessions.length == ephOrd)) =
      ((!useDh1) && (initSessionSlotIdx sid == tStep))) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
        (fgInitiateActiveGdh useDh1 false ephOrd S maxLen U hasOpk sid u bundle stA) =
      (fgKeyIndStepPure P ddh useDh1 tStep bStep S maxLen U V q stA.st1.sim >>=
        fun p => pure (p.1, nextActiveState useDh1 ord1 q stA ⟨p.2, stA.st1.sigBudget⟩)) := by
  unfold fgInitiateActiveGdh
  rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
    sim_fgRunInitiateActiveGdh_eq_fgRunInitiatePure P ddh useDh1 false ephOrd tStep S maxLen U
      hasOpk sid u bundle stA.st1.sim stA.sendOpkCnt
      (fun _ hAny => by cases hasOpk <;> simpa using hEphEq hAny), hStepQ]
  split_ifs <;> simp [hNextQ]

/-! ## Per-ordinal `DH2` (`Ik`) bound via unified retargeting -/

private theorem deadDh2_retarget {S : Setup} (P : Primitives) (s1 s2 k1 k2 : ℕ) (V : Bytes)
    (hst : KeyIndFgCutoffState S)
    (hS : SlotRetarget (fun s => initSessionSlotIdx s.sid) s1 s2 hst.base.sessions)
    (hK : SlotRetarget Prod.fst k1 k2 hst.base.principals) :
    deadDh2 P s1 k1 V hst = deadDh2 P s2 k2 V hst := by
  unfold deadDh2 sessDeadIk prinTargetIsV deadDh1
  rw [hS.find?_eq, hK.find?_eq, hK.all_eq (fun kv => kv.2.ikAPk == V)]

private theorem fgSimInvDh2_1Key_retarget {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {s1 s2 k1 k2 rem : ℕ} {ikSk ekSk : Bytes}
    {hikSk : ikSk.length = 32} {hekSk : ekSk.length = 32}
    {hst : KeyIndFgCutoffState S} {st1 : FgKeyInd1KeySimState S}
    (hS : SlotRetarget (fun s => initSessionSlotIdx s.sid) s1 s2 hst.base.sessions)
    (hK : SlotRetarget Prod.fst k1 k2 hst.base.principals)
    (hKSpk : k1 = k2 ∨ ∀ kb ∈ hst.base.spkBundles, kb.1.1 ≠ k1)
    (hInv : FgSimInvDh2_1Key S b P hP s1 k1 ikSk ekSk hikSk hekSk rem hst st1) :
    FgSimInvDh2_1Key S b P hP s2 k2 ikSk ekSk hikSk hekSk rem hst st1 := by
  rcases hInv with ⟨stGhost, hSim, ⟨hBase, hAdv, hCache, hFgLen, hAdvLen, hVEc, hPV, hPrin, hSpk,
      hOpk, hSess⟩, hBud, hSecEq⟩
  refine ⟨stGhost,
    hK.elim (fun e => e ▸ hSim) fun hA => by
      have hGP : stGhost.base.principals = hst.base.principals := by
        rw [hBase]; exact erasePrincipalsFg_of_absent k1 _ (fun kv h => (hA kv h).1)
      rw [hSim, clearTargetSecIKAsign_of_absent k1 stGhost (hGP ▸ fun kv h => (hA kv h).1),
          clearTargetSecIKAsign_of_absent k2 stGhost (hGP ▸ fun kv h => (hA kv h).2)],
    ⟨by rw [hBase]; unfold eraseStateFgIk; rw [hK.erasePrin, hS.eraseSess],
     hAdv, hCache, hFgLen, hAdvLen, hVEc,
     (by unfold prinTargetIsV at hPV ⊢
         exact (hK.all_eq (fun kv => kv.2.ikAPk == P.x25519Base ikSk)).symm.trans hPV),
     fun kv hm => ⟨(hPrin kv hm).1, (hPrin kv hm).2.1, hK.imp_ne hm (hPrin kv hm).2.2⟩,
     hSpk, hOpk,
     fun s hm => ⟨(hSess s hm).1, (hSess s hm).2.1, hS.imp_ne hm (hSess s hm).2.2⟩⟩,
    hKSpk.elim (fun e => e ▸ hBud) fun hNo => by
      rw [bundleSignedMessages_of_absent k1 _ hNo] at hBud; dsimp only [List.length_nil] at hBud; omega,
    hSecEq⟩

private theorem pqxdhKeyIndFgPreImpl1KeyOrdIk_run_eq {S : Setup} (sOrd pOrd : ℕ)
    (ikSk ekSk : Bytes) (P : Primitives) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) :
    (pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd (some ikSk) (some ekSk) S P q).run hst =
      (pqxdhKeyIndFgPreImpl1KeyIk (stepSessSlot sOrd q hst) (stepPrinSlot pOrd q hst)
        (some ikSk) (some ekSk) S P q).run hst := by
  dsimp only [pqxdhKeyIndFgPreImpl1KeyOrdIk, StateT_run_mk]
  cases q with
  | initPrin u =>
    unfold pqxdhKeyIndFgPreImpl1KeyIk liftFgBase fgPreInitPrin1Key
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
    · have h1 : (u.val == curPrinSlot pOrd (.initPrin u) hst) = (hst.base.principals.length == pOrd) := by
        unfold curPrinSlot; cases (hst.base.principals.length == pOrd) <;> simp [Nat.ne_of_lt u.isLt]
      simp only [Bool.false_eq_true, ↓reduceIte, h1, active_isTargetPrin_eq pOrd u hst hAny]
    · simp
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndFgPreImpl1KeyIk pqxdhKeyIndFgPreImpl liftFgBase fgPreInitiate
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
      cases hAny : hst.base.sessions.any (fun e => e.sid == .sendOPK u i)
      · have h1 : (initSessionSlotIdx (.sendOPK u i) == curSessSlot sOrd (.initiateOPK u i bundle) hst) =
            (hst.base.sessions.length == sOrd) := by
          unfold curSessSlot; cases (hst.base.sessions.length == sOrd) <;>
            simp [Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial)]
        simp only [Bool.false_eq_true, ↓reduceIte, h1,
          active_isTargetEph_eq sOrd (.sendOPK u i) trivial (.initiateOPK u i bundle) hst hAny rfl]
      · simp
    · simp
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndFgPreImpl1KeyIk pqxdhKeyIndFgPreImpl liftFgBase fgPreInitiate
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
      cases hAny : hst.base.sessions.any (fun e => e.sid == .sendNoOPK u i)
      · have h1 : (initSessionSlotIdx (.sendNoOPK u i) == curSessSlot sOrd (.initiateNoOPK u i bundle) hst) =
            (hst.base.sessions.length == sOrd) := by
          unfold curSessSlot; cases (hst.base.sessions.length == sOrd) <;>
            simp [Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i)]
        simp only [Bool.false_eq_true, ↓reduceIte, h1,
          active_isTargetEph_eq sOrd (.sendNoOPK u i) trivial (.initiateNoOPK u i bundle) hst hAny rfl]
      · simp
    · simp
  | _ => rfl

private theorem pqxdhKeyIndFgPreImpl1KeyOrdIk_preserves_deadDh2 {S : Setup} (P : Primitives)
    (sOrd pOrd : ℕ) (ikSk ekSk : Bytes) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hV : BaseBounds S hst.base)
    (hDead : deadDh2 P (sessSlotAtOrd S hst.base sOrd) (prinSlotAtOrd S hst.base pOrd)
      (P.x25519Base ikSk) hst = true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd (some ikSk) (some ekSk) S P q).run hst)) :
    deadDh2 P (sessSlotAtOrd S x.2.base sOrd) (prinSlotAtOrd S x.2.base pOrd)
      (P.x25519Base ikSk) x.2 = true := by
  have hxIk : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyIk (curSessSlot sOrd q hst)
      (curPrinSlot pOrd q hst) (some ikSk) (some ekSk) S P q).run hst) := hx
  have hSh := fgStepShape_of_preImpl1KeyIk _ _ (some ikSk) (some ekSk) P q hst x hxIk
  set s0 := sessSlotAtOrd S hst.base sOrd
  set k0 := prinSlotAtOrd S hst.base pOrd
  set V := P.x25519Base ikSk
  have hDead' := hDead; unfold deadDh2 at hDead'
  rcases Bool.and_eq_true_iff.mp hDead' with ⟨hPV, hOr⟩
  rcases Bool.or_eq_true_iff.mp hOr with hD1 | hSD
  · unfold deadDh1 at hD1
    cases hFP : hst.base.principals.find? (fun (u, _) => u == k0) with
    | none => rw [hFP] at hD1; cases hD1
    | some p0 =>
      rcases p0 with ⟨u0, e0⟩; rw [hFP] at hD1
      have hu0Mem := List.mem_of_find?_eq_some hFP
      have hu0Eq : u0 = k0 :=
        beq_iff_eq.mp (List.find?_some (p := fun kv : Nat × PrincipalEntry => kv.1 == k0) hFP)
      have hpLt : pOrd < hst.base.principals.length := Nat.lt_of_not_ge fun hGe =>
        Nat.ne_of_lt (hu0Eq ▸ hV.prin _ hu0Mem) (ordLookup_of_ge hGe)
      have hk' : prinSlotAtOrd S x.2.base pOrd = k0 := by
        rw [← hSh.stepPrinSlot_post pOrd]; simp [stepPrinSlot, hpLt, k0]
      have hSameP : x.2.base.principals = hst.base.principals →
          deadDh2 P (sessSlotAtOrd S x.2.base sOrd) k0 V x.2 = true := fun hP => by
        unfold deadDh2; rw [show prinTargetIsV k0 V x.2 = true by unfold prinTargetIsV at hPV ⊢; rwa [hP],
          deadDh1_eq_of_principals k0 hP]; unfold deadDh1; rw [hFP]; simp [hD1]
      rw [hk']
      cases q with
      | initPrin u =>
        rcases fgPreInitPrin1Key_elim true _ (some ikSk) P u hst x hxIk with ⟨_, hB⟩ | ⟨hAny, _, _, hB⟩
        · exact hSameP (by rw [hB])
        · have hNeU : (u.val == k0) = false := Bool.eq_false_iff.mpr fun hE => Bool.false_ne_true
            (hAny.symm.trans (List.any_eq_true.mpr
              ⟨(u0, e0), hu0Mem, beq_iff_eq.mpr (hu0Eq.trans (beq_iff_eq.mp hE).symm)⟩))
          unfold deadDh2
          have hPV' : prinTargetIsV k0 V x.2 = true := by
            unfold prinTargetIsV at hPV ⊢; rw [hB]; simp [hPV, hNeU]
          have hD1' : deadDh1 k0 x.2 = true := by
            unfold deadDh1; rw [hB]; dsimp only [List.find?]; rw [hNeU, hFP]; exact hD1
          simp [hPV', hD1']
      | corruptIK u =>
        have hS := mem_support_pqxdhKeyIndImpl true S P (.corruptIK u) hst.base (x.1, x.2.base)
          (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hxIk)
        dsimp only [PqxdhStepShape] at hS
        rcases hS with hB | hB
        · exact hSameP (by rw [hB])
        · unfold deadDh2
          have hPV' : prinTargetIsV k0 V x.2 = true := by
            unfold prinTargetIsV at hPV ⊢; rw [hB]; dsimp only; rw [List.all_map]
            refine List.all_eq_true.mpr fun ⟨idx, e⟩ hm => ?_
            have hOld := List.all_eq_true.mp hPV (idx, e) hm
            dsimp only [Function.comp_def] at hOld ⊢; split_ifs <;> exact hOld
          have hD10 : deadDh1 k0 hst = true := by unfold deadDh1; rw [hFP]; exact hD1
          simp [hPV', deadDh1_mono_map_corrupted k0 u.val (by rw [hB]) hD10]
      | _ =>
        have hP : x.2.base.principals = hst.base.principals := by
          rw [pqxdhKeyIndFgPreImpl1KeyIk_eq_of_ne_initPrin _ _ ikSk ekSk P _ (fun _ h => by cases h),
            pqxdhKeyIndFgPreImpl1KeyIk_eq_fgPreImpl_of_ne_initPrin _ _ ikSk ekSk P _ (fun _ h => by cases h)] at hxIk
          exact mem_support_pqxdhKeyIndFgPreImpl_elim false _ _ (some ekSk) none P _ hst x hxIk
            (fun hP _ _ _ => hP) (fun _ _ h _ _ => by cases h) (fun _ _ _ h _ _ => by cases h)
            (fun _ _ _ _ _ _ _ hB => by rw [hB]) (fun _ _ _ _ _ _ _ hB => by rw [hB])
            (fun _ _ _ hB => by rw [hB]) (fun _ _ _ hP _ _ _ => hP)
            (fun _ _ _ _ _ hP _ _ _ => hP) (fun _ _ hB => by rw [hB])
        exact hSameP hP
  · have hsLt : s0 < S.N_send_tot := by
      unfold sessDeadIk at hSD
      cases hFS : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == s0) with
      | none => rw [hFS] at hSD; cases hSD
      | some se =>
        have hEq := beq_iff_eq.mp (List.find?_some (p := fun s : KeyIndInitiatorEntry S =>
          initSessionSlotIdx s.sid == s0) hFS)
        exact hEq ▸ initSessionSlotIdx_lt_of_isSendSessionId se.sid (hV.sess se (List.mem_of_find?_eq_some hFS))
    have hStepS : stepSessSlot sOrd q hst = s0 := by
      simp [stepSessSlot, Nat.lt_of_not_ge fun hGe => Nat.ne_of_lt hsLt (ordLookup_of_ge hGe), s0]
    have hDeadPre : deadDh2 P (stepSessSlot sOrd q hst) (stepPrinSlot pOrd q hst) V hst = true :=
      (deadDh2_retarget P _ _ _ _ V hst (stepSessSlot_retarget_pre sOrd q hst hV)
        (stepPrinSlot_retarget_pre pOrd q hst hV).1).symm.trans hDead
    rw [pqxdhKeyIndFgPreImpl1KeyOrdIk_run_eq sOrd pOrd ikSk ekSk P q hst] at hx
    have hStatic : deadDh2 P (stepSessSlot sOrd q hst) (stepPrinSlot pOrd q hst) V x.2 = true := by
      cases q with
      | initPrin u =>
        rcases fgPreInitPrin1Key_elim true _ (some ikSk) P u hst x hx with ⟨_, hB⟩ | ⟨hAny, sk, hSk, hB⟩
        · exact (deadDh2_eq_of_prin_sess P _ _ V (by rw [hB]) (by rw [hB])).trans hDeadPre
        · rw [deadDh2_prin_cons_eq P _ _ V (hst1 := hst) (hst2 := x.2) u.val _ (by rw [hB]) (by rw [hB])
            hAny (fun hU => by
              simp only [hU, Bool.true_and, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSk
              subst hSk; exact ⟨rfl, rfl⟩)]
          exact hDeadPre
      | _ =>
        exact pqxdhKeyIndFgPreImpl_preserves_deadDh2 P _ _ (hStepS ▸ hsLt) ekSk V _
          (fun _ h => by cases h) hst hDeadPre x hx
    exact (deadDh2_retarget P _ _ _ _ V x.2 (hSh.stepSessSlot_post hV sOrd)
      (Or.inl (hSh.stepPrinSlot_post pOrd))).symm.trans hStatic

private def FgSimInvDh2Ord_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOrd pOrd : ℕ) (ikSk ekSk : Bytes)
    (hikSk : ikSk.length = 32) (hekSk : ekSk.length = 32) (rem : ℕ)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) : Prop :=
  FgSimInvDh2_1Key S b P hP (sessSlotAtOrd S hst.base sOrd) (prinSlotAtOrd S hst.base pOrd)
    ikSk ekSk hikSk hekSk rem hst (toStaticSt1 b stA.st1) ∧
  stA.resolvedPrin? = (if pOrd < hst.base.principals.length
    then some (prinSlotAtOrd S hst.base pOrd) else none) ∧
  hst.base.spkBundles.length + rem ≤ b.q_total

private theorem fgSimInvDh2_1Key_maps {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {s0 k0 rem : ℕ} {ikSk ekSk : Bytes}
    {hikSk : ikSk.length = 32} {hekSk : ekSk.length = 32}
    {hst : KeyIndFgCutoffState S} {st1 : FgKeyInd1KeySimState S}
    (hInv : FgSimInvDh2_1Key S b P hP s0 k0 ikSk ekSk hikSk hekSk rem hst st1) :
    st1.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst ∧
    st1.sim.base.spkBundles.length = hst.base.spkBundles.length ∧
    st1.sim.base.sessions.map KeyIndInitiatorEntry.sid =
      hst.base.sessions.map KeyIndInitiatorEntry.sid := by
  rcases hInv with ⟨_, hSim, hG, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hSim, clearTargetSecIKAsign_base_principals, hG.1]
    simp [eraseStateFgIk, erasePrincipalsFg, erasePrincipalEntryFg, List.map_map, Function.comp_def]
  · rw [hSim, clearTargetSecIKAsign_base_spkBundles, hG.1]; rfl
  · rw [hSim, clearTargetSecIKAsign_base_sessions, hG.1]
    unfold eraseStateFgIk eraseSessionsFg eraseSessionEntryFg
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun _ _ => by split_ifs <;> rfl

private theorem fgKeyInd1KeyActiveStep_dh2_eq {S : Setup} (b : QueryBudget)
    (P : Primitives) (ikSk ekSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (sOrd pOrd : Nat) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (stA : FgKeyInd1KeyActiveSimState S)
    (hPrinKeys : stA.st1.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst)
    (hSessSids : stA.st1.sim.base.sessions.map KeyIndInitiatorEntry.sid =
      hst.base.sessions.map KeyIndInitiatorEntry.sid)
    (hRes : stA.resolvedPrin? =
      (if pOrd < hst.base.principals.length then some (prinSlotAtOrd S hst.base pOrd) else none))
    (hSpkLt : stA.st1.sim.base.spkBundles.length < b.q_total + 1)
    (hBud : sigBudgetSlack S b = 0 ∨ 1 ≤ stA.st1.sigBudget) :
    let ikPk := P.x25519Base ikSk; let ekPk := P.x25519Base ekSk
    (fgKeyInd1KeyActiveSimImpl (activeParamsDh2 b ikPk ekPk sOrd pOrd) P ikSk ddh S b.q_total q).run stA =
      ((fgKeyInd1KeySimImplIk P ikSk ddh (stepSessSlot sOrd q hst) (stepPrinSlot pOrd q hst)
          S b.q_total ikPk ekPk q).run (toStaticSt1 b stA.st1) >>=
        fun p => pure (p.1, nextActiveState true pOrd q stA (fromStaticSt1 b p.2))) := by
  intro ikPk ekPk
  dsimp only [fgKeyInd1KeyActiveSimImpl, fgKeyInd1KeySimImplIk, StateT_run_mk]
  cases q with
  | initPrin u =>
    exact sim_fgInitPrin1KeyActiveGdh_eq_true b P ikSk ddh pOrd ikPk u hst stA hPrinKeys
  | genSPK u j =>
    have hMatch : optNatMatches stA.resolvedPrin? u.val =
        (u.val == stepPrinSlot pOrd (.genSPK u j) hst) := by
      rw [hRes]; unfold stepPrinSlot
      by_cases hLt : pOrd < hst.base.principals.length
      · simp [hLt, optNatMatches]
      · simp [hLt, optNatMatches, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt u.isLt)]
    have hSpkNe : (stA.st1.sim.base.spkBundles.length == b.q_total + 1) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hSpkLt)
    exact sim_fgGenSPK1KeyActiveGdh_eq_static b P ikSk ddh false pOrd _ _ _ _ b.q_total ekPk ikPk
      u j stA hMatch
      (fun _ => by
        dsimp only [activeParamsDh2]
        rw [hSpkNe, show SignalPqxdh.Security.FgGapDh.Ik.noSpkIdx S =
            SignalPqxdh.Security.FgGapDh.Opk.noSpkIdx S from rfl, spkBundleFlatIdx_ne_noSpkIdx S u j])
      hBud
  | genOPK u j o =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh2 fgKeyInd1KeyStepPureIk nextActiveState
    dsimp only; simp only [toStaticSt1_sim, bind_fromStaticSt1_with_sim]
    exact sim_fgGenOPKActiveGdh_eq_false P ikSk ddh false _ _ _ b.q_total ekPk ikPk u j o stA
  | initiateOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh2 fgKeyInd1KeyStepPureIk
    dsimp only; simp only [toStaticSt1_sim, bind_assoc, pure_bind, fromStaticSt1_with_sim]
    have hLenEq : stA.st1.sim.base.sessions.length = hst.base.sessions.length := by
      simpa using congrArg List.length hSessSids
    refine sim_fgInitiateActiveGdh_to_stepPure P ikSk ddh false pOrd sOrd _ _ b.q_total ekPk ikPk
      true (.sendOPK u i) u bundle (.initiateOPK u i bundle) stA
      (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isNone <;> rfl)
      (fun _ => rfl) fun hAny => by
        simp only [Bool.not_false, Bool.true_and, hLenEq]
        exact active_isTargetEph_eq sOrd (.sendOPK u i) trivial (.initiateOPK u i bundle) hst
          ((any_map_eq KeyIndInitiatorEntry.sid (.sendOPK u i) hSessSids).symm.trans hAny) rfl
  | initiateNoOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh2 fgKeyInd1KeyStepPureIk
    dsimp only; simp only [toStaticSt1_sim, bind_assoc, pure_bind, fromStaticSt1_with_sim]
    have hLenEq : stA.st1.sim.base.sessions.length = hst.base.sessions.length := by
      simpa using congrArg List.length hSessSids
    refine sim_fgInitiateActiveGdh_to_stepPure P ikSk ddh false pOrd sOrd _ _ b.q_total ekPk ikPk
      false (.sendNoOPK u i) u bundle (.initiateNoOPK u i bundle) stA
      (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isSome <;> rfl)
      (fun _ => rfl) fun hAny => by
        simp only [Bool.not_false, Bool.true_and, hLenEq]
        exact active_isTargetEph_eq sOrd (.sendNoOPK u i) trivial (.initiateNoOPK u i bundle) hst
          ((any_map_eq KeyIndInitiatorEntry.sid (.sendNoOPK u i) hSessSids).symm.trans hAny) rfl
  | acceptOPK _ _ _ _ =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh2 liftSimStep1KeyActive fgKeyInd1KeyStepPureIk
      fgKeyIndStepPure nextActiveState
    simp only [Bool.false_eq_true, ↓reduceIte, toStaticSt1_sim, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_liftGdhToSign, simulateQ_gapDhFullImpl_fgRunAcceptOPKGdh,
      simulateQ_pure]
    exact (bind_fromStaticSt1_with_sim b stA _).symm
  | _ =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh2 liftSimStep1KeyActive fgKeyInd1KeyStepPureIk
      nextActiveState
    simp only [toStaticSt1_sim, simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
      simulateQ_gapDhFullImpl_fgKeyIndStep, simulateQ_pure]
    exact (bind_fromStaticSt1_with_sim b stA _).symm

private theorem fgStepCoupling_dh2_ord_1Key {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOrd pOrd : ℕ) (ikSk ekSk : Bytes)
    (hikSk : ikSk.length = 32) (hekSk : ekSk.length = 32) (q : KeyIndQuery S) (rem : ℕ)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hV : BaseBounds S hst.base)
    (hDead : deadDh2 P (sessSlotAtOrd S hst.base sOrd) (prinSlotAtOrd S hst.base pOrd)
      (P.x25519Base ikSk) hst = false)
    (hOrd : FgSimInvDh2Ord_1Key S b P hP sOrd pOrd ikSk ekSk hikSk hekSk (rem + 1) hst stA)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp Bool)
    (hCont : ∀ r hst' stA', BaseBounds S hst'.base →
      deadDh2 P (sessSlotAtOrd S hst'.base sOrd) (prinSlotAtOrd S hst'.base pOrd)
        (P.x25519Base ikSk) hst' = false →
      FgSimInvDh2Ord_1Key S b P hP sOrd pOrd ikSk ekSk hikSk hekSk rem hst' stA' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, stA')] {true})
    (hDeadCont : ∀ r hst', BaseBounds S hst'.base →
      deadDh2 P (sessSlotAtOrd S hst'.base sOrd) (prinSlotAtOrd S hst'.base pOrd)
        (P.x25519Base ikSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd (some ikSk) (some ekSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyInd1KeyActiveSimImpl (activeParamsDh2 b (P.x25519Base ikSk) (P.x25519Base ekSk) sOrd pOrd)
          P ikSk P.isValidDhTriple S b.q_total q).run stA >>= k2] {true} := by
  rcases hOrd with ⟨hInv1, hRes, hSpk⟩
  rcases fgSimInvDh2_1Key_maps hInv1 with ⟨hPrinKeys, hSpkLen, hSessSids⟩
  have hBud : sigBudgetSlack S b = 0 ∨ 1 ≤ stA.st1.sigBudget := by
    rcases hInv1 with ⟨_, _, _, hB, _⟩; exact activeSigSlack_or_pos_of_budget hB hSpk
  have hsPre := stepSessSlot_retarget_pre sOrd q hst hV
  have hkPre := stepPrinSlot_retarget_pre pOrd q hst hV
  refine stepCoupling_support_lift
    (upd := fun st1' => nextActiveState true pOrd q stA (fromStaticSt1 b st1'))
    (pqxdhKeyIndFgPreImpl1KeyOrdIk_run_eq sOrd pOrd ikSk ekSk P q hst)
    (fgKeyInd1KeyActiveStep_dh2_eq b P ikSk ekSk P.isValidDhTriple sOrd pOrd q hst stA
      hPrinKeys hSessSids hRes (by rw [toStaticSt1_sim] at hSpkLen; omega) hBud)
    k1 k2
    (fgStepCoupling_dh2_1Key S b P hP (stepSessSlot sOrd q hst) (stepPrinSlot pOrd q hst)
      ikSk ekSk hikSk hekSk q rem hst (toStaticSt1 b stA.st1)
      ((deadDh2_retarget P _ _ _ _ _ hst hsPre hkPre.1).symm.trans hDead)
      (fgSimInvDh2_1Key_retarget hsPre hkPre.1 hkPre.2 hInv1))
    hCont hDeadCont (fun r hst' hx => ?_)
  dsimp only [pqxdhKeyIndFgPreImpl1KeyOrdIk, StateT_run_mk] at hx
  have hSh := fgStepShape_of_preImpl1KeyIk _ _ (some ikSk) (some ekSk) P q hst (r, hst') hx
  have hsPost := hSh.stepSessSlot_post hV sOrd
  have hkPost := hSh.stepPrinSlot_post pOrd
  have hSpk' : hst'.base.spkBundles.length + rem ≤ b.q_total := by
    have := hSh.lengths_mono.2.2.1; dsimp only at this; omega
  refine ⟨hSh.preserves_baseBounds hV,
    (deadDh2_retarget P _ _ _ _ _ hst' hsPost (Or.inl hkPost)).symm, fun st1' hInv' => ?_⟩
  have hInvOrd' := fgSimInvDh2_1Key_retarget hsPost (Or.inl hkPost) (Or.inl hkPost) hInv'
  have hRound : toStaticSt1 b (fromStaticSt1 b st1') = st1' := by
    rcases hInvOrd' with ⟨_, _, _, hB', _⟩
    exact toStaticSt1_fromStaticSt1_of_le b st1' (activeSigSlack_le_of_budget hB' hSpk')
  exact ⟨by simpa only [nextActiveState_st1, hRound] using hInvOrd',
    hSh.resolvedPrin_post pOrd stA (fromStaticSt1 b st1') hPrinKeys hRes, hSpk'⟩

/-- Active creation-order `DH2` (`Ik`) per-ordinal `GapDhWithSign` bound. -/
theorem prob_badKeyIndFgDh2OrdAt_1Key_le_gapDhWithSign_active
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    {sOrd pOrd : Nat}
    (_hsOrd : sOrd < activeSendCount S b.q_on)
    (_hpOrd : pOrd < activeIdCount S b.q_on) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh2OrdAt P b.q_ro sOrd pOrd x.2.2.base x.2.2.advRoLog)]
        {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdvAtIk sOrd pOrd S b A) :=
  prob_badKeyIndFgOrd_le_gapDhWithSign_active S b P A
    (fun U V => activeParamsDh2 b U V sOrd pOrd)
    (fgKeyInd1KeyGapDhActiveAdvAtIk sOrd pOrd S b A) (fun _ _ => rfl)
    (fun s => badKeyIndFgDh2OrdAt P b.q_ro sOrd pOrd s.base s.advRoLog)
    (fun ikSk ekSk => pqxdhKeyIndFgPreImpl1KeyOrdIk sOrd pOrd (some ikSk) (some ekSk) S P)
    (evalDist_runKeyIndFgSim1Key_eq_preSample_ord_dh2 sOrd pOrd P A.1)
    (fun _ _ s1 => BaseBounds S s1.base)
    (fun ikSk _ s1 => deadDh2 P (sessSlotAtOrd S s1.base sOrd) (prinSlotAtOrd S s1.base pOrd)
      (P.x25519Base ikSk) s1)
    (fun ikSk ekSk hik hek => FgSimInvDh2Ord_1Key S b P hP sOrd pOrd ikSk ekSk hik hek)
    (fun ikSk ekSk _ _ q s1 hV x hx => by
      dsimp only [pqxdhKeyIndFgPreImpl1KeyOrdIk, StateT_run_mk] at hx
      exact (fgStepShape_of_preImpl1KeyIk _ _ (some ikSk) (some ekSk) P q s1 x hx).preserves_baseBounds hV)
    (fun ikSk ekSk _ _ q s1 hV hD x hx =>
      pqxdhKeyIndFgPreImpl1KeyOrdIk_preserves_deadDh2 P sOrd pOrd ikSk ekSk q s1 hV hD x hx)
    (fun ikSk ekSk hik hek q rem s1 s2 hV hDF hRel k1 k2 hC hDC =>
      fgStepCoupling_dh2_ord_1Key b P hP sOrd pOrd ikSk ekSk hik hek q rem s1 s2 hV hDF hRel
        k1 k2 hC hDC)
    (fun ikSk _ _ _ s1 _ hD => by
      unfold badKeyIndFgDh2OrdAt
      exact badKeyIndFgDh2At_eq_false_of_deadDh2 P b.q_ro _ _ (P.x25519Base ikSk) s1 hD)
    (fun ikSk ekSk hik hek a rem s1 s2 _ hDF hRel => by
      unfold badKeyIndFgDh2OrdAt fgKeyInd1KeyActiveFinishPure activeParamsDh2
      have hT := fgSimInvDh2_1Key_terminal_le S b P hP b.q_ro _ _ ikSk ekSk hik hek a rem s1
        (toStaticSt1 b s2.st1) hDF hRel.1
      rw [toStaticSt1_sim] at hT
      have hComm : P.pow8 (P.x25519 ekSk (P.x25519Base ikSk)) =
          P.pow8 (P.x25519 ikSk (P.x25519Base ekSk)) := by
        rw [hP.x25519_comm ekSk ikSk]
      simpa only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hComm] using hT)
    (fun ikSk ekSk hik hek secb => ⟨baseBounds_empty S secb,
      by rw [toStaticSt1_empty]
         exact fgSimInvDh2_1Key_empty S b P hP _ _ ikSk ekSk hik hek secb,
      by simp [KeyIndFgCutoffState.empty, FgKeyInd1KeyActiveSimState.empty, KeyIndState.empty],
      by simp [KeyIndFgCutoffState.empty, KeyIndState.empty]⟩)

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs
