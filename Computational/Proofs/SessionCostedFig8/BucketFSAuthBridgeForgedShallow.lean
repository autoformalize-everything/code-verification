/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthShort -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11
import Computational.Proofs.ReductionDsl.SM.Engine

/-!
# Forged-Header Phase-1 Invariant, Exits, and Table-Lookup Coupling Steps

Shared definitions and coupling helpers for `BucketFSAuthBridgeForgedHop`:
1. `isTargetEp`, party-sender helpers, and `eraseSt` post-leak / `epMgmt` lemmas.
2. `VSAlign`, `VRAlign`, `VPAlign`, `HookTableInv`, `ForgedPhase1Inv`, `mkParties_forgedPhase1Inv`.
3. Exit bounds (`forgedPhase1_exit_{halted,lfWin,postLeak}`) and `lookup_{off,target}_step`.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow

public section

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.FSAEAD.Thm5 (hp hInit)
open _root_.CryptoGames.SM (GameState Pos Record RecvResult authLosingConditionsAvoided healedBy
  lastLeakGuessAdmissible ltOpt maxOpt)
open _root_.CryptoGames.SM.Engine (Ctx EState VP)
open _root_.CryptoGames.SM.Construction (Header mkParties healEpoch sampleT FSMultiSpec)
open _root_.CryptoGames.SM.Construction.AuthL11 (lImpl eraseSt eraseSt_tL eraseSt_win
  eraseSt_leaks eraseSt_corrs)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  LibsignalCiphertextWithSalt32 lChainPRG lAeadR lIdeal lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (multiSessSpec)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (postLeak
  isHonestHdrLocalBucket hooksLocalBucketAuthForgedHdr implLocalBucketAuthGen)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  lookupMultiBucketF validGuessBucketParAuth isHonestHdrMultiBucket regSessMultiBucket
  hooksFSMultiBucketAuth implFSMultiBucketAuth)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (mSessMain
  healedBy_imp_healEpoch_le LeAdd LeOne leAdd_of_la_one leAdd_bind leAdd_bind_dummy_loc
  keySlotSpec pubFsMultiImpl pubFsMultiImpl_inl_run)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (mainParOut halted_leOne
  lfWin_aborted_eq_one SessHSt ActiveSessInv activeSessInv_init)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopSlot (LocalForgedSlotState
  ForgedSlotHM sampleOrSlot lookupLocalSlotF lookupLocalForgedSlotF hooksLocalForgedSlot
  implLocalForgedSlot keySlotFixedImpl sim_sampleT_inl sim_sampleT_fixed
  forgedSlot_fixed_eq_localGen_of_halted_or_postLeak)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux (sIdxForged
  sIdxForged_lt_mSessMain sIdxForged_inj not_isSome_and_eq_healEpoch_of_validGuess CompUnhealed
  compUnhealed_init LocEpochInv LocDeadForged locDeadForged_of_postLeak
  evalDist_locForged_eq_zero_of_dead)

/-! ### 1. Target Epoch & Small Helpers -/

@[expose] def isTargetEp (qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) : Bool :=
  decide (1 ≤ t0) && !(decide (qep + 1 < t0)) && validGuessBucketParAuth 1 tL par t0

theorem isTargetEp_zero (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    isTargetEp qep tL par 0 = false := rfl

theorem isTargetEp_imp {qep : ℕ} {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (h : isTargetEp qep tL par t0 = true) :
    1 ≤ t0 ∧ t0 ≤ qep + 1 ∧ (!decide (qep + 1 < t0)) = true ∧
      validGuessBucketParAuth 1 tL par t0 = true ∧
      lastLeakGuessAdmissible 3 tL t0 = true ∧ healedBy tL 3 t0 = true ∧ healEpoch tL ≤ t0 ∧
      (tL.isSome && decide (t0 = healEpoch tL)) = false ∧
      (tL.isSome && (t0 == healEpoch tL)) = false ∧
      (!decide (t0 < healEpoch tL)) = true := by
  unfold isTargetEp at h; simp only [Bool.and_eq_true] at h; rcases h with ⟨⟨h1, hq⟩, hv⟩
  have hlga : lastLeakGuessAdmissible 3 tL t0 = true := by
    unfold validGuessBucketParAuth at hv; simp only [Bool.and_eq_true] at hv; exact hv.1
  have hh : healedBy tL 3 t0 = true := by simpa [lastLeakGuessAdmissible] using hlga
  have hhe : healEpoch tL ≤ t0 := healedBy_imp_healEpoch_le tL t0 hh
  have hnot := not_isSome_and_eq_healEpoch_of_validGuess tL par t0 hv
  exact ⟨of_decide_eq_true h1, by simp at hq; exact hq, hq, hv, hlga, hh, hhe,
    hnot.1, hnot.2, by simp; omega⟩

theorem sendsIn_succ_false_imp (P : Party) {t : ℕ} (h : P.sendsIn (t + 1) = false) :
    P.sendsIn t = true := by cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

theorem sendsIn_exclusive {P Q : Party} {t : ℕ} (hP : P.sendsIn t = true) (hQ : Q.sendsIn t = true) :
    P = Q := by cases P <;> cases Q <;> simp [Party.sendsIn] at hP hQ ⊢ <;> omega

theorem sendsIn_false_unique {P Q : Party} {t : ℕ} (_ht : 1 ≤ t)
    (hP : P.sendsIn t = false) (hQ : Q.sendsIn t = false) :
    Q = P := by cases P <;> cases Q <;> simp [Party.sendsIn] at hP hQ ⊢ <;> omega

theorem eraseSt_postLeak {St₁ St₂ M C : Type} {tL : Option ℕ}
    {g₁ : GameState St₁ M C} {g₂ : GameState St₂ M C} (h : eraseSt g₁ = eraseSt g₂) :
    postLeak tL g₁ = postLeak tL g₂ := by
  cases g₁; cases g₂; dsimp [eraseSt] at h; injection h; subst_vars; rfl

theorem epMgmt_align {St₁ St₂ M C : Type} {Δ qep : ℕ} {P : Party} {bad : Bool}
    {g₁ : GameState St₁ M C} {g₂ : GameState St₂ M C} (h : eraseSt g₁ = eraseSt g₂) :
    (g₁.epMgmt Δ qep P bad = none ∧ g₂.epMgmt Δ qep P bad = none) ∨
    ∃ s₁ s₂, g₁.epMgmt Δ qep P bad = some s₁ ∧ g₂.epMgmt Δ qep P bad = some s₂ ∧
      eraseSt s₁ = eraseSt s₂ ∧ s₁.st = g₁.st ∧ s₂.st = g₂.st ∧
      s₂.epoch P = (if P.sendsIn (g₂.epoch P + 1) then g₂.epoch P + 1 else g₂.epoch P) := by
  cases g₁; cases g₂; dsimp [eraseSt] at h; injection h; subst_vars
  unfold GameState.epMgmt GameState.leak GameState.safeCh
  cases P.sendsIn _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, by simp⟩
  · simp only [↓reduceIte]
    split_ifs <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, by simp⟩

theorem epMgmt_leaks_tL {St M C : Type} {Δ qep : ℕ} {P : Party} {bad : Bool}
    {g s₁ : GameState St M C}
    (htL : ∀ cur, g.tL = some cur → ∃ lk ∈ g.leaks, cur = lk)
    (hep : g.epMgmt Δ qep P bad = some s₁) :
    ∀ cur, s₁.tL = some cur → ∃ lk ∈ s₁.leaks, cur = lk := by
  unfold GameState.epMgmt GameState.leak at hep
  split_ifs at hep <;> injection hep with hs₁ <;> subst hs₁
  · intro cur hcur
    exact ⟨maxOpt g.tL (g.epoch P + 1), List.mem_cons.mpr (Or.inl rfl), (Option.some.inj hcur).symm⟩
  · exact htL
  · exact htL

theorem run_sampleT_fixedF {T Sig K I α : Type} [SampleableType α]
    (ks : ℕ → K) (st : LocalForgedSlotState T Sig K I) :
    simulateQ (keySlotFixedImpl ks)
      (((StateT.lift (sampleT (tspec := multiSessSpec (keySlotSpec K)) α) :
        ForgedSlotHM T Sig K I α)).run st) =
    (($ᵗ α : ProbComp α) >>= fun x => pure (x, st)) := by
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, sim_sampleT_fixed]

theorem run_sampleT_inl_gen {ι HS σ α : Type} {tspec : OracleSpec.{0, 0} ι} [SampleableType α]
    (impl : QueryImpl (unifSpec + tspec) (StateT σ ProbComp))
    (hInl : ∀ (n : ℕ) (s : σ), (impl (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, s))) (st : HS) (pSt : σ) :
    (simulateQ impl (((StateT.lift (sampleT (tspec := tspec) α) :
      _root_.CryptoGames.SM.Engine.HM tspec HS α)).run st)).run pSt =
    (($ᵗ α : ProbComp α) >>= fun x => pure ((x, st), pSt)) := by
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    sim_sampleT_inl impl hInl pSt, bind_assoc, pure_bind]

theorem sampleOrSlot_false_run {T Sig K I : Type} [SampleableType K]
    (ks : ℕ → K) (M_sess sIdx : ℕ) (st : LocalForgedSlotState T Sig K I) :
    simulateQ (keySlotFixedImpl ks)
      ((sampleOrSlot M_sess false sIdx : ForgedSlotHM T Sig K I K).run st) =
    (($ᵗ K : ProbComp K) >>= fun x => pure (x, st)) := by
  unfold sampleOrSlot
  simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, run_sampleT_fixedF]

theorem sampleOrSlot_true_run {T Sig K I : Type} [SampleableType K]
    (ks : ℕ → K) {M_sess sIdx : ℕ} {st : LocalForgedSlotState T Sig K I}
    (hlt : sIdx < M_sess) (hnot : st.usedSlot sIdx = false) :
    simulateQ (keySlotFixedImpl ks)
      ((sampleOrSlot M_sess true sIdx : ForgedSlotHM T Sig K I K).run st) =
    pure (ks sIdx, { st with usedSlot := Function.update st.usedSlot sIdx true }) := by
  unfold sampleOrSlot
  have hcond : (true && decide (sIdx < M_sess) && !st.usedSlot sIdx) = true := by simp [hlt, hnot]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hcond, ↓reduceIte, StateT.run_modify]
  dsimp only [StateT.lift, StateT.run]; erw [simulateQ_query_bind]
  change ((fun a => (a, { st with usedSlot := Function.update st.usedSlot sIdx true })) <$>
    (pure (ks sIdx) : ProbComp K)) = _; simp

/-! ### 2. Alignment & Phase-1 Invariant -/

@[expose] def VSAlign {SS : Type} (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ssMap : ℕ → SS) (P : Party) (tcur : ℕ) (vsLoc : Option SS) (vsM : Option (SS ⊕ ℕ)) : Prop :=
  (vsLoc = none ∧ vsM = none) ∨
  (∃ ss, vsLoc = some ss ∧ vsM = some (.inl ss)) ∨
  (∃ tS idx, idx < q ∧ tS ≤ tcur ∧ healEpoch tL ≤ tS ∧
    isTargetEp qep tL par tS = true ∧ P.sendsIn tS = true ∧
    (P.sendsIn tcur = true → tS = tcur) ∧
    vsLoc = some (ssMap (sIdxForged q tL tS idx)) ∧
    vsM = some (.inr (sIdxForged q tL tS idx)))

@[expose] def VRAlign {RS : Type} (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (rsMap : ℕ → RS) (P : Party) (t : ℕ) (vrLoc : Option RS) (vrM : Option (RS ⊕ ℕ)) : Prop :=
  (vrLoc = none ∧ vrM = none) ∨
  (∃ rs, vrLoc = some rs ∧ vrM = some (.inl rs)) ∨
  (∃ idx, idx < q ∧ healEpoch tL ≤ t ∧
    isTargetEp qep tL par t = true ∧ P.sendsIn t = false ∧
    vrLoc = some (rsMap (sIdxForged q tL t idx)) ∧
    vrM = some (.inr (sIdxForged q tL t idx)))

structure VPAlign {Γ T Sig SS RS : Type} (q qep rem : ℕ) (tL : Option ℕ) (par : Bool)
    (ssMap : ℕ → SS) (rsMap : ℕ → RS) (P : Party)
    (vpLoc : VP Γ T Sig SS RS) (vpM : VP Γ T Sig (SS ⊕ ℕ) (RS ⊕ ℕ)) : Prop where
  id_loc : vpLoc.id = P
  id_m : vpM.id = P
  γ_eq : vpM.γ = vpLoc.γ
  root_eq : vpM.root = vpLoc.root
  cka_eq : vpM.curCkaMsg = vpLoc.curCkaMsg
  tcur_eq : vpM.tcur = vpLoc.tcur
  tcur_rem : vpLoc.tcur + rem ≤ q
  vR_gt : ∀ t, vpLoc.tcur < t → vpLoc.vR t = none ∧ vpM.vR t = none
  vS_align : VSAlign q qep tL par ssMap P vpLoc.tcur vpLoc.vS vpM.vS
  vR_align : ∀ t, VRAlign q qep tL par rsMap P t (vpLoc.vR t) (vpM.vR t)

abbrev Fig8Γ (Pt : Type) := CryptoGames.CKA.DDH.State (BitVec 256) Pt
abbrev Fig8Sig := CryptoGames.Ratchet.RootKey
abbrev Fig8K := BitVec 256
abbrev Fig8SS := RatchetSenderState Fig8K
abbrev Fig8RS := RatchetReceiverState Fig8K (BitVec 256)
abbrev Fig8E := ℕ × LibsignalCiphertextWithSalt32

local notation "Pl" => fun ℓ => LibsignalMsgPublicPart × Plain ℓ
local notation "LocHSt" => fun Pt => LocalForgedSlotState Pt Fig8Sig Fig8K Pt
local notation "MultiHSt" => fun Pt => FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E
local notation "fsF" => fun C ℓ encT idOf => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pubImplF" => fun C ℓ encT idOf la =>
  pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG (Crypto.F C)) maxForwardJumps (hp 0 0 la))

abbrev SlotES (Pt : Type) (ℓ : ℕ) :=
  EState (VP (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS) (Pl ℓ) (Header Pt × Fig8E) (LocHSt Pt)

abbrev MultiES (Pt : Type) (ℓ : ℕ) :=
  EState (VP (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ)) (Pl ℓ) (Header Pt × Fig8E) (MultiHSt Pt)

structure HookTableInv (Pt : Type) [DecidableEq Pt]
    (q qep rem : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (hLoc : LocHSt Pt) (hM : MultiHSt Pt) : Prop where
  not_lfWin : hM.lfWin = false
  sess_eq : ∀ t0, hM.sessions t0 = hLoc.sessions t0
  sess_nodup : ∀ t0, (hLoc.sessions t0).Nodup
  sess_rem : ∀ t0, (hLoc.sessions t0).length + rem ≤ q
  ftbl_off : ∀ t0, isTargetEp qep tL par t0 = false →
    hM.fTable t0 = hLoc.loc.fTable t0 ∧ hLoc.sessions t0 = []
  ftbl_dom : ∀ t0 ik, isTargetEp qep tL par t0 = true →
    (((hLoc.loc.fTable t0).lookup ik).isSome ↔ ik ∈ hLoc.sessions t0) ∧
    (((hM.fTable t0).lookup ik).isSome ↔ ik ∈ hLoc.sessions t0)
  ftbl_val : ∀ t0 idx (hidx : idx < (hLoc.sessions t0).length),
    isTargetEp qep tL par t0 = true →
    (hLoc.loc.fTable t0).lookup ((hLoc.sessions t0)[idx]) = some (ks (sIdxForged q tL t0 idx))
  used_iff : ∀ sIdx, hLoc.usedSlot sIdx = true ↔
    ∃ t1 idx1, isTargetEp qep tL par t1 = true ∧ idx1 < (hLoc.sessions t1).length ∧
      sIdx = sIdxForged q tL t1 idx1
  cache_off : ∀ t0, isTargetEp qep tL par t0 = false →
    hM.cache t0 = (hLoc.loc.cache t0).map (fun (Tc, σc, kVal) => (Tc, σc, kVal, none))
  cache_on : ∀ t0, isTargetEp qep tL par t0 = true →
    (hLoc.loc.cache t0 = none ∧ hM.cache t0 = none) ∨
    ∃ Tc σc kD idx, idx < (hLoc.sessions t0).length ∧
      hLoc.loc.cache t0 = some (Tc, σc, ks (sIdxForged q tL t0 idx)) ∧
      hM.cache t0 = some (Tc, σc, kD, some (sIdxForged q tL t0 idx))

theorem hookTableInv_empty (Pt : Type) [DecidableEq Pt]
    (q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) :
    HookTableInv Pt q qep q tL par ks {} {} where
  not_lfWin := rfl; sess_eq _ := rfl; sess_nodup _ := List.nodup_nil
  sess_rem _ := by simp
  ftbl_off _ _ := ⟨rfl, rfl⟩; ftbl_dom _ _ _ := by simp
  ftbl_val _ _ hidx _ := by simp at hidx
  used_iff _ := Iff.intro (fun h => nomatch h) (fun ⟨_, _, _, h, _⟩ => by simp at h)
  cache_off _ _ := rfl; cache_on _ _ := Or.inl ⟨rfl, rfl⟩

theorem hookTableInv_mono_rem {Pt : Type} [DecidableEq Pt]
    {q qep rem' rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}
    {hLoc : LocHSt Pt} {hM : MultiHSt Pt}
    (hle : rem' ≤ rem) (htbl : HookTableInv Pt q qep rem tL par ks hLoc hM) :
    HookTableInv Pt q qep rem' tL par ks hLoc hM :=
  { htbl with sess_rem := fun t0 => by have := htbl.sess_rem t0; omega }

structure ForgedPhase1Inv (ℓ : ℕ) (Pt : Type) [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (q qep rem : ℕ) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256) (ssMap : ℕ → Fig8SS) (rsMap : ℕ → Fig8RS)
    (esLoc : SlotES Pt ℓ) (esM : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  not_abort : esLoc.abort = false ∧ esM.abort = false
  not_win : esLoc.g.win = false
  not_pl : postLeak tL esLoc.g = false
  ctx_eq : eraseSt esM.g = eraseSt esLoc.g
  loc_epoch : LocEpochInv esLoc.g
  comp_unhealed : CompUnhealed esLoc.g
  leaks_tL : ∀ cur, esLoc.g.tL = some cur → ∃ lk ∈ esLoc.g.leaks, cur = lk
  vp_align : ∀ P, VPAlign q qep rem tL par ssMap rsMap P (esLoc.g.st P) (esM.g.st P)
  htbl : HookTableInv Pt q qep rem tL par ks esLoc.h esM.h
  ss_fresh : ∀ t0 idx, isTargetEp qep tL par t0 = true → idx < q →
    (∀ P, P.sendsIn t0 = true → (esLoc.g.st P).tcur < t0) →
    ssMap (sIdxForged q tL t0 idx) = (fsF C ℓ encT idOf).initSender (ks (sIdxForged q tL t0 idx))
  rs_fresh : ∀ t0 idx, isTargetEp qep tL par t0 = true → idx < q →
    (∀ P, P.sendsIn t0 = false → (esLoc.g.st P).tcur < t0) →
    rsMap (sIdxForged q tL t0 idx) = (fsF C ℓ encT idOf).initReceiver (ks (sIdxForged q tL t0 idx))
  sess_inv : ∀ sIdx, ActiveSessInv C ℓ encT idOf true (ks sIdx) (ssMap sIdx) (rsMap sIdx)
    ((esM.h.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)

theorem isHonestHdr_eq_of_inv {Pt : Type} [DecidableEq Pt]
    {q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}
    {hLoc : LocHSt Pt} {hM : MultiHSt Pt}
    (htbl : HookTableInv Pt q qep rem tL par ks hLoc hM) (hdr : Header Pt) :
    isHonestHdrMultiBucket hM hdr = isHonestHdrLocalBucket hLoc.loc hdr := by
  unfold isHonestHdrMultiBucket isHonestHdrLocalBucket
  by_cases htar : isTargetEp qep tL par hdr.1 = true
  · rcases htbl.cache_on hdr.1 htar with ⟨h1, h2⟩ | ⟨_, _, _, _, _, h1, h2⟩ <;>
      cases hdr.2 <;> simp [h1, h2]
  · rw [htbl.cache_off hdr.1 (Bool.eq_false_iff.mpr htar)]
    cases hLoc.loc.cache hdr.1 <;> cases hdr.2 <;> rfl

theorem forgedPhase1Inv_mono_rem {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {q qep rem' rem : ℕ} {tL : Option ℕ} {par : Bool}
    {ks : ℕ → BitVec 256} {ssMap : ℕ → Fig8SS} {rsMap : ℕ → Fig8RS}
    {esLoc : SlotES Pt ℓ} {esM : MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hle : rem' ≤ rem)
    (hinv : ForgedPhase1Inv ℓ Pt C encT idOf q qep rem tL par ks ssMap rsMap esLoc esM tblM tblL) :
    ForgedPhase1Inv ℓ Pt C encT idOf q qep rem' tL par ks ssMap rsMap esLoc esM tblM tblL :=
  { hinv with
    vp_align := fun P => { hinv.vp_align P with tcur_rem := by have := (hinv.vp_align P).tcur_rem; omega }
    htbl := hookTableInv_mono_rem hle hinv.htbl }

abbrev runLocForged {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (esLoc : SlotES Pt ℓ) (we : Option ℕ) : ProbComp Bool :=
  simulateQ (keySlotFixedImpl ks) do
    let (_, es, winEp) ←
      (simulateQ (implLocalForgedSlot
        (hooksLocalForgedSlot (dhScheme Dh) (rootPRNG C.F encPt) (fsF C ℓ encT idOf)
          (sIdxForged q tL) 1 qep (mSessMain q qep tL) tL par)
        1 qep (fsF C ℓ encT idOf).maxSkip tL) oa).run (esLoc, we)
    return mainParOut 3 tL par es winEp

abbrev runSideForged {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (es0 : MultiES Pt ℓ) (we0 : Option ℕ) (tbl0 : ℕ → SessHSt Pt ℓ) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubImplF C ℓ encT idOf la) do
    let (_, es, winEp) ←
      (simulateQ (implFSMultiBucketAuth
        (hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) (fsF C ℓ encT idOf)
          1 qep false tL par la) 1 qep (fsF C ℓ encT idOf).maxSkip false tL) oa).run (es0, we0)
    if la then return es.h.lfWin else return mainParOut 3 tL par es winEp).run (fun _ => false, tbl0)

/-! ### 3. Phase-1 Exits & Table-Lookup Steps -/

section ExitsAndLookups

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
  (q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)

theorem forgedPhase1_exit_halted
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (esLoc : SlotES Pt ℓ) (esM esL : MultiES Pt ℓ) (we weL : Option ℕ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (habort : esM.abort = esLoc.abort) (hctx : eraseSt esM.g = eraseSt esLoc.g) :
    LeAdd (runLocForged C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc we)
      (runSideForged C Dh encPt encT idOf ℓ q qep tL par false oa esM we tblM)
      (runSideForged C Dh encPt encT idOf ℓ q qep tL par true oa esL weL tblL) := by
  unfold LeAdd runLocForged runSideForged
  rw [forgedSlot_fixed_eq_localGen_of_halted_or_postLeak (dhScheme Dh) (rootPRNG C.F encPt)
    (fsF C ℓ encT idOf) (sIdxForged q tL) ks 1 qep (mSessMain q qep tL) tL par oa esLoc we (Or.inl hhalt)]
  apply le_add_of_le_left
  simpa [LeOne] using halted_leOne
    (hooksLocalBucketAuthForgedHdr (dhScheme Dh) (rootPRNG C.F encPt) (fsF C ℓ encT idOf) 1 qep tL)
    (hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) (fsF C ℓ encT idOf) 1 qep false tL par false)
    1 qep (fsF C ℓ encT idOf).maxSkip false tL par (pubImplF C ℓ encT idOf false) (pubFsMultiImpl_inl_run _) oa
    { g := esLoc.g, h := esLoc.h.loc, abort := esLoc.abort } esM we (fun _ => false, tblM)
    hhalt habort (eraseSt_win hctx) (eraseSt_leaks hctx) (eraseSt_corrs hctx)

theorem forgedPhase1_exit_lfWin
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (esLoc : SlotES Pt ℓ) (esM esL : MultiES Pt ℓ) (we weM weL : Option ℕ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (habortL : esL.abort = true) (hlf : esL.h.lfWin = true) :
    LeAdd (runLocForged C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc we)
      (runSideForged C Dh encPt encT idOf ℓ q qep tL par false oa esM weM tblM)
      (runSideForged C Dh encPt encT idOf ℓ q qep tL par true oa esL weL tblL) :=
  leAdd_of_la_one <| by
    simpa [runSideForged] using lfWin_aborted_eq_one
      (hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) (fsF C ℓ encT idOf) 1 qep false tL par true)
      1 qep (fsF C ℓ encT idOf).maxSkip false tL (pubImplF C ℓ encT idOf true)
      (pubFsMultiImpl_inl_run _) oa esL weL (fun _ => false, tblL) habortL hlf

theorem forgedPhase1_exit_postLeak
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    {g₀ : Ctx (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS (Pl ℓ) Fig8E}
    (esLoc : SlotES Pt ℓ) (esM esL : MultiES Pt ℓ) (weM weL : Option ℕ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hepoch : LocEpochInv esLoc.g) (hpl₀ : postLeak tL g₀ = false) (hpl₁ : postLeak tL esLoc.g = true)
    (htL : ∀ cur, esLoc.g.tL = some cur → g₀.tL = some cur ∨ ∃ lk ∈ esLoc.g.leaks, cur = lk) :
    LeAdd (runLocForged C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc none)
      (runSideForged C Dh encPt encT idOf ℓ q qep tL par false oa esM weM tblM)
      (runSideForged C Dh encPt encT idOf ℓ q qep tL par true oa esL weL tblL) := by
  unfold LeAdd runLocForged
  rw [forgedSlot_fixed_eq_localGen_of_halted_or_postLeak (dhScheme Dh) (rootPRNG C.F encPt)
    (fsF C ℓ encT idOf) (sIdxForged q tL) ks 1 qep (mSessMain q qep tL) tL par oa esLoc none (Or.inr hpl₁),
    evalDist_locForged_eq_zero_of_dead
      (hooksLocalBucketAuthForgedHdr (dhScheme Dh) (rootPRNG C.F encPt) (fsF C ℓ encT idOf) 1 qep tL)
      (fun _ _ _ _ => rfl) qep (fsF C ℓ encT idOf).maxSkip tL par oa
      { g := esLoc.g, h := esLoc.h.loc, abort := esLoc.abort } none
      (locDeadForged_of_postLeak (es := { g := esLoc.g, h := esLoc.h.loc, abort := esLoc.abort })
        (g₀ := g₀) hepoch hpl₀ hpl₁ htL)]
  exact zero_le

end ExitsAndLookups

theorem lookup_off_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}
    {hLoc : LocHSt Pt} {hM : MultiHSt Pt} {tblM tblL : ℕ → SessHSt Pt ℓ}
    {t0 : ℕ} (hoff : isTargetEp qep tL par t0 = false) (ik : Pt)
    (htbl : HookTableInv Pt q qep rem tL par ks hLoc hM)
    (kLoc : Fig8K × LocHSt Pt → ProbComp Bool)
    (kSide : Bool → (Fig8K × MultiHSt Pt) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) → ProbComp Bool)
    (hk : ∀ kVal hLoc' hM',
      hM'.book = hM.book → hLoc'.loc.cache = hLoc.loc.cache → hM'.cache = hM.cache →
      HookTableInv Pt q qep rem tL par ks hLoc' hM' →
      LeAdd (kLoc (kVal, hLoc'))
        (kSide false ((kVal, hM'), (fun _ => false, tblM)))
        (kSide true ((kVal, hM'), (fun _ => false, tblL)))) :
    let pubImpl := pubImplF C ℓ encT idOf
    LeAdd
      (simulateQ (keySlotFixedImpl ks)
        ((lookupLocalForgedSlotF (sIdxForged q tL) (mSessMain q qep tL) false t0 ik).run hLoc) >>= kLoc)
      ((simulateQ (pubImpl false)
        ((lookupMultiBucketF (SS := Fig8SS) (RS := Fig8RS) (M := Pl ℓ) t0 ik).run hM)).run
        (fun _ => false, tblM) >>= kSide false)
      ((simulateQ (pubImpl true)
        ((lookupMultiBucketF (SS := Fig8SS) (RS := Fig8RS) (M := Pl ℓ) t0 ik).run hM)).run
        (fun _ => false, tblL) >>= kSide true) := by
  intro pubImpl
  have ⟨hft, hses0⟩ := htbl.ftbl_off t0 hoff
  unfold lookupLocalForgedSlotF lookupLocalSlotF lookupMultiBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [hft]
  cases (hLoc.loc.fTable t0).lookup ik with
  | some kVal =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
    exact hk kVal hLoc hM rfl rfl rfl htbl
  | none =>
    simp only [StateT.run_bind, simulateQ_bind, sampleOrSlot_false_run,
      run_sampleT_inl_gen (pubImpl false) (pubFsMultiImpl_inl_run _),
      run_sampleT_inl_gen (pubImpl true) (pubFsMultiImpl_inl_run _),
      Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure, simulateQ_pure,
      bind_assoc, pure_bind]
    refine leAdd_bind ($ᵗ Fig8K : ProbComp Fig8K) fun kVal _ => hk kVal _ _ rfl rfl rfl
      { htbl with
        ftbl_off := fun t1 h1 => by
          by_cases heq : t1 = t0
          · subst heq; simp [hses0]
          · simp [Function.update_of_ne heq, htbl.ftbl_off t1 h1]
        ftbl_dom := fun t1 ik1 h1 => by
          have hne : t1 ≠ t0 := fun heq => by rw [heq, hoff] at h1; cases h1
          simpa [Function.update_of_ne hne] using htbl.ftbl_dom t1 ik1 h1
        ftbl_val := fun t1 idx1 hidx1 h1 => by
          have hne : t1 ≠ t0 := fun heq => by rw [heq, hoff] at h1; cases h1
          simpa [Function.update_of_ne hne] using htbl.ftbl_val t1 idx1 hidx1 h1 }

@[expose] def hmTargetM {Pt : Type} [DecidableEq Pt] (ℓ L : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : Pt) :
    _root_.CryptoGames.SM.Engine.HM (FSMultiSpec Fig8SS Fig8RS Pt (Pl ℓ) Fig8E) (MultiHSt Pt) (Fig8K × ℕ) := do
  let kD ← lookupMultiBucketF t0 ik
  let s1 ← get
  let (sIdx, s2) := regSessMultiBucket L false tL t0 ik s1
  set s2; return (kD, sIdx)

theorem lookup_target_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {q qep rem' : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}
    {hLoc : LocHSt Pt} {hM : MultiHSt Pt} {tblM tblL : ℕ → SessHSt Pt ℓ}
    {t0 : ℕ} (htar : isTargetEp qep tL par t0 = true) (ik : Pt)
    (htbl : HookTableInv Pt q qep (rem' + 1) tL par ks hLoc hM)
    (kLoc : Fig8K × LocHSt Pt → ProbComp Bool)
    (kSide : Bool → ((Fig8K × ℕ) × MultiHSt Pt) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) → ProbComp Bool)
    (hk : ∀ idx kD hLoc' hM',
      idx < (hLoc'.sessions t0).length → idx < q →
      hM'.book = hM.book → hLoc'.loc.cache = hLoc.loc.cache → hM'.cache = hM.cache →
      HookTableInv Pt q qep rem' tL par ks hLoc' hM' →
      LeAdd (kLoc (ks (sIdxForged q tL t0 idx), hLoc'))
        (kSide false (((kD, sIdxForged q tL t0 idx), hM'), (fun _ => false, tblM)))
        (kSide true (((kD, sIdxForged q tL t0 idx), hM'), (fun _ => false, tblL)))) :
    let pubImpl := pubImplF C ℓ encT idOf
    LeAdd
      (simulateQ (keySlotFixedImpl ks)
        ((lookupLocalForgedSlotF (sIdxForged q tL) (mSessMain q qep tL) true t0 ik).run hLoc) >>= kLoc)
      ((simulateQ (pubImpl false) ((hmTargetM ℓ (q + 1) tL t0 ik).run hM)).run
        (fun _ => false, tblM) >>= kSide false)
      ((simulateQ (pubImpl true) ((hmTargetM ℓ (q + 1) tL t0 ik).run hM)).run
        (fun _ => false, tblL) >>= kSide true) := by
  intro pubImpl
  rcases isTargetEp_imp htar with ⟨_, _, hqep, hv, _, _, hhe, _, _, _⟩
  have ⟨hdomL, hdomM⟩ := htbl.ftbl_dom t0 ik htar
  have hses_eq := htbl.sess_eq t0; have hses_rem := htbl.sess_rem t0
  unfold lookupLocalForgedSlotF lookupLocalSlotF hmTargetM lookupMultiBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hlkL : (hLoc.loc.fTable t0).lookup ik with
  | some kVal =>
    have hmem : ik ∈ hLoc.sessions t0 := hdomL.mp (by simp [hlkL])
    rcases Option.isSome_iff_exists.mp (hdomM.mpr hmem) with ⟨kD, hlkM⟩
    let idx := (hLoc.sessions t0).idxOf ik
    have hidx_len : idx < (hLoc.sessions t0).length := List.idxOf_lt_length_of_mem hmem
    have hkVal : kVal = ks (sIdxForged q tL t0 idx) := by
      have hv0 := htbl.ftbl_val t0 idx hidx_len htar
      rw [List.getElem_idxOf hidx_len, hlkL] at hv0; exact Option.some.inj hv0
    have hsIdxM : regSessMultiBucket (q + 1) false tL t0 ik hM = (sIdxForged q tL t0 idx, hM) := by
      unfold regSessMultiBucket sIdxForged; simp [hmem, hses_eq, idx]
    simp only [hlkM, List.contains_iff_mem.mpr hmem, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, StateT.run_pure, StateT.run_set, hsIdxM, simulateQ_pure, pure_bind]
    rw [hkVal]
    exact hk idx kD hLoc hM hidx_len (by omega) rfl rfl rfl (hookTableInv_mono_rem (Nat.le_succ rem') htbl)
  | none =>
    have hnmem : ik ∉ hLoc.sessions t0 := fun hm => by have := hdomL.mpr hm; simp [hlkL] at this
    have hlkM : (hM.fTable t0).lookup ik = none := by
      cases hm : (hM.fTable t0).lookup ik with
      | none => rfl | some _ => exfalso; exact hnmem (hdomM.mp (by simp [hm]))
    let idx := (hLoc.sessions t0).length; have hidx_q : idx < q := by omega
    let sIdx := sIdxForged q tL t0 idx
    have hsIdx_lt := sIdxForged_lt_mSessMain q qep tL par (by simpa using hqep) hv hidx_q
    have hnot_used : hLoc.usedSlot sIdx = false := by
      cases hu : hLoc.usedSlot sIdx with
      | false => rfl
      | true =>
        exfalso; rcases (htbl.used_iff sIdx).mp hu with ⟨t1, idx1, htar1, hidx1, heq⟩
        have hrem1 := htbl.sess_rem t1
        have ⟨ht_eq, _⟩ := sIdxForged_inj hhe (isTargetEp_imp htar1).2.2.2.2.2.2.1 hidx_q (by omega) heq
        subst ht_eq; omega
    have hslot_run := sampleOrSlot_true_run (st := hLoc) ks hsIdx_lt hnot_used
    dsimp only [sIdx, idx] at hslot_run
    have hreg : ∀ kD, regSessMultiBucket (q + 1) false tL t0 ik
        { hM with fTable := Function.update hM.fTable t0 ((ik, kD) :: hM.fTable t0) } =
        (sIdx, { hM with
          fTable := Function.update hM.fTable t0 ((ik, kD) :: hM.fTable t0)
          sessions := Function.update hM.sessions t0 (hLoc.sessions t0 ++ [ik]) }) := fun _ => by
      unfold regSessMultiBucket; simp [hnmem, hses_eq, sIdx, sIdxForged, idx]
    simp only [hlkM, StateT.run_bind, simulateQ_bind, hslot_run,
      run_sampleT_inl_gen (pubImpl false) (pubFsMultiImpl_inl_run _),
      run_sampleT_inl_gen (pubImpl true) (pubFsMultiImpl_inl_run _),
      ↓reduceIte, StateT.run_modify, StateT.run_set, StateT.run_pure,
      simulateQ_pure, bind_assoc, pure_bind, hreg]
    refine leAdd_bind_dummy_loc ($ᵗ Fig8K : ProbComp Fig8K) fun kD _ =>
      hk idx kD _ _ (by simp [idx]) hidx_q rfl rfl rfl
        { not_lfWin := htbl.not_lfWin
          sess_eq := fun t1 => by
            by_cases heq : t1 = t0 <;> [ (subst heq; simp); simp [Function.update_of_ne heq, htbl.sess_eq t1] ]
          sess_nodup := fun t1 => by
            by_cases heq : t1 = t0
            · subst heq; simp only [Function.update_self]
              exact List.nodup_append.mpr ⟨htbl.sess_nodup t1, List.nodup_singleton ik,
                fun x hx y hy => by simp at hy; subst hy; rintro rfl; exact hnmem hx⟩
            · simp [Function.update_of_ne heq, htbl.sess_nodup t1]
          sess_rem := fun t1 => by
            by_cases heq : t1 = t0
            · subst heq; simp; omega
            · have := htbl.sess_rem t1; simp [Function.update_of_ne heq]; omega
          ftbl_off := fun t1 h1 => by
            have hne : t1 ≠ t0 := fun heq => by rw [heq, htar] at h1; cases h1
            simpa [Function.update_of_ne hne] using htbl.ftbl_off t1 h1
          ftbl_dom := fun t1 ik1 h1 => by
            by_cases heq : t1 = t0
            · subst heq; simp only [Function.update_self, List.lookup_cons, List.mem_append, List.mem_singleton]
              by_cases hik : ik1 = ik
              · subst hik; simp
              · simp [beq_eq_false_iff_ne.mpr hik, hik, (htbl.ftbl_dom t1 ik1 htar).1, (htbl.ftbl_dom t1 ik1 htar).2]
            · simpa [Function.update_of_ne heq] using htbl.ftbl_dom t1 ik1 h1
          ftbl_val := fun t1 idx1 hidx1 h1 => by
            by_cases heq : t1 = t0
            · subst heq; simp only [Function.update_self] at hidx1 ⊢
              have hidx1' : idx1 < (hLoc.sessions t1).length + 1 := by simpa using hidx1
              by_cases hi : idx1 = idx
              · subst hi; simp [idx, List.getElem_append_right (le_refl _)]
              · have hlt : idx1 < (hLoc.sessions t1).length := by omega
                have hne_ik : (hLoc.sessions t1)[idx1]'hlt ≠ ik := fun he => hnmem (he ▸ List.getElem_mem hlt)
                rw [List.getElem_append_left hlt]
                simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne_ik, htbl.ftbl_val t1 idx1 hlt htar]
            · simp only [Function.update_of_ne heq] at hidx1 ⊢; exact htbl.ftbl_val t1 idx1 hidx1 h1
          used_iff := fun s1 => by
            by_cases hs : s1 = sIdx
            · subst hs; simp only [sIdx, idx, Function.update_self, true_iff]
              exact ⟨t0, idx, htar, by simp [idx], rfl⟩
            · simp only [sIdx, idx] at hs ⊢; simp only [Function.update_of_ne hs, htbl.used_iff s1]
              refine ⟨fun ⟨t1, idx1, h1, hi1, hs1⟩ => ⟨t1, idx1, h1, ?_, hs1⟩,
                fun ⟨t1, idx1, h1, hi1, hs1⟩ => ⟨t1, idx1, h1, ?_, hs1⟩⟩
              · by_cases ht : t1 = t0 <;> [ (subst ht; simp [Nat.lt_succ_of_lt hi1]); simpa [Function.update_of_ne ht] using hi1 ]
              · by_cases ht : t1 = t0
                · subst ht; simp only [Function.update_self, List.length_append, List.length_singleton] at hi1
                  have hne_i : idx1 ≠ idx := fun he => hs (by subst he; exact hs1)
                  omega
                · simpa [Function.update_of_ne ht] using hi1
          cache_off := htbl.cache_off
          cache_on := fun t1 h1 => by
            rcases htbl.cache_on t1 h1 with ⟨hc1, hc2⟩ | ⟨Tc, σc, kD0, idx0, hi0, hc1, hc2⟩
            · exact Or.inl ⟨hc1, hc2⟩
            · refine Or.inr ⟨Tc, σc, kD0, idx0, ?_, hc1, hc2⟩
              by_cases ht : t1 = t0 <;> [ (subst ht; simp [Nat.lt_succ_of_lt hi0]); simpa [Function.update_of_ne ht] using hi0 ] }

theorem mkParties_forgedPhase1Inv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (γA γB : Fig8Γ Pt) (σ0 : Fig8Sig) (k0 : Fig8K) (hLoc : LocHSt Pt) (hM : MultiHSt Pt)
    (hbook : hM.book = fun _ => none) (htbl : HookTableInv Pt q qep q tL par ks hLoc hM) :
    let locFs := fsF C ℓ encT idOf
    let pLoc := mkParties γA γB σ0 (locFs.initSender k0) (locFs.initReceiver k0)
    let pM := mkParties γA γB σ0 (Sum.inl (locFs.initSender k0) : Fig8SS ⊕ ℕ)
      (Sum.inl (locFs.initReceiver k0) : Fig8RS ⊕ ℕ)
    let gLoc : Ctx (Fig8Γ Pt) Pt Fig8Sig Fig8SS Fig8RS (Pl ℓ) Fig8E :=
      { st := (fun P => match P with | .A => pLoc.1 | .B => pLoc.2), b := false }
    let gM : Ctx (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) (Pl ℓ) Fig8E :=
      { st := (fun P => match P with | .A => pM.1 | .B => pM.2), b := false }
    ForgedPhase1Inv ℓ Pt C encT idOf q qep q tL par ks
      (fun sIdx => locFs.initSender (ks sIdx)) (fun sIdx => locFs.initReceiver (ks sIdx))
      { g := gLoc, h := hLoc, abort := false } { g := gM, h := hM, abort := false }
      (fun i => hInit (bs i) (.seed (ks i))) (fun i => hInit (bs i) (.seed (ks i))) := by
  intro locFs pLoc pM gLoc gM
  refine
    { not_abort := ⟨rfl, rfl⟩, not_win := rfl, not_pl := by cases tL <;> rfl, ctx_eq := rfl
      loc_epoch := ⟨fun P => by cases P <;> simp [gLoc, pLoc, mkParties], fun _ hr => by simp [gLoc] at hr⟩
      comp_unhealed := compUnhealed_init _ false, leaks_tL := fun _ h => nomatch h
      vp_align := fun P => by
        cases P <;> refine
          { id_loc := by simp [gLoc, pLoc, mkParties], id_m := by simp [gM, pM, mkParties]
            γ_eq := by simp [gLoc, gM, pLoc, pM, mkParties], root_eq := by simp [gLoc, gM, pLoc, pM, mkParties]
            cka_eq := by simp [gLoc, gM, pLoc, pM, mkParties], tcur_eq := by simp [gLoc, gM, pLoc, pM, mkParties]
            tcur_rem := by simp [gLoc, pLoc, mkParties]
            vR_gt := fun t ht => by
              have hne : t ≠ 0 := by simp [gLoc, pLoc, mkParties] at ht; omega
              simp [gLoc, gM, pLoc, pM, mkParties, hne]
            vS_align := by
              simp only [gLoc, gM, pLoc, pM, mkParties]
              first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
            vR_align := fun t => by
              by_cases ht0 : t = 0
              · subst ht0; simp only [gLoc, gM, pLoc, pM, mkParties]
                first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
              · simp [gLoc, gM, pLoc, pM, mkParties, ht0, VRAlign] }
      htbl := htbl, ss_fresh := fun _ _ _ _ _ => rfl, rs_fresh := fun _ _ _ _ _ => rfl
      sess_inv := fun sIdx => by rw [hbook]; exact activeSessInv_init C ℓ encT idOf true (ks sIdx) (bs sIdx) }

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow
