/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10
import ProofLib.Solvers
import VCVio.OracleComp.EvalDist.Measure

/-!
# Shared Hop-2a Split Engine (`unsplit ≤ Main + ForgedHdr` at `t = healEpoch tL`)

Provides the `HSt`-parametric and oracle-spec-parametric Hop-2a split engine (`UnsplitInvGen`,
`PostTHLeak`, `Split2aHooksSpec`, `vRecv`/`deliverE`/`injectE`/`transmitRaw` split lemmas,
`Split2aEngineSpec`, and `split2a_le_main_add_forged`), reused by both `BucketPRNGAuthHop2aSplit`
and `DeliverForgePaperBucketPRNG`.
-/

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aSplit

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM
  (Config GameState Pos Record RecvResult
   authLosingConditionsAvoided healedBy lastLeakGuessAdmissible ltOpt spec)
open _root_.CryptoGames.SM.Engine
  (VP Ctx HM EState EM Hooks commitE abortE liftH vSend vRecv deliverE injectE)
open _root_.CryptoGames.SM.Construction
  (Header PartyState healEpoch realParty SchemeAdversary)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (postLeak bucketAuthCfg PRNGBucketAuthState resolveCorrRoot
   hooksPRNGBucketAuthHybrid PRNGBucketAuthEState isHonestHdrPRNGBucket
   hooksPRNGBucketAuthMain hooksPRNGBucketAuthForgedHdr implPRNGBucketAuthGen
   runPRNGAuthBucketHybridGen runPRNGAuthBucketHybrid
   redPRNGAuthBucketHybridMain redPRNGAuthBucketHybridForgedHdr)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
  (twoLayer_dead_eq_false evalDist_bind_le_add_of_support
   healEpoch_none_eq healEpoch_some_eq startSendPBucket_body
   startSendPBucket_some_eq startSendPBucket_none_eq
   unsplitRedPRNGAuthBucketHybrid initES_PBucket
   initPRNGBucket_run_none_zero initPRNGBucket_run_some)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon
  (BucketStOps authStOps lookupFGen rootHybridGen rootHybridGen_auth)

local macro "run_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte] $(loc)?)
local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]"
    loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)
local macro "supp_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff] $(loc)?)
local macro "supp_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]"
    loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff, $xs,*] $(loc)?)

section SharedSplit2a

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open _root_.CryptoGames.SM.Construction.AuthL10
  (pImpl healedBy_leak_false comp_inv_record comp_inv_accept comp_inv_afterCorr
   trivial_false_of_safeInj party_eq_or_eq_other sendsIn_other inTransit_some_props
   sendsIn_of_succ_false sendsIn_pred_false
   epMgmtNew epMgmt_eq_epMgmtNew epMgmtNew_st epMgmtNew_epoch initSP initSP_zero)
open _root_.CryptoGames.SM.Construction.AuthL11 (run_liftH)

variable {KC Γ CCoins T I KR Sig K SS RS M E HSt : Type}

local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "VP'" => VP Γ T (Option Sig) SS RS
local notation "Ctx'" => Ctx Γ T (Option Sig) SS RS M E
local notation:max "EsPGen" hst:max => EState VP' M (Header T × E) hst
local notation:max "HkGen" hst:max => Hooks (PRFPRNG.spec Sig I K) hst Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS
local notation:max "HMGen" hst:max => HM (PRFPRNG.spec Sig I K) hst
local notation:max "EMGen" hst:max => EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E hst

/-! ### 1. Generic `UnsplitInvGen` & `PostTHLeak` -/

@[expose] def isHonestHdrCache [DecidableEq T]
    (cache : HSt → ℕ → Option (T × Option Sig × K)) (h : HSt) (hdr : Header T) : Bool :=
  match cache h hdr.1, hdr.2 with
  | some (Tc, _, _), some Tn => Tc == Tn
  | _, _ => false

structure UnsplitInvGen [DecidableEq T]
    (cache : HSt → ℕ → Option (T × Option Sig × K)) (Δcka qep : ℕ) (es : EsPGen HSt) : Prop where
  abort_false : es.abort = false
  win_false : es.g.win = false
  id_eq : ∀ P, (es.g.st P).id = P
  tcur_eq : ∀ P, (es.g.st P).tcur = es.g.epoch P
  root_some : ∀ P, ((es.g.st P).root).isSome = true
  cache_some : ∀ m Tc σc kc, cache es.h m = some (Tc, σc, kc) → σc.isSome = true
  epoch_le_qep : ∀ P, es.g.epoch P ≤ qep
  cache_gt : ∀ m, max (es.g.epoch .A) (es.g.epoch .B) < m → cache es.h m = none
  epoch_le : ∀ P, es.g.epoch P ≤ es.g.epoch P.other + 1
  epoch_sends : ∀ P, es.g.epoch P.other < es.g.epoch P → P.sendsIn (es.g.epoch P) = true
  sender_cur : ∀ P, 1 ≤ es.g.epoch P → P.sendsIn (es.g.epoch P) = true →
    isHonestHdrCache cache es.h (es.g.epoch P, (es.g.st P).curCkaMsg) = true
  trans_inv : ∀ r ∈ es.g.trans,
    r.ct.1.1 = r.pos.epoch ∧ r.pos.epoch ≤ es.g.epoch r.pos.sender ∧
    (1 ≤ r.pos.epoch → isHonestHdrCache cache es.h r.ct.1 = true)
  comp_inv : ∀ pos ∈ es.g.comp, healedBy es.g.tL (2 + Δcka) pos.epoch = false

theorem sendsIn_succ_not_2a (P : Party) (e : ℕ) : P.sendsIn (e + 1) = !P.sendsIn e := by
  cases h : P.sendsIn (e + 1)
  · simpa using sendsIn_of_succ_false h
  · simpa using sendsIn_pred_false h

section UnsplitInvLemmas

variable [DecidableEq T] {cache : HSt → ℕ → Option (T × Option Sig × K)} {Δcka qep : ℕ}

local notation "UInv" => UnsplitInvGen cache Δcka qep

theorem UnsplitInvGen.synced_of_sendsIn_succ {es : EsPGen HSt}
    (hI : UInv es) {P : Party}
    (hsend : P.sendsIn (es.g.epoch P + 1) = true) :
    es.g.epoch P.other = es.g.epoch P ∧ max (es.g.epoch .A) (es.g.epoch .B) = es.g.epoch P := by
  have heq : es.g.epoch P.other = es.g.epoch P := by
    by_cases hlt1 : es.g.epoch P.other < es.g.epoch P
    · have hs := hI.epoch_sends P hlt1; have hsucc := sendsIn_succ_not_2a P (es.g.epoch P)
      rw [hs] at hsucc; simp [hsend] at hsucc
    · by_cases hlt2 : es.g.epoch P < es.g.epoch P.other
      · have hle := hI.epoch_le P.other; rw [Party.other_other] at hle
        have hop : es.g.epoch P.other = es.g.epoch P + 1 := by bound_solve
        have hs := hI.epoch_sends P.other (by rw [Party.other_other]; exact hlt2)
        rw [hop, sendsIn_other, hsend] at hs; simp at hs
      · bound_solve
  exact ⟨heq, by cases P <;> simp [Party.other] at heq <;> bound_solve⟩

theorem UnsplitInvGen.record_same {es : EsPGen HSt}
    (hI : UInv es) {P : Party}
    (hsend0 : P.sendsIn (es.g.epoch P + 1) = false) (st' : VP')
    (m_msg : M) (e_ct : E) (hid' : st'.id = P) (htcur' : st'.tcur = es.g.epoch P)
    (hroot' : st'.root = (es.g.st P).root) (hcur' : st'.curCkaMsg = (es.g.st P).curCkaMsg) :
    let hdr : Header T := (es.g.epoch P, (es.g.st P).curCkaMsg)
    let recE : Record M (Header T × E) := ⟨⟨P, es.g.epoch P, es.g.idx P + 1⟩, m_msg, (hdr, e_ct)⟩
    UInv { es with g := es.g.record (2 + Δcka) P st' recE false } where
  abort_false := hI.abort_false
  win_false := hI.win_false
  id_eq Q := by by_cases hQ : Q = P <;> simp [GameState.record, hQ, hid', hI.id_eq Q]
  tcur_eq Q := by by_cases hQ : Q = P <;> simp [GameState.record, hQ, htcur', hI.tcur_eq Q]
  root_some Q := by by_cases hQ : Q = P <;> simp [GameState.record, hQ, hroot', hI.root_some P, hI.root_some Q]
  cache_some := hI.cache_some
  epoch_le_qep := hI.epoch_le_qep
  cache_gt := hI.cache_gt
  epoch_le := hI.epoch_le
  epoch_sends := hI.epoch_sends
  sender_cur Q h1 hs := by
    by_cases hQ : Q = P
    · subst Q; simpa [GameState.record, hcur'] using hI.sender_cur P h1 hs
    · simpa [GameState.record, hQ] using hI.sender_cur Q h1 hs
  trans_inv r hr := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, le_rfl, fun h1 => hI.sender_cur P h1 (sendsIn_of_succ_false hsend0)⟩
    · exact hI.trans_inv r hr
  comp_inv := comp_inv_record es.g (2 + Δcka) P st' _ false rfl hI.comp_inv

theorem UnsplitInvGen.record_new {es : EsPGen HSt}
    (hI : UInv es) {P : Party}
    (hsend : P.sendsIn (es.g.epoch P + 1) = true) (hqep : es.g.epoch P + 1 ≤ qep)
    {s₁ : Ctx'} (hs1_st : s₁.st = es.g.st) (hs1_win : s₁.win = es.g.win)
    (hs1_ep : s₁.epoch = Function.update es.g.epoch P (es.g.epoch P + 1))
    (hs1_trans : s₁.trans = es.g.trans)
    (hs1_comp : ∀ pos ∈ s₁.comp, healedBy s₁.tL (2 + Δcka) pos.epoch = false)
    (γ' : Γ) (Tm : T) (σ' : Option Sig) (kVal : K) (vS' : Option SS)
    (m_msg : M) (e_ct : E) (h' : HSt) (hσ' : σ'.isSome = true)
    (hcache' : cache h' = Function.update (cache es.h) (es.g.epoch P + 1) (some (Tm, σ', kVal))) :
    let m := es.g.epoch P + 1
    let st' : VP' := { es.g.st P with tcur := m, γ := γ', curCkaMsg := some Tm, root := σ', vS := vS' }
    let recE : Record M (Header T × E) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m_msg, ((m, some Tm), e_ct)⟩
    UInv { es with g := s₁.record (2 + Δcka) P st' recE false, h := h' } := by
  obtain ⟨hepO, hmax⟩ := hI.synced_of_sendsIn_succ hsend
  have hs1P : s₁.epoch P = es.g.epoch P + 1 := by simp [hs1_ep]
  have hs1O : s₁.epoch P.other = es.g.epoch P := by simp [hs1_ep, Party.other_ne P, hepO]
  have hmax1 : max (s₁.epoch .A) (s₁.epoch .B) = es.g.epoch P + 1 := by
    cases P <;> simp [Party.other] at hs1P hs1O <;> bound_solve
  refine ⟨hI.abort_false, by simp [GameState.record, hs1_win, hI.win_false],
    fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, hQ, hs1_st, hI.id_eq P, hI.id_eq Q],
    fun Q => by rcases party_eq_or_eq_other Q P with hQ | hQ <;>
      (subst Q; simp [GameState.record, Party.other_ne P, hs1_st, hs1P, hs1O, ← hepO, hI.tcur_eq P.other]),
    fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, hQ, hs1_st, hσ', hI.root_some Q],
    fun k Tc σc kc hk => by
      rw [hcache'] at hk; by_cases hkP : k = es.g.epoch P + 1
      · subst k; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hk; exact hk.2.1 ▸ hσ'
      · exact hI.cache_some k Tc σc kc (by rwa [Function.update_of_ne hkP] at hk),
    fun Q => by
      rcases party_eq_or_eq_other Q P with hQ | hQ
      · subst Q; simp [GameState.record, hs1P, hqep]
      · subst Q; simp [GameState.record, hs1O, ← hepO, hI.epoch_le_qep P.other],
    fun k hk => by simp only [GameState.record, hmax1] at hk; rw [hcache', Function.update_of_ne (by bound_solve)]
                   exact hI.cache_gt k (by bound_solve),
    fun Q => by rcases party_eq_or_eq_other Q P with rfl | rfl <;>
      simp [GameState.record, Party.other_other, hs1P, hs1O] <;> bound_solve,
    fun Q hlt => by
      simp only [GameState.record] at hlt ⊢
      rcases party_eq_or_eq_other Q P with rfl | rfl
      · rwa [hs1P]
      · rw [Party.other_other, hs1P, hs1O] at hlt; bound_solve,
    fun Q h1 hs => by
      simp only [GameState.record] at h1 hs ⊢
      rcases party_eq_or_eq_other Q P with rfl | rfl
      · simp [hs1P, isHonestHdrCache, hcache']
      · rw [hs1O, ← hepO] at h1 hs ⊢
        simpa [Party.other_ne P, hs1_st, isHonestHdrCache, hcache',
          Function.update_of_ne (show es.g.epoch P.other ≠ es.g.epoch P + 1 by bound_solve)]
          using hI.sender_cur P.other h1 hs,
    fun r hr => by
      simp only [GameState.record, hs1_trans, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨hs1P.symm, le_rfl, fun _ => by simp [isHonestHdrCache, hcache']⟩
      · obtain ⟨ht1, hle_r, hhon_r⟩ := hI.trans_inv r hr
        have hle_max : es.g.epoch r.pos.sender ≤ es.g.epoch P := by rw [← hmax]; cases r.pos.sender <;> simp
        have hle_s1 : es.g.epoch r.pos.sender ≤ s₁.epoch r.pos.sender := by
          rw [hs1_ep]; by_cases hS : r.pos.sender = P <;> simp [hS]
        exact ⟨ht1, le_trans hle_r hle_s1, fun h1 => by
          simpa [isHonestHdrCache, hcache', Function.update_of_ne (show r.ct.1.1 ≠ es.g.epoch P + 1 by bound_solve)]
            using hhon_r h1⟩,
    comp_inv_record s₁ (2 + Δcka) P _ _ false rfl hs1_comp⟩

theorem UnsplitInvGen.accept_old [DecidableEq M] [DecidableEq E] {es : EsPGen HSt}
    (hI : UInv es) {P : Party} {pos : Pos}
    (hle : pos.epoch ≤ es.g.epoch P) (st' : VP') (hid' : st'.id = P) (htcur' : st'.tcur = es.g.epoch P)
    (hroot' : st'.root = (es.g.st P).root) (hcur' : st'.curCkaMsg = (es.g.st P).curCkaMsg) :
    UInv { es with g := es.g.accept P st' pos } := by
  have hep_eq : (es.g.accept P st' pos).epoch = es.g.epoch := by
    funext Q; by_cases hQ : Q = P <;> simp [GameState.accept, GameState.delete, hQ, Nat.max_eq_left hle]
  exact ⟨hI.abort_false, hI.win_false,
    fun Q => by by_cases hQ : Q = P <;> simp [GameState.accept, GameState.delete, hQ, hid', hI.id_eq Q],
    fun Q => by rw [hep_eq]; by_cases hQ : Q = P <;> simp [GameState.accept, GameState.delete, hQ, htcur', hI.tcur_eq Q],
    fun Q => by by_cases hQ : Q = P <;> simp [GameState.accept, GameState.delete, hQ, hroot', hI.root_some P, hI.root_some Q],
    hI.cache_some, fun Q => hep_eq ▸ hI.epoch_le_qep Q, fun m hm => hI.cache_gt m (hep_eq ▸ hm),
    fun Q => hep_eq ▸ hI.epoch_le Q, fun Q hlt => hep_eq ▸ hI.epoch_sends Q (hep_eq ▸ hlt),
    fun Q h1 hs => by
      rw [hep_eq] at h1 hs ⊢
      by_cases hQ : Q = P
      · subst Q; simpa [GameState.accept, GameState.delete, hcur'] using hI.sender_cur P h1 hs
      · simpa [GameState.accept, GameState.delete, hQ] using hI.sender_cur Q h1 hs,
    fun r hr => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; rw [hep_eq]; exact hI.trans_inv r hr.1,
    comp_inv_accept es.g (2 + Δcka) P st' pos hI.comp_inv⟩

theorem UnsplitInvGen.accept_new [DecidableEq M] [DecidableEq E] {es : EsPGen HSt}
    (hI : UInv es) {P : Party} {pos : Pos}
    (heq_m : pos.epoch = es.g.epoch P + 1) (hle_other : pos.epoch ≤ es.g.epoch P.other)
    (hsendP : P.sendsIn pos.epoch = false) (st' : VP') (hid' : st'.id = P)
    (htcur' : st'.tcur = pos.epoch) (hroot' : st'.root.isSome = true) :
    UInv { es with g := es.g.accept P st' pos } := by
  have hepO : es.g.epoch P.other = es.g.epoch P + 1 := by
    have := hI.epoch_le P.other; rw [Party.other_other] at this; bound_solve
  have hacc_ep : ∀ Q, (es.g.accept P st' pos).epoch Q = es.g.epoch P + 1 := fun Q => by
    rcases party_eq_or_eq_other Q P with hQ | hQ <;>
      (subst Q; simp [GameState.accept, GameState.delete, Party.other_ne P, heq_m, hepO])
  have hmax_before : max (es.g.epoch .A) (es.g.epoch .B) = es.g.epoch P + 1 := by
    cases P <;> simp [Party.other] at hepO <;> bound_solve
  exact ⟨hI.abort_false, hI.win_false,
    fun Q => by by_cases hQ : Q = P <;> simp [GameState.accept, GameState.delete, hQ, hid', hI.id_eq Q],
    fun Q => by rw [hacc_ep Q]; rcases party_eq_or_eq_other Q P with hQ | hQ <;>
      (subst Q; simp [GameState.accept, GameState.delete, Party.other_ne P, htcur', heq_m, hI.tcur_eq P.other, hepO]),
    fun Q => by by_cases hQ : Q = P <;> simp [GameState.accept, GameState.delete, hQ, hroot', hI.root_some Q],
    hI.cache_some, fun Q => by rw [hacc_ep Q, ← hepO]; exact hI.epoch_le_qep P.other,
    fun m hm => by rw [hacc_ep .A, hacc_ep .B, max_self] at hm; exact hI.cache_gt m (by bound_solve),
    fun Q => by rw [hacc_ep Q, hacc_ep Q.other]; bound_solve,
    fun Q hlt => by rw [hacc_ep Q, hacc_ep Q.other] at hlt; bound_solve,
    fun Q h1 hs => by
      rw [hacc_ep Q] at h1 hs ⊢
      rcases party_eq_or_eq_other Q P with rfl | rfl
      · rw [← heq_m, hsendP] at hs; simp at hs
      · rw [← hepO] at h1 hs ⊢
        simpa [GameState.accept, GameState.delete, Party.other_ne P] using hI.sender_cur P.other h1 hs,
    fun r hr => by
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hr
      obtain ⟨ht1, hle_r, hhon_r⟩ := hI.trans_inv r hr.1
      have hle_acc : es.g.epoch r.pos.sender ≤ (es.g.accept P st' pos).epoch r.pos.sender := by
        rw [hacc_ep r.pos.sender, ← hmax_before]; cases r.pos.sender <;> simp
      exact ⟨ht1, le_trans hle_r hle_acc, hhon_r⟩,
    comp_inv_accept es.g (2 + Δcka) P st' pos hI.comp_inv⟩

theorem UnsplitInvGen.of_init {st : Party → VP'} {h : HSt}
    (hid : ∀ P, (st P).id = P) (htcur : ∀ P, (st P).tcur = 0)
    (hroot : ∀ P, (st P).root.isSome = true) (hcache : ∀ m, cache h m = none) :
    UInv ({ g := ({ st := st, b := false } : Ctx'), h := h } : EsPGen HSt) where
  abort_false := rfl; win_false := rfl; id_eq := hid; tcur_eq := htcur; root_some := hroot
  cache_some m _ _ _ hk := by dsimp only at hk; rw [hcache m] at hk; cases hk
  epoch_le_qep _ := Nat.zero_le _; cache_gt m _ := hcache m; epoch_le _ := Nat.zero_le _
  epoch_sends _ h := by dsimp only at h; simp at h
  sender_cur _ h := by dsimp only at h; simp at h
  trans_inv _ h := by dsimp only at h; cases h
  comp_inv _ h := by dsimp only at h; cases h

theorem UnsplitInvGen.afterCorr {es : EsPGen HSt}
    (hI : UInv es) (P : Party) (h' : HSt) (hcache' : cache h' = cache es.h) :
    UInv { es with g := es.g.afterCorr P, h := h' } where
  abort_false := hI.abort_false; win_false := hI.win_false; id_eq := hI.id_eq
  tcur_eq := hI.tcur_eq; root_some := hI.root_some
  cache_some m Tc σc kc hk := hI.cache_some m Tc σc kc (hcache' ▸ hk)
  epoch_le_qep := hI.epoch_le_qep; cache_gt m hm := hcache' ▸ hI.cache_gt m hm
  epoch_le := hI.epoch_le; epoch_sends := hI.epoch_sends
  sender_cur Q h1 hs := by simpa [isHonestHdrCache, GameState.afterCorr, GameState.leak, hcache'] using hI.sender_cur Q h1 hs
  trans_inv r hr := let ⟨h1, h2, h3⟩ := hI.trans_inv r hr
    ⟨h1, h2, fun hge => by simpa [isHonestHdrCache, hcache'] using h3 hge⟩
  comp_inv := comp_inv_afterCorr es.g (2 + Δcka) (by bound_solve) P (fun r hr => (hI.trans_inv r hr).2.1) hI.comp_inv

end UnsplitInvLemmas

@[expose] def PostTHLeak {St Msg C : Type} (tL : Option ℕ) (g : GameState St Msg C) : Prop :=
  ∃ l ∈ g.leaks, ltOpt tL l = true ∧ ∃ cur, g.tL = some cur ∧ l ≤ cur

theorem PostTHLeak.leak {St Msg C : Type} {tL : Option ℕ} {g : GameState St Msg C}
    (hPL : PostTHLeak tL g) (m : ℕ) : PostTHLeak tL (g.leak m) := by
  rcases hPL with ⟨l, hl_mem, hlt, cur, htL, hle⟩
  exact ⟨l, List.mem_cons_of_mem _ hl_mem, hlt, max cur m,
    by simp [GameState.leak, htL, CryptoGames.SM.maxOpt], le_trans hle (le_max_left _ _)⟩

theorem PostTHLeak.of_eq {St Msg C : Type} {tL : Option ℕ} {g g' : GameState St Msg C}
    (hPL : PostTHLeak tL g) (htL : g'.tL = g.tL) (hleaks : g'.leaks = g.leaks) :
    PostTHLeak tL g' := by
  rcases hPL with ⟨l, hl, hlt, cur, ht, hle⟩
  exact ⟨l, hleaks ▸ hl, hlt, cur, htL.trans ht, hle⟩

theorem PostTHLeak.afterCorr_of_ge_tH {St Msg C : Type} {tL : Option ℕ}
    {g : GameState St Msg C} (P : Party) (hge : healEpoch tL ≤ max (g.epoch .A) (g.epoch .B)) :
    PostTHLeak tL (g.afterCorr P) := by
  let L := CryptoGames.SM.maxOpt g.tL (max (g.epoch .A) (g.epoch .B))
  have heMax_le : max (g.epoch .A) (g.epoch .B) ≤ L := by
    dsimp only [L]; cases g.tL <;> simp [CryptoGames.SM.maxOpt]
  have hlt : ltOpt tL L = true := by
    cases tL with
    | none => rfl
    | some l => simp only [healEpoch] at hge; simp only [ltOpt, decide_eq_true_eq]; bound_solve
  exact ⟨L, by simp [GameState.afterCorr, GameState.leak, L], hlt, L,
    by simp [GameState.afterCorr, GameState.leak, L], le_rfl⟩

theorem authOK_false_of_postTHLeak {St Msg C : Type} {Δcka : ℕ} {tL : Option ℕ}
    {g g' : GameState St Msg C} (P : Party) (hPL : PostTHLeak tL g)
    (hsafe : g.safeInj (2 + Δcka) = true) (hleaks : g'.leaks = g.leaks) :
    authLosingConditionsAvoided (2 + Δcka) tL (g.epoch P + 1) g' = false := by
  rcases hPL with ⟨l, hl_mem, hlt, cur, htL, hle⟩
  simp only [GameState.safeInj, htL, healedBy, decide_eq_true_eq] at hsafe
  have hmin : min (g.epoch .A) (g.epoch .B) ≤ g.epoch P := by cases P <;> simp
  have hall : g'.leaks.all (fun x => !(ltOpt tL x && decide (x < g.epoch P + 1))) = false :=
    List.all_eq_false.mpr ⟨l, hleaks ▸ hl_mem, by simp [hlt, show l < g.epoch P + 1 by bound_solve]⟩
  simp only [authLosingConditionsAvoided, hall, Bool.and_false, Bool.false_and]

theorem commitE_trivial_run {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (hcom : ∀ s P old new, hk.commit s P old new = pure (some new))
    (s : Ctx') (P : Party) (old new : VP') (pos : Pos) (es : EsPGen HS) :
    (commitE hk s P old new pos).run es = pure (some (s.accept P new pos), es) := by
  have hAcc_st : { (s.accept P new pos) with st := Function.update (s.accept P new pos).st P new } =
      s.accept P new pos := by simp [GameState.accept]
  have hes_eq : { es with h := es.h } = es := by cases es; rfl
  run_simp [commitE, run_liftH, hcom, hAcc_st, hes_eq]

theorem healEpoch_lt_of_admissible_ne (Δ : ℕ) (tL : Option ℕ) (t0 : ℕ)
    (hΔ : 2 ≤ Δ) (ht0 : 1 ≤ t0) (hadm : lastLeakGuessAdmissible Δ tL t0 = true)
    (hne : (tL.isSome && decide (t0 = healEpoch tL)) = false) : healEpoch tL < t0 := by
  cases tL with
  | none => simp only [healEpoch]; bound_solve
  | some l =>
    have hne' : t0 ≠ l + 2 := fun heq => by subst heq; simp [healEpoch] at hne
    simp [lastLeakGuessAdmissible, healedBy, healEpoch] at hadm ⊢; bound_solve

/-! ### 2. Generic Hook Split Lemmas (`vRecv`, `deliverE`, `injectE`, `transmitRaw`) -/

structure Split2aHooksSpec [DecidableEq T] [DecidableEq I] [SampleableType I] [SampleableType K]
    (cache : HSt → ℕ → Option (T × Option Sig × K))
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ)
    (inB : ℕ → Bool) (hkH hkM : HkGen HSt) where
  hkH_fsSend : ∀ ctx P t0 ss h m r, hkH.fsSend ctx P t0 ss h m r = pure (some (fs.send ss h m))
  hkH_fsRecv : ∀ ctx P t0 rs h e r, hkH.fsRecv ctx P t0 rs h e r = pure (some (fs.receive rs h e))
  hkM_fsRecv : ∀ ctx P t0 rs h e r, hkM.fsRecv ctx P t0 rs h e r = pure (some (fs.receive rs h e))
  hkH_commit : ∀ s P old new, hkH.commit s P old new = pure (some new)
  hkM_commit : ∀ s P old new, hkM.commit s P old new = pure (some new)
  startRecv_honest : ∀ ctx P t0 γ0 σv0 Tn σ kVal h0, cache h0 t0 = some (Tn, some σ, kVal) →
    (hkH.startRecv ctx P t0 γ0 σv0 Tn).run h0 = pure (some (some ((cka.receive γ0 Tn).1, some σ, fs.initReceiver kVal)), h0) ∧
    (hkM.startRecv ctx P t0 γ0 σv0 Tn).run h0 = pure (some (some ((cka.receive γ0 Tn).1, some σ, fs.initReceiver kVal)), h0)
  startRecv_miss_out : ∀ ctx P t0 γ0 σv0 Tn h0, (∀ σc k, cache h0 t0 ≠ some (Tn, σc, k)) → inB t0 = false →
    (hkH.startRecv ctx P t0 γ0 σv0 Tn).run h0 = pure (some none, h0) ∧
    (hkM.startRecv ctx P t0 γ0 σv0 Tn).run h0 = pure (some none, h0)
  startRecv_miss_tH : ∀ ctx P t0 γ0 σv0 Tn h0,
    (∀ σc k, cache h0 t0 ≠ some (Tn, σc, k)) → t0 ≤ qep + 1 → inB t0 = true →
    (tL.isSome && decide (t0 = healEpoch tL)) = true → (hkH.startRecv ctx P t0 γ0 σv0 Tn).run h0 = pure (none, h0)
  startRecv_miss_gt : ∀ ctx P t0 γ0 σ Tn h0,
    (∀ σc k, cache h0 t0 ≠ some (Tn, σc, k)) → 1 ≤ t0 → t0 ≤ qep + 1 → inB t0 = true →
    (tL.isSome && decide (t0 = healEpoch tL)) = false →
    let kk := cka.receive γ0 Tn; let p := prng.up σ kk.2
    (hkH.startRecv ctx P t0 γ0 (some σ) Tn).run h0 = pure (some (some (kk.1, some p.1, fs.initReceiver p.2)), h0) ∧
    (hkM.startRecv ctx P t0 γ0 (some σ) Tn).run h0 = pure (some none, h0)
  startSend_support : ∀ ctx P m γ σv r0 h0 sp out,
    out ∈ support ((simulateQ (pImpl prng) ((hkH.startSend ctx P m γ σv r0).run h0)).run sp) →
    out.1.1 = none ∨ ∃ coins σ' kVal,
      out.1.1 = some ((cka.send γ coins).1, (cka.send γ coins).2.1, σ', fs.initSender kVal) ∧
      σ'.isSome = true ∧ cache out.1.2 = Function.update (cache h0) m (some ((cka.send γ coins).2.1, σ', kVal))

section GenericSplitSteps

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType I] [SampleableType K]
  {cache : HSt → ℕ → Option (T × Option Sig × K)}
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ}
  {inB : ℕ → Bool}
  {hkH hkM : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS}

local notation "UInv" => UnsplitInvGen cache Δcka qep
local notation "SHSpec" => Split2aHooksSpec cache cka prng fs Δcka qep tL inB hkH hkM

private theorem unsplitInv_of_accept_vRecv
    {es : EsPGen HSt} (hI : UInv es) {P : Party} {pos : Pos} {st' : VP'}
    (hsend0 : P.sendsIn pos.epoch = false) (hle1 : pos.epoch ≤ es.g.epoch P + 1)
    (hid' : st'.id = P) (htcur' : st'.tcur = max (es.g.epoch P) pos.epoch) (hcur' : st'.curCkaMsg = (es.g.st P).curCkaMsg)
    (hroot_new : pos.epoch = es.g.epoch P + 1 → st'.root.isSome = true)
    (hroot_old : pos.epoch ≠ es.g.epoch P + 1 → st'.root = (es.g.st P).root)
    (hnew_le : pos.epoch = es.g.epoch P + 1 → pos.epoch ≤ es.g.epoch P.other) :
    UInv { es with g := es.g.accept P st' pos } := by
  by_cases hnew : pos.epoch = es.g.epoch P + 1
  · exact hI.accept_new hnew (hnew_le hnew) hsend0 st' hid' (by bound_solve) (hroot_new hnew)
  · exact hI.accept_old (by bound_solve) st' hid' (by bound_solve) (hroot_old hnew) hcur'

theorem vRecv_main_hybrid_of_not_newForged_gen
    (hSpec : SHSpec)
    (ctx : Ctx') (P : Party) (s : VP') (c : Header T × E)
    (rec : Option (Record M (Header T × E))) (h0 : HSt)
    (hc_some : ∀ m Tc σc kc, cache h0 m = some (Tc, σc, kc) → σc.isSome = true)
    (hnf : (decide (c.1.1 = s.tcur + 1) && !isHonestHdrCache cache h0 c.1) = false) :
    ((vRecv hkH ctx P s c rec).run h0 = pure (some none, h0) ∧
     (vRecv hkM ctx P s c rec).run h0 = pure (some none, h0)) ∨
    (∃ st' i' m',
      ((vRecv hkH ctx P s c rec).run h0 = pure (some (some (st', c.1.1, i', m')), h0) ∧
       (vRecv hkM ctx P s c rec).run h0 = pure (some (some (st', c.1.1, i', m')), h0)) ∧
      s.id.sendsIn c.1.1 = false ∧ c.1.1 ≤ s.tcur + 1 ∧ st'.id = s.id ∧
      st'.tcur = max s.tcur c.1.1 ∧ st'.curCkaMsg = s.curCkaMsg ∧
      (c.1.1 = s.tcur + 1 → st'.root.isSome = true) ∧ (c.1.1 ≠ s.tcur + 1 → st'.root = s.root)) := by
  rcases c with ⟨⟨ep, TnOpt⟩, e_ct⟩; unfold vRecv
  by_cases hbad : s.id.sendsIn ep = true ∨ s.tcur + 1 < ep
  · rcases hbad with h | h <;> exact Or.inl ⟨by run_simp [h, Bool.true_or, Bool.or_true, decide_eq_true],
      by run_simp [h, Bool.true_or, Bool.or_true, decide_eq_true]⟩
  · push Not at hbad; rcases hbad with ⟨hsend, hle⟩
    have hgf : (s.id.sendsIn ep || decide (s.tcur + 1 < ep)) = false := by
      simp [Bool.eq_false_iff.mpr hsend, decide_eq_false (Nat.not_lt.mpr hle)]
    have hsendF := Bool.eq_false_iff.mpr hsend
    by_cases hnew : ep = s.tcur + 1
    · subst ep
      have hhon : isHonestHdrCache cache h0 (s.tcur + 1, TnOpt) = true := by simpa using hnf
      rcases TnOpt with _ | Tn
      · simp [isHonestHdrCache] at hhon
      · rcases hcache : cache h0 (s.tcur + 1) with _ | ⟨Tc, _ | σ, kVal⟩
        · simp [isHonestHdrCache, hcache] at hhon
        · have := hc_some _ Tc none kVal hcache; simp at this
        · have hTc : Tc = Tn := by simpa [isHonestHdrCache, hcache] using hhon
          subst Tc
          obtain ⟨hsH, hsM⟩ := hSpec.startRecv_honest ctx P (s.tcur + 1) s.γ s.root Tn σ kVal h0 hcache
          rcases hfs : fs.receive (fs.initReceiver kVal) (s.tcur + 1, some Tn) e_ct with _ | ⟨v', i', m'⟩
          · exact Or.inl (by constructor <;>
              run_simp [hgf, hsH, hsM, Function.update_self, hSpec.hkH_fsRecv, hSpec.hkM_fsRecv, hfs])
          · let s₁ : VP' :=
              { s with
                tcur := s.tcur + 1, γ := (cka.receive s.γ Tn).1, root := some σ,
                vR := Function.update s.vR (s.tcur + 1) (some (fs.initReceiver kVal)) }
            refine Or.inr ⟨{ s₁ with vR := Function.update s₁.vR (s.tcur + 1) (some v') }, i', m', ⟨?_, ?_⟩,
              hsendF, le_rfl, rfl, by dsimp [s₁]; bound_solve, rfl, fun _ => rfl, fun hne => absurd rfl hne⟩ <;>
              run_simp [hgf, hsH, hsM, Function.update_self, hSpec.hkH_fsRecv, hSpec.hkM_fsRecv, hfs, s₁]
    · rcases hvR : s.vR ep with _ | v
      · exact Or.inl (by constructor <;> run_simp [hgf, hnew, hvR])
      · rcases hfs : fs.receive v (ep, TnOpt) e_ct with _ | ⟨v', i', m'⟩
        · exact Or.inl (by constructor <;> run_simp [hgf, hnew, hvR, hSpec.hkH_fsRecv, hSpec.hkM_fsRecv, hfs])
        · refine Or.inr ⟨{ s with vR := Function.update s.vR ep (some v') }, i', m', ⟨?_, ?_⟩,
            hsendF, hle, rfl, by dsimp; bound_solve, rfl, fun heq => absurd heq hnew, fun _ => rfl⟩ <;>
            run_simp [hgf, hnew, hvR, hSpec.hkH_fsRecv, hSpec.hkM_fsRecv, hfs]

theorem vRecv_newForged_cases_gen
    (hSpec : SHSpec)
    (ctx : Ctx') (P : Party) (s : VP') (c : Header T × E) (h0 : HSt)
    (hroot : s.root.isSome = true) (hqep : s.tcur ≤ qep)
    (hnf : (decide (c.1.1 = s.tcur + 1) && !isHonestHdrCache cache h0 c.1) = true) :
    ((vRecv hkH ctx P s c none).run h0 = pure (some none, h0) ∧
     (vRecv hkM ctx P s c none).run h0 = pure (some none, h0)) ∨
    ((vRecv hkH ctx P s c none).run h0 = pure (none, h0)) ∨
    (∃ st' i' m',
      (vRecv hkH ctx P s c none).run h0 = pure (some (some (st', c.1.1, i', m')), h0) ∧
      (vRecv hkM ctx P s c none).run h0 = pure (some none, h0) ∧
      inB c.1.1 = true ∧ c.1.1 = s.tcur + 1) := by
  rcases c with ⟨⟨ep, TnOpt⟩, e_ct⟩
  have hnew : ep = s.tcur + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hnf).1; subst ep
  have hhon_f : isHonestHdrCache cache h0 (s.tcur + 1, TnOpt) = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnf; exact hnf.2
  rcases hroot_eq : s.root with _ | σ
  · simp [hroot_eq] at hroot
  · unfold vRecv
    by_cases hsend : s.id.sendsIn (s.tcur + 1) = true
    · left; constructor <;> run_simp [hsend, Bool.true_or]
    · have hgf : (s.id.sendsIn (s.tcur + 1) || decide (s.tcur + 1 < s.tcur + 1)) = false := by simp [hsend]
      rcases TnOpt with _ | Tn
      · left; constructor <;> run_simp [hgf]
      · have hmiss : ∀ σc k, cache h0 (s.tcur + 1) ≠ some (Tn, σc, k) := fun σc k hc => by simp [isHonestHdrCache, hc] at hhon_f
        by_cases hinB : inB (s.tcur + 1) = true
        · by_cases htH : (tL.isSome && decide (s.tcur + 1 = healEpoch tL)) = true
          · right; left; run_simp [hgf, hSpec.startRecv_miss_tH ctx P (s.tcur + 1) s.γ s.root Tn h0 hmiss (by bound_solve) hinB htH]
          · obtain ⟨hsH, hsM⟩ := hSpec.startRecv_miss_gt ctx P (s.tcur + 1) s.γ σ Tn h0 hmiss (by bound_solve) (by bound_solve) hinB (Bool.eq_false_iff.mpr htH)
            rw [← hroot_eq] at hsH hsM; let kk := cka.receive s.γ Tn; let p := prng.up σ kk.2
            rcases hfs : fs.receive (fs.initReceiver p.2) (s.tcur + 1, some Tn) e_ct with _ | ⟨v', i', m'⟩
            · left; constructor <;> run_simp [hgf, hsH, hsM, Function.update_self, hSpec.hkH_fsRecv, hfs, kk, p]
            · right; right
              let s₁ : VP' :=
                { s with
                  tcur := s.tcur + 1, γ := kk.1, root := some p.1,
                  vR := Function.update s.vR (s.tcur + 1) (some (fs.initReceiver p.2)) }
              refine ⟨{ s₁ with vR := Function.update s₁.vR (s.tcur + 1) (some v') }, i', m', ?_, ?_, hinB, rfl⟩ <;>
                run_simp [hgf, hsH, hsM, Function.update_self, hSpec.hkH_fsRecv, hfs, s₁, kk, p]
        · obtain ⟨hsH, hsM⟩ := hSpec.startRecv_miss_out ctx P (s.tcur + 1) s.γ s.root Tn h0 hmiss (Bool.eq_false_iff.mpr hinB)
          left; constructor <;> run_simp [hgf, hsH, hsM]

theorem deliverE_eq_and_unsplitInv_gen
    (hSpec : SHSpec)
    (cfg : Config M) (hcfg_win : cfg.deliverWin = false) (P : Party) (c : Header T × E)
    {es : EsPGen HSt} (hI : UInv es) :
    ∃ out es',
      ((deliverE hkH fs.maxSkip cfg) (P, c)).run es = pure (out, es') ∧
      ((deliverE hkM fs.maxSkip cfg) (P, c)).run es = pure (out, es') ∧
      UInv es' ∧ es'.g.tL = es.g.tL ∧ es'.g.leaks = es.g.leaks := by
  have hab0 := hI.abort_false; have hwin0 := hI.win_false
  have hidP := hI.id_eq P; have htcurP := hI.tcur_eq P
  have hes_acc : ∀ g1, ({ g := g1, h := es.h, abort := false } : EsPGen HSt) = { es with g := g1 } :=
    fun _ => by cases es; dsimp only at hab0; subst hab0; rfl
  have hes_h0 : ({ g := es.g, h := es.h, abort := false } : EsPGen HSt) = es := hes_acc es.g
  rcases hr : es.g.inTransit P.other c with _ | r
  · refine ⟨none, es, ?_, ?_, hI, rfl, rfl⟩ <;> run_simp [deliverE, hab0, hwin0, Bool.or_self, hr]
  · obtain ⟨hmem, hsender, hct⟩ := inTransit_some_props hr
    obtain ⟨ht1, hle_other, hhon_r⟩ := hI.trans_inv r hmem
    rw [hct] at ht1 hhon_r; rw [hsender] at hle_other
    have hnf : (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrCache cache es.h c.1) = false := by
      by_cases h1 : c.1.1 = (es.g.st P).tcur + 1 <;> [simp [h1, hhon_r (by bound_solve)]; simp [h1]]
    rcases vRecv_main_hybrid_of_not_newForged_gen hSpec es.g P (es.g.st P) c (some r)
        es.h hI.cache_some hnf with ⟨hvH, hvM⟩ |
        ⟨st', i', m', ⟨hvH, hvM⟩, hsend0, hle1, hid', htcur', hcur', hroot_new, hroot_old⟩
    · refine ⟨some .rejected, es, ?_, ?_, hI, rfl, rfl⟩ <;>
        run_simp [deliverE, run_liftH, hcfg_win, hab0, hwin0, Bool.or_self, Bool.false_and, hr, hvH, hvM, hes_h0]
    · have hcomH := commitE_trivial_run hkH hSpec.hkH_commit es.g P (es.g.st P) st' r.pos es
      have hcomM := commitE_trivial_run hkM hSpec.hkM_commit es.g P (es.g.st P) st' r.pos es
      refine ⟨some (.accepted c.1.1 i' (if es.g.chall.contains r.pos then none else some m')),
        { es with g := es.g.accept P st' r.pos },
        by run_simp [deliverE, run_liftH, hcfg_win, hab0, hwin0, Bool.or_self, Bool.false_and, hr, hvH, hes_h0, hcomH, hes_acc],
        by run_simp [deliverE, run_liftH, hcfg_win, hab0, hwin0, Bool.or_self, Bool.false_and, hr, hvM, hes_h0, hcomM, hes_acc],
        ?_, rfl, rfl⟩
      rw [hidP] at hid' hsend0; rw [htcurP] at hle1 htcur' hroot_new hroot_old
      exact unsplitInv_of_accept_vRecv hI (ht1 ▸ hsend0) (ht1 ▸ hle1) hid' (ht1 ▸ htcur') hcur'
        (fun h => hroot_new (ht1.trans h)) (fun h => hroot_old (fun he => h (ht1.symm.trans he))) (fun _ => hle_other)

@[expose] def postVRecvCont (hk : HkGen HSt) (Δcka : ℕ) (cfg : Config M) (P : Party)
    (badEp : ℕ → Prop) [DecidablePred badEp] (es : EsPGen HSt) (vp' : VP') (t' i' : ℕ) (m' : M) :
    EMGen HSt (Option (RecvResult M)) :=
  if badEp t' then pure (some .rejected)
  else if es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then
    (commitE hk es.g P (es.g.st P) vp' ⟨P.other, t', i'⟩ >>= fun
      | none => pure none
      | some s₁ => do modify fun es => { es with g := s₁ }; pure (some (.accepted t' i' (some m'))))
  else if cfg.injectFull t' then
    (do modify fun es => { es with g := { es.g with win := true } }; pure (some .rejected))
  else pure (some .rejected)

theorem vRecv_post_not_newForged_gen
    (hSpec : SHSpec)
    (cfg : Config M) (P : Party) (c : Header T × E)
    (badEp : ℕ → Prop) [DecidablePred badEp] {es : EsPGen HSt}
    (hI : UInv es)
    (hnf : (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrCache cache es.h c.1) = false)
    {mH mM : EMGen HSt (Option (RecvResult M))}
    {kH kM : Option (Option (VP' × ℕ × ℕ × M)) → EMGen HSt (Option (RecvResult M))}
    (hrunH : mH.run es = (liftH (vRecv hkH es.g P (es.g.st P) c none) >>= kH).run es)
    (hrunM : mM.run es = (liftH (vRecv hkM es.g P (es.g.st P) c none) >>= kM).run es)
    (hrejH : kH (some none) = pure (some .rejected)) (hrejM : kM (some none) = pure (some .rejected))
    (hsome : ∀ vp' t' i' m',
      kH (some (some (vp', t', i', m'))) = postVRecvCont hkH Δcka cfg P badEp es vp' t' i' m' ∧
      kM (some (some (vp', t', i', m'))) = postVRecvCont hkM Δcka cfg P badEp es vp' t' i' m')
    (hacc_new : ∀ i', ¬ badEp c.1.1 → es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true →
      c.1.1 = es.g.epoch P + 1 → c.1.1 ≤ es.g.epoch P.other) :
    ∃ out es', mH.run es = pure (out, es') ∧ mM.run es = pure (out, es') ∧
      (es'.g.win = false → UInv es' ∧ es'.g.tL = es.g.tL ∧ es'.g.leaks = es.g.leaks) := by
  have hidP := hI.id_eq P; have htcurP := hI.tcur_eq P; have hes_h : { es with h := es.h } = es := by cases es; rfl
  rcases vRecv_main_hybrid_of_not_newForged_gen hSpec es.g P (es.g.st P) c none
      es.h hI.cache_some hnf with ⟨hvH, hvM⟩ |
      ⟨st', i', m', ⟨hvH, hvM⟩, hsend0, hle1, hid', htcur', hcur', hroot_new, hroot_old⟩
  · refine ⟨some .rejected, es, ?_, ?_, fun _ => ⟨hI, rfl, rfl⟩⟩ <;>
      run_simp [hrunH, hrunM, run_liftH, hvH, hvM, hrejH, hrejM, hes_h]
  · obtain ⟨hsH, hsM⟩ := hsome st' c.1.1 i' m'
    by_cases hbad : badEp c.1.1
    · refine ⟨some .rejected, es, ?_, ?_, fun _ => ⟨hI, rfl, rfl⟩⟩ <;>
        run_simp [hrunH, hrunM, run_liftH, hvH, hvM, hsH, hsM, postVRecvCont, hbad, hes_h]
    · let pos : Pos := ⟨P.other, c.1.1, i'⟩
      by_cases htriv : es.g.trivial (2 + Δcka) pos = true
      · have hcomH := commitE_trivial_run hkH hSpec.hkH_commit es.g P (es.g.st P) st' pos es
        have hcomM := commitE_trivial_run hkM hSpec.hkM_commit es.g P (es.g.st P) st' pos es
        refine ⟨some (.accepted c.1.1 i' (some m')), { es with g := es.g.accept P st' pos },
          by run_simp [hrunH, run_liftH, hvH, hsH, postVRecvCont, hbad, pos, htriv, hcomH, hes_h],
          by run_simp [hrunM, run_liftH, hvM, hsM, postVRecvCont, hbad, pos, htriv, hcomM, hes_h], fun _ => ⟨?_, rfl, rfl⟩⟩
        rw [hidP] at hid' hsend0; rw [htcurP] at hle1 htcur' hroot_new hroot_old
        exact unsplitInv_of_accept_vRecv hI hsend0 hle1 hid' htcur' hcur' hroot_new hroot_old (hacc_new i' hbad htriv)
      · simp only [Bool.not_eq_true] at htriv
        by_cases hinj : cfg.injectFull c.1.1 = true
        · refine ⟨some .rejected, { es with g := { es.g with win := true } }, ?_, ?_, fun hw => by simp at hw⟩ <;>
            run_simp [hrunH, hrunM, run_liftH, hvH, hvM, hsH, hsM, postVRecvCont, hbad, pos, htriv, hinj, hes_h]
        · simp only [Bool.not_eq_true] at hinj
          refine ⟨some .rejected, es, ?_, ?_, fun _ => ⟨hI, rfl, rfl⟩⟩ <;>
            run_simp [hrunH, hrunM, run_liftH, hvH, hvM, hsH, hsM, postVRecvCont, hbad, pos, htriv, hinj, hes_h]

theorem injectE_eq_of_isNewForged_false_gen
    (hSpec : SHSpec)
    (cfg : Config M) (P : Party) (c : Header T × E) {es : EsPGen HSt}
    (hI : UInv es)
    (hnf : (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrCache cache es.h c.1) = false) :
    ∃ out es',
      ((injectE hkH (2 + Δcka) qep cfg) (P, c)).run es = pure (out, es') ∧
      ((injectE hkM (2 + Δcka) qep cfg) (P, c)).run es = pure (out, es') ∧
      (es'.g.win = false → UInv es' ∧ es'.g.tL = es.g.tL ∧ es'.g.leaks = es.g.leaks) := by
  by_cases hguard :
      (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj (2 + Δcka))) = true
  · refine ⟨none, es, ?_, ?_, fun _ => ⟨hI, rfl, rfl⟩⟩ <;> run_simp [injectE, hguard]
  · simp only [Bool.not_eq_true] at hguard
    have hsafe0 : es.g.safeInj (2 + Δcka) = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard; exact hguard.2
    have hrun (hk : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS) :
        ((injectE hk (2 + Δcka) qep cfg) (P, c)).run es =
        (liftH (vRecv hk es.g P (es.g.st P) c none) >>= fun
          | none => do abortE; pure none
          | some none => pure (some .rejected)
          | some (some (vp', t', i', m')) => postVRecvCont hk Δcka cfg P (fun t' => qep + 1 < t') es vp' t' i' m').run es := by
      unfold injectE; rw [StateT.run_bind, StateT.run_get, pure_bind]
      simp only [hguard, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      congr 1; funext ⟨o, es1⟩; rcases o with _ | (_ | ⟨vp', t', i', m'⟩)
      · rfl
      · rfl
      · dsimp [postVRecvCont]; split_ifs <;>
          first | rfl | (rw [StateT.run_bind, StateT.run_bind]; congr 1; funext ⟨x, _⟩; cases x <;> rfl)
    exact vRecv_post_not_newForged_gen hSpec cfg P c (fun t' => qep + 1 < t') hI hnf
      (hrun hkH) (hrun hkM) rfl rfl (fun _ _ _ _ => ⟨rfl, rfl⟩)
      fun i' _ htriv hnew => by
        rw [hnew, trivial_false_of_safeInj es.g (2 + Δcka) P i' hsafe0 hI.comp_inv] at htriv; cases htriv

theorem injectE_isNewForged_true_gen
    (hSpec : SHSpec)
    (cfg : Config M) (hcfg_inj : ∀ e, inB e = true → cfg.injectFull e = true)
    (P : Party) (c : Header T × E) {es : EsPGen HSt}
    (hI : UInv es)
    (hnf : (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrCache cache es.h c.1) = true) :
    (∃ out, ((injectE hkH (2 + Δcka) qep cfg) (P, c)).run es = pure (out, es) ∧
      ((injectE hkM (2 + Δcka) qep cfg) (P, c)).run es = pure (out, es)) ∨
    (((injectE hkH (2 + Δcka) qep cfg) (P, c)).run es = pure (none, { es with abort := true })) ∨
    (es.g.safeInj (2 + Δcka) = true ∧ c.1.1 = es.g.epoch P + 1 ∧
      isHonestHdrCache cache es.h c.1 = false ∧
      ((injectE hkH (2 + Δcka) qep cfg) (P, c)).run es =
        pure (some .rejected, { es with g := { es.g with win := true } })) := by
  have htcurP := hI.tcur_eq P; have hes_h : { es with h := es.h } = es := by cases es; rfl
  by_cases hguard :
      (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj (2 + Δcka))) = true
  · exact Or.inl ⟨none, by run_simp [injectE, hguard], by run_simp [injectE, hguard]⟩
  · simp only [Bool.not_eq_true] at hguard
    have hsafe0 : es.g.safeInj (2 + Δcka) = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard; exact hguard.2
    rcases vRecv_newForged_cases_gen hSpec es.g P (es.g.st P) c es.h (hI.root_some P)
        (by rw [htcurP]; exact hI.epoch_le_qep P) hnf with
        ⟨hvH, hvM⟩ | hvAbort | ⟨st', i', m', hvH, _, hinB, hnew⟩
    · exact Or.inl ⟨some .rejected, by run_simp [injectE, run_liftH, hguard, hvH, hes_h],
        by run_simp [injectE, run_liftH, hguard, hvM, hes_h]⟩
    · exact Or.inr (Or.inl (by run_simp [injectE, run_liftH, abortE, hguard, hvAbort, hes_h]))
    · have hnew_ep : c.1.1 = es.g.epoch P + 1 := by rw [← htcurP]; exact hnew
      have hhon_f : isHonestHdrCache cache es.h c.1 = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnf; exact hnf.2
      have hqep_ok : ¬ (qep + 1 < c.1.1) := by have := hI.epoch_le_qep P; bound_solve
      have htriv : es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = false := by
        rw [hnew_ep]; exact trivial_false_of_safeInj es.g (2 + Δcka) P i' hsafe0 hI.comp_inv
      exact Or.inr (Or.inr ⟨hsafe0, hnew_ep, hhon_f,
        by run_simp [injectE, run_liftH, hguard, hvH, hes_h, hqep_ok, htriv, hcfg_inj _ hinB]⟩)

@[expose] def transmitRawSplit (hk : HkGen HSt) (Δ qep : ℕ) (arg : Party × M × Option CCoins) :
    EMGen HSt (Option (Header T × E)) := do
  let es ← get
  if es.abort || es.g.win then return none
  match es.g.epMgmt Δ qep arg.1 arg.2.2.isSome with
  | none => return none
  | some s₁ =>
    match ← liftH (vSend hk s₁ arg.1 (s₁.st arg.1) arg.2.1 none arg.2.2) with
    | none => abortE; return none
    | some (st', c) =>
      modify fun es =>
        { es with g := s₁.record Δ arg.1 st' ⟨⟨arg.1, s₁.epoch arg.1, s₁.idx arg.1 + 1⟩, arg.2.1, c⟩ false }
      return some c

theorem transmitRaw_support_unsplitInv_gen
    (hSpec : SHSpec)
    (P : Party) (m_msg : M) (r0 : Option CCoins) {es : EsPGen HSt} {sp : PRNGGs}
    (hI : UInv es)
    {r : (Option (Header T × E) × EsPGen HSt) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng)
      ((transmitRawSplit hkH (2 + Δcka) qep (P, m_msg, r0)).run es)).run sp)) :
    r.1.2.abort = true ∨ (UInv r.1.2 ∧ (PostTHLeak tL es.g → PostTHLeak tL r.1.2.g)) := by
  have hab0 := hI.abort_false; have hwin0 := hI.win_false
  have hidP := hI.id_eq P; have htcurP := hI.tcur_eq P
  run_simp [transmitRawSplit, hab0, hwin0, Bool.or_self] at hr
  by_cases hsend : P.sendsIn (es.g.epoch P + 1) = true
  · by_cases hqep : qep < es.g.epoch P + 1
    · supp_simp [GameState.epMgmt, hsend, hqep] at hr; rcases hr with rfl; exact Or.inr ⟨hI, id⟩
    · have hqep_m : es.g.epoch P + 1 ≤ qep := by bound_solve
      have hep := epMgmt_eq_epMgmtNew es.g (2 + Δcka) qep P r0.isSome hsend hqep
      let s₁ := epMgmtNew es.g (2 + Δcka) P r0.isSome
      have hs1_epP : s₁.epoch P = es.g.epoch P + 1 := by simp [s₁, epMgmtNew_epoch]
      have hs1_comp : ∀ pos ∈ s₁.comp, healedBy s₁.tL (2 + Δcka) pos.epoch = false := fun pos hp => by
        dsimp only [s₁, epMgmtNew] at hp ⊢; split_ifs at hp ⊢
        · exact healedBy_leak_false _ _ _ _ (hI.comp_inv pos hp)
        · exact hI.comp_inv pos hp
      run_simp [hep, vSend, epMgmtNew_st, hidP, htcurP, hsend, run_liftH] at hr
      rw [mem_support_bind_iff] at hr; rcases hr with ⟨⟨⟨ans, h'⟩, sp'⟩, hans_mem, hr2⟩
      rcases hSpec.startSend_support s₁ P (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root
          r0 es.h sp _ hans_mem with hnone | ⟨coins, σ', kVal, hsome, hσ', hcache'⟩
      · dsimp only at hnone; subst hnone; supp_simp [abortE] at hr2; rcases hr2 with rfl; exact Or.inl rfl
      · dsimp only at hsome hcache'; subst hsome
        supp_simp [hSpec.hkH_fsSend] at hr2; rcases hr2 with rfl; right
        let cOut := cka.send (es.g.st P).γ coins
        let fe := fs.send (fs.initSender kVal) (es.g.epoch P + 1, some cOut.2.1) m_msg
        have hInv' := hI.record_new hsend hqep_m (epMgmtNew_st ..) (by dsimp [s₁, epMgmtNew]; split <;> rfl)
          (epMgmtNew_epoch ..) (by dsimp [s₁, epMgmtNew]; split <;> rfl) hs1_comp cOut.1 cOut.2.1 σ' kVal (some fe.1) m_msg fe.2 h' hσ' hcache'
        refine ⟨by dsimp only [cOut, fe] at hInv' ⊢; simpa [hs1_epP, hidP, hab0] using hInv',
          fun hPL => by dsimp only [GameState.record, s₁, epMgmtNew]; split <;> [exact hPL.leak _; exact hPL]⟩
  · simp only [Bool.not_eq_true] at hsend
    have hep : es.g.epMgmt (2 + Δcka) qep P r0.isSome = some es.g := by
      simp [GameState.epMgmt, hsend, show ¬ qep < es.g.epoch P by have := hI.epoch_le_qep P; bound_solve]
    rcases hvS : (es.g.st P).vS with _ | v
    · supp_simp [hep, vSend, hidP, htcurP, hsend, hvS, run_liftH] at hr; rcases hr with rfl
      exact Or.inr ⟨by simpa [htcurP, hab0] using hI.record_same hsend (es.g.st P) m_msg default hidP htcurP rfl rfl, id⟩
    · supp_simp [hep, vSend, hidP, htcurP, hsend, hvS, hSpec.hkH_fsSend, run_liftH] at hr; rcases hr with rfl
      let fe := fs.send v (es.g.epoch P, (es.g.st P).curCkaMsg) m_msg
      exact Or.inr ⟨by simpa [fe, hidP, htcurP, hab0] using hI.record_same hsend { es.g.st P with vS := some fe.1 } m_msg fe.2 hidP htcurP rfl rfl, id⟩

end GenericSplitSteps

/-! ### 3. Generic Oracle-Spec-Parametric Induction Engine (`unsplit ≤ Main + ForgedHdr`) -/

section GenericSplitInduction

variable {ι : Type} {SMQ : OracleSpec.{0, 0} ι}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
  [SampleableType KR] [SampleableType I] [SampleableType K]

local notation "Impl2a" =>
  QueryImpl (unifSpec + SMQ) (StateT (EsPGen HSt × Option ℕ) (PRFPRNG.AdversaryComp Sig I K))

@[expose] def Split2aStepSame (cache : HSt → ℕ → Option (T × Option Sig × K))
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ)
    (implH implM implF : Impl2a) (q : SMQ.Domain) (es : EsPGen HSt) (sp : PRNGGs) : Prop :=
  (implM (.inr q)).run (es, none) = (implH (.inr q)).run (es, none) ∧
  (implF (.inr q)).run (es, none) = (implH (.inr q)).run (es, none) ∧
  ∀ r ∈ support ((simulateQ (pImpl prng) ((implH (.inr q)).run (es, none))).run sp),
    r.1.2.1.abort = true ∨
      ∃ es', r.1.2 = (es', none) ∧ UnsplitInvGen cache Δcka qep es' ∧
        (PostTHLeak tL es.g → PostTHLeak tL es'.g)

@[expose] def Split2aStepDisj (cache : HSt → ℕ → Option (T × Option Sig × K))
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ)
    (implH implM implF : Impl2a) (q : SMQ.Domain) (es : EsPGen HSt) (sp : PRNGGs) : Prop :=
  Split2aStepSame cache prng Δcka qep tL implH implM implF q es sp ∨
  (∃ out es' ep, es'.g.win = true ∧
    (implH (.inr q)).run (es, none) = pure (out, (es', some ep)) ∧
    (implM (.inr q)).run (es, none) = pure (out, (es', some ep))) ∨
  (∃ out es', es'.abort = true ∧ (implH (.inr q)).run (es, none) = pure (out, (es', none))) ∨
  (∃ P out, es.g.safeInj (2 + Δcka) = true ∧
    (implH (.inr q)).run (es, none) = pure (out, ({ es with g := { es.g with win := true } }, some (es.g.epoch P + 1))) ∧
    (implF (.inr q)).run (es, none) = pure (out, ({ es with g := { es.g with win := true } }, some (es.g.epoch P + 1)))) ∨
  (∃ P out h', UnsplitInvGen cache Δcka qep { es with g := es.g.afterCorr P, h := h' } ∧
    (implH (.inr q)).run (es, none) = pure (out, ({ es with g := es.g.afterCorr P, h := h' }, none)) ∧
    (implM (.inr q)).run (es, none) = pure (out, ({ es with g := es.g.afterCorr P, h := h' }, none)) ∧
    (max (es.g.epoch .A) (es.g.epoch .B) < healEpoch tL → h' = es.h ∧
      (implF (.inr q)).run (es, none) = pure (out, ({ es with g := es.g.afterCorr P, h := es.h }, none))))

structure Split2aEngineSpec (cache : HSt → ℕ → Option (T × Option Sig × K))
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ)
    (implH implM implF : Impl2a) (postH postF : EsPGen HSt × Option ℕ → Bool) where
  frozenOut : ∀ q : SMQ.Domain, SMQ.Range q
  frozen_inl : ∀ (impl : Impl2a), (impl = implH ∨ impl = implM ∨ impl = implF) →
    ∀ n st sp, (simulateQ (pImpl prng) ((impl (.inl n)).run st)).run sp =
      (query (spec := unifSpec) n >>= fun u => pure ((u, st), sp))
  frozen_inr : ∀ (impl : Impl2a), (impl = implH ∨ impl = implM ∨ impl = implF) →
    ∀ q es winEp, (es.abort = true ∨ es.g.win = true) →
    (impl (.inr q)).run (es, winEp) = pure (frozenOut q, (es, winEp))
  postH_le_postF : ∀ st, postH st = true → postF st = true
  postH_none : ∀ es, postH (es, none) = false
  postH_abort : ∀ st, st.1.abort = true → postH st = false
  postH_false_of_authOK_false : ∀ es tWin,
    authLosingConditionsAvoided (2 + Δcka) tL tWin es.g = false → postH (es, some tWin) = false
  step_inr : ∀ (q : SMQ.Domain) (es : EsPGen HSt) (sp : PRNGGs),
    UnsplitInvGen cache Δcka qep es →
    Split2aStepDisj cache prng Δcka qep tL implH implM implF q es sp

@[expose] def runSplitPost (prng : PRFPRNG KR Sig I K) (impl : Impl2a)
    (post : EsPGen HSt × Option ℕ → Bool) {α : Type}
    (oa : OracleComp (unifSpec + SMQ) α) (st : EsPGen HSt × Option ℕ) (sp : PRNGGs) : ProbComp Bool :=
  (simulateQ (pImpl prng) ((simulateQ impl oa).run st)).run sp >>= fun r => pure (post r.1.2)

section Split2aProofs

variable {cache : HSt → ℕ → Option (T × Option Sig × K)} {prng : PRFPRNG KR Sig I K}
  {Δcka qep : ℕ} {tL : Option ℕ}

private theorem split2a_frozen_eq {implH implM implF postH postF}
    (hE : Split2aEngineSpec cache prng Δcka qep tL implH implM implF postH postF)
    {impl₁ impl₂} (h1 : impl₁ = implH ∨ impl₁ = implM ∨ impl₁ = implF)
    (h2 : impl₂ = implH ∨ impl₂ = implM ∨ impl₂ = implF)
    {α : Type} (oa : OracleComp (unifSpec + SMQ) α) (es : EsPGen HSt) (winEp : Option ℕ)
    (sp : PRNGGs) (hfr : es.abort = true ∨ es.g.win = true) :
    (simulateQ (pImpl prng) ((simulateQ impl₁ oa).run (es, winEp))).run sp =
      (simulateQ (pImpl prng) ((simulateQ impl₂ oa).run (es, winEp))).run sp := by
  induction oa using OracleComp.inductionOn generalizing sp with
  | pure _ => rfl
  | query_bind q cont ih =>
    run_simp [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    cases q with
    | inl n => rw [hE.frozen_inl impl₁ h1, hE.frozen_inl impl₂ h2]; run_simp; congr 1; funext u; exact ih u sp
    | inr q' => rw [hE.frozen_inr impl₁ h1 q' es winEp hfr, hE.frozen_inr impl₂ h2 q' es winEp hfr]; run_simp; exact ih _ sp

private theorem split2a_dead_zero {implH implM implF postH postF}
    (hE : Split2aEngineSpec cache prng Δcka qep tL implH implM implF postH postF)
    {α : Type} (oa : OracleComp (unifSpec + SMQ) α) (st : EsPGen HSt × Option ℕ) (sp : PRNGGs)
    (hfr : st.1.abort = true ∨ st.1.g.win = true) (hpost : postH st = false) :
    𝒟[(simulateQ (pImpl prng) ((simulateQ implH oa).run st)).run sp >>= fun r => pure (postH r.1.2)] {true} = 0 := by
  have heq := twoLayer_dead_eq_false (pImpl prng) implH
    (fun st' _ => (st'.1.abort = true ∨ st'.1.g.win = true) ∧ postH st' = false)
    (fun q ⟨es', winEp'⟩ sp' ⟨hfr', hpost'⟩ r hr => by
      cases q with
      | inl n => rw [hE.frozen_inl implH (Or.inl rfl)] at hr; supp_simp at hr; rcases hr with ⟨_, _, rfl⟩; exact ⟨hfr', hpost'⟩
      | inr q' => rw [hE.frozen_inr implH (Or.inl rfl) q' es' winEp' hfr'] at hr; supp_simp at hr; rcases hr with rfl; exact ⟨hfr', hpost'⟩)
    oa (fun _ st' _ => pure (postH st')) (fun _ st' _ ⟨_, hp⟩ => by rw [hp]) (esL := st) (gsL := sp) ⟨hfr, hpost⟩
  simp only [heq, evalDist_pure]; simp

private theorem split2a_le_main_of_post_tH_leak {implH implM implF postH postF}
    (hE : Split2aEngineSpec cache prng Δcka qep tL implH implM implF postH postF)
    {α : Type} (oa : OracleComp (unifSpec + SMQ) α) (es : EsPGen HSt) (sp : PRNGGs)
    (hI : UnsplitInvGen cache Δcka qep es) (hPL : PostTHLeak tL es.g) :
    𝒟[runSplitPost prng implH postH oa (es, none) sp] {true} ≤
      𝒟[runSplitPost prng implM postH oa (es, none) sp] {true} := by
  induction oa using OracleComp.inductionOn generalizing es sp with
  | pure _ => exact le_rfl
  | query_bind q cont ih =>
    dsimp only [runSplitPost]; run_simp [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    cases q with
    | inl n =>
      rw [hE.frozen_inl implH (Or.inl rfl), hE.frozen_inl implM (Or.inr (Or.inl rfl))]; run_simp
      exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun u _ => ih u es sp hI hPL
    | inr q' =>
      rcases hE.step_inr q' es sp hI with
        ⟨hM, _, hsupp⟩ | ⟨out, es', ep, hwin', hH, hM⟩ | ⟨out, es', hab', hH⟩ |
        ⟨P, out, hsafe0, hH, _⟩ | ⟨P, out, h', hI', hH, hM, _⟩
      · rw [hM]
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun r hr => ?_
        rcases hsupp r hr with hab | ⟨es', hes', hI', hPL_imp⟩
        · rw [split2a_dead_zero hE (cont r.1.1) r.1.2 r.2 (Or.inl hab) (hE.postH_abort _ hab)]; exact zero_le
        · rw [hes']; exact ih r.1.1 es' r.2 hI' (hPL_imp hPL)
      · run_simp [hH, hM]
        rw [split2a_frozen_eq hE (Or.inl rfl) (Or.inr (Or.inl rfl)) (cont out) es' (some ep) sp (Or.inr hwin')]
      · run_simp [hH]; rw [split2a_dead_zero hE (cont out) (es', none) sp (Or.inl hab') (hE.postH_none es')]; exact zero_le
      · run_simp [hH]
        have hpost_f := hE.postH_false_of_authOK_false { es with g := { es.g with win := true } }
          (es.g.epoch P + 1) (authOK_false_of_postTHLeak (g' := { es.g with win := true }) P hPL hsafe0 rfl)
        have hz := split2a_dead_zero hE (cont out) ({ es with g := { es.g with win := true } }, some (es.g.epoch P + 1)) sp (Or.inr rfl) hpost_f
        dsimp only at hz; rw [hz]; exact zero_le
      · run_simp [hH, hM]
        exact ih out { es with g := es.g.afterCorr P, h := h' } sp hI' (hPL.leak (max (es.g.epoch .A) (es.g.epoch .B)))

theorem split2a_le_main_add_forged {implH implM implF postH postF}
    (hE : Split2aEngineSpec cache prng Δcka qep tL implH implM implF postH postF)
    {α : Type} (oa : OracleComp (unifSpec + SMQ) α) (es : EsPGen HSt) (sp : PRNGGs)
    (hI : UnsplitInvGen cache Δcka qep es) :
    𝒟[runSplitPost prng implH postH oa (es, none) sp] {true} ≤
      𝒟[runSplitPost prng implM postH oa (es, none) sp] {true} +
        𝒟[runSplitPost prng implF postF oa (es, none) sp] {true} := by
  induction oa using OracleComp.inductionOn generalizing es sp with
  | pure _ => simp [runSplitPost, hE.postH_none]
  | query_bind q cont ih =>
    dsimp only [runSplitPost]; run_simp [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    cases q with
    | inl n =>
      rw [hE.frozen_inl implH (Or.inl rfl), hE.frozen_inl implM (Or.inr (Or.inl rfl)),
          hE.frozen_inl implF (Or.inr (Or.inr rfl))]; run_simp
      exact evalDist_bind_le_add_of_support _ _ _ _ fun u _ => ih u es sp hI
    | inr q' =>
      rcases hE.step_inr q' es sp hI with
        ⟨hM, hF, hsupp⟩ | ⟨out, es', ep, hwin', hH, hM⟩ | ⟨out, es', hab', hH⟩ |
        ⟨P, out, _, hH, hF⟩ | ⟨P, out, h', hI', hH, hM, hlt_imp⟩
      · rw [hM, hF]
        refine evalDist_bind_le_add_of_support _ _ _ _ fun r hr => ?_
        rcases hsupp r hr with hab | ⟨es', hes', hI', _⟩
        · rw [split2a_dead_zero hE (cont r.1.1) r.1.2 r.2 (Or.inl hab) (hE.postH_abort _ hab)]; exact zero_le
        · rw [hes']; exact ih r.1.1 es' r.2 hI'
      · run_simp [hH, hM]
        rw [split2a_frozen_eq hE (Or.inl rfl) (Or.inr (Or.inl rfl)) (cont out) es' (some ep) sp (Or.inr hwin')]; exact le_self_add
      · run_simp [hH]; rw [split2a_dead_zero hE (cont out) (es', none) sp (Or.inl hab') (hE.postH_none es')]; exact zero_le
      · run_simp [hH, hF]; refine le_trans ?_ le_add_self
        rw [split2a_frozen_eq hE (Or.inl rfl) (Or.inr (Or.inr rfl)) (cont out)
          { es with g := { es.g with win := true } } (some (es.g.epoch P + 1)) sp (Or.inr rfl)]
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun r _ => ?_
        cases h : postH r.1.2
        · simp
        · simp [hE.postH_le_postF _ h]
      · by_cases hlt_max : max (es.g.epoch .A) (es.g.epoch .B) < healEpoch tL
        · obtain ⟨hh', hF⟩ := hlt_imp hlt_max; subst hh'; run_simp [hH, hM, hF]
          exact ih out { es with g := es.g.afterCorr P, h := es.h } sp hI'
        · run_simp [hH, hM]
          exact (split2a_le_main_of_post_tH_leak hE (cont out) { es with g := es.g.afterCorr P, h := h' } sp hI'
            (PostTHLeak.afterCorr_of_ge_tH P (by bound_solve))).trans le_self_add

end Split2aProofs

end GenericSplitInduction

theorem support_rootHybridGen_props [DecidableEq I] [SampleableType KR] [SampleableType I]
    [SampleableType K] (ops : BucketStOps HSt T Sig K I)
    (hcache_cr : ∀ h v, ops.cache (ops.updCorrRoot h v) = ops.cache h)
    (hextra_cr : ∀ h v, ops.extra (ops.updCorrRoot h v) = ops.extra h)
    (inB : ℕ → Bool) (prng : PRFPRNG KR Sig I K) (tL : Option ℕ) (t t0 : ℕ) (pl : Bool)
    (ik0 : I) (σv0 : Option Sig) (h0 : HSt) (sp0 : PRNGGs)
    {r : (Option (Option Sig × K) × HSt) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng)
      ((rootHybridGen ops inB prng tL t t0 pl ik0 σv0).run h0)).run sp0)) :
    ops.cache r.1.2 = ops.cache h0 ∧ ops.extra r.1.2 = ops.extra h0 ∧
      (t = healEpoch tL → ∀ σ' kVal, r.1.1 = some (σ', kVal) → σ'.isSome = true) := by
  let P (r' : (Option (Option Sig × K) × HSt) × PRNGGs) : Prop :=
    ops.cache r'.1.2 = ops.cache h0 ∧ ops.extra r'.1.2 = ops.extra h0 ∧
      (t = healEpoch tL → ∀ σ' kVal, r'.1.1 = some (σ', kVal) → σ'.isSome = true)
  change P r
  have hstep : ∀ {α : Type} (sp : PRNGGs) (q1 : PRFPRNG.AdversaryComp Sig I K (Option α))
      (f : α → HMGen HSt (Option (Option Sig × K))),
      (∀ a sp1 r', r' ∈ support ((simulateQ (pImpl prng) ((f a).run h0)).run sp1) → P r') →
      ∀ r', r' ∈ support ((simulateQ (pImpl prng)
        (((StateT.lift q1 >>= fun o => match o with | none => pure none | some a => f a)).run h0)).run sp) → P r' := by
    intro _ sp q1 f hf r' hmem
    supp_simp [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply] at hmem
    rcases hmem with ⟨⟨_ | a, sp1⟩, _, hm2⟩
    · supp_simp at hm2; rcases hm2 with rfl; exact ⟨rfl, rfl, fun _ _ _ h => nomatch h⟩
    · exact hf a sp1 r' hm2
  have h2some : ∀ {α β : Type} (q1 : PRFPRNG.AdversaryComp Sig I K (Option α))
      (q2 : α → PRFPRNG.AdversaryComp Sig I K (Option β)) (g : α → β → Sig × K),
      r ∈ support ((simulateQ (pImpl prng)
        (((StateT.lift q1 >>= fun o => match o with
          | none => pure none
          | some a => StateT.lift (q2 a) >>= fun o2 => match o2 with
            | none => pure none
            | some b => pure (some (some (g a b).1, (g a b).2))) : HMGen HSt _).run h0)).run sp0) → P r :=
    fun q1 q2 _ hr' => hstep sp0 q1 _ (fun a sp1 => hstep sp1 (q2 a) _ fun _ _ _ hm2 => by
      supp_simp at hm2; rcases hm2 with rfl; simp [P]) r hr'
  unfold rootHybridGen at hr; run_simp at hr
  by_cases h1 : t < t0
  · simp only [h1, ↓reduceIte] at hr
    cases hres : BucketPRNGAuthHop2bCommon.resolveCorrRootGen ops h0 (t0 - 1) σv0 <;>
      (supp_simp [hres] at hr; rcases hr with rfl; simp [P])
  · simp only [h1, ↓reduceIte] at hr
    by_cases h2 : (pl || (ops.corrRoot h0).isSome) = true
    · simp only [h2, ↓reduceIte] at hr
      cases hres : BucketPRNGAuthHop2bCommon.resolveCorrRootGen ops h0 (t0 - 1) σv0
      · simp only [hres] at hr
        exact hstep sp0 _ _ (fun _ _ _ hm => by supp_simp at hm; rcases hm with rfl; simp [P, hcache_cr, hextra_cr]) r hr
      · supp_simp [hres] at hr; rcases hr with rfl; simp [P]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr
      by_cases h3 : t0 = t
      · subst t0; simp only [↓reduceIte] at hr
        by_cases h3a : (tL.isSome && decide (t = healEpoch tL)) = true
        · simp only [h3a, ↓reduceIte] at hr; exact h2some _ _ (fun k s => (s, k)) hr
        · simp only [h3a, Bool.false_eq_true, ↓reduceIte] at hr
          by_cases h3b : inB t = true
          · supp_simp [h3b, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply] at hr
            rcases hr with ⟨⟨_ | ⟨_, _⟩, _⟩, _, hm⟩ <;> (supp_simp at hm; rcases hm with rfl; simp [P])
          · simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hr; exact h2some _ _ (fun k s => (s, k)) hr
      · simp only [h3, ↓reduceIte] at hr
        by_cases h4 : t0 < healEpoch tL
        · simp only [h4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr; exact h2some _ _ (fun k s => (s, k)) hr
        · simp only [h4, decide_false, Bool.not_false, ↓reduceIte] at hr
          have ht_ne : t ≠ healEpoch tL := by bound_solve
          by_cases h5 : (tL.isSome && decide (t0 = healEpoch tL)) = true
          · simp only [h5, ↓reduceIte] at hr
            exact hstep sp0 _ _ (fun _ _ _ hm => by
              supp_simp [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply] at hm
              rcases hm with ⟨⟨_, _⟩, _, rfl⟩; exact ⟨rfl, rfl, fun ht => absurd ht ht_ne⟩) r hr
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hr
            by_cases h6 : inB t0 = true
            · simp only [h6, ↓reduceIte] at hr
              exact hstep sp0 _ _ (fun _ _ _ hm => by
                unfold lookupFGen at hm; run_simp at hm
                cases hlk : (ops.fTable h0 t0).lookup ik0
                · supp_simp [hlk, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply] at hm
                  rcases hm with ⟨⟨_, _⟩, _, rfl⟩; exact ⟨ops.cache_updFTable .., ops.extra_updFTable .., fun ht => absurd ht ht_ne⟩
                · supp_simp [hlk] at hm; rcases hm with rfl; exact ⟨rfl, rfl, fun ht => absurd ht ht_ne⟩) r hr
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hr
              exact hstep sp0 _ _ (fun _ _ _ hm => by supp_simp at hm; rcases hm with rfl; exact ⟨rfl, rfl, fun ht => absurd ht ht_ne⟩) r hr

theorem split2a_step_pure_same {ι : Type} {SMQ : OracleSpec.{0, 0} ι}
    [DecidableEq T] [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    {cache : HSt → ℕ → Option (T × Option Sig × K)} {prng : PRFPRNG KR Sig I K}
    {Δcka qep : ℕ} {tL : Option ℕ} {q : SMQ.Domain}
    {iH iM iF : QueryImpl (unifSpec + SMQ)
      (StateT (EsPGen HSt × Option ℕ) (PRFPRNG.AdversaryComp Sig I K))}
    {es es' : EsPGen HSt} {sp : PRNGGs} {out : SMQ.Range q}
    (hH : (iH (.inr q)).run (es, none) = pure (out, (es', none)))
    (hM : (iM (.inr q)).run (es, none) = pure (out, (es', none)))
    (hF : (iF (.inr q)).run (es, none) = pure (out, (es', none)))
    (hI' : UnsplitInvGen cache Δcka qep es') (hPL : PostTHLeak tL es.g → PostTHLeak tL es'.g) :
    Split2aStepSame cache prng Δcka qep tL iH iM iF q es sp :=
  ⟨hM.trans hH.symm, hF.trans hH.symm, fun r hr => by
    rw [hH] at hr; supp_simp at hr; rcases hr with rfl; exact Or.inr ⟨es', rfl, hI', hPL⟩⟩

end SharedSplit2a

/-! ### 4. `BucketPRNGAuth` Instantiation & Public Bridge -/

section PublicBridge

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open _root_.CryptoGames.SM.Construction.AuthL10 (pImpl initSP initSP_zero)
open _root_.CryptoGames.SM.Construction.AuthL11 (run_liftH)

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

local notation "EsP" =>
  EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketAuthState T Sig K I)
local notation "EsPw" => PRNGBucketAuthEState Γ T Sig SS RS M E K I
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "SMQ" => spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "AuthHk" =>
  Hooks (PRFPRNG.spec Sig I K) (PRNGBucketAuthState T Sig K I) Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS

local macro "auth_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [implPRNGBucketAuthGen, StateT.lift, StateT.run_bind, StateT.run_get,
    StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, $xs,*])

private def postPBucket (Δcka : ℕ) (tL : Option ℕ) (esPw : EsPw) : Bool :=
  match esPw.2 with
  | none => false
  | some tWin =>
    !esPw.1.abort && esPw.1.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin esPw.1.g

private def frozenInrOut (q : (SMQ).Domain) : (SMQ).Range q :=
  match q with
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

section AuthBridge

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ)

private abbrev hkHA := hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL (healEpoch tL)
private abbrev hkMA := hooksPRNGBucketAuthMain cka prng fs Δcka qep tL (healEpoch tL)
private abbrev hkFA := hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL (healEpoch tL)
private abbrev iHA := implPRNGBucketAuthGen (hkHA cka prng fs Δcka qep tL) Δcka qep fs.maxSkip tL false
private abbrev iMA := implPRNGBucketAuthGen (hkMA cka prng fs Δcka qep tL) Δcka qep fs.maxSkip tL false
private abbrev iFA := implPRNGBucketAuthGen (hkFA cka prng fs Δcka qep tL) Δcka qep fs.maxSkip tL true

end AuthBridge

section AuthBridgeProofs

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ}

local notation "hHA" => hkHA cka prng fs Δcka qep tL
local notation "hMA" => hkMA cka prng fs Δcka qep tL
local notation "hFA" => hkFA cka prng fs Δcka qep tL
local notation "impH" => iHA cka prng fs Δcka qep tL
local notation "impM" => iMA cka prng fs Δcka qep tL
local notation "impF" => iFA cka prng fs Δcka qep tL
local notation "UInvA" => UnsplitInvGen PRNGBucketAuthState.cache Δcka qep

private theorem authSplit2aHooksSpec :
    Split2aHooksSpec (M := M) (E := E) PRNGBucketAuthState.cache cka prng fs Δcka qep tL
      (lastLeakGuessAdmissible (2 + Δcka) tL) hHA hMA where
  hkH_fsSend _ _ _ _ _ _ _ := rfl; hkH_fsRecv _ _ _ _ _ _ _ := rfl; hkM_fsRecv _ _ _ _ _ _ _ := rfl
  hkH_commit _ _ _ _ := rfl; hkM_commit _ _ _ _ := rfl
  startRecv_honest _ _ _ _ _ _ _ _ _ hc := by
    constructor <;> simp [hkHA, hkMA, hooksPRNGBucketAuthHybrid, hooksPRNGBucketAuthMain, hc, resolveCorrRoot,
      StateT.run_bind, StateT.run_get, StateT.run_pure]
  startRecv_miss_out _ _ t0 _ _ Tn h0 hc hout := by
    rcases hcm : h0.cache t0 with _ | ⟨Tc, σc, kVal⟩ <;>
      (try have hne : Tc ≠ Tn := fun h => hc σc kVal (h ▸ hcm)) <;>
      (constructor <;> simp [hkHA, hkMA, hooksPRNGBucketAuthHybrid, hooksPRNGBucketAuthMain,
        StateT.run_bind, StateT.run_get, StateT.run_pure, *])
  startRecv_miss_tH _ _ t0 _ _ Tn h0 hc hle hin htH := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htH; rcases htH with ⟨htL_some, rfl⟩
    rcases hcm : h0.cache (healEpoch tL) with _ | ⟨Tc, σc, kVal⟩ <;>
      (try have hne : Tc ≠ Tn := fun h => hc σc kVal (h ▸ hcm)) <;>
      simp [hkHA, hooksPRNGBucketAuthHybrid, StateT.run_bind, StateT.run_get, StateT.run_pure, *]
  startRecv_miss_gt _ _ t0 _ _ Tn h0 hc h1 hle hin htH := by
    have hlt := healEpoch_lt_of_admissible_ne (2 + Δcka) tL t0 (by bound_solve) h1 hin htH
    have hne_tH : t0 ≠ healEpoch tL := by bound_solve
    rcases hcm : h0.cache t0 with _ | ⟨Tc, σc, kVal⟩ <;>
      (try have hne : Tc ≠ Tn := fun h => hc σc kVal (h ▸ hcm)) <;>
      exact ⟨by simp [hkHA, hooksPRNGBucketAuthHybrid, resolveCorrRoot, StateT.run_bind, StateT.run_get, StateT.run_pure, *],
        by simp [hkMA, hooksPRNGBucketAuthMain, StateT.run_bind, StateT.run_get, StateT.run_pure, *]⟩
  startSend_support ctx P m γ σv r0 h0 sp out hout := by
    obtain ⟨coins, hm⟩ : ∃ coins, out ∈ support ((simulateQ (pImpl prng)
        ((startSendPBucket_body cka prng fs tL (healEpoch tL) m (postLeak tL ctx) γ σv coins).run h0)).run sp) := by
      rcases r0 with _ | coins
      · rw [startSendPBucket_none_eq] at hout; simp only [mem_support_bind_iff] at hout
        rcases hout with ⟨coins, _, hm⟩; exact ⟨coins, hm⟩
      · rw [startSendPBucket_some_eq] at hout; exact ⟨coins, hout⟩
    supp_simp [startSendPBucket_body] at hm; rcases hm with ⟨⟨⟨rootAns, h₁⟩, sp₁⟩, hroot_mem, hm2⟩
    rw [← rootHybridGen_auth] at hroot_mem
    obtain ⟨hcache1, _, hsome1⟩ := support_rootHybridGen_props (authStOps (T := T))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => true) prng tL (healEpoch tL) m
      (postLeak tL ctx) (cka.send γ coins).2.2 σv h0 sp hroot_mem
    rcases rootAns with _ | ⟨σ', kVal⟩ <;> (supp_simp at hm2; rcases hm2 with rfl)
    · exact Or.inl rfl
    · dsimp only [authStOps] at hcache1; exact Or.inr ⟨coins, σ', kVal, rfl, hsome1 rfl σ' kVal rfl, by simp [hcache1]⟩

local notation "authSpec" => authSplit2aHooksSpec (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (qep := qep) (tL := tL)

private theorem auth_split2a_frozen_inr (hk : AuthHk) (onf : Bool) (q : (SMQ).Domain)
    (es : EsP) (winEp : Option ℕ) (hfr : es.abort = true ∨ es.g.win = true) :
    (implPRNGBucketAuthGen hk Δcka qep fs.maxSkip tL onf (.inr q)).run (es, winEp) =
      pure (frozenInrOut q, (es, winEp)) := by
  rcases q with (((⟨P, m, r0⟩ | x) | x) | x) | P
  · rcases hfr with h | h <;> auth_simp [frozenInrOut, h]
  · auth_simp [frozenInrOut]
  · rcases hfr with h | h <;> auth_simp [frozenInrOut, deliverE, h]
  · have hw : (!es.g.win && es.g.win && (!onf || (decide (x.2.1.1 = (es.g.st x.1).tcur + 1) &&
        !isHonestHdrPRNGBucket es.h x.2.1))) = false := by cases es.g.win <;> simp
    rcases hfr with h | h <;> auth_simp [frozenInrOut, injectE, h, hw]
  · rcases hfr with h | h <;> auth_simp [frozenInrOut, h]

private theorem auth_split2a_transmit_eq (hk : AuthHk) (onf : Bool)
    (hss : hk.startSend = (hHA).startSend) (hfs : hk.fsSend = (hHA).fsSend)
    (P : Party) (m_msg : M) (r0 : Option CCoins) (es : EsP) :
    (implPRNGBucketAuthGen hk Δcka qep fs.maxSkip tL onf
      (.inr (.inl (.inl (.inl (.inl (P, m_msg, r0))))))).run (es, none) =
      ((transmitRawSplit hHA (2 + Δcka) qep (P, m_msg, r0)).run es >>= fun r => pure (r.1, (r.2, none))) := by
  have hv : vSend hk = vSend hHA := by unfold vSend; rw [hss, hfs]
  simp only [implPRNGBucketAuthGen, QueryImpl.add_apply, transmitRawSplit, hv, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp [StateT.run_pure]
  · cases es.g.epMgmt (2 + Δcka) qep P r0.isSome
    · simp [StateT.run_pure]
    · simp only [StateT.run_bind, StateT.run_lift, run_liftH, map_eq_bind_pure_comp, Function.comp_apply, pure_bind, bind_assoc]
      congr 1; funext ⟨res, _⟩
      rcases res with _ | ⟨_, _⟩ <;> simp [abortE, StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure]

private theorem auth_split2a_inject_step (P : Party) (c : Header T × E) (es : EsP) (sp : PRNGGs) (hI : UInvA es) :
    Split2aStepDisj PRNGBucketAuthState.cache prng Δcka qep tL impH impM impF (.inl (.inr (P, c))) es sp := by
  have hwin0 := hI.win_false
  have hlift (hk : AuthHk) (onf : Bool) out es'
      (h : ((injectE hk (2 + Δcka) qep (bucketAuthCfg Δcka tL)) (P, c)).run es = pure (out, es'))
      (hw' : es'.g.win = false) :
      (implPRNGBucketAuthGen hk Δcka qep fs.maxSkip tL onf (.inr (.inl (.inr (P, c))))).run (es, none) =
        pure (out, (es', none)) := by auth_simp [h, hwin0, hw']
  by_cases hnf : (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrPRNGBucket es.h c.1) = true
  · rcases injectE_isNewForged_true_gen authSpec (bucketAuthCfg Δcka tL) (fun _ h => h) P c hI hnf with
        ⟨out, hiH, hiM⟩ | hiAb | ⟨hsafe0, hnew_ep, hhon_f, hiH⟩
    · exact Or.inl (split2a_step_pure_same (hlift _ false out es hiH hwin0)
        (hlift _ false out es hiM hwin0) (hlift _ true out es hiH hwin0) hI id)
    · exact Or.inr (Or.inr (Or.inl ⟨none, { es with abort := true }, rfl, hlift _ false none _ hiAb hwin0⟩))
    · have htcurP := hI.tcur_eq P; have hhon_f' : isHonestHdrPRNGBucket es.h c.1 = false := hhon_f
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P, some .rejected, hsafe0,
        by auth_simp [iHA, hiH, hwin0, hnew_ep],
        by auth_simp [iFA, (show ((injectE hFA (2 + Δcka) qep (bucketAuthCfg Δcka tL)) (P, c)).run es = _ from hiH),
          hwin0, hnew_ep, htcurP, hhon_f']⟩)))
  · obtain ⟨out, es', hiH, hiM, hwin_imp⟩ :=
      injectE_eq_of_isNewForged_false_gen authSpec (bucketAuthCfg Δcka tL) P c hI (Bool.eq_false_iff.mpr hnf)
    cases hwin' : es'.g.win
    · obtain ⟨hI', htL', hleaks'⟩ := hwin_imp hwin'
      exact Or.inl (split2a_step_pure_same (hlift _ false out es' hiH hwin')
        (hlift _ false out es' hiM hwin') (hlift _ true out es' hiH hwin') hI' fun hPL => hPL.of_eq htL' hleaks')
    · exact Or.inr (Or.inl ⟨out, es', c.1.1, hwin',
        by auth_simp [iHA, hiH, hwin0, hwin'], by auth_simp [iMA, hiM, hwin0, hwin']⟩)

private theorem auth_split2a_corr_step (P : Party) (es : EsP) (sp : PRNGGs) (hI : UInvA es) :
    Split2aStepDisj PRNGBucketAuthState.cache prng Δcka qep tL impH impM impF (.inr P) es sp := by
  have hab0 := hI.abort_false; have hwin0 := hI.win_false
  cases hcorr : es.g.corrAllowed P
  · have hc (hk : AuthHk) (onf : Bool) :
        (implPRNGBucketAuthGen hk Δcka qep fs.maxSkip tL onf (.inr (.inr P))).run (es, none) =
          pure (none, (es, none)) := by auth_simp [hab0, hwin0, hcorr]
    exact Or.inl (split2a_step_pure_same (hc _ false) (hc _ false) (hc _ true) hI id)
  · rcases hroot_eq : (es.g.st P).root with _ | σ
    · have := hI.root_some P; simp [hroot_eq] at this
    · let stOut := realParty (es.g.st P) (es.g.st P).γ σ (es.g.st P).vS (es.g.st P).vR
      let cond := !decide ((es.g.st P).tcur < healEpoch tL) && es.h.corrRoot.isNone
      let h' : PRNGBucketAuthState T Sig K I := if cond then { es.h with corrRoot := some ((es.g.st P).tcur, σ) } else es.h
      have hcache' : h'.cache = es.h.cache := by dsimp only [h']; split <;> rfl
      have hrevH : ((hHA).reveal es.g P (es.g.st P)).run es.h = pure (some stOut, h') := by
        dsimp only [hkHA, hooksPRNGBucketAuthHybrid, h', cond, stOut]
        run_simp [hroot_eq, resolveCorrRoot]; split <;> simp [StateT.run_bind, StateT.run_modify, StateT.run_pure]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨P, some stOut, h', hI.afterCorr P h' hcache',
        by auth_simp [iHA, hab0, hwin0, hcorr, hrevH],
        by auth_simp [iMA, hab0, hwin0, hcorr, (show ((hMA).reveal es.g P (es.g.st P)).run es.h = pure (some stOut, h') from hrevH)],
        fun hlt_max => ?_⟩)))
      have hep_le : es.g.epoch P ≤ max (es.g.epoch .A) (es.g.epoch .B) := by cases P <;> simp
      have htcur_lt : (es.g.st P).tcur < healEpoch tL := by have := hI.tcur_eq P; bound_solve
      have hrevF : ((hFA).reveal es.g P (es.g.st P)).run es.h = pure (some stOut, es.h) := by
        simp [hkFA, hooksPRNGBucketAuthForgedHdr, htcur_lt, not_le_of_gt htcur_lt,
          not_le_of_gt ((Nat.le_max_left _ _).trans_lt hlt_max),
          not_le_of_gt ((Nat.le_max_right _ _).trans_lt hlt_max), hroot_eq, stOut, StateT.run_pure]
      exact ⟨by simp [h', cond, htcur_lt], by auth_simp [iFA, hab0, hwin0, hcorr, hrevF]⟩

private def auth_split2a_engine :
    Split2aEngineSpec (M := M) (E := E) PRNGBucketAuthState.cache prng Δcka qep tL
      impH impM impF (postPBucket Δcka tL) (postPBucket Δcka tL) := by
  refine ⟨frozenInrOut, ?_, ?_, fun _ h => h, fun _ => rfl, ?_, ?_, ?_⟩
  · intro impl himpl n st sp
    rcases himpl with rfl | rfl | rfl <;>
      simp [iHA, iMA, iFA, implPRNGBucketAuthGen, pImpl, StateT.run_lift, StateT.run_bind, StateT.run_pure,
        simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc]
  · intro impl himpl q es winEp hfr
    rcases himpl with rfl | rfl | rfl <;> exact auth_split2a_frozen_inr _ _ q es winEp hfr
  · rintro ⟨es, w⟩ hab; dsimp only at hab; cases w <;> simp [postPBucket, hab]
  · intro es tWin h; simp [postPBucket, h]
  · intro q es sp hI
    rcases q with (((⟨P, m_msg, r0⟩ | x) | ⟨P, c⟩) | ⟨P, c⟩) | P
    · have hH := auth_split2a_transmit_eq hHA false rfl rfl P m_msg r0 es
      refine Or.inl ⟨(auth_split2a_transmit_eq hMA false rfl rfl P m_msg r0 es).trans hH.symm,
        (auth_split2a_transmit_eq hFA true rfl rfl P m_msg r0 es).trans hH.symm, fun r hr => ?_⟩
      rw [hH] at hr; supp_simp [map_eq_bind_pure_comp] at hr; rcases hr with ⟨r0', hr0', rfl⟩
      rcases transmitRaw_support_unsplitInv_gen authSpec P m_msg r0 hI hr0' with hab | ⟨hI', hPL⟩
      · exact Or.inl hab
      · exact Or.inr ⟨r0'.1.2, rfl, hI', hPL⟩
    · exact Or.inl (split2a_step_pure_same (out := none) (by simp [iHA, implPRNGBucketAuthGen])
        (by simp [iMA, implPRNGBucketAuthGen]) (by simp [iFA, implPRNGBucketAuthGen]) hI id)
    · obtain ⟨out, es', hdH, hdM, hI', htL', hleaks'⟩ :=
        deliverE_eq_and_unsplitInv_gen authSpec (bucketAuthCfg Δcka tL) rfl P c hI
      have hd (hk : AuthHk) (onf : Bool) (h : ((deliverE hk fs.maxSkip (bucketAuthCfg Δcka tL)) (P, c)).run es = pure (out, es')) :
          (implPRNGBucketAuthGen hk Δcka qep fs.maxSkip tL onf (.inr (.inl (.inl (.inr (P, c)))))).run (es, none) =
            pure (out, (es', none)) := by auth_simp [h]
      exact Or.inl (split2a_step_pure_same (hd hHA false hdH) (hd hMA false hdM) (hd hFA true hdH)
        hI' fun hPL => hPL.of_eq htL' hleaks')
    · exact auth_split2a_inject_step P c es sp hI
    · exact auth_split2a_corr_step P es sp hI

private theorem branch_runSplitPost_eq [SampleableType KC] (lam : I) (onf : Bool) (hk : AuthHk)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (f : Option (Bool × EsPw) → PRFPRNG.AdversaryComp Sig I K Bool)
    (hf_some : ∀ a esPw, f (some (a, esPw)) = pure (postPBucket Δcka tL esPw)) :
    PRFPRNG.branch prng false
      (show PRFPRNG.AdversaryComp Sig I K Bool from
        runPRNGAuthBucketHybridGen cka prng fs hk lam Δcka qep tL (healEpoch tL) onf A >>= f) =
      ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
        runSplitPost prng (implPRNGBucketAuthGen hk Δcka qep fs.maxSkip tL onf)
          (postPBucket Δcka tL) A
          (initES_PBucket cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc, none)
          (match tL with | none => initSP_zero prng kr | some l => initSP prng lam (some l) kr)) := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT PRNGGs ProbComp) + PRFPRNG.oracleImpl prng = pImpl prng := rfl
  rcases tL with _ | l <;>
    (unfold PRFPRNG.branch runPRNGAuthBucketHybridGen initES_PBucket runSplitPost;
     run_simp [healEpoch_none_eq, healEpoch_some_eq, StateT.run'_eq, hpImpl,
       initPRNGBucket_run_none_zero cka prng fs lam, initPRNGBucket_run_some cka prng fs lam,
       map_eq_bind_pure_comp, Function.comp_apply];
     congr 1; funext kr; congr 1; funext kc; congr 1; funext ⟨⟨a, esPw⟩, sp'⟩;
     simp [hf_some, simulateQ_pure, StateT.run_pure])

end AuthBridgeProofs

theorem unsplit_prng_false_le_main_add_forgedHdr
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng false
        (unsplitRedPRNGAuthBucketHybrid cka prng fs lam Δcka qep tL (healEpoch tL) A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
          (redPRNGAuthBucketHybridMain cka prng fs lam Δcka qep tL (healEpoch tL) A)] {true} +
        𝒟[PRFPRNG.branch prng false
          (redPRNGAuthBucketHybridForgedHdr cka prng fs lam Δcka qep tL (healEpoch tL) A)] {true} := by
  unfold unsplitRedPRNGAuthBucketHybrid redPRNGAuthBucketHybridMain redPRNGAuthBucketHybridForgedHdr
    runPRNGAuthBucketHybrid
  rw [branch_runSplitPost_eq (hf_some := fun _ ⟨_, w⟩ => by cases w <;> rfl),
    branch_runSplitPost_eq (hf_some := fun _ ⟨_, w⟩ => by cases w <;> rfl),
    branch_runSplitPost_eq (hf_some := fun _ ⟨_, w⟩ => by cases w <;> rfl)]
  exact evalDist_bind_le_add_of_support _ _ _ _ fun kr _ =>
    evalDist_bind_le_add_of_support _ _ _ _ fun kc _ =>
      split2a_le_main_add_forged auth_split2a_engine A _ _
        (UnsplitInvGen.of_init (fun P => by cases P <;> rfl) (fun P => by cases P <;> rfl)
          (fun P => by cases P <;> rfl) (fun _ => rfl))

end PublicBridge

end

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aSplit
