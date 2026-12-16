/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRPCSTraces
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.CompromisedTraces

public section

set_option autoImplicit false

/-!
# Tightness of the `Compromised` Predicate

Proves necessity and redundancy results for each disjunct of `(mkTestTracePredicates tr).Compromised`
and its sub-predicates `HandshakeRootCompromised`, `HandshakeKeysAt`, `HandshakeWasCompromisedAt`,
and `honestDH` in `ForwardSecrecy` and `PostCompromiseSecurity`, plus strictness of session-scoped
`HandshakeRootCompromised` over the existential baseline (`b6_tight_bob_strict`).
-/

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.Compromised

open Symbolic.Proofs.Tests.Shared.Composed.Adversary
  (isAnyTRExposure isBrokenDH not_tr_logged trAlias trAlias_keys trAlias_out trEvIdx trIKA trIKB_out
   witAlias_bundle witIKA_bundle)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (dhsA dhsB1 evIdx ikA ikB isCompromise
  mem_evIdx noCompromise_of_evIdx not_logged pqskB spkB stA0 stB2)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRPCSTraces (mkB0 stB2_cks_eq trCK
  trCK_nonCks_indices trCK_wit trMK trMK_nonMk_indices trMK_wit trRKPre trRKPre_compromised
  trRKPre_exposure_eq trRKPre_wit)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.CompromisedTraces
  (cBDH dhsBDH fsQuery_mono_compromised handshakeKeysAt_of_aliceSingleton honestDH_event_imp_stored
   isNonCksExposure isNonMkExposure mkBDH mkHrcCk mkHrcRk not_dhs_excuses_msgKey
   not_fsQuery_of_no_compromised pcsQuery_mono_compromised trBDH trBDH_exposedRK_eq trBDH_honestDHEv_eq
   trBDH_honestDH_dhsA trBDH_knows_mkBDH trBDH_msgKey trBDH_nonRk_indices trBDH_not_handshakeExcusedAt
   trBDH_reach trCKr trCKr_compromise_indices trCKr_knows_mkCKr trCKr_msgKey trCKr_nonCkr_indices
   trCKr_reach trHrcCk trHrcCk_aliceDone_at trHrcCk_aliceDone_indices trHrcCk_bobDone_indices
   trHrcCk_brokenDH_indices trHrcCk_knows_mkHrcCk trHrcCk_msgKey trHrcCk_reach trHrcCk_trExposure_indices
   trHrcRk trHrcRk_aliceDone_at trHrcRk_aliceDone_indices trHrcRk_bobDone_indices
   trHrcRk_brokenDH_indices trHrcRk_knows_mkHrcRk trHrcRk_msgKey trHrcRk_reach trHrcRk_trExposure_indices
   trIKA_knows_mkIKA trIKA_msgKey)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (FSQueryP PCSQueryP
  TestTracePredicates chainKeyAt_root_inj createChain_snd_inj eq_of_rootDescends_pqxdhKdf_rk
  fsQuery_iff_test isChainRoot_createChain_snd isChainRoot_pqxdhKdf_ck isChainRoot_pqxdhKdf_rk
  kdfCk_snd_inj mkTestTracePredicates not_chainKeyAt_eq_of_root not_exposedKey_of_trEvIdx
  not_handshakeRootCompromised_of_noCompromise pcsQuery_iff_test pqxdhKdf_ck_ne_createChain_snd
  pqxdhKdf_ck_ne_kdfCk_snd pqxdhKdf_rk_ne_ck pqxdhKdf_rk_ne_kdfCk_snd rnd_inj_pair saltDepth
  saltDepth_le_of_rootDescends)
open DY DY.DiffieHellman DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys HandshakeKeysAt HandshakeWasCompromisedAt
  AliceHandshakeWasCompromised BobHandshakeWasCompromised NoCompromise pqxdhKdf)
open DY.Libsignal.TripleRatchet (TREvent createChain kdfCk chainKeyAt DerivesMsgKey DerivesChain)
open DY.Libsignal.TripleRatchet.Cheval (StateStoredAt HandshakeRootCompromised CompromisedKey)

abbrev withExpTR5 (tr : ExecTrace) (k : Bytes) (rest : Prop) : Prop :=
  (∃ s i, tr.EventLogged (TREvent.ExposedRK s k i)) ∨
  (∃ s i, tr.EventLogged (TREvent.ExposedDHs s k i)) ∨
  (∃ s ns i, tr.EventLogged (TREvent.ExposedCKs s k ns i)) ∨
  (∃ s nr i, tr.EventLogged (TREvent.ExposedCKr s k nr i)) ∨
  (∃ s n i, tr.EventLogged (TREvent.ExposedMK s k n i)) ∨ rest

/-! ## Top-Level `Compromised` Disjuncts -/

section TopLevelDisjuncts

/-- The seven top-level disjuncts of `(mkTestTracePredicates tr).Compromised`. -/
inductive CompromisedKind where
  | rk | dhs | cks | ckr | mk | hrc | bdh
  deriving DecidableEq

@[expose] def keepUnless (drop : Option CompromisedKind) (kind : CompromisedKind) (p : Prop) : Prop :=
  match drop with | none => p | some o => o ≠ kind ∧ p

@[expose] def tracePredicatesWithout (tr : ExecTrace) (drop : Option CompromisedKind) : TestTracePredicates :=
  let honestDH (d : Bytes) : Prop := (∃ s i, tr.EventLogged (TREvent.HonestDH s d i)) ∨
    (∃ me st idx, StateStoredAt me st idx tr ∧ st.dhs = d)
  { mkTestTracePredicates tr with
    Compromised := fun k =>
      keepUnless drop .rk (∃ s i, tr.EventLogged (TREvent.ExposedRK s k i)) ∨
      keepUnless drop .dhs (∃ s i, tr.EventLogged (TREvent.ExposedDHs s k i)) ∨
      keepUnless drop .cks (∃ s ns i, tr.EventLogged (TREvent.ExposedCKs s k ns i)) ∨
      keepUnless drop .ckr (∃ s nr i, tr.EventLogged (TREvent.ExposedCKr s k nr i)) ∨
      keepUnless drop .mk (∃ s n i, tr.EventLogged (TREvent.ExposedMK s k n i)) ∨
      keepUnless drop .hrc (HandshakeRootCompromised tr k) ∨
      keepUnless drop .bdh (honestDH k ∧ tr.EventLogged PQXDHEvent.BrokenDH) }

@[expose] def ForwardSecrecyWithout (drop : Option CompromisedKind) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → FSQueryP (tracePredicatesWithout tr drop)

@[expose] def PostCompromiseSecurityWithout (drop : Option CompromisedKind) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → PCSQueryP (tracePredicatesWithout tr drop)

theorem tracePredicatesWithout_none (tr : ExecTrace) :
    tracePredicatesWithout tr none = mkTestTracePredicates tr := rfl

theorem forwardSecrecyWithout_none : ForwardSecrecyWithout none ↔ ForwardSecrecy := by
  simp only [ForwardSecrecyWithout, tracePredicatesWithout_none, ForwardSecrecy, fsQuery_iff_test]

theorem postCompromiseSecurityWithout_none : PostCompromiseSecurityWithout none ↔ PostCompromiseSecurity := by
  simp only [PostCompromiseSecurityWithout, tracePredicatesWithout_none, PostCompromiseSecurity, pcsQuery_iff_test]

private theorem compromisedWithout_imp_real {tr : ExecTrace} {o : CompromisedKind} {k : Bytes}
    (h : (tracePredicatesWithout tr (some o)).Compromised k) : (mkTestTracePredicates tr).Compromised k := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    simp_all [mkTestTracePredicates, CompromisedKey, DY.Libsignal.TripleRatchet.Cheval.HonestDHKey]

private theorem fsQuery_without_of_keep {tr : ExecTrace} {o : CompromisedKind}
    (hkeep : ∀ mk, (mkTestTracePredicates tr).MessageKey mk → ∀ k,
      (mkTestTracePredicates tr).Compromised k →
      (k = mk ∨ DerivesMsgKey k mk ∨ ∃ ck, DerivesChain k ck ∧ DerivesMsgKey ck mk) →
      (tracePredicatesWithout tr (some o)).Compromised k) :
    FSQueryP (tracePredicatesWithout tr (some o)) ↔ FSQueryP (mkTestTracePredicates tr) :=
  ⟨fsQuery_mono_compromised (fun _ => id) (fun _ => id) (fun _ => compromisedWithout_imp_real),
   fun hfs mk hmk hknow => match hfs mk hmk hknow with
   | .inl hc => .inl (hkeep mk hmk mk hc (.inl rfl))
   | .inr (.inl ⟨ck, hd, hc⟩) => .inr (.inl ⟨ck, hd, hkeep mk hmk ck hc (.inr (.inl hd))⟩)
   | .inr (.inr ⟨rk, ck, hdc, hd, hc⟩) =>
       .inr (.inr ⟨rk, ck, hdc, hd, hkeep mk hmk rk hc (.inr (.inr ⟨ck, hdc, hd⟩))⟩)⟩

private theorem predKnows_of_msgKey {tr : ExecTrace} {seed : Bytes}
    (hmk : (mkTestTracePredicates tr).MessageKey seed) (hk : seed.AttackerKnows tr) :
    (mkTestTracePredicates tr).AttackerKnows seed :=
  let ⟨pqSalt, hev⟩ := hmk; ⟨pqSalt, hev, .inl hk⟩

private theorem not_compWithout_of_noComp {tr : ExecTrace} {o : CompromisedKind} {p : TREvent → Bool}
    (hnc : NoCompromise tr) (hno : trEvIdx tr p = [])
    (hrk : o ≠ .rk → ∀ s k i, p (.ExposedRK s k i) = true := by intros; first | rfl | exact absurd rfl ‹_›)
    (hdhs : o ≠ .dhs → ∀ s k i, p (.ExposedDHs s k i) = true := by intros; first | rfl | exact absurd rfl ‹_›)
    (hcks : o ≠ .cks → ∀ s k ns i, p (.ExposedCKs s k ns i) = true := by intros; first | rfl | exact absurd rfl ‹_›)
    (hckr : o ≠ .ckr → ∀ s k nr i, p (.ExposedCKr s k nr i) = true := by intros; first | rfl | exact absurd rfl ‹_›)
    (hmk : o ≠ .mk → ∀ s k n i, p (.ExposedMK s k n i) = true := by intros; first | rfl | exact absurd rfl ‹_›)
    {k : Bytes} (hc : (tracePredicatesWithout tr (some o)).Compromised k) : False := by
  rcases hc with ⟨hne, _, _, h⟩ | ⟨hne, _, _, h⟩ | ⟨hne, _, _, _, h⟩ | ⟨hne, _, _, _, h⟩ |
      ⟨hne, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · exact not_tr_logged hno (hrk hne _ _ _) h
  · exact not_tr_logged hno (hdhs hne _ _ _) h
  · exact not_tr_logged hno (hcks hne _ _ _ _) h
  · exact not_tr_logged hno (hckr hne _ _ _ _) h
  · exact not_tr_logged hno (hmk hne _ _ _ _) h
  · exact not_handshakeRootCompromised_of_noCompromise hnc h
  · exact hnc.2.2.2.2.1 h

private theorem rest_of_withExpTR5 {tr : ExecTrace} {k : Bytes} {rest : Prop}
    (htr : trEvIdx tr isAnyTRExposure = []) (hc : withExpTR5 tr k rest) : rest := by
  rcases hc with ⟨s, i, h⟩ | ⟨s, i, h⟩ | ⟨s, ns, i, h⟩ | ⟨s, nr, i, h⟩ | ⟨s, n, i, h⟩ | h
  · exact (not_exposedKey_of_trEvIdx htr (.inl ⟨s, i, h⟩)).elim
  · exact (not_exposedKey_of_trEvIdx htr (.inr (.inl ⟨s, i, h⟩))).elim
  · exact (not_exposedKey_of_trEvIdx htr (.inr (.inr (.inl ⟨s, ns, i, h⟩)))).elim
  · exact (not_exposedKey_of_trEvIdx htr (.inr (.inr (.inr (.inl ⟨s, nr, i, h⟩))))).elim
  · exact (not_exposedKey_of_trEvIdx htr (.inr (.inr (.inr (.inr ⟨s, n, i, h⟩))))).elim
  · exact h

@[simp] private theorem saltDepth_cBDH_chainKey : saltDepth cBDH.chainKey = 6 := by
  have h : cBDH.chainKey = (createChain stA0.rk (dhPk dhsA) dhsA).2 := rfl; rw [h]; simp

private theorem not_pcsQuery_trBDH {P : TestTracePredicates}
    (hmk : P.MessageKey mkBDH) (hknow : P.AttackerKnows mkBDH) (hdh : P.HonestDH dhsA)
    (hcomp : ∀ k, P.Compromised k → k = stA0.rk ∨ k = dhsBDH) : ¬ PCSQueryP P := by
  intro hpcs
  have hstep : DerivesMsgKey (createChain stA0.rk (dhPk dhsA) dhsA).2 mkBDH := ⟨0, rfl⟩
  rcases hpcs mkBDH stA0.rk dhsA dhsA hmk hknow hdh hdh (.inl hstep) with
    hc | ⟨ck, ⟨_, heq⟩, hc⟩ | ⟨rk, _, hr, _, _, hc⟩ | ⟨_, hc | hc⟩
  · rcases hcomp mkBDH hc with h | h <;> (have := congrArg saltDepth h; simp at this)
  · rcases hcomp ck hc with rfl | rfl <;>
      exact not_chainKeyAt_eq_of_root (n := 0) (isChainRoot_createChain_snd _ _ _) (by simp) (kdfCk_snd_inj heq)
  · have hle := saltDepth_le_of_rootDescends hr; rcases hcomp rk hc with rfl | rfl <;> simp at hle
  all_goals rcases hcomp dhsA hc with h | h
  · have := congrArg saltDepth h; simp at this
  · have := (rnd_inj_pair h).1; omega
  · have := congrArg saltDepth h; simp at this
  · have := (rnd_inj_pair h).1; omega

theorem not_ForwardSecrecy_compromisedWithoutRK : ¬ ForwardSecrecyWithout (some .rk) := by
  intro hfs
  have hcomp_dhs : ∀ k, (tracePredicatesWithout trRKPre (some .rk)).Compromised k →
      ∃ s i, trRKPre.EventLogged (TREvent.ExposedDHs s k i) := by
    intro k hc
    rcases hc with ⟨hne, _⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, h⟩ | ⟨_, _, h⟩
    · exact (hne rfl).elim
    · exact h
    · rcases trRKPre_exposure_eq rfl h with h | h <;> cases h
    · rcases trRKPre_exposure_eq rfl h with h | h <;> cases h
    · rcases trRKPre_exposure_eq rfl h with h | h <;> cases h
    · exact (not_handshakeRootCompromised_of_noCompromise trRKPre_wit.noComp h).elim
    · exact (trRKPre_wit.noComp.2.2.2.2.1 h).elim
  rcases hfs trRKPre trRKPre_wit.reach mkB0 trRKPre_wit.msgKey trRKPre_wit.knows with
    hc | ⟨ck, hd, hc⟩ | ⟨rk, ck, hdc, hd, hc⟩
  · exact (not_dhs_excuses_msgKey trRKPre_wit.reach trRKPre_wit.msgKey (.inl (hcomp_dhs mkB0 hc))).1 rfl
  · exact (not_dhs_excuses_msgKey trRKPre_wit.reach trRKPre_wit.msgKey (.inl (hcomp_dhs ck hc))).2.1 hd
  · exact (not_dhs_excuses_msgKey trRKPre_wit.reach trRKPre_wit.msgKey (.inl (hcomp_dhs rk hc))).2.2 ck ⟨hdc, hd⟩

theorem not_PostCompromiseSecurity_compromisedWithoutDHs : ¬ PostCompromiseSecurityWithout (some .dhs) := by
  intro hpcs
  have hstep : DerivesMsgKey (createChain stA0.rk (dhPk dhsA) dhsB1).2 mkB0 :=
    ⟨0, by show (kdfCk stB2.cks).2 = (kdfCk (chainKeyAt (createChain stA0.rk (dhPk dhsA) dhsB1).2 0)).2; rw [stB2_cks_eq]; rfl⟩
  have hcomp_rk : ∀ k, (tracePredicatesWithout trRKPre (some .dhs)).Compromised k → k = stA0.rk := by
    intro k hc
    rcases trRKPre_compromised (compromisedWithout_imp_real hc) with rfl | rfl
    · rfl
    · exfalso
      rcases hc with ⟨_, _, _, h⟩ | ⟨hne, _⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, h⟩ | ⟨_, _, h⟩
      · rcases trRKPre_exposure_eq rfl h with heq | heq
        · injection heq with _ hk _; have hsd := congrArg saltDepth hk; simp at hsd
        · cases heq
      · exact hne rfl
      · rcases trRKPre_exposure_eq rfl h with h | h <;> cases h
      · rcases trRKPre_exposure_eq rfl h with h | h <;> cases h
      · rcases trRKPre_exposure_eq rfl h with h | h <;> cases h
      · exact not_handshakeRootCompromised_of_noCompromise trRKPre_wit.noComp h
      · exact trRKPre_wit.noComp.2.2.2.2.1 h
  rcases hpcs trRKPre trRKPre_wit.reach mkB0 stA0.rk dhsB1 dhsA trRKPre_wit.msgKey trRKPre_wit.knows
      trRKPre_wit.hdh1 trRKPre_wit.hdh2 (.inl hstep) with
    hc | ⟨ck, ⟨_, heq⟩, hc⟩ | ⟨rk, _, hr, _, _, hc⟩ | ⟨_, hc | hc⟩
  · have := congrArg saltDepth (hcomp_rk mkB0 hc); simp at this
  · rw [hcomp_rk ck hc] at heq
    exact not_chainKeyAt_eq_of_root (n := 0) (isChainRoot_createChain_snd _ _ _) (by simp) (kdfCk_snd_inj heq)
  · rw [hcomp_rk rk hc] at hr; have hle := saltDepth_le_of_rootDescends hr; simp at hle
  · have := congrArg saltDepth (hcomp_rk dhsB1 hc); simp at this
  · have := congrArg saltDepth (hcomp_rk dhsA hc); simp at this

private theorem fsQuery_without_dhsOrBdh {tr : ExecTrace} (hR : tr.Reachable reachability) (o : CompromisedKind)
    (ho : o = .dhs ∨ o = .bdh) :
    FSQueryP (tracePredicatesWithout tr (some o)) ↔ FSQueryP (mkTestTracePredicates tr) :=
  fsQuery_without_of_keep fun mk hmk k hc hrel => by
    have dead : ∀ (hd : (∃ s' i', tr.EventLogged (TREvent.ExposedDHs s' k i')) ∨ (mkTestTracePredicates tr).HonestDH k),
        False := fun hd =>
      let hnd := not_dhs_excuses_msgKey hR hmk hd
      hrel.elim (fun he => hnd.1 he.symm) fun h => h.elim hnd.2.1 fun ⟨ck, hdc, hd'⟩ => hnd.2.2 ck ⟨hdc, hd'⟩
    rcases ho with rfl | rfl <;> (
      rcases hc with h | h | h | h | h | h | h
      · exact .inl ⟨by decide, h⟩
      · first | exact (dead (.inl h)).elim | exact .inr (.inl ⟨by decide, h⟩)
      · exact .inr (.inr (.inl ⟨by decide, h⟩))
      · exact .inr (.inr (.inr (.inl ⟨by decide, h⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨by decide, h⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by decide, h⟩)))))
      · first | exact (dead (.inr h.1)).elim | exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by decide, h⟩))))))

theorem fsQuery_compromisedWithoutDHs_iff (tr : ExecTrace) (hR : tr.Reachable reachability) :
    FSQueryP (tracePredicatesWithout tr (some .dhs)) ↔ FSQueryP (mkTestTracePredicates tr) :=
  fsQuery_without_dhsOrBdh hR .dhs (.inl rfl)

theorem forwardSecrecy_compromisedWithoutDHs_of_real (h : ForwardSecrecy) :
    ForwardSecrecyWithout (some .dhs) :=
  fun tr hR => (fsQuery_compromisedWithoutDHs_iff tr hR).mpr ((fsQuery_iff_test tr _).mp (h tr hR))

theorem not_ForwardSecrecy_compromisedWithoutCKs : ¬ ForwardSecrecyWithout (some .cks) := fun hfs =>
  not_fsQuery_of_no_compromised (P := tracePredicatesWithout trCK (some .cks)) trCK_wit.msgKey
    trCK_wit.knows (fun _ => not_compWithout_of_noComp trCK_wit.noComp
      (trCK_nonCks_indices isNonCksExposure (fun _ _ _ _ => rfl)
        (fun ev h => by cases ev <;> simp_all [isAnyTRExposure, isNonCksExposure])))
    (hfs trCK trCK_wit.reach)

theorem not_ForwardSecrecy_compromisedWithoutCKr : ¬ ForwardSecrecyWithout (some .ckr) := fun hfs =>
  not_fsQuery_of_no_compromised (P := tracePredicatesWithout trCKr (some .ckr)) trCKr_msgKey
    (predKnows_of_msgKey trCKr_msgKey trCKr_knows_mkCKr)
    (fun _ => not_compWithout_of_noComp (noCompromise_of_evIdx trCKr_compromise_indices) trCKr_nonCkr_indices)
    (hfs trCKr trCKr_reach)

theorem not_ForwardSecrecy_compromisedWithoutMK : ¬ ForwardSecrecyWithout (some .mk) := fun hfs =>
  not_fsQuery_of_no_compromised (P := tracePredicatesWithout trMK (some .mk)) trMK_wit.msgKey
    trMK_wit.knows (fun _ => not_compWithout_of_noComp trMK_wit.noComp
      (trMK_nonMk_indices isNonMkExposure (fun _ _ _ _ => rfl)
        (fun ev h => by cases ev <;> simp_all [isAnyTRExposure, isNonMkExposure])))
    (hfs trMK trMK_wit.reach)

theorem not_ForwardSecrecy_compromisedWithoutHRC : ¬ ForwardSecrecyWithout (some .hrc) := fun hfs =>
  not_fsQuery_of_no_compromised (P := tracePredicatesWithout trHrcRk (some .hrc))
    trHrcRk_msgKey (predKnows_of_msgKey trHrcRk_msgKey trHrcRk_knows_mkHrcRk) (fun _ hc => by
      rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hne, _⟩ | ⟨_, _, h⟩
      · exact rest_of_withExpTR5 trHrcRk_trExposure_indices (.inl h)
      · exact rest_of_withExpTR5 trHrcRk_trExposure_indices (.inr (.inl h))
      · exact rest_of_withExpTR5 trHrcRk_trExposure_indices (.inr (.inr (.inl h)))
      · exact rest_of_withExpTR5 trHrcRk_trExposure_indices (.inr (.inr (.inr (.inl h))))
      · exact rest_of_withExpTR5 trHrcRk_trExposure_indices (.inr (.inr (.inr (.inr (.inl h)))))
      · exact hne rfl
      · exact not_logged trHrcRk_brokenDH_indices (e := PQXDHEvent.BrokenDH) rfl h)
    (hfs trHrcRk trHrcRk_reach)

private theorem trBDH_comp_of_withExpTR5 {k : Bytes} {rest : Prop}
    (hc : withExpTR5 trBDH k (HandshakeRootCompromised trBDH k ∨ rest)) : k = stA0.rk ∨ rest := by
  rcases hc with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨⟨keys, j, hhk, hkb⟩, hall⟩ | h
  · exact .inl (trBDH_exposedRK_eq h)
  · exact (not_tr_logged trBDH_nonRk_indices rfl h).elim
  · exact (not_tr_logged trBDH_nonRk_indices rfl h).elim
  · exact (not_tr_logged trBDH_nonRk_indices rfl h).elim
  · exact (not_tr_logged trBDH_nonRk_indices rfl h).elim
  · exact (trBDH_not_handshakeExcusedAt (hall keys j hhk hkb)).elim
  · exact .inr h

theorem not_PostCompromiseSecurity_compromisedWithoutBDH : ¬ PostCompromiseSecurityWithout (some .bdh) := fun hpcs =>
  not_pcsQuery_trBDH (P := tracePredicatesWithout trBDH (some .bdh)) trBDH_msgKey
    (predKnows_of_msgKey trBDH_msgKey trBDH_knows_mkBDH) trBDH_honestDH_dhsA (fun _ hc =>
      (trBDH_comp_of_withExpTR5 (rest := False) (by
        rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hne, _⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
        · exact (hne rfl).elim)).elim .inl False.elim)
    (hpcs trBDH trBDH_reach)

theorem fsQuery_compromisedWithoutBDH_iff (tr : ExecTrace) (hR : tr.Reachable reachability) :
    FSQueryP (tracePredicatesWithout tr (some .bdh)) ↔ FSQueryP (mkTestTracePredicates tr) :=
  fsQuery_without_dhsOrBdh hR .bdh (.inr rfl)

theorem forwardSecrecy_compromisedWithoutBDH_of_real (h : ForwardSecrecy) :
    ForwardSecrecyWithout (some .bdh) :=
  fun tr hR => (fsQuery_compromisedWithoutBDH_iff tr hR).mpr ((fsQuery_iff_test tr _).mp (h tr hR))

end TopLevelDisjuncts

/-! ## Sub-Disjuncts of `HandshakeRootCompromised` -/

section HandshakeRootCompromisedMutants

@[expose] def HandshakeRootCompromisedWith (HK : ExecTrace → Nat → HandshakeKeys → Prop)
    (HE : ExecTrace → Nat → Prop) (KB : HandshakeKeys → Bytes → Prop)
    (tr : ExecTrace) (k : Bytes) : Prop :=
  (∃ keys j, HK tr j keys ∧ KB keys k) ∧ (∀ keys j, HK tr j keys → KB keys k → HE tr j)

theorem handshakeRootCompromisedWith_real :
    HandshakeRootCompromisedWith HandshakeKeysAt HandshakeWasCompromisedAt
      (fun keys k => k = keys.rk ∨ k = keys.ck) = HandshakeRootCompromised := rfl

@[expose] def tracePredicatesWithHRC (HRC : ExecTrace → Bytes → Prop) (tr : ExecTrace) : TestTracePredicates :=
  let honestDH (d : Bytes) : Prop := (∃ s i, tr.EventLogged (TREvent.HonestDH s d i)) ∨
    (∃ me st idx, StateStoredAt me st idx tr ∧ st.dhs = d)
  { mkTestTracePredicates tr with
    Compromised := fun k => withExpTR5 tr k (HRC tr k ∨ (honestDH k ∧ tr.EventLogged PQXDHEvent.BrokenDH)) }

@[expose] def ForwardSecrecyWithHRC (HRC : ExecTrace → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → FSQueryP (tracePredicatesWithHRC HRC tr)

theorem tracePredicatesWithHRC_real (tr : ExecTrace) :
    tracePredicatesWithHRC HandshakeRootCompromised tr = mkTestTracePredicates tr := rfl

theorem forwardSecrecyWithHRC_real : ForwardSecrecyWithHRC HandshakeRootCompromised ↔ ForwardSecrecy := by
  simp only [ForwardSecrecyWithHRC, tracePredicatesWithHRC_real, ForwardSecrecy, fsQuery_iff_test]

@[expose] def HandshakeRootCompromised_withoutRk (tr : ExecTrace) (k : Bytes) : Prop :=
  HandshakeRootCompromisedWith HandshakeKeysAt HandshakeWasCompromisedAt (fun keys k => k = keys.ck) tr k

@[expose] def HandshakeRootCompromised_withoutCk (tr : ExecTrace) (k : Bytes) : Prop :=
  HandshakeRootCompromisedWith HandshakeKeysAt HandshakeWasCompromisedAt (fun keys k => k = keys.rk) tr k

@[expose] def HandshakeExcusedAt_withoutAlice (tr : ExecTrace) (j : Nat) : Prop :=
  ∃ b a ikB ikA spk pqpk opk ek ct keys,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) j ∧
      BobHandshakeWasCompromised b a ikB ikA spk pqpk opk j tr

@[expose] def HandshakeExcusedAt_withoutBob (tr : ExecTrace) (j : Nat) : Prop :=
  ∃ a b ikA ikB spk pqpk opk ek ct keys,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j ∧
      AliceHandshakeWasCompromised b ikB spk pqpk j tr

theorem handshakeExcusedAt_real (tr : ExecTrace) (j : Nat) :
    (HandshakeExcusedAt_withoutBob tr j ∨ HandshakeExcusedAt_withoutAlice tr j) =
      HandshakeWasCompromisedAt tr j := rfl

@[expose] def HandshakeRootCompromised_withoutAliceExcuse (tr : ExecTrace) (k : Bytes) : Prop :=
  HandshakeRootCompromisedWith HandshakeKeysAt HandshakeExcusedAt_withoutAlice
    (fun keys k => k = keys.rk ∨ k = keys.ck) tr k

@[expose] def HandshakeRootCompromised_withoutBobExcuse (tr : ExecTrace) (k : Bytes) : Prop :=
  HandshakeRootCompromisedWith HandshakeKeysAt HandshakeExcusedAt_withoutBob
    (fun keys k => k = keys.rk ∨ k = keys.ck) tr k

def HandshakeKeysAt_withoutAlice (tr : ExecTrace) (j : Nat) (keys : HandshakeKeys) : Prop :=
  ∃ b a ikB ikA spk pqpk opk ek ct,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) j

@[expose] def HandshakeKeysAt_withoutBob (tr : ExecTrace) (j : Nat) (keys : HandshakeKeys) : Prop :=
  ∃ a b ikA ikB spk pqpk opk ek ct,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j

theorem handshakeKeysAt_real (tr : ExecTrace) (j : Nat) (keys : HandshakeKeys) :
    (HandshakeKeysAt_withoutBob tr j keys ∨ HandshakeKeysAt_withoutAlice tr j keys) ↔
      HandshakeKeysAt tr j keys :=
  ⟨fun | .inl ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, h⟩ => ⟨a, b, ikA, ikB, spk, pqpk, opk, .inl ⟨ek, ct, h⟩⟩
       | .inr ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, h⟩ => ⟨a, b, ikA, ikB, spk, pqpk, opk, .inr ⟨ek, ct, h⟩⟩,
   fun ⟨a, b, ikA, ikB, spk, pqpk, opk, h⟩ => h.elim
     (fun ⟨ek, ct, h⟩ => .inl ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, h⟩)
     (fun ⟨ek, ct, h⟩ => .inr ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, h⟩)⟩

def HandshakeRootCompromised_withoutAliceKeys (tr : ExecTrace) (k : Bytes) : Prop :=
  HandshakeRootCompromisedWith HandshakeKeysAt_withoutAlice HandshakeWasCompromisedAt
    (fun keys k => k = keys.rk ∨ k = keys.ck) tr k

@[expose] def HandshakeRootCompromised_withoutBobKeys (tr : ExecTrace) (k : Bytes) : Prop :=
  HandshakeRootCompromisedWith HandshakeKeysAt_withoutBob HandshakeWasCompromisedAt
    (fun keys k => k = keys.rk ∨ k = keys.ck) tr k

abbrev ForwardSecrecy_hrcWithoutRk : Prop := ForwardSecrecyWithHRC HandshakeRootCompromised_withoutRk
abbrev ForwardSecrecy_hrcWithoutCk : Prop := ForwardSecrecyWithHRC HandshakeRootCompromised_withoutCk
abbrev ForwardSecrecy_hrcWithoutAliceExcuse : Prop := ForwardSecrecyWithHRC HandshakeRootCompromised_withoutAliceExcuse
abbrev ForwardSecrecy_hrcWithoutBobExcuse : Prop := ForwardSecrecyWithHRC HandshakeRootCompromised_withoutBobExcuse
abbrev ForwardSecrecy_hrcWithoutAliceKeys : Prop := ForwardSecrecyWithHRC HandshakeRootCompromised_withoutAliceKeys
abbrev ForwardSecrecy_hrcWithoutBobKeys : Prop := ForwardSecrecyWithHRC HandshakeRootCompromised_withoutBobKeys

private theorem compWithHRC_imp_hrc_of_no_tr_no_bdh {HRC : ExecTrace → Bytes → Prop}
    {tr : ExecTrace} {k : Bytes} (htr : trEvIdx tr isAnyTRExposure = [])
    (hbdh : evIdx tr isBrokenDH = []) (hc : (tracePredicatesWithHRC HRC tr).Compromised k) : HRC tr k :=
  (rest_of_withExpTR5 htr hc).elim id fun ⟨_, h⟩ =>
    (not_logged hbdh (e := PQXDHEvent.BrokenDH) rfl h).elim

theorem not_ForwardSecrecy_hrcWithoutRk : ¬ ForwardSecrecy_hrcWithoutRk := by
  intro hfs
  have hcomp_ck : ∀ k, (tracePredicatesWithHRC HandshakeRootCompromised_withoutRk trHrcRk).Compromised k →
      k = trIKB_out.keys.ck := fun _ hc => by
    rcases compWithHRC_imp_hrc_of_no_tr_no_bdh trHrcRk_trExposure_indices trHrcRk_brokenDH_indices hc with
      ⟨⟨_, _, hhk, rfl⟩, _⟩
    exact congrArg HandshakeKeys.ck (handshakeKeysAt_of_aliceSingleton trHrcRk_aliceDone_indices
      trHrcRk_bobDone_indices trHrcRk_aliceDone_at hhk).2
  obtain ⟨ikm₀, hikm₀⟩ : ∃ ikm, trIKB_out.keys = pqxdhKdf ikm := ⟨_, rfl⟩
  have hck_eq := congrArg HandshakeKeys.ck hikm₀
  have hrk_eq := congrArg HandshakeKeys.rk hikm₀
  rcases hfs trHrcRk trHrcRk_reach mkHrcRk trHrcRk_msgKey
      (predKnows_of_msgKey trHrcRk_msgKey trHrcRk_knows_mkHrcRk) with
    hc | ⟨ck, ⟨_, heq⟩, hc⟩ | ⟨rk, _, ⟨rk', pk, sk, hdesc, rfl⟩, ⟨_, heq⟩, hc⟩
  · have h1 := hcomp_ck mkHrcRk hc; rw [hck_eq] at h1; exact pqxdhKdf_ck_ne_kdfCk_snd ikm₀ _ h1.symm
  · have h1 := hcomp_ck ck hc; rw [h1, hck_eq] at heq
    exact pqxdhKdf_ck_ne_createChain_snd ikm₀ _ _ _
      (chainKeyAt_root_inj (n₁ := 0) (isChainRoot_createChain_snd _ _ _)
        (isChainRoot_pqxdhKdf_ck ikm₀) (kdfCk_snd_inj heq)).1.symm
  · have h1 := hcomp_ck rk hc
    have hrk' : trIKB_out.keys.rk = rk' := createChain_snd_inj
      (chainKeyAt_root_inj (n₁ := 0) (isChainRoot_createChain_snd _ _ _)
        (isChainRoot_createChain_snd rk' pk sk) (kdfCk_snd_inj heq)).1
    rw [h1, hck_eq, ← hrk', hrk_eq] at hdesc
    exact (pqxdhKdf_rk_ne_ck ikm₀ ikm₀) (eq_of_rootDescends_pqxdhKdf_rk hdesc).symm

theorem not_ForwardSecrecy_hrcWithoutCk : ¬ ForwardSecrecy_hrcWithoutCk := by
  intro hfs
  have hcomp_rk : ∀ k, (tracePredicatesWithHRC HandshakeRootCompromised_withoutCk trHrcCk).Compromised k →
      k = trIKB_out.keys.rk := fun _ hc => by
    rcases compWithHRC_imp_hrc_of_no_tr_no_bdh trHrcCk_trExposure_indices trHrcCk_brokenDH_indices hc with
      ⟨⟨_, _, hhk, rfl⟩, _⟩
    exact congrArg HandshakeKeys.rk (handshakeKeysAt_of_aliceSingleton trHrcCk_aliceDone_indices
      trHrcCk_bobDone_indices trHrcCk_aliceDone_at hhk).2
  obtain ⟨ikm₀, hikm₀⟩ : ∃ ikm, trIKB_out.keys = pqxdhKdf ikm := ⟨_, rfl⟩
  have hck_eq := congrArg HandshakeKeys.ck hikm₀
  have hrk_eq := congrArg HandshakeKeys.rk hikm₀
  rcases hfs trHrcCk trHrcCk_reach mkHrcCk trHrcCk_msgKey
      (predKnows_of_msgKey trHrcCk_msgKey trHrcCk_knows_mkHrcCk) with
    hc | ⟨ck, ⟨_, heq⟩, hc⟩ | ⟨_, _, ⟨rk', pk, sk, _, rfl⟩, ⟨_, heq⟩, _⟩
  · have h1 := hcomp_rk mkHrcCk hc; rw [hrk_eq] at h1; exact pqxdhKdf_rk_ne_kdfCk_snd ikm₀ _ h1.symm
  · have h1 := hcomp_rk ck hc; rw [h1, hrk_eq] at heq
    exact (pqxdhKdf_rk_ne_ck ikm₀ ikm₀)
      (chainKeyAt_root_inj (n₁ := 0) (isChainRoot_pqxdhKdf_ck ikm₀) (isChainRoot_pqxdhKdf_rk ikm₀)
        (by rw [← hck_eq]; exact kdfCk_snd_inj heq)).1.symm
  · exact pqxdhKdf_ck_ne_createChain_snd ikm₀ rk' pk sk
      (chainKeyAt_root_inj (n₁ := 0) (isChainRoot_pqxdhKdf_ck ikm₀)
        (isChainRoot_createChain_snd rk' pk sk) (by rw [← hck_eq]; exact kdfCk_snd_inj heq)).1

private theorem trIKA_brokenDH_nil : evIdx trIKA isBrokenDH = [] :=
  witIKA_bundle.1.evIdx_eq (fun e h => by cases e <;> simp_all [isBrokenDH, isCompromise])

private theorem not_fs_hrc_of_empty {HRC : ExecTrace → Bytes → Prop} {tr : ExecTrace} {mk : Bytes}
    (hR : tr.Reachable reachability) (hmk : (mkTestTracePredicates tr).MessageKey mk)
    (hk : mk.AttackerKnows tr) (htr : trEvIdx tr isAnyTRExposure = []) (hbdh : evIdx tr isBrokenDH = [])
    (hno : ∀ k, ¬ HRC tr k) : ¬ ForwardSecrecyWithHRC HRC := fun hfs =>
  not_fsQuery_of_no_compromised (P := tracePredicatesWithHRC HRC tr) hmk (predKnows_of_msgKey hmk hk)
    (fun k hc => hno k (compWithHRC_imp_hrc_of_no_tr_no_bdh htr hbdh hc)) (hfs tr hR)

theorem not_ForwardSecrecy_hrcWithoutAliceExcuse : ¬ ForwardSecrecy_hrcWithoutAliceExcuse :=
  not_fs_hrc_of_empty trHrcRk_reach trHrcRk_msgKey trHrcRk_knows_mkHrcRk trHrcRk_trExposure_indices
    trHrcRk_brokenDH_indices fun _ ⟨⟨keys, j, hhk, hkb⟩, hall⟩ =>
      let ⟨_, _, _, _, _, _, _, _, _, _, hj, _⟩ := hall keys j hhk hkb
      not_logged trHrcRk_bobDone_indices (e := PQXDHEvent.BobDone ..) rfl ⟨j, hj⟩

theorem not_ForwardSecrecy_hrcWithoutBobExcuse : ¬ ForwardSecrecy_hrcWithoutBobExcuse :=
  not_fs_hrc_of_empty witIKA_bundle.1.reach trIKA_msgKey trIKA_knows_mkIKA witIKA_bundle.1.trExpNil
    trIKA_brokenDH_nil fun _ ⟨⟨keys, j, hhk, hkb⟩, hall⟩ =>
      let ⟨_, _, _, _, _, _, _, _, _, _, hj, _⟩ := hall keys j hhk hkb
      not_logged witIKA_bundle.2.2.2 (e := PQXDHEvent.AliceDone ..) rfl ⟨j, hj⟩

theorem not_ForwardSecrecy_hrcWithoutAliceKeys : ¬ ForwardSecrecy_hrcWithoutAliceKeys :=
  not_fs_hrc_of_empty trHrcRk_reach trHrcRk_msgKey trHrcRk_knows_mkHrcRk trHrcRk_trExposure_indices
    trHrcRk_brokenDH_indices fun _ ⟨⟨_, j, ⟨_, _, _, _, _, _, _, _, _, hj⟩, _⟩, _⟩ =>
      not_logged trHrcRk_bobDone_indices (e := PQXDHEvent.BobDone ..) rfl ⟨j, hj⟩

theorem not_ForwardSecrecy_hrcWithoutBobKeys : ¬ ForwardSecrecy_hrcWithoutBobKeys :=
  not_fs_hrc_of_empty witIKA_bundle.1.reach trIKA_msgKey trIKA_knows_mkIKA witIKA_bundle.1.trExpNil
    trIKA_brokenDH_nil fun _ ⟨⟨_, j, ⟨_, _, _, _, _, _, _, _, _, hj⟩, _⟩, _⟩ =>
      not_logged witIKA_bundle.2.2.2 (e := PQXDHEvent.AliceDone ..) rfl ⟨j, hj⟩

end HandshakeRootCompromisedMutants

/-! ## Sub-Disjuncts of `honestDH` Inside `Compromised` -/

section BrokenDHHonestMutants

@[expose] def tracePredicatesWithBDH (HDH : ExecTrace → Bytes → Prop) (tr : ExecTrace) : TestTracePredicates :=
  { mkTestTracePredicates tr with
    Compromised := fun k => withExpTR5 tr k (HandshakeRootCompromised tr k ∨ (HDH tr k ∧ tr.EventLogged PQXDHEvent.BrokenDH)) }

@[expose] def HonestDHEventOnly (tr : ExecTrace) (d : Bytes) : Prop :=
  ∃ s i, tr.EventLogged (TREvent.HonestDH s d i)

@[expose] def HonestDHStoredOnly (tr : ExecTrace) (d : Bytes) : Prop :=
  ∃ me st idx, StateStoredAt me st idx tr ∧ st.dhs = d

theorem honestDH_real (tr : ExecTrace) (d : Bytes) :
    (HonestDHEventOnly tr d ∨ HonestDHStoredOnly tr d) = (mkTestTracePredicates tr).HonestDH d := rfl

theorem tracePredicatesWithBDH_real (tr : ExecTrace) :
    tracePredicatesWithBDH (fun tr d => HonestDHEventOnly tr d ∨ HonestDHStoredOnly tr d) tr =
      mkTestTracePredicates tr := rfl

@[expose] def ForwardSecrecyWithBDH (HDH : ExecTrace → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → FSQueryP (tracePredicatesWithBDH HDH tr)

@[expose] def PostCompromiseSecurityWithBDH (HDH : ExecTrace → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → PCSQueryP (tracePredicatesWithBDH HDH tr)

theorem forwardSecrecyWithBDH_real :
    ForwardSecrecyWithBDH (fun tr d => HonestDHEventOnly tr d ∨ HonestDHStoredOnly tr d) ↔ ForwardSecrecy := by
  simp only [ForwardSecrecyWithBDH, tracePredicatesWithBDH_real, ForwardSecrecy, fsQuery_iff_test]

theorem postCompromiseSecurityWithBDH_real :
    PostCompromiseSecurityWithBDH (fun tr d => HonestDHEventOnly tr d ∨ HonestDHStoredOnly tr d) ↔
      PostCompromiseSecurity := by
  simp only [PostCompromiseSecurityWithBDH, tracePredicatesWithBDH_real, PostCompromiseSecurity, pcsQuery_iff_test]

theorem compromised_bdhStoredOnly_iff (tr : ExecTrace) (hR : tr.Reachable reachability) (k : Bytes) :
    (tracePredicatesWithBDH HonestDHStoredOnly tr).Compromised k ↔ (mkTestTracePredicates tr).Compromised k := by
  have hhdh : HonestDHStoredOnly tr k ↔ (HonestDHEventOnly tr k ∨ HonestDHStoredOnly tr k) :=
    ⟨Or.inr, fun h => h.elim (fun ⟨_, _, hev⟩ => honestDH_event_imp_stored hR hev) id⟩
  exact or_congr_right <| or_congr_right <| or_congr_right <| or_congr_right <| or_congr_right <|
    or_congr_right (and_congr_left fun _ => hhdh)

theorem fsQuery_bdhStoredOnly_iff (tr : ExecTrace) (hR : tr.Reachable reachability) :
    FSQueryP (tracePredicatesWithBDH HonestDHStoredOnly tr) ↔ FSQueryP (mkTestTracePredicates tr) :=
  ⟨fsQuery_mono_compromised (fun _ => id) (fun _ => id) (fun k => (compromised_bdhStoredOnly_iff tr hR k).mp),
   fsQuery_mono_compromised (fun _ => id) (fun _ => id) (fun k => (compromised_bdhStoredOnly_iff tr hR k).mpr)⟩

theorem pcsQuery_bdhStoredOnly_iff (tr : ExecTrace) (hR : tr.Reachable reachability) :
    PCSQueryP (tracePredicatesWithBDH HonestDHStoredOnly tr) ↔ PCSQueryP (mkTestTracePredicates tr) :=
  ⟨pcsQuery_mono_compromised (fun _ => id) (fun _ => id) (fun _ => id) (fun k => (compromised_bdhStoredOnly_iff tr hR k).mp),
   pcsQuery_mono_compromised (fun _ => id) (fun _ => id) (fun _ => id) (fun k => (compromised_bdhStoredOnly_iff tr hR k).mpr)⟩

theorem forwardSecrecy_bdhStoredOnly_of_real (h : ForwardSecrecy) : ForwardSecrecyWithBDH HonestDHStoredOnly :=
  fun tr hR => (fsQuery_bdhStoredOnly_iff tr hR).mpr ((fsQuery_iff_test tr _).mp (h tr hR))

theorem postCompromiseSecurity_bdhStoredOnly_of_real (h : PostCompromiseSecurity) :
    PostCompromiseSecurityWithBDH HonestDHStoredOnly :=
  fun tr hR => (pcsQuery_bdhStoredOnly_iff tr hR).mpr ((pcsQuery_iff_test tr _).mp (h tr hR))

theorem not_PostCompromiseSecurity_bdhEventOnly : ¬ PostCompromiseSecurityWithBDH HonestDHEventOnly := fun hpcs =>
  not_pcsQuery_trBDH (P := tracePredicatesWithBDH HonestDHEventOnly trBDH) trBDH_msgKey
    (predKnows_of_msgKey trBDH_msgKey trBDH_knows_mkBDH) trBDH_honestDH_dhsA
    (fun _ hc => (trBDH_comp_of_withExpTR5 hc).imp id fun ⟨⟨_, _, h⟩, _⟩ => trBDH_honestDHEv_eq h)
    (hpcs trBDH trBDH_reach)

end BrokenDHHonestMutants

/-! ## Strictness of Session-Scoped `HandshakeRootCompromised` -/

section B6TightBob

def HandshakeRootCompromised_old_bob (tr : ExecTrace) (k : Bytes) : Prop :=
  ∃ keys j, HandshakeKeysAt tr j keys ∧ HandshakeWasCompromisedAt tr j ∧ (k = keys.rk ∨ k = keys.ck)

private theorem eventLoggedAt_unique_pqxdh {tr : ExecTrace} {e₁ e₂ : PQXDHEvent} {j : Nat}
    (h₁ : tr.EventLoggedAt e₁ j) (h₂ : tr.EventLoggedAt e₂ j) : e₁ = e₂ := by
  rw [Trace.EventLoggedAt_eq_getEventAt] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)

theorem b6_tight_bob_strict : ∃ (tr : ExecTrace) (keys : HandshakeKeys) (a b c : Participant)
      (ikA' ikB' spk pqpk ek ct : Bytes) (jCompB jA jB : Nat),
      tr.Reachable reachability ∧
      tr.EventLoggedAt (PQXDHEvent.CompromisedIK b ikB') jCompB ∧ jCompB < jA ∧
      tr.EventLoggedAt (PQXDHEvent.AliceDone a c ikA' ikB' spk pqpk none ek ct keys) jA ∧
      HandshakeWasCompromisedAt tr jA ∧
      tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB' ikA' spk pqpk none ek ct keys) jB ∧
      ¬ HandshakeWasCompromisedAt tr jB ∧
      (HandshakeRootCompromised_old_bob tr keys.rk ∧ ¬ HandshakeRootCompromised tr keys.rk) ∧
      (HandshakeRootCompromised_old_bob tr keys.ck ∧ ¬ HandshakeRootCompromised tr keys.ck) ∧
      ((tracePredicatesWithHRC HandshakeRootCompromised_old_bob tr).Compromised keys.rk ∧
        ¬ CompromisedKey tr keys.rk) ∧
      ((tracePredicatesWithHRC HandshakeRootCompromised_old_bob tr).Compromised keys.ck ∧
        ¬ CompromisedKey tr keys.ck) := by
  obtain ⟨w, hA, hB⟩ := witAlias_bundle
  have hCompB := w.compLogged _ (.head _)
  have hCompC := w.compLogged _ (.tail _ (.head _))
  have hCompEq : ∀ {e j}, trAlias.EventLoggedAt e j → isCompromise e = true →
      e = .CompromisedIK "bob" (dhPk ikB) ∨ e = .CompromisedIK "carol" (dhPk ikB) := by
    intro e j hj hp
    have hm := mem_evIdx hj hp
    rw [w.compIdx] at hm; simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inl (eventLoggedAt_unique_pqxdh hj hCompB)
    · exact .inr (eventLoggedAt_unique_pqxdh hj hCompC)
  have hExcA : HandshakeWasCompromisedAt trAlias 31 :=
    .inl ⟨"alice", "carol", dhPk ikA, dhPk ikB, dhPk spkB, DY.PQKem.kemPk pqskB, none,
      trAlias_out.ek, trAlias_out.ct, trAlias_keys, hA, .inl ⟨25, hCompC, .inl (by decide)⟩⟩
  have hNotB : ¬ HandshakeWasCompromisedAt trAlias 44 := by
    rintro (⟨_, _, _, _, _, _, _, _, _, _, h44, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h44, hc⟩)
    · cases eventLoggedAt_unique_pqxdh h44 hB
    · cases eventLoggedAt_unique_pqxdh h44 hB
      rcases hc with (⟨j, hj, _⟩ | ⟨j, hj, _⟩ | ⟨j, hj, _⟩) | ⟨_, ⟨j, hj⟩, _⟩ | ⟨⟨j, hj⟩, _⟩
      · rcases hCompEq hj rfl with h | h <;> (injection h with hp _; exact absurd hp (by decide))
      all_goals rcases hCompEq hj rfl with h | h <;> cases h
  have hhk31 : HandshakeKeysAt trAlias 31 trAlias_keys := ⟨_, _, _, _, _, _, _, .inl ⟨_, _, hA⟩⟩
  have hhk44 : HandshakeKeysAt trAlias 44 trAlias_keys := ⟨_, _, _, _, _, _, _, .inr ⟨_, _, hB⟩⟩
  have hbdh : evIdx trAlias isBrokenDH = [] :=
    w.evIdx_eq (fun e h => by cases e <;> simp_all [isBrokenDH, isCompromise])
  have hnoRk : ¬ HandshakeRootCompromised trAlias trAlias_keys.rk :=
    fun ⟨_, hall⟩ => hNotB (hall trAlias_keys 44 hhk44 (.inl rfl))
  have hnoCk : ¬ HandshakeRootCompromised trAlias trAlias_keys.ck :=
    fun ⟨_, hall⟩ => hNotB (hall trAlias_keys 44 hhk44 (.inr rfl))
  have holdRk : HandshakeRootCompromised_old_bob trAlias trAlias_keys.rk := ⟨trAlias_keys, 31, hhk31, hExcA, .inl rfl⟩
  have holdCk : HandshakeRootCompromised_old_bob trAlias trAlias_keys.ck := ⟨trAlias_keys, 31, hhk31, hExcA, .inr rfl⟩
  exact ⟨trAlias, trAlias_keys, "alice", "bob", "carol", dhPk ikA, dhPk ikB, dhPk spkB,
    DY.PQKem.kemPk pqskB, trAlias_out.ek, trAlias_out.ct, 22, 31, 44, w.reach, hCompB, by decide,
    hA, hExcA, hB, hNotB, ⟨holdRk, hnoRk⟩, ⟨holdCk, hnoCk⟩,
    ⟨.inr (.inr (.inr (.inr (.inr (.inl holdRk))))),
      fun hc => hnoRk (compWithHRC_imp_hrc_of_no_tr_no_bdh w.trExpNil hbdh hc)⟩,
    ⟨.inr (.inr (.inr (.inr (.inr (.inl holdCk))))),
      fun hc => hnoCk (compWithHRC_imp_hrc_of_no_tr_no_bdh w.trExpNil hbdh hc)⟩⟩

end B6TightBob

end Symbolic.Proofs.Tests.Model.ExplanationTightness.Compromised
