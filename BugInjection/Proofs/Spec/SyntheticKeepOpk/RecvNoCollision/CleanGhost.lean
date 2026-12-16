/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanVis
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RealSetup
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network

/-!
# Clean Ghost Construction, `GhostWF`, and Real-Primitive Public-Key/Kyber Evaluation (`CleanGhost.lean`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost

open scoped DY.Libsignal.Composed
open DY (Bytes Trace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost VisEntry PreKeyFields PreKeyRep
   gamma clamp slice randTerm rngEntry kyberCoinEntries setupRandomsAt setupPublic secretBytes
   GhostAndSemMatchSetup GhostWF stepView runTrace runWrapped)
open DY.Libsignal.Composed.Refinement.Cli (serializeAddresses aliceUuid bobUuid)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd NetE)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (t4Opk t5Opk pqskB oOpk mhOpk t4Opk_length t7Opk_length)
open Symbolic.Swarm.CREF.TR (gamma_rand gamma_litByte gamma_concat gamma_dhPk)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberPk compKyberSk)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0
  (keepOpkSecretIdx keepOpkPubOfIdx keepOpkLookupPub keepOpkKyberE0 keepOpkKyberE1)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup (keepOpkCompFitsRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
  (KyberMismatchOn StepReadsBobStartMismatch kemEncap_fst_inj
   interp_x25519Pub_of_secretIdx kyberEncapsDecaps_row0 kyberEncapsDecaps_row1)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 ev ev0In_eq ev0Coins_eq ev2Coins_eq ev3Coins_eq ev5Coins_eq
   ev0KyberEnt ev0KyberEnt_eq ev3KyberEnt ev3KyberEnt_eq
   ev0_coins_base ev3_coins_base ev1_facts ev2_facts ev4_facts)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens append_len le_append_of_le at?_mono at?_append_at
   cleanCallSteps ssClean trClean2 o2Clean cleanPreKeyRep runTrace_ssClean_eqs setupPublic_eqs)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis
  (visClean visClean_succ stepView_s0 stepView_s1 stepView_s2 stepView_s3 stepView_s4)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon

attribute [local irreducible] WitnessParse.ev

/-! ## 1. Unpacking `keepOpkCompFitsRealPinned` -/

structure FitFacts (r : ProtocolSetup) : Prop where
  wf : ProtocolSetupWF r
  alice_eq : r.alice = "alice"
  bob_eq : r.bob = "bob"
  withOpk_eq : r.withOpk = true
  opkId_eq : r.opkId = 3#32
  spkId_eq : r.spkId = 7#32
  kpkId_eq : r.kpkId = 9#32
  regIdA_eq : r.regIdA = w0.regIdA
  regIdB_eq : r.regIdB = w0.regIdB
  sec0_eq : secretBytes r 0 = w0.aliceId
  sec1_eq : secretBytes r 1 = w0.bobId
  sec2_eq : secretBytes r 2 = w0.spk
  sec3_eq : secretBytes r 3 = fillFresh 11 64
  sec4_eq : secretBytes r 4 = fillFresh 16 64
  sec5_eq : secretBytes r 5 = fillFresh 17 64
  sec6_eq : secretBytes r 6 = w0.opk
  pub5_eq : r.opaqueBytes (setupPublic r 5) = w0.spkSig
  pub6_eq : r.opaqueBytes (setupPublic r 6) = w0.kyberPk
  pub7_eq : r.opaqueBytes (setupPublic r 7) = w0.kyberPkSig
  kyberSec_eq : r.kyberSecB = w0.kyberSec

theorem r_facts_of_fit {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : keepOpkCompFitsRealPinned iw r) : FitFacts r :=
  ⟨hfit.1.1.1, hfit.2.2.1, hfit.2.2.2, hfit.1.1.2.1.1, hfit.1.1.2.1.2.1,
   hfit.1.1.2.2.2.2.1, hfit.1.1.2.2.2.2.2.1, hfit.1.1.2.2.1, hfit.1.1.2.2.2.1,
   hfit.1.1.2.2.2.2.2.2.1, hfit.1.1.2.2.2.2.2.2.2.1, hfit.1.1.2.2.2.2.2.2.2.2.1,
   hfit.2.1.1, hfit.2.1.2.1, hfit.2.1.2.2, hfit.1.1.2.1.2.2,
   hfit.1.1.2.2.2.2.2.2.2.2.2.1, hfit.1.1.2.2.2.2.2.2.2.2.2.2.1,
   hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem setupRandomsAt_of_fit {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : keepOpkCompFitsRealPinned iw r) :
    setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64), (22, 32)] := by
  have hf := r_facts_of_fit hfit
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r (by rw [hf.alice_eq, hf.bob_eq]; decide)
  rw [hf.withOpk_eq] at h; simpa using h

/-! ## 2. Clean Ghost `gClean` and Lookup Equations -/

abbrev pqAddrBytes : HwBytes := serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩

def gClean (r : ProtocolSetup) (_cls : Nat → Nat) : Ghost where
  σ ts n :=
    if ts < 26 then r.fresh ts n
    else if ts = 26 then slice (ev 0).coins 0 32
    else if ts = 27 then ev0KyberEnt
    else if ts = 28 then slice (ev 0).coins 160 32
    else if ts = 35 then (ev 1).input
    else if ts = 36 then (ev 1).coins.take n
    else if ts = 42 then (ev 2).coins.take 32
    else if ts = 52 then slice (ev 3).coins 0 32
    else if ts = 53 then ev3KyberEnt
    else if ts = 54 then slice (ev 3).coins 160 32
    else if ts = 61 then (ev 4).input
    else if ts = 62 then (ev 4).coins.take n
    else r.fresh ts n
  addr _ := pqAddrBytes

theorem gClean_sigma_lt26 (r : ProtocolSetup) (cls : Nat → Nat) {ts n : Nat} (h : ts < 26) :
    (gClean r cls).σ ts n = r.fresh ts n := by simp [gClean, h]
theorem gClean_sigma_26 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 26 n = slice (ev 0).coins 0 32 := rfl
theorem gClean_sigma_27 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 27 n = ev0KyberEnt := rfl
theorem gClean_sigma_28 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 28 n = slice (ev 0).coins 160 32 := rfl
theorem gClean_sigma_35 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 35 n = (ev 1).input := rfl
theorem gClean_sigma_36 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 36 n = (ev 1).coins.take n := rfl
theorem gClean_sigma_42 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 42 n = (ev 2).coins.take 32 := rfl
theorem gClean_sigma_52 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 52 n = slice (ev 3).coins 0 32 := rfl
theorem gClean_sigma_53 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 53 n = ev3KyberEnt := rfl
theorem gClean_sigma_54 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 54 n = slice (ev 3).coins 160 32 := rfl
theorem gClean_sigma_61 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 61 n = (ev 4).input := rfl
theorem gClean_sigma_62 (r : ProtocolSetup) (cls : Nat → Nat) (n : Nat) :
    (gClean r cls).σ 62 n = (ev 4).coins.take n := rfl
theorem gClean_addr (r : ProtocolSetup) (cls : Nat → Nat) (w : Bytes) :
    (gClean r cls).addr w = pqAddrBytes := rfl

/-! ## 3. `GhostAndSemMatchSetup` and `GhostWF` on `gClean` -/

abbrev gamma_KemPk := @PeelAgreeKit.gamma_KemPk
abbrev gamma_Sign := @PeelAgreeKit.gamma_Sign

theorem gamma_randTerm_pos {i : CryptoProofLib.Refinement.ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts n : Nat} (hn : n ≠ 0) :
    gamma i S g (randTerm ts n) = g.σ ts n :=
  EncMsgRepKit.gamma_randTerm_ne_zero i S g hn

theorem ghostAndSemMatchSetup_gClean {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} (cls : Nat → Nat)
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hCompat : GhostAndSemMatchSetup iw.1 r S g) :
    GhostAndSemMatchSetup iw.1 r S (gClean r cls) := by
  have hf := r_facts_of_fit hfit
  have hNe : r.alice ≠ r.bob := by rw [hf.alice_eq, hf.bob_eq]; decide
  have hrandAt := setupRandomsAt_of_fit hfit
  have hc1 : ∀ p ∈ setupRandomsAt r, (gClean r cls).σ p.1 p.2 = r.fresh p.1 p.2 := by
    rw [hrandAt]; intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact gClean_sigma_lt26 r cls (by decide)
  have hsig : ∀ ts n,
      (ts, n) ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64), (22, 32)] →
      n ≠ 0 → gamma iw.1 S (gClean r cls) (randTerm ts n) = gamma iw.1 S g (randTerm ts n) :=
    fun ts n hm hn => by
      have hm' : (ts, n) ∈ setupRandomsAt r := hrandAt ▸ hm
      rw [gamma_randTerm_pos hn, gamma_randTerm_pos hn]
      exact (hc1 (ts, n) hm').trans (hCompat.1 (ts, n) hm').symm
  refine ⟨hc1, fun t ht => ?_, hCompat.2.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [← hCompat.2.1 r.spkSigTerm (by simp), show r.spkSigTerm = setupPublic r 5 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe]; unfold DY.Libsignal.PQXDH.encodeEC
    rw [gamma_Sign, gamma_Sign, gamma_concat, gamma_concat, gamma_litByte, gamma_litByte,
        gamma_dhPk, gamma_dhPk, hsig 5 32 (by decide) (by decide),
        hsig 11 64 (by decide) (by decide), hsig 10 32 (by decide) (by decide)]
  · rw [← hCompat.2.1 r.pqpkPubTerm (by simp), show r.pqpkPubTerm = setupPublic r 6 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe, gamma_KemPk, gamma_KemPk,
        hsig 16 64 (by decide) (by decide)]
  · rw [← hCompat.2.1 r.pqpkSigTerm (by simp), show r.pqpkSigTerm = setupPublic r 7 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe]; unfold DY.Libsignal.PQXDH.encodeKEM
    rw [gamma_Sign, gamma_Sign, gamma_concat, gamma_concat, gamma_litByte, gamma_litByte,
        gamma_KemPk, gamma_KemPk, hsig 5 32 (by decide) (by decide),
        hsig 17 64 (by decide) (by decide), hsig 16 64 (by decide) (by decide)]

theorem ghostWF_visClean {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {cls : Nat → Nat} {m : Nat} (hfit : keepOpkCompFitsRealPinned iw r)
    (hv : ValidCoinLens cls) (hm : m ≤ 5) :
    GhostWF (gClean r cls) (visClean r cls m) := by
  have hf := r_facts_of_fit hfit
  obtain ⟨ht0, ht1, ht2, ht3, ht4, _⟩ := runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq
  have hrandInj : ∀ {a b c d : Nat}, randTerm a b = randTerm c d → a = c ∧ b = d := fun h =>
    let h' := DY.BytesView.pack_inj.mp h
    ⟨congrArg DY.Random.Random.timestamp h', congrArg DY.Random.Random.size h'⟩
  have mkInit : ∀ {inp : VisEntry} {ts0 anc : Nat}, inp.kind ≠ .rng → inp.kind ≠ .send →
      ((gClean r cls).σ ts0 32).length = 32 → ((gClean r cls).σ (ts0 + 1) 32).length = 32 →
      ((gClean r cls).σ (ts0 + 2) 32).length = 32 →
      (∀ v ∈ inp :: rngEntry (randTerm ts0 32) ::
          (kyberCoinEntries (randTerm (ts0 + 1) 32) ++
            [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := some anc }]),
        v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → ((gClean r cls).σ ts n).length = n) ∧
      (∀ v ∈ inp :: rngEntry (randTerm ts0 32) ::
          (kyberCoinEntries (randTerm (ts0 + 1) 32) ++
            [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := some anc }]),
        v.kind = .send → v.layout ≠ .whisper) := fun h1 h2 l0 l1 l2 =>
    ⟨fun _ hv hk _ _ _ hm => by
       simp only [kyberCoinEntries, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv
       rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | rfl
       · exact absurd hk h1
       all_goals (obtain ⟨rfl, rfl⟩ := hrandInj (List.mem_singleton.mp hm); assumption),
     fun _ hv hk => by
       simp only [kyberCoinEntries, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false, rngEntry] at hv
       rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | rfl; · exact absurd hk h2
       all_goals cases hk⟩
  have mkSR : ∀ {inp out : VisEntry} (ts cl : Nat), inp.kind ≠ .rng → inp.kind ≠ .send →
      out.kind ≠ .rng → out.layout ≠ .whisper → (cl ≠ 0 → ((gClean r cls).σ ts cl).length = cl) →
      (∀ v ∈ inp :: ((if cl != 0 then [rngEntry (randTerm ts cl)] else []) ++ [out]),
        v.kind = .rng → ∀ ts' n', n' ≠ 0 → randTerm ts' n' ∈ v.terms → ((gClean r cls).σ ts' n').length = n') ∧
      (∀ v ∈ inp :: ((if cl != 0 then [rngEntry (randTerm ts cl)] else []) ++ [out]),
        v.kind = .send → v.layout ≠ .whisper) := fun ts cl h1 h2 h3 h4 hlen =>
    ⟨fun _ hv hk _ _ _ hm => by
       by_cases h0 : cl = 0 <;> simp only [h0, bne_self_eq_false, bne_iff_ne, ne_eq, not_false_eq_true,
         Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at hv
       · rcases hv with rfl | rfl; exacts [absurd hk h1, absurd hk h3]
       · rcases hv with rfl | rfl | rfl
         · exact absurd hk h1
         · obtain ⟨rfl, rfl⟩ := hrandInj (List.mem_singleton.mp hm); exact hlen h0
         · exact absurd hk h3,
     fun _ hv hk => by
       by_cases h0 : cl = 0 <;> simp only [h0, bne_self_eq_false, bne_iff_ne, ne_eq, not_false_eq_true,
         Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at hv
       · rcases hv with rfl | rfl; exacts [absurd hk h2, h4]
       · rcases hv with rfl | rfl | rfl; exacts [absurd hk h2, (by cases hk), h4]⟩
  have hstep : ∀ k < 5, ∀ s, (cleanCallSteps cls)[k]? = some s →
      (∀ v ∈ stepView s (runTrace r (ssClean cls k)) (runWrapped (ev k)),
        v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → ((gClean r cls).σ ts n).length = n) ∧
      (∀ v ∈ stepView s (runTrace r (ssClean cls k)) (runWrapped (ev k)),
        v.kind = .send → v.layout ≠ .whisper) := fun k hk s hs => by
    match k with
    | 0 =>
      injection hs with hs; subst hs; rw [ht0, stepView_s0]
      exact mkInit (fun h => by cases h) (fun h => by cases h)
        (by rw [gClean_sigma_26]; simp [slice, ev0_coins_base.1])
        (by rw [gClean_sigma_27]; exact ev0_coins_base.2.1)
        (by rw [gClean_sigma_28]; simp [slice, ev0_coins_base.1])
    | 1 =>
      injection hs with hs; subst hs; rw [ht1, ev1_facts.2.2.2.2, stepView_s1]
      exact mkSR _ _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) fun _ => by
        rw [gClean_sigma_36]; exact List.length_take_of_le (by have := ev1_facts.2.2.2.1; rcases hv.1 with h | h | h <;> omega)
    | 2 =>
      injection hs with hs; subst hs; rw [ht2, stepView_s2]
      exact mkSR _ 32 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) fun _ => by
        rw [gClean_sigma_42]; exact List.length_take_of_le (by have := ev2_facts.2.2.1; omega)
    | 3 =>
      injection hs with hs; subst hs; rw [ht3, stepView_s3]
      exact mkInit (fun h => by cases h) (fun h => by cases h)
        (by rw [gClean_sigma_52]; simp [slice, ev3_coins_base.1])
        (by rw [gClean_sigma_53]; exact ev3_coins_base.2.1)
        (by rw [gClean_sigma_54]; simp [slice, ev3_coins_base.1])
    | 4 =>
      injection hs with hs; subst hs; rw [ht4, ev4_facts.2.2.2.2, stepView_s4]
      exact mkSR _ _ (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) fun _ => by
        rw [gClean_sigma_62]; exact List.length_take_of_le (by have := ev4_facts.2.2.2.1; rcases hv.2 with h | h | h <;> omega)
    | _ + 5 => omega
  have hvis : ∀ j ≤ 5,
      (∀ v ∈ visClean r cls j, v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → ((gClean r cls).σ ts n).length = n) ∧
      (∀ v ∈ visClean r cls j, v.kind = .send → v.layout ≠ .whisper) := fun j hj => by
    induction j with
    | zero => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    | succ k ih =>
      have hs : (cleanCallSteps cls)[k]? =
          some ((cleanCallSteps cls)[k]'(by rw [CleanTrace.cleanCallSteps_length]; omega)) :=
        List.getElem?_eq_getElem _
      rw [visClean_succ (by omega) hs]
      have h1 := ih (by omega); have h2 := hstep k (by omega) _ hs
      exact ⟨fun v hv => (List.mem_append.mp hv).elim (h1.1 v) (h2.1 v),
             fun v hv => (List.mem_append.mp hv).elim (h1.2 v) (h2.2 v)⟩
  obtain ⟨hrng, hnowhisp⟩ := hvis m hm
  exact ⟨hrng, fun _ => Or.inr rfl, fun v hv hk => ⟨fun _ _ _ _ _ _ _ => rfl, fun hl => False.elim (hnowhisp v hv hk hl)⟩⟩

/-! ## 4. X25519 Public-Key & Kyber-1024 Evaluations on `gClean` -/

theorem keepOpkPubOfIdx_length (i : Fin 10) : (keepOpkPubOfIdx i).length = 32 := by revert i; decide

def dhSecretTimestamps : List Nat := [0, 5, 10, 22, 26, 28, 42, 52, 54]

def dhTsSecretIdx : Nat → Fin 10
  | 0 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | 10 => ⟨2, by decide⟩
  | 22 => ⟨3, by decide⟩ | 26 => ⟨4, by decide⟩ | 28 => ⟨5, by decide⟩
  | 42 => ⟨6, by decide⟩ | 52 => ⟨7, by decide⟩ | _ => ⟨8, by decide⟩

theorem secretIdx_coins_facts :
    keepOpkSecretIdx (clamp w0.aliceId) = some ⟨0, by decide⟩ ∧
    keepOpkSecretIdx (clamp w0.bobId) = some ⟨1, by decide⟩ ∧
    keepOpkSecretIdx (clamp w0.spk) = some ⟨2, by decide⟩ ∧
    keepOpkSecretIdx (clamp w0.opk) = some ⟨3, by decide⟩ ∧
    keepOpkSecretIdx (clamp (slice (ev 0).coins 0 32)) = some ⟨4, by decide⟩ ∧
    keepOpkSecretIdx (clamp (slice (ev 0).coins 160 32)) = some ⟨5, by decide⟩ ∧
    keepOpkSecretIdx (clamp ((ev 2).coins.take 32)) = some ⟨6, by decide⟩ ∧
    keepOpkSecretIdx (clamp (slice (ev 3).coins 0 32)) = some ⟨7, by decide⟩ ∧
    keepOpkSecretIdx (clamp (slice (ev 3).coins 160 32)) = some ⟨8, by decide⟩ ∧
    keepOpkSecretIdx (clamp ((ev 5).coins.take 32)) = some ⟨9, by decide⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by rw [ev0Coins_eq]; decide +kernel, by rw [ev0Coins_eq]; decide +kernel,
    by rw [ev2Coins_eq]; decide +kernel, by rw [ev3Coins_eq]; decide +kernel,
    by rw [ev3Coins_eq]; decide +kernel, by rw [ev5Coins_eq]; decide +kernel⟩

theorem ev0_bundle_opk_spk :
    slice (ev 0).input 9 33 = DY.Libsignal.Composed.Refinement.ecKey (keepOpkPubOfIdx ⟨3, by decide⟩) ∧
    slice (ev 0).input 46 33 = DY.Libsignal.Composed.Refinement.ecKey (keepOpkPubOfIdx ⟨2, by decide⟩) := by
  rw [ev0In_eq]; exact ⟨by decide +kernel, by decide +kernel⟩

theorem gamma_dhPk_ts {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {cls : Nat → Nat} {ts : Nat} (hfit : keepOpkCompFitsRealPinned iw r)
    (hts : ts ∈ dhSecretTimestamps) :
    gamma iw.1 S (gClean r cls) (dhPk (rnd ts 32)) = keepOpkPubOfIdx (dhTsSecretIdx ts) := by
  have hf := r_facts_of_fit hfit; have hrandAt := setupRandomsAt_of_fit hfit
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, _⟩ := secretIdx_coins_facts
  have hsecIdx : keepOpkSecretIdx (clamp ((gClean r cls).σ ts 32)) = some (dhTsSecretIdx ts) := by
    simp only [dhSecretTimestamps, List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [gClean_sigma_lt26 r cls (by decide), show r.fresh 0 32 = secretBytes r 0 by unfold secretBytes; rw [hrandAt]; rfl, hf.sec0_eq]; exact hi0
    · rw [gClean_sigma_lt26 r cls (by decide), show r.fresh 5 32 = secretBytes r 1 by unfold secretBytes; rw [hrandAt]; rfl, hf.sec1_eq]; exact hi1
    · rw [gClean_sigma_lt26 r cls (by decide), show r.fresh 10 32 = secretBytes r 2 by unfold secretBytes; rw [hrandAt]; rfl, hf.sec2_eq]; exact hi2
    · rw [gClean_sigma_lt26 r cls (by decide), show r.fresh 22 32 = secretBytes r 6 by unfold secretBytes; rw [hrandAt]; rfl, hf.sec6_eq]; exact hi3
    · rw [gClean_sigma_26]; exact hi4
    · rw [gClean_sigma_28]; exact hi5
    · rw [gClean_sigma_42]; exact hi6
    · rw [gClean_sigma_52]; exact hi7
    · rw [gClean_sigma_54]; exact hi8
  unfold rnd; rw [gamma_dhPk, gamma_rand]; simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [interp_x25519Pub_of_secretIdx hfit.1.2.2 (by rw [hsecIdx]; rfl)]
  unfold keepOpkLookupPub; rw [hsecIdx]; rfl

/-! ## 5. Scoped `¬ KyberMismatchOn` and `¬ StepReadsBobStartMismatch` -/

private theorem not_kyberMismatchOn_of_ct {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {p : PreKeyFields} {x : PreKeyRep}
    {ts : Nat} {eBytes ctBytes ssBytes : HwBytes}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hxct : x.ct = (kemEncap (kemPk pqskB) (rnd ts 32)).1)
    (he : (gClean r cls).σ ts 32 = eBytes)
    (hrow : r.opaqueBytes r.pqpkPubTerm = compKyberPk → r.kyberSecB.drop 1 = compKyberSk →
      DY.Libsignal.Composed.Refinement.kyberEncapsBytes iw.1 r eBytes = some (ctBytes, ssBytes) ∧
      DY.Libsignal.Composed.Refinement.kyberDecapsBytes iw.1 r ctBytes = ssBytes) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p x := by
  have hf := r_facts_of_fit hfit
  have hct0 : x.ct = (kemEncap r.pqpkPubTerm (rnd ts 32)).1 := by
    change x.ct = (kemEncap (setupPublic r 6) (rnd ts 32)).1
    rwa [(setupPublic_eqs hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.1]
  rintro ⟨_, _, _, hct_eq, _, _, henc', hndec'⟩
  obtain ⟨_, rfl⟩ := kemEncap_fst_inj (hct0.symm.trans hct_eq)
  rw [show gamma iw.1 S (gClean r cls) (rnd ts 32) = eBytes from
    (gamma_randTerm_pos (by decide)).trans he] at henc'
  obtain ⟨hEnc, hDec⟩ := hrow (hf.pub6_eq.trans (by decide +kernel))
    ((congrArg (List.drop 1) hf.kyberSec_eq).trans (by decide +kernel))
  rw [hEnc] at henc'; injection henc' with hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact hndec' hDec

private theorem not_kyberMismatchOn_of_ct_oOpk {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {p : PreKeyFields} {x : PreKeyRep}
    (hfit : keepOpkCompFitsRealPinned iw r) (hxct : x.ct = oOpk.ct) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p x :=
  not_kyberMismatchOn_of_ct hfit (ts := 27) (eBytes := keepOpkKyberE0)
    (by rw [hxct]; dsimp only [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
          DY.Libsignal.PQXDH.aliceAgreement]; rw [t4Opk_length]; rfl)
    (by rw [gClean_sigma_27, ev0KyberEnt_eq]; decide +kernel)
    (kyberEncapsDecaps_row0 hfit.1.2.2)

theorem not_kyberMismatchOn_2 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} (p : PreKeyFields)
    (hfit : keepOpkCompFitsRealPinned iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p (cleanPreKeyRep cls 2) :=
  not_kyberMismatchOn_of_ct_oOpk hfit rfl

theorem not_kyberMismatchOn_5 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} (p : PreKeyFields)
    (hfit : keepOpkCompFitsRealPinned iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p (cleanPreKeyRep cls 5) :=
  not_kyberMismatchOn_of_ct hfit (ts := 53) (eBytes := keepOpkKyberE1)
    (by dsimp only [cleanPreKeyRep, show (5 = 2) = False by decide, ↓reduceIte, o2Clean,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
          DY.Libsignal.PQXDH.aliceAgreement]; rw [t7Opk_length]; rfl)
    (by rw [gClean_sigma_53, ev3KyberEnt_eq]; decide +kernel)
    (kyberEncapsDecaps_row1 hfit.1.2.2)

theorem not_stepReadsBobStartMismatch_2 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} (input : HwBytes)
    (hfit : keepOpkCompFitsRealPinned iw r) :
    ¬ StepReadsBobStartMismatch iw.1 r S (gClean r cls) (trClean2 cls) input mhOpk := by
  have hat30 : (trClean2 cls).at? 30 = some (NetE oOpk.ct) := by
    refine at?_mono (CleanTrace.encTrGen_le _ _ _ _ _ _) ?_
    dsimp only [t5Opk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpk,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le
      (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4Opk_length]))
  have hget30 : (trClean2 cls).getMessageSentAt mhOpk.ct = some oOpk.ct := by
    change (trClean2 cls).getMessageSentAt 30 = some oOpk.ct
    simp [DY.Trace.getMessageSentAt_eq_1, hat30]
  rintro ⟨_, _, _, _, _, _, hget_ct, _, hkm⟩
  rw [hget30] at hget_ct; injection hget_ct with hct_eq
  exact not_kyberMismatchOn_of_ct_oOpk hfit hct_eq.symm hkm

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
