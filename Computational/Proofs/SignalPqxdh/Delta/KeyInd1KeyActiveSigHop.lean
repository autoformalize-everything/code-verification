/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHop1Key -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyCoupling
import Computational.Proofs.SignalPqxdh.Security.CollisionsA
import Computational.Proofs.SignalPqxdh.Security.CollisionsC
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.SigHop
import Computational.Proofs.SignalPqxdh.Security.SigHop1KeyA
import Computational.Proofs.SignalPqxdh.Security.SigHopA
import Computational.Proofs.SignalPqxdh.Security.SigHopB
import Computational.Proofs.SignalPqxdh.Security.SigHopC
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.ProbComp

/-!
# Creation-Order Active One-Key `KeyInd` `GapSigEufCma` Hop (`G0 -> G1` and `G0 -> G2`)

Proves the creation-order `G0_1 -> G1` / `G0_1 -> G2` `GapSigEufCma` bounds for the
activity-bounded one-key `KeyInd` game via `sigReductionKeyInd1KeyActive`.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open MonadAttach (mem_support_bind)
open Set (mem_singleton_iff)
open StateT (run_pure run_bind run_get run_set run_monadLift)
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.RoKem SignalPqxdh.Security.Sig1Key
open Proofs.SignalPqxdh.Security (mul_toReal_sampleIndexRange_bind_eq_sum)
open Proofs.SignalPqxdh.Security.FgGapDh Proofs.SignalPqxdh.Security.FgGapDh.Ik
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths (
  principals_length_le_of_valid keyIndActiveLengths_of_runKeyInd1KeySim)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigHop

public section

/-! ## Creation-order attribution and active principal count -/

private abbrev FgSt (S : Setup) := KeyIndFgCutoffState S
private abbrev ActSt (S : Setup) := Sig1KeyActiveSimState S
private abbrev StatSt (S : Setup) := Sig1KeySimState S
private abbrev fullSig (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  gapSigEufCmaFullImpl P ddh sk
private abbrev unifFg (S : Setup) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (FgSt S) ProbComp)
private abbrev unifKi (S : Setup) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp)

private def prinAtOrd? (ord : ℕ) (ps : List (Nat × PrincipalEntry)) : Option ℕ :=
  (ps.reverse[ord]?).map Prod.fst

private def badAtOrd (S : Setup) (P : Primitives) (ord : ℕ) (st : KeyIndState S) : Bool :=
  match prinAtOrd? ord st.principals with | some k => hasBadSigKeyIndAt S P k st | none => false

private theorem prinAtOrd?_none {ord : ℕ} {ps : List (Nat × PrincipalEntry)} (h : ps.length ≤ ord) :
    prinAtOrd? ord ps = none := by
  unfold prinAtOrd?; rw [List.getElem?_eq_none (by simpa using h)]; rfl

private theorem prinAtOrd?_cons_eq {ord u : ℕ} {e : PrincipalEntry} {ps : List (Nat × PrincipalEntry)}
    (h : ps.length = ord) : prinAtOrd? ord ((u, e) :: ps) = some u := by
  unfold prinAtOrd?; rw [List.reverse_cons, List.getElem?_append_right (by simp [h])]; simp [h]

private theorem prinAtOrd?_cons_lt {ord u : ℕ} {e : PrincipalEntry} {ps : List (Nat × PrincipalEntry)}
    (h : ord < ps.length) : prinAtOrd? ord ((u, e) :: ps) = prinAtOrd? ord ps := by
  unfold prinAtOrd?; rw [List.reverse_cons, List.getElem?_append_left (by simpa using h)]

private theorem bad_eq_any_ord (S : Setup) (P : Primitives) (st : KeyIndState S) (n : ℕ)
    (hClean : CleanPeers S P S.N_id st.principals (badPeersKeyInd st)) (hLen : st.principals.length ≤ n) :
    (hasBadSigKeyInd st && noPrinPkColl P st.principals) =
      (List.range n).any (fun ord => badAtOrd S P ord st) := by
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]; constructor
  · intro hL
    simp only [hasBadSigKeyInd, HasKeyIndState.toKeyIndState, Bool.and_eq_true, List.any_eq_true] at hL
    rcases hL with ⟨⟨s, hs, hfr, hbad⟩, hnp⟩
    have hPm : s.peerIkPk ∈ badPeersKeyInd st := by
      simp only [badPeersKeyInd, List.mem_map, List.mem_filter, Bool.and_eq_true]; exact ⟨s, ⟨hs, hfr, hbad⟩, rfl⟩
    rcases hClean s.peerIkPk hPm with ⟨k, e, hMp, hkLt, _, hPow⟩
    have hFind := findHonestPrincipal_eq_some_of_noPrinPkColl P st.principals k e s.peerIkPk
      hnp hMp (beq_iff_eq.mp hPow).symm
    have hBad : hasBadSigKeyIndAt S P k st = true := by
      unfold hasBadSigKeyIndAt SigGameLens.badAt keyIndSigLens
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      exact ⟨⟨s.peerIkPk, hPm, by unfold peerPartyIdx; simp [hFind, hkLt]⟩, hnp⟩
    rcases List.mem_iff_getElem?.mp (List.mem_reverse.mpr hMp) with ⟨ord, hGet⟩
    have hLt : ord < st.principals.length := by
      by_contra hGe; rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hGe)] at hGet; cases hGet
    exact ⟨ord, Nat.lt_of_lt_of_le hLt hLen, by simp [badAtOrd, prinAtOrd?, hGet, hBad]⟩
  · rintro ⟨ord, _, hOB⟩; unfold badAtOrd at hOB
    cases hPO : prinAtOrd? ord st.principals with
    | none => rw [hPO] at hOB; cases hOB
    | some _ =>
      rw [hPO] at hOB; unfold hasBadSigKeyIndAt SigGameLens.badAt keyIndSigLens badPeersKeyInd at hOB
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_map, List.mem_filter] at hOB
      rcases hOB with ⟨⟨_, ⟨s, ⟨hs, hfr, hbad⟩, rfl⟩, _⟩, hnp⟩
      simp only [hasBadSigKeyInd, HasKeyIndState.toKeyIndState, Bool.and_eq_true, List.any_eq_true]
      exact ⟨⟨s, hs, hfr, hbad⟩, hnp⟩

private theorem otherPres {S : Setup} (P : Primitives) (q : KeyIndQuery S) (st : KeyIndState S)
    (h1 : ∀ u, q ≠ .initPrin u) (h2 : ∀ u, q ≠ .corruptIK u) (h3 : ∀ u j, q ≠ .genSPK u j)
    (h4 : ∀ u i b, q ≠ .initiateOPK u i b) (h5 : ∀ u i b, q ≠ .initiateNoOPK u i b) :
    ∀ x ∈ support ((pqxdhKeyIndImpl true S P q).run st),
      x.2.principals = st.principals ∧ SpksPreserved S st.spkBundles x.2.spkBundles ∧
      badPeersKeyInd x.2 = badPeersKeyInd st := fun x hx => by
  have hcomm := pqxdhKeyIndCachedImpl_commutes_cache true S P q st; unfold CommutesRel at hcomm
  have hmem : (x.1, cacheKeyIndAdvKeys S P x.2) ∈
      support ((pqxdhKeyIndCachedImpl true S P q).run (cacheKeyIndAdvKeys S P st)) := by
    rw [hcomm, support_map]; exact ⟨x, hx, rfl⟩
  simpa [cacheKeyIndAdvKeys, badPeersKeyInd] using
    pqxdhKeyIndImpl_other_pres true S P q (cacheKeyIndAdvKeys S P st) h1 h2 h3 h4 h5 _ hmem

private theorem cleanStep {S : Setup} (P : Primitives) (q : KeyIndQuery S) (st : KeyIndState S)
    (hVP : ValidPrincipals S st.principals) (hClean : CleanPeers S P S.N_id st.principals (badPeersKeyInd st)) :
    ∀ x ∈ support ((pqxdhKeyIndImpl1KeyRo S P q).run st),
      ValidPrincipals S x.2.principals ∧ CleanPeers S P S.N_id x.2.principals (badPeersKeyInd x.2) := by
  intro x hx
  have hInitPost {bnd} (hp : InitPostKeyInd P bnd st x.2) :
      ValidPrincipals S x.2.principals ∧ CleanPeers S P S.N_id x.2.principals (badPeersKeyInd x.2) := by
    rcases hp with ⟨hP, _, hBp | ⟨_, hBp, _, _, hFr, _⟩⟩
    · rw [hP, hBp]; exact ⟨hVP, hClean⟩
    · rw [hP, hBp]
      exact ⟨hVP, cleanPeers_cons_of_before S P S.N_id st.principals (badPeersKeyInd st) bnd.ikB
        (fun p hp => ⟨hVP.1 p hp, Nat.ne_of_lt (hVP.1 p hp)⟩) hClean hFr⟩
  cases q with
  | initPrin u =>
    unfold pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal at hx
    simp only [run_bind, run_get, pure_bind] at hx
    cases hAny : st.principals.any (fun (idx, _) => idx == u.val) with
    | true =>
      rw [hAny] at hx; simp only [↓reduceIte, run_pure, support_pure, mem_singleton_iff] at hx
      subst hx; exact ⟨hVP, hClean⟩
    | false =>
      rw [hAny] at hx
      simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_monadLift, monadLift_self, run_set,
        run_pure, bind_assoc, pure_bind, mem_support_bind, support_pure, mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩
      exact ⟨(validPrincipals_cons S u _ st.principals hVP hAny).1,
        cleanPeers_cons_principal S P S.N_id u.val _ st.principals (badPeersKeyInd st) hClean⟩
  | corruptIK u =>
    rcases (keyIndSigLens S).mem_support_realCorruptIK u st x hx with ⟨_, hN⟩ | ⟨_, _, _, hSm⟩
    · rw [(Prod.mk.inj hN).2]; exact ⟨hVP, hClean⟩
    · dsimp only [keyIndSigLens] at hSm; rw [(Prod.mk.inj hSm).2]
      exact ⟨validPrincipals_corrupt S u.val st.principals hVP,
        cleanPeers_corrupt S P S.N_id u.val st.principals (badPeersKeyInd st) hClean⟩
  | genSPK u j =>
    rcases (keyIndSigLens S).mem_support_realGenSPK P u j st x hx with hN | ⟨_, _, _, _, _, _, hSm⟩
    · rw [(Prod.mk.inj hN).2]; exact ⟨hVP, hClean⟩
    · dsimp only [keyIndSigLens] at hSm; rw [(Prod.mk.inj hSm).2]; exact ⟨hVP, hClean⟩
  | initiateOPK u i bnd => exact hInitPost (pqxdhKeyIndImpl_initiateOPK_pres true S P u i bnd st x hx)
  | initiateNoOPK u i bnd => exact hInitPost (pqxdhKeyIndImpl_initiateNoOPK_pres true S P u i bnd st x hx)
  | _ =>
    rcases otherPres P _ st (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) x hx with ⟨hP, _, hBp⟩
    rw [hP, hBp]; exact ⟨hVP, hClean⟩

private theorem simClean {S : Setup} {α : Type} (P : Primitives) (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (st : KeyIndState S) (hVP : ValidPrincipals S st.principals)
    (hClean : CleanPeers S P S.N_id st.principals (badPeersKeyInd st)) :
    ∀ x ∈ support ((simulateQ (unifKi S + pqxdhKeyIndImpl1KeyRo S P) oa).run st),
      ValidPrincipals S x.2.principals ∧ CleanPeers S P S.N_id x.2.principals (badPeersKeyInd x.2) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure _ =>
    intro x hx; simp only [simulateQ_pure, run_pure, support_pure, mem_singleton_iff] at hx
    subst hx; exact ⟨hVP, hClean⟩
  | query_bind q _ ih =>
    cases q with
    | inl _ =>
      intro x hx; simp only [simulateQ_run_query_inl, mem_support_bind] at hx
      rcases hx with ⟨u, _, hx'⟩; exact ih u st hVP hClean x hx'
    | inr gq =>
      intro x hx; simp only [simulateQ_run_query_inr, mem_support_bind] at hx
      rcases hx with ⟨y, hy, hx'⟩
      have ⟨h1, h2⟩ := cleanStep P gq st hVP hClean y hy; exact ih y.1 y.2 h1 h2 x hx'

private noncomputable def badProbAtOrd (S : Setup) (P : Primitives) (ord : ℕ) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[runKeyInd1KeySim S P A >>= fun (_, _, s) => pure (badAtOrd S P ord s)] {true}).toReal

private theorem badSigNoColl_le_sum_ord (S : Setup) (b : QueryBudget) (P : Primitives)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    badSigNoCollProbKeyInd1Key S P A.1 ≤
      ∑ ord ∈ Finset.range (activeIdCount S b.q_on), badProbAtOrd S P ord A.1 := by
  unfold badSigNoCollProbKeyInd1Key badProbAtOrd
  have hCongr :
      𝒟[runKeyInd1KeySim S P A.1 >>= fun (_, _, s) => pure (hasBadSigKeyInd s && noPrinPkColl P s.principals)] =
      𝒟[runKeyInd1KeySim S P A.1 >>= fun (_, _, s) =>
          pure ((List.range (activeIdCount S b.q_on)).any fun ord => badAtOrd S P ord s)] := by
    refine OracleComp.evalDist_bind_congr_of_support (runKeyInd1KeySim S P A.1) _ _ fun ⟨secb, b', s⟩ hr => ?_
    have hLen := (keyIndActiveLengths_of_runKeyInd1KeySim S P b A (secb, b', s) hr).principals_le
    unfold runKeyInd1KeySim at hr
    simp only [mem_support_bind, support_pure, mem_singleton_iff] at hr
    rcases hr with ⟨secb0, _, ⟨b0, st0⟩, hSim, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
    have hCl := (simClean P A.1.run (KeyIndState.empty S secb) ⟨(fun _ h => by cases h), List.nodup_nil⟩
      (cleanPeers_nil S P S.N_id []) (b', s) hSim).2
    dsimp only; rw [bad_eq_any_ord S P s (activeIdCount S b.q_on) hCl hLen]
  rw [hCongr]
  exact toReal_any_range_le_sum (runKeyInd1KeySim S P A.1) (activeIdCount S b.q_on)
    fun ord (_, _, s) => badAtOrd S P ord s

/-! ## Pre-sampled creation-order game -/

private noncomputable def actPreInit (ord : ℕ) (optSk : Option Bytes) (S : Setup) (P : Primitives)
    (u : Fin S.N_id) : StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
  let sk ← liftM (match optSk with
    | some sk0 => if st.principals.length == ord then pure sk0 else sampleScalar32
    | none => sampleScalar32)
  let pk := P.x25519Base sk
  set { st with principals := (u.val, ⟨sk, pk, sk, pk, false⟩) :: st.principals }
  return .initPrinResp pk pk

private noncomputable def actPreImpl (ord : ℕ) (optSk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (FgSt S) ProbComp)
  | .initPrin u => liftFgBase (actPreInit ord optSk S P u)
  | q           => pqxdhKeyIndFgImpl S P q

private theorem fgPresOrd {S : Setup} (P : Primitives) (ord : ℕ) (q : KeyIndQuery S) (hst : FgSt S)
    (hq : ∀ u, q ≠ .initPrin u) (x : KeyIndResponse × FgSt S)
    (hx : x ∈ support ((pqxdhKeyIndFgImpl S P q).run hst)) :
    x.2.base.principals.length = hst.base.principals.length ∧
      prinAtOrd? ord x.2.base.principals = prinAtOrd? ord hst.base.principals := by
  have hb := mem_support_pqxdhKeyIndFgImpl_base P q hst x hx
  cases q with
  | initPrin u => exact absurd rfl (hq u)
  | corruptIK u =>
    rcases (keyIndSigLens S).mem_support_realCorruptIK u hst.base (x.1, x.2.base) hb with ⟨_, hN⟩ | ⟨_, _, _, hSm⟩
    · rw [(Prod.mk.inj hN).2]; exact ⟨rfl, rfl⟩
    · dsimp only [keyIndSigLens] at hSm; rw [(Prod.mk.inj hSm).2]; refine ⟨by simp, ?_⟩
      unfold prinAtOrd?; rw [← List.map_reverse, List.getElem?_map, Option.map_map]
      congr 1; funext ⟨i, _⟩; dsimp only [Function.comp_def]; split_ifs <;> rfl
  | genSPK u j =>
    rcases (keyIndSigLens S).mem_support_realGenSPK P u j hst.base (x.1, x.2.base) hb with hN | ⟨_, _, _, _, _, _, hSm⟩
    · rw [(Prod.mk.inj hN).2]; exact ⟨rfl, rfl⟩
    · dsimp only [keyIndSigLens] at hSm; rw [(Prod.mk.inj hSm).2]; exact ⟨rfl, rfl⟩
  | initiateOPK u i bnd => rw [(pqxdhKeyIndImpl_initiateOPK_pres true S P u i bnd hst.base (x.1, x.2.base) hb).1]; exact ⟨rfl, rfl⟩
  | initiateNoOPK u i bnd => rw [(pqxdhKeyIndImpl_initiateNoOPK_pres true S P u i bnd hst.base (x.1, x.2.base) hb).1]; exact ⟨rfl, rfl⟩
  | _ =>
    rw [(otherPres P _ hst.base (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (x.1, x.2.base) hb).1]
    exact ⟨rfl, rfl⟩

private theorem preInitSupp {S : Setup} (P : Primitives) (u : Fin S.N_id) (mSk : ProbComp Bytes)
    (hst : FgSt S) {x : KeyIndResponse × FgSt S}
    (hx : x ∈ support ((liftFgBase (do
      let st ← get
      if st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
      let sk ← liftM mSk; let pk := P.x25519Base sk
      set { st with principals := (u.val, ⟨sk, pk, sk, pk, false⟩) :: st.principals }
      return .initPrinResp pk pk)).run hst)) :
    (hst.base.principals.any (fun (idx, _) => idx == u.val) = true ∧ x.2.base = hst.base) ∨
    (hst.base.principals.any (fun (idx, _) => idx == u.val) = false ∧
      ∃ e, x.2.base = { hst.base with principals := (u.val, e) :: hst.base.principals }) := by
  rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
  simp only [run_bind, run_get, pure_bind] at hb
  cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val) with
  | true =>
    rw [hAny] at hb; simp only [↓reduceIte, run_pure, support_pure, mem_singleton_iff] at hb
    exact Or.inl ⟨rfl, (Prod.mk.inj hb).2⟩
  | false =>
    rw [hAny] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_monadLift, monadLift_self, run_set,
      run_pure, bind_assoc, pure_bind, mem_support_bind, support_pure, mem_singleton_iff] at hb
    rcases hb with ⟨_, _, hEq⟩; exact Or.inr ⟨rfl, _, (Prod.mk.inj hEq).2⟩

private theorem evalDist_preSample {S : Setup} (ord : ℕ) (P : Primitives) (A : KeyIndAdversary S)
    (obs : KeyIndState S → Bool) :
    𝒟[do let sk ← sampleScalar32; let secb ← $ᵗ Bool
         let (_, s) ← (simulateQ (unifFg S + actPreImpl ord (some sk) S P) A.run).run (KeyIndFgCutoffState.empty S secb)
         pure (obs s.base)] =
    𝒟[runKeyInd1KeySim S P A >>= fun (_, _, s) => pure (obs s)] := by
  have hNone : ∀ {α : Type} (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : FgSt S),
      Prod.map id KeyIndFgCutoffState.base <$> (simulateQ (unifFg S + actPreImpl ord none S P) oa).run hst =
      (simulateQ (unifKi S + pqxdhKeyIndImpl1KeyRo S P) oa).run hst.base := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _; simp [run_pure]
    | query_bind q _ ih =>
      intro hst; cases q with
      | inl _ => simp only [simulateQ_run_query_inl, map_bind]; exact bind_congr fun u => ih u hst
      | inr gq =>
        have hStep : Prod.map id KeyIndFgCutoffState.base <$> (actPreImpl ord none S P gq).run hst =
            (pqxdhKeyIndImpl1KeyRo S P gq).run hst.base := by
          cases gq with
          | initPrin u =>
            unfold actPreImpl actPreInit liftFgBase pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal
            simp only [StateT_run_mk, run_bind, run_get, pure_bind]
            cases hst.base.principals.any (fun (idx, _) => idx == u.val) <;>
              simp [run_bind, run_monadLift, monadLift_self, run_set, run_pure, map_eq_bind_pure_comp, bind_assoc]
          | _ => unfold actPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl1KeyRo; simp [map_eq_bind_pure_comp, bind_assoc]
        simp only [simulateQ_run_query_inr, map_bind, ← hStep, bind_map_left]
        exact bind_congr fun y => ih y.1 y.2
  rw [OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _]
  unfold runKeyInd1KeySim; simp only [bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  have hPre := evalDist_simulateQ_preSample_slot_eq sampleScalar32 (fun s => ord < s.base.principals.length)
    (actPreImpl ord none S P) (fun sk => actPreImpl ord (some sk) S P)
    (fun q s hLt => ⟨fun sk => by
      cases q with
      | initPrin u =>
        unfold actPreImpl actPreInit liftFgBase; simp only [StateT_run_mk, run_bind, run_get, pure_bind]
        cases s.base.principals.any (fun (idx, _) => idx == u.val) <;> simp [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)]
      | _ => rfl,
     fun x hx => by
      cases q with
      | initPrin u =>
        rcases preInitSupp P u _ s hx with ⟨_, hB⟩ | ⟨_, _, hB⟩ <;> [rw [hB]; (rw [hB]; simp)] <;> omega
      | _ => rw [(fgPresOrd P ord _ s (fun _ h => by cases h) x hx).1]; exact hLt⟩)
    (fun q s _ => by
      cases q with
      | initPrin u =>
        unfold actPreImpl actPreInit liftFgBase; simp only [StateT_run_mk, run_bind, run_get, pure_bind]
        cases s.base.principals.any (fun (idx, _) => idx == u.val) with
        | true => exact Or.inl fun _ => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hSl : (s.base.principals.length == ord) = true
          · refine Or.inr ⟨fun _ => by
              simp only [hSl, ↓reduceIte, run_bind, run_pure, run_monadLift, monadLift_self, run_set, pure_bind, bind_assoc],
             fun _ _ hx => by
              simp only [hSl, ↓reduceIte, run_bind, run_pure, run_monadLift, monadLift_self, run_set, pure_bind,
                support_pure, mem_singleton_iff] at hx
              have := beq_iff_eq.mp hSl; rw [(Prod.mk.inj hx).2]; simp; omega⟩
          · exact Or.inl fun _ => by simp [hSl]
      | _ => exact Or.inl fun _ => rfl) A.run (KeyIndFgCutoffState.empty S secb) (fun x => pure (obs x.2.base))
  rw [hPre, show KeyIndState.empty S secb = (KeyIndFgCutoffState.empty S secb).base from rfl,
    ← hNone A.run (KeyIndFgCutoffState.empty S secb), bind_map_left]; rfl

private noncomputable def actWin {S : Setup} {α : Type} (P : Primitives) (sk : Bytes)
    (res : (α × ActSt S) × List Bytes) : Bool :=
  sig1KeyWinBool P sk ((res.1.1, res.1.2.inner), res.2)

private theorem simSig_query_inl {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (n : ℕ) (f : unifSpec.Range n → OracleComp SigDdhSimSpec α) (msgs : List Bytes) :
    (simulateQ (fullSig P ddh sk)
      (liftM (OracleSpec.query (spec := SigDdhSimSpec) (.inl (.inl n))) >>= f)).run msgs =
    (liftM (unifSpec.query n) >>= fun u => (simulateQ (fullSig P ddh sk) (f u)).run msgs) := by
  simp [fullSig, gapSigEufCmaFullImpl, primBaseImpl, QueryImpl.liftTarget, simulateQ_bind, run_bind, run_monadLift]

private theorem one_le_won {S : Setup} {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) (maxLen : ℕ) (oa : OracleComp (unifSpec + keyIndSpec S) α) (st : ActSt S)
    (msgs : List Bytes) (hWon : Sig1KeyWon P sk st.inner msgs) :
    1 ≤ 𝒟[(simulateQ (fullSig P ddh sk) (runWithSigDdhStep (sig1KeyActiveStep S maxLen) oa st)).run msgs >>=
          fun res => pure (actWin P sk res)] {true} := by
  induction oa using OracleComp.inductionOn generalizing st msgs with
  | pure _ =>
    rcases hWon with ⟨_, _, hfg, hver, hnm⟩
    simp [runWithSigDdhStep_pure, run_pure, actWin, sig1KeyWinBool, hfg, hver, hnm]
  | query_bind q _ ih =>
    cases q with
    | inl n =>
      rw [runWithSigDdhStep_query_inl, simSig_query_inl, bind_assoc]
      calc (1 : ℝ≥0∞) = 𝒟[liftM (unifSpec.query n) >>= fun _ => pure true] {true} := by rw [OracleComp.evalDist_bind_const]; simp
        _ ≤ _ := evalDist_bind_true_mono_of_support _ _ _ fun u _ => by simpa using ih u st msgs hWon
    | inr gq =>
      rcases hWon with ⟨m, sg, hfg, hver, hnm⟩; rw [runWithSigDdhStep_query_inr]
      rw [show sig1KeyActiveStep S maxLen gq st = pure (.noneResp, st) by unfold sig1KeyActiveStep; simp [hfg], pure_bind]
      exact ih .noneResp st msgs ⟨m, sg, hfg, hver, hnm⟩

private theorem safe_eq_zero {S : Setup} {α : Type} (P : Primitives) (ord k : ℕ) (optSk : Option Bytes)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : FgSt S) (hLt : ord < hst.base.principals.length)
    (hOrd : prinAtOrd? ord hst.base.principals = some k) (hSafe : (keyIndSigLens S).Safe P k hst.base) :
    𝒟[(simulateQ (unifFg S + actPreImpl ord optSk S P) oa).run hst >>= fun (_, s) => pure (badAtOrd S P ord s.base)] {true} = 0 := by
  induction oa using OracleComp.inductionOn generalizing hst with
  | pure _ => simp [run_pure, badAtOrd, hasBadSigKeyIndAt, hOrd, (keyIndSigLens S).safe_badAt_eq_false P k hst.base hSafe]
  | query_bind q _ ih =>
    cases q with
    | inl _ => simp only [simulateQ_run_query_inl, bind_assoc]; exact evalDist_bind_true_eq_zero_of_support _ _ fun u _ => ih u hst hLt hOrd hSafe
    | inr gq =>
      simp only [simulateQ_run_query_inr, bind_assoc]
      refine evalDist_bind_true_eq_zero_of_support _ _ fun y hy => ?_
      have hEq : (actPreImpl ord optSk S P gq).run hst = (pqxdhKeyInd1KeyFgPreImpl k none S P gq).run hst := by
        cases gq with
        | initPrin u =>
          unfold actPreImpl pqxdhKeyInd1KeyFgPreImpl actPreInit fg1KeyPreInitPrin liftFgBase
          simp only [StateT_run_mk, run_bind, run_get, pure_bind]
          cases hst.base.principals.any (fun (idx, _) => idx == u.val) <;> cases optSk <;>
            simp [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)]
        | _ => rfl
      have hSf' := pqxdhKeyInd1KeyFgPreImpl_safe_step S P k none gq hst hSafe y (hEq ▸ hy)
      cases gq with
      | initPrin u =>
        rcases preInitSupp P u _ hst hy with ⟨_, hB⟩ | ⟨_, _, hB⟩
        · exact ih y.1 y.2 (hB ▸ hLt) (hB ▸ hOrd) (hB ▸ hSafe)
        · exact ih y.1 y.2 (by rw [hB]; simp; omega) (by rw [hB, prinAtOrd?_cons_lt hLt]; exact hOrd) hSf'
      | _ =>
        have hPr := fgPresOrd P ord _ hst (fun _ h => by cases h) y hy
        exact ih y.1 y.2 (by omega) (by rw [hPr.2]; exact hOrd) hSf'

/-! ## Two-phase creation-order coupling (`ActRel`) -/

private def slack (S : Setup) (b : QueryBudget) : ℕ := min S.N_spk_tot S.N_recv - activeSigBudget S b

private def toStat {S : Setup} (b : QueryBudget) (k : ℕ) (stA : ActSt S) : StatSt S :=
  { stA.inner with targetParty := k, signBudget := stA.inner.signBudget + slack S b }

private def fromStat {S : Setup} (b : QueryBudget) (tp? : Option Nat) (ord : ℕ) (s : StatSt S) : ActSt S :=
  { resolvedPrin? := tp?, inner := { s with targetParty := ord, signBudget := s.signBudget - slack S b } }

private def ActRel (S : Setup) (b : QueryBudget) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (ord : ℕ) (uSk sk : Bytes) (huSk : uSk.length = 32) (hvSk : sk.length = 32) (rem : ℕ)
    (hst : FgSt S) (stA : ActSt S) (msgs : List Bytes) : Prop :=
  stA.inner.targetParty = ord ∧ min rem (stA.inner.signBudget + slack S b) ≤ stA.inner.signBudget ∧
  ((stA.resolvedPrin? = none ∧ hst.base.principals.length ≤ ord ∧
    Sig1KeyRel S b P hP S.N_id uSk sk huSk hvSk rem hst (toStat b S.N_id stA) msgs) ∨
   (∃ k : ℕ, stA.resolvedPrin? = some k ∧ k < S.N_id ∧ ord < hst.base.principals.length ∧
    prinAtOrd? ord hst.base.principals = some k ∧
    Sig1KeyRel S b P hP k uSk sk huSk hvSk rem hst (toStat b k stA) msgs))

private theorem map_id_of {α : Type} {f : α → α} {L : List α} (h : ∀ x ∈ L, f x = x) : L.map f = L := by
  simpa only [List.map_id] using List.map_congr_left (g := id) h

private theorem relRetarget {S : Setup} {b : QueryBudget} {P : Primitives} {hP : CryptoWellFormedPrimitivesδ P}
    {uSk sk : Bytes} {huSk : uSk.length = 32} {hvSk : sk.length = 32} {rem : ℕ} {hst : FgSt S}
    {stA : ActSt S} {msgs : List Bytes} (u : Fin S.N_id)
    (hAny : hst.base.principals.any (fun (idx, _) => idx == u.val) = false)
    (hRel : Sig1KeyRel S b P hP S.N_id uSk sk huSk hvSk rem hst (toStat b S.N_id stA) msgs) :
    Sig1KeyRel S b P hP u.val uSk sk huSk hvSk rem hst (toStat b u.val stA) msgs := by
  rcases hRel with ⟨hFgN, _, hPk, ⟨st0, hClr, hInv⟩, _, hCl, hBud, hMsgs, _⟩
  rcases hInv with ⟨hBEq, hAEq, hCa, hFL, hAL, hVEc, _, hPr, hSp, hOp, hSe⟩
  have hNotN : ∀ kv ∈ hst.base.principals, (kv.1 == S.N_id) = false := fun kv hkv =>
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (hVEc.1.1 kv hkv))
  have hNotU : ∀ kv ∈ hst.base.principals, (kv.1 == u.val) = false := fun kv hkv =>
    Bool.eq_false_iff.mpr fun hEq => by rw [List.any_eq_true.mpr ⟨kv, hkv, hEq⟩] at hAny; cases hAny
  have hEr (k : ℕ) (hN : ∀ kv ∈ hst.base.principals, (kv.1 == k) = false) :
      erasePrincipalsFg k hst.base.principals = hst.base.principals :=
    map_id_of fun ⟨a, e⟩ hm => by unfold erasePrincipalEntryFg; simp [hN (a, e) hm]
  have hClEq (k : ℕ) (hN : ∀ kv ∈ hst.base.principals, (kv.1 == k) = false) :
      clearPrincipalsTargetSign k hst.base.principals = hst.base.principals :=
    map_id_of fun ⟨a, e⟩ hm => by simp [hN (a, e) hm]
  have hSt0P : st0.base.principals = hst.base.principals := by rw [hBEq]; exact hEr S.N_id hNotN
  have hBsm : bundleSignedMessages S.N_id hst.base.spkBundles = [] := by
    unfold bundleSignedMessages
    rw [List.filter_eq_nil_iff.mpr fun ⟨⟨_, _⟩, _⟩ he => by simp [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (hVEc.2.1.1 _ he).1)]]; rfl
  refine ⟨hFgN, rfl, hPk, ⟨st0, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun kv hkv hEq => by rw [hNotU kv hkv] at hEq; cases hEq⟩
  · dsimp only [toStat] at hClr ⊢
    rw [show clearFgTargetSign u.val st0 = clearFgTargetSign S.N_id st0 by
      unfold clearFgTargetSign; rw [hSt0P, hClEq u.val hNotU, hClEq S.N_id hNotN]]
    exact hClr
  · refine ⟨hBEq.trans (by unfold eraseStateFgIk; rw [hEr u.val hNotU, hEr S.N_id hNotN]),
      hAEq, hCa, hFL, hAL, hVEc, List.all_eq_true.mpr fun ⟨k0, e0⟩ hkv => by simp [hNotU (k0, e0) hkv],
      fun kv hkv => ⟨(hPr kv hkv).1, (hPr kv hkv).2.1, fun hEq => by rw [hNotU kv hkv] at hEq; cases hEq⟩, hSp, hOp, hSe⟩
  · unfold deadDh1; cases hF : hst.base.principals.find? (fun (u0, _) => u0 == u.val) with
    | none => rfl
    | some kv =>
      have hEq := List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hF
      rw [hNotU kv (List.mem_of_find?_eq_some hF)] at hEq; cases hEq
  · intro ikB hI; rcases hCl ikB hI with ⟨u0, e0, hM, hu0, _, hPw⟩
    exact ⟨u0, e0, hM, hu0, fun h => by have := hNotU (u0, e0) hM; simp [h] at this, hPw⟩
  · dsimp only [toStat] at hBud ⊢; rw [hBsm] at hBud; simp only [List.length_nil, Nat.add_zero] at hBud; omega
  · intro m hm; have := hMsgs m hm; rw [hBsm] at this; cases this

private theorem relSimPrins {S : Setup} {b : QueryBudget} {P : Primitives} {hP : CryptoWellFormedPrimitivesδ P}
    {k : ℕ} {uSk sk : Bytes} {huSk : uSk.length = 32} {hvSk : sk.length = 32} {rem : ℕ}
    {hst : FgSt S} {stA : ActSt S} {msgs : List Bytes}
    (hRel : Sig1KeyRel S b P hP k uSk sk huSk hvSk rem hst (toStat b k stA) msgs) :
    stA.inner.fg.base.principals.length = hst.base.principals.length ∧
    (∀ v, stA.inner.fg.base.principals.any (fun (idx, _) => idx == v) = hst.base.principals.any (fun (idx, _) => idx == v)) ∧
    stA.inner.fg.base.principals.length ≤ S.N_dh ∧ (∀ kv ∈ stA.inner.fg.base.principals, kv.1 < S.N_id) := by
  rcases hRel with ⟨_, _, _, ⟨st0, hClr, ⟨hBEq, _, _, _, _, hVEc, _, _, _, _, _⟩⟩, _, _, _, _, _⟩
  dsimp only [toStat] at hClr
  have hPEq : stA.inner.fg.base.principals = clearPrincipalsTargetSign k (erasePrincipalsFg k hst.base.principals) := by
    rw [hClr]; dsimp only [clearFgTargetSign]; rw [hBEq]; rfl
  have hLEq : stA.inner.fg.base.principals.length = hst.base.principals.length := by
    rw [hPEq, length_clearPrincipalsTargetSign, erasePrincipalsFg_length]
  have hNid := principals_length_le_of_valid hVEc.1
  have hDh : S.N_id ≤ S.N_dh := by unfold Setup.N_dh; omega
  refine ⟨hLEq, fun v => by rw [hPEq, any_idx_clearPrincipalsTargetSign, any_idx_erasePrincipalsFg], by omega, fun kv hkv => ?_⟩
  rw [hPEq] at hkv; unfold clearPrincipalsTargetSign erasePrincipalsFg at hkv
  rcases List.mem_map.mp hkv with ⟨⟨i1, _⟩, hkv1, hEq1⟩
  rcases List.mem_map.mp hkv1 with ⟨⟨i0, e0⟩, hkv0, hEq0⟩
  have hF1 : kv.1 = i1 := by by_cases h : (i1 == k) = true <;> simp [h] at hEq1 <;> rw [← hEq1]
  simp at hEq0; rw [hF1, ← hEq0.1]; exact hVEc.1.1 (i0, e0) hkv0

private theorem simMapFrom {S : Setup} (b : QueryBudget) (P : Primitives) (sk : Bytes)
    (tp' : Option Nat) (ord : ℕ) (msgs : List Bytes)
    {c1 : OracleComp SigDdhSimSpec (KeyIndResponse × ActSt S)} {c2 : OracleComp SigDdhSimSpec (KeyIndResponse × StatSt S)}
    (h : c1 = Prod.map id (fromStat b tp' ord) <$> c2) :
    (simulateQ (fullSig P P.isValidDhTriple sk) c1).run msgs =
      (fun res => ((res.1.1, fromStat b tp' ord res.1.2), res.2)) <$>
      (simulateQ (fullSig P P.isValidDhTriple sk) c2).run msgs := by
  rw [h, simulateQ_map, StateT.run_map]; rfl

private theorem simStepNonInit {S : Setup} (b : QueryBudget) (P : Primitives) (sk : Bytes)
    (ord maxLen rem : ℕ) (gq : KeyIndQuery S) (hq : ∀ u, gq ≠ .initPrin u)
    (stA : ActSt S) (msgs : List Bytes) (hOrd : stA.inner.targetParty = ord) (hFg : stA.inner.forgery = none)
    (hTp : stA.resolvedPrin? = none ∨ ∃ k0 < S.N_id, stA.resolvedPrin? = some k0)
    (hLen : stA.inner.fg.base.principals.length ≤ S.N_dh) (hLt : ∀ kv ∈ stA.inner.fg.base.principals, kv.1 < S.N_id)
    (hMin : min (rem + 1) (stA.inner.signBudget + slack S b) ≤ stA.inner.signBudget) :
    let k := stA.resolvedPrin?.getD S.N_id
    (simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyActiveStep S maxLen gq stA)).run msgs =
      (fun res => ((res.1.1, fromStat b stA.resolvedPrin? ord res.1.2), res.2)) <$>
      (simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyStepB5 S maxLen gq (toStat b k stA))).run msgs := by
  intro k; cases gq with
  | initPrin u => exact absurd rfl (hq u)
  | genSPK u j =>
    have hM : optNatMatches stA.resolvedPrin? u.val = (u.val == k) := by
      rcases hTp with hN | ⟨k0, _, hS⟩
      · simp [hN, k, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt u.isLt)]
      · simp [hS, k]
    refine simMapFrom b P sk stA.resolvedPrin? ord msgs ?_
    rcases stA with ⟨tp, ⟨fg, tP, tPk, sb, forg⟩⟩; dsimp only at hOrd hFg hM hMin; subst tP forg
    unfold sig1KeyActiveStep sig1KeyTargetGenSpk sig1KeyStepB5 sig1KeyStep toStat fromStat; dsimp only
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hM]
    cases (u.val == k) with
    | false => simp [map_eq_bind_pure_comp]
    | true =>
      simp only [↓reduceIte]
      cases fg.base.spkBundles.any (fun (p, _) => p == (u.val, j.val)) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases fg.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp
        | some p =>
          rcases p with ⟨_, _⟩; cases sb with
          | zero =>
            have h0 : slack S b = 0 := by omega
            simp [h0]
          | succ sb' =>
            rw [show sb' + 1 + slack S b = (sb' + slack S b) + 1 by omega]
            simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map_apply, id_eq, Nat.add_sub_cancel]
  | initiateOPK u i bnd | initiateNoOPK u i bnd =>
    have hEB : simulateQ (primBaseImpl P) (extractBundleForgeryActivePrim S stA.resolvedPrin? stA.inner.targetPk
          stA.inner.fg.base.principals stA.inner.fg.base.spkBundles bnd none) =
        simulateQ (primBaseImpl P) (extractBundleForgeryPrimB5 S k stA.inner.targetPk
          stA.inner.fg.base.principals stA.inner.fg.base.spkBundles bnd none) := by
      rcases hTp with hN | ⟨k0, _, hS⟩
      · simp only [hN, k, Option.getD_none]
        unfold extractBundleForgeryActivePrim extractBundleForgeryPrimB5 extractBundleForgeryPrim bundleLengthsOk
        split_ifs
        · simp only [simulateQ_bind, simulateQ_isHonestUncorruptedPeerPrim S P _ bnd.ikB hLen, pure_bind]
          congr 1; ext _; congr 1; ext _; simp only [simulateQ_pure]; congr 1
          cases hPeer : isHonestUncorruptedPeer P stA.inner.fg.base.principals bnd.ikB with
          | none => rfl
          | some p =>
            rcases findHonestPrincipal_of_isHonestUncorruptedPeer_eq_some P _ bnd.ikB hPeer with ⟨e, _, hm, _⟩
            simp [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (hLt (p, e) hm))]
        · rfl
      · simp only [hS, k, Option.getD_some]
        unfold extractBundleForgeryActivePrim extractBundleForgeryPrimB5 extractBundleForgeryPrim bundleLengthsOk
        split_ifs
        · congr 1; congr 1; funext p?; congr 1; funext _; congr 1; funext _; cases p? <;> rfl
        · rfl
    rcases stA with ⟨tp, ⟨fg, tP, tPk, sb, forg⟩⟩; dsimp only at hOrd hFg hEB; subst tP forg
    unfold sig1KeyActiveStep sig1KeyStepB5 toStat fromStat; dsimp only
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, run_bind,
      simulateQ_embedPrim_sigDdh_run, map_bind, bind_map_left, hEB]
    congr 1; ext fg'; cases fg'.isSome <;>
      simp [simulateQ_bind, run_bind, simulateQ_pure, run_pure, map_eq_bind_pure_comp, bind_assoc]
  | _ =>
    refine simMapFrom b P sk stA.resolvedPrin? ord msgs ?_
    rcases stA with ⟨tp, ⟨fg, tP, tPk, sb, forg⟩⟩; dsimp only at hOrd hFg; subst tP forg
    unfold sig1KeyActiveStep sig1KeyStepB5 sig1KeyStep toStat fromStat; simp [map_eq_bind_pure_comp]

private theorem stepB5BudSupp {S : Setup} (P : Primitives) (sk : Bytes) (maxLen : ℕ) (gq : KeyIndQuery S)
    (stS : StatSt S) (msgs : List Bytes) {res : (KeyIndResponse × StatSt S) × List Bytes}
    (hMem : res ∈ support ((simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyStepB5 S maxLen gq stS)).run msgs)) :
    res.1.2.signBudget = stS.signBudget ∨ (1 ≤ stS.signBudget ∧ res.1.2.signBudget + 1 = stS.signBudget) := by
  have hPure {r : KeyIndResponse} {s : StatSt S} {ms : List Bytes}
      (h : res ∈ support ((simulateQ (fullSig P P.isValidDhTriple sk) (pure (r, s))).run ms))
      (hs : s.signBudget = stS.signBudget) : res.1.2.signBudget = stS.signBudget := by
    simp only [simulateQ_pure, run_pure, support_pure, mem_singleton_iff] at h; subst h; exact hs
  have hBind {β : Type} {ms : List Bytes} (m : OracleComp SigDdhSimSpec β) (f : β → KeyIndResponse × StatSt S)
      (hf : ∀ y, (f y).2.signBudget = stS.signBudget)
      (h : res ∈ support ((simulateQ (fullSig P P.isValidDhTriple sk) (m >>= fun y => pure (f y))).run ms)) :
      res.1.2.signBudget = stS.signBudget := by
    simp only [simulateQ_bind, run_bind, simulateQ_pure, run_pure, mem_support_bind, support_pure, mem_singleton_iff] at h
    rcases h with ⟨⟨y, _⟩, _, hEq⟩; subst hEq; exact hf y
  unfold sig1KeyStepB5 at hMem; cases hFg : stS.forgery.isSome
  · rw [hFg] at hMem; simp only [Bool.false_eq_true, ↓reduceIte] at hMem
    cases gq with
    | initiateOPK u i bnd | initiateNoOPK u i bnd =>
      simp only [simulateQ_bind, run_bind, mem_support_bind] at hMem
      rcases hMem with ⟨⟨fg', _⟩, _, h2⟩
      cases hFs : fg'.isSome <;> rw [hFs] at h2
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2; exact Or.inl (hBind _ _ (fun _ => rfl) h2)
      · simp only [↓reduceIte] at h2; exact Or.inl (hPure h2 rfl)
    | initPrin u =>
      unfold sig1KeyStep at hMem; rw [hFg] at hMem; simp only [Bool.false_eq_true, ↓reduceIte] at hMem
      cases hAny : stS.fg.base.principals.any (fun x => x.1 == u.val) <;> rw [hAny] at hMem
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, run_bind, simulateQ_pure, run_pure,
          mem_support_bind, support_pure, mem_singleton_iff] at hMem
        rcases hMem with ⟨_, _, _, _, hEq⟩; subst hEq; exact Or.inl rfl
      · simp only [↓reduceIte] at hMem; exact Or.inl (hPure hMem rfl)
    | genSPK u j =>
      unfold sig1KeyStep at hMem; rw [hFg] at hMem; simp only [Bool.false_eq_true, ↓reduceIte] at hMem
      cases hTgt : (u.val == stS.targetParty) <;> rw [hTgt] at hMem
      · simp only [Bool.false_eq_true, ↓reduceIte] at hMem; exact Or.inl (hBind _ _ (fun _ => rfl) hMem)
      · simp only [↓reduceIte] at hMem
        cases hDup : stS.fg.base.spkBundles.any (fun x => x.1 == (u.val, j.val)) <;> rw [hDup] at hMem
        · simp only [Bool.false_eq_true, ↓reduceIte] at hMem
          cases hFind : stS.fg.base.principals.find? (fun x => x.1 == u.val) with
          | none => rw [hFind] at hMem; exact Or.inl (hPure hMem rfl)
          | some kv =>
            rcases kv with ⟨_, _⟩; rw [hFind] at hMem; dsimp only at hMem
            cases hSb : stS.signBudget with
            | zero => rw [hSb] at hMem; exact Or.inl (by simpa [hSb] using hPure hMem rfl)
            | succ sb' =>
              rw [hSb] at hMem
              simp only [simulateQ_bind, run_bind, simulateQ_pure, run_pure, mem_support_bind,
                support_pure, mem_singleton_iff] at hMem
              rcases hMem with ⟨_, _, _, _, _, _, _, _, ⟨_, _⟩, _, _, _, hEq⟩; subst hEq; exact Or.inr ⟨by omega, rfl⟩
        · simp only [↓reduceIte] at hMem; exact Or.inl (hPure hMem rfl)
    | _ =>
      unfold sig1KeyStep at hMem; rw [hFg] at hMem; simp only [Bool.false_eq_true, ↓reduceIte] at hMem
      exact Or.inl (hBind _ _ (fun _ => rfl) hMem)
  · rw [hFg] at hMem; simp only [↓reduceIte] at hMem; exact Or.inl (hPure hMem rfl)

private theorem applyStat {S : Setup} {b : QueryBudget} {P : Primitives} {hP : CryptoWellFormedPrimitivesδ P}
    {ord k : ℕ} {tp' : Option Nat} {uSk sk : Bytes} {huSk : uSk.length = 32} {hvSk : sk.length = 32}
    {gq : KeyIndQuery S} {rem : ℕ} {hst : FgSt S} {stA : ActSt S} {msgs : List Bytes}
    (hMin : min (rem + 1) (stA.inner.signBudget + slack S b) ≤ stA.inner.signBudget)
    (hm1 : (actPreImpl ord (some sk) S P gq).run hst = (pqxdhKeyInd1KeyFgPreImpl k (some sk) S P gq).run hst)
    (hm2 : (simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyActiveStep S b.q_total gq stA)).run msgs =
      (fun res => ((res.1.1, fromStat b tp' ord res.1.2), res.2)) <$>
      (simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyStepB5 S b.q_total gq (toStat b k stA))).run msgs)
    (hRelS : Sig1KeyRel S b P hP k uSk sk huSk hvSk (rem + 1) hst (toStat b k stA) msgs)
    (k1 : KeyIndResponse × FgSt S → ProbComp Bool) (k2 : (KeyIndResponse × ActSt S) × List Bytes → ProbComp Bool)
    (hSafeBr : ∀ r hst', (r, hst') ∈ support ((pqxdhKeyInd1KeyFgPreImpl k (some sk) S P gq).run hst) →
      (keyIndSigLens S).Safe P k hst'.base → 𝒟[k1 (r, hst')] {true} = 0)
    (hWonBr : ∀ r stA' msgs', Sig1KeyWon P sk stA'.inner msgs' → 1 ≤ 𝒟[k2 ((r, stA'), msgs')] {true})
    (hContBr : ∀ r hst' stS' msgs', (r, hst') ∈ support ((pqxdhKeyInd1KeyFgPreImpl k (some sk) S P gq).run hst) →
      min rem ((fromStat b tp' ord stS').inner.signBudget + slack S b) ≤ (fromStat b tp' ord stS').inner.signBudget →
      Sig1KeyRel S b P hP k uSk sk huSk hvSk rem hst' (toStat b k (fromStat b tp' ord stS')) msgs' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 ((r, fromStat b tp' ord stS'), msgs')] {true}) :
    𝒟[(actPreImpl ord (some sk) S P gq).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyActiveStep S b.q_total gq stA)).run msgs >>= k2] {true} := by
  let mS := (pqxdhKeyInd1KeyFgPreImpl k (some sk) S P gq).run hst
  let mR := (simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyStepB5 S b.q_total gq (toStat b k stA))).run msgs
  let k1' : KeyIndResponse × FgSt S → ProbComp Bool := open scoped Classical in fun x => if x ∈ support mS then k1 x else pure false
  let k2' : (KeyIndResponse × StatSt S) × List Bytes → ProbComp Bool := open scoped Classical in
    fun x => if x ∈ support mR then k2 ((x.1.1, fromStat b tp' ord x.1.2), x.2) else pure true
  rw [hm1, OracleComp.evalDist_bind_congr_of_support mS k1 k1' (fun x hx => by simp only [k1', hx, ↓reduceIte]),
    hm2, bind_map_left, OracleComp.evalDist_bind_congr_of_support mR _ k2' (fun x hx => by simp only [k2', hx, ↓reduceIte])]
  refine sig1Key_step_coupling_b5 S b P hP k uSk sk huSk hvSk gq rem hst (toStat b k stA) msgs hRelS k1' k2'
    (fun r hst' hSf => by
      dsimp only [k1']; split_ifs with hx
      · exact hSafeBr r hst' hx hSf
      · simp)
    (fun r stS' msgs' hW => by
      dsimp only [k2']; split_ifs with hy
      · exact hWonBr r _ msgs' hW
      · simp)
    fun r hst' stS' msgs' hRel' => by
      dsimp only [k1', k2']; split_ifs with hx hy
      · have hBS := stepB5BudSupp P sk b.q_total gq (toStat b k stA) msgs hy
        dsimp only [toStat] at hBS
        have hGe : slack S b ≤ stS'.signBudget := by omega
        have hMin' : min rem ((fromStat b tp' ord stS').inner.signBudget + slack S b) ≤
            (fromStat b tp' ord stS').inner.signBudget := by dsimp only [fromStat]; omega
        refine hContBr r hst' stS' msgs' hx hMin' ?_
        have hRnd : toStat b k (fromStat b tp' ord stS') = { stS' with targetParty := k } := by
          cases stS'; dsimp only [toStat, fromStat] at hGe ⊢; congr 1; omega
        rw [hRnd]; have hP0 := hRel'.2.1; cases stS'; dsimp at hP0; subst hP0; exact hRel'
      · simp
      · simp
      · simp

private theorem preInitEqStat {S : Setup} (P : Primitives) (ord k : ℕ) (sk : Bytes) (u : Fin S.N_id) (hst : FgSt S)
    (hC : hst.base.principals.any (fun (idx, _) => idx == u.val) = true ∨ (hst.base.principals.length == ord) = (u.val == k)) :
    (actPreImpl ord (some sk) S P (.initPrin u)).run hst = (pqxdhKeyInd1KeyFgPreImpl k (some sk) S P (.initPrin u)).run hst := by
  unfold actPreImpl pqxdhKeyInd1KeyFgPreImpl actPreInit fg1KeyPreInitPrin liftFgBase
  simp only [StateT_run_mk, run_bind, run_get, pure_bind]
  rcases hC with hA | hE
  · simp [hA]
  · cases hst.base.principals.any (fun (idx, _) => idx == u.val) <;> simp [hE]

private theorem stepInitEqStat {S : Setup} (b : QueryBudget) (ord k maxLen : ℕ) (tp' : Option Nat)
    (u : Fin S.N_id) (stA : ActSt S) (hOrd : stA.inner.targetParty = ord) (hFg : stA.inner.forgery = none)
    (hC : (stA.inner.fg.base.principals.any (fun (idx, _) => idx == u.val) = true ∧ tp' = stA.resolvedPrin?) ∨
      (stA.inner.fg.base.principals.any (fun (idx, _) => idx == u.val) = false ∧
        (stA.inner.fg.base.principals.length == ord) = (u.val == k) ∧
        tp' = if u.val == k then some u.val else stA.resolvedPrin?)) :
    sig1KeyActiveStep S maxLen (.initPrin u) stA =
      Prod.map id (fromStat b tp' ord) <$> sig1KeyStepB5 S maxLen (.initPrin u) (toStat b k stA) := by
  rcases stA with ⟨tp, ⟨fg, tP, tPk, sb, forg⟩⟩; dsimp only at hOrd hFg hC; subst tP forg
  unfold sig1KeyActiveStep sig1KeyStepB5 sig1KeyStep toStat fromStat; dsimp only
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rcases hC with ⟨hA, rfl⟩ | ⟨hAF, hE, rfl⟩
  · simp [hA]
  · simp [hAF, hE, map_eq_bind_pure_comp, bind_assoc]

private theorem stepNoRetarget {S : Setup} {b : QueryBudget} {P : Primitives} {hP : CryptoWellFormedPrimitivesδ P}
    {ord k : ℕ} {uSk sk : Bytes} {huSk : uSk.length = 32} {hvSk : sk.length = 32} {gq : KeyIndQuery S}
    {rem : ℕ} {hst : FgSt S} {stA : ActSt S} {msgs : List Bytes}
    (hOrd : stA.inner.targetParty = ord)
    (hMin : min (rem + 1) (stA.inner.signBudget + slack S b) ≤ stA.inner.signBudget)
    (hTp : (stA.resolvedPrin? = none ∧ k = S.N_id) ∨ (k < S.N_id ∧ stA.resolvedPrin? = some k))
    (hRelS : Sig1KeyRel S b P hP k uSk sk huSk hvSk (rem + 1) hst (toStat b k stA) msgs)
    (hNoRet : ∀ u : Fin S.N_id, gq = .initPrin u →
      hst.base.principals.any (fun (idx, _) => idx == u.val) = false → hst.base.principals.length ≠ ord ∧ u.val ≠ k)
    (PInv : KeyIndState S → Prop) (hInv0 : PInv hst.base)
    (hInitInv : ∀ u : Fin S.N_id, ∀ e, gq = .initPrin u →
      hst.base.principals.any (fun (idx, _) => idx == u.val) = false →
      PInv { hst.base with principals := (u.val, e) :: hst.base.principals })
    (hPresInv : ∀ base', base'.principals.length = hst.base.principals.length →
      prinAtOrd? ord base'.principals = prinAtOrd? ord hst.base.principals → PInv base')
    (k1 : KeyIndResponse × FgSt S → ProbComp Bool) (k2 : (KeyIndResponse × ActSt S) × List Bytes → ProbComp Bool)
    (hSafeK : ∀ r hst', PInv hst'.base → (keyIndSigLens S).Safe P k hst'.base → 𝒟[k1 (r, hst')] {true} = 0)
    (hWon : ∀ r stA' msgs', Sig1KeyWon P sk stA'.inner msgs' → 1 ≤ 𝒟[k2 ((r, stA'), msgs')] {true})
    (hContK : ∀ r hst' stS' msgs', PInv hst'.base →
      min rem ((fromStat b stA.resolvedPrin? ord stS').inner.signBudget + slack S b) ≤
        (fromStat b stA.resolvedPrin? ord stS').inner.signBudget →
      Sig1KeyRel S b P hP k uSk sk huSk hvSk rem hst' (toStat b k (fromStat b stA.resolvedPrin? ord stS')) msgs' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 ((r, fromStat b stA.resolvedPrin? ord stS'), msgs')] {true}) :
    𝒟[(actPreImpl ord (some sk) S P gq).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyActiveStep S b.q_total gq stA)).run msgs >>= k2] {true} := by
  rcases relSimPrins hRelS with ⟨hSimLen, hSimAny, hSimDh, hSimLt⟩
  have hParts : (actPreImpl ord (some sk) S P gq).run hst = (pqxdhKeyInd1KeyFgPreImpl k (some sk) S P gq).run hst ∧
      (simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyActiveStep S b.q_total gq stA)).run msgs =
        (fun res => ((res.1.1, fromStat b stA.resolvedPrin? ord res.1.2), res.2)) <$>
        (simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyStepB5 S b.q_total gq (toStat b k stA))).run msgs ∧
      (∀ r hst', (r, hst') ∈ support ((pqxdhKeyInd1KeyFgPreImpl k (some sk) S P gq).run hst) → PInv hst'.base) := by
    by_cases hIsInit : ∃ u, gq = .initPrin u
    · rcases hIsInit with ⟨u, rfl⟩
      have hC : hst.base.principals.any (fun (idx, _) => idx == u.val) = true ∨
          (hst.base.principals.any (fun (idx, _) => idx == u.val) = false ∧
           (hst.base.principals.length == ord) = false ∧ (u.val == k) = false) := by
        cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val) with
        | true => exact Or.inl rfl
        | false => exact Or.inr ⟨rfl, beq_eq_false_iff_ne.mpr (hNoRet u rfl hAny).1, beq_eq_false_iff_ne.mpr (hNoRet u rfl hAny).2⟩
      refine ⟨preInitEqStat P ord k sk u hst (hC.imp id fun ⟨_, h1, h2⟩ => h1.trans h2.symm),
        simMapFrom b P sk stA.resolvedPrin? ord msgs (stepInitEqStat b ord k b.q_total stA.resolvedPrin? u stA hOrd hRelS.1
          (by rcases hC with hA | ⟨hAF, h1, h2⟩
              · exact Or.inl ⟨by rw [hSimAny]; exact hA, rfl⟩
              · exact Or.inr ⟨by rw [hSimAny]; exact hAF, by rw [hSimLen, h1, h2], by simp [h2]⟩)),
        fun r hst' hx => ?_⟩
      rcases preInitSupp P u _ hst hx with ⟨_, hB⟩ | ⟨hAF, e, hB⟩
      · rw [hB]; exact hInv0
      · rw [hB]; exact hInitInv u e rfl hAF
    · have hNoI : ∀ u, gq ≠ .initPrin u := fun u hu => hIsInit ⟨u, hu⟩
      have hGetD : stA.resolvedPrin?.getD S.N_id = k := by rcases hTp with ⟨hN, rfl⟩ | ⟨_, hS⟩ <;> simp [*]
      have hm2 := simStepNonInit b P sk ord b.q_total rem gq hNoI stA msgs hOrd hRelS.1
        (hTp.imp And.left fun ⟨hk, hS⟩ => ⟨k, hk, hS⟩) hSimDh hSimLt hMin
      dsimp only at hm2; rw [hGetD] at hm2
      refine ⟨by cases gq with | initPrin u => exact absurd rfl (hNoI u) | _ => rfl, hm2, fun r hst' hx => ?_⟩
      have hFg : (r, hst') ∈ support ((pqxdhKeyIndFgImpl S P gq).run hst) := by
        cases gq with | initPrin u => exact absurd rfl (hNoI u) | _ => exact hx
      have hPr := fgPresOrd P ord gq hst hNoI (r, hst') hFg; exact hPresInv hst'.base hPr.1 hPr.2
  exact applyStat hMin hParts.1 hParts.2.1 hRelS k1 k2
    (fun r hst' hx hSf => hSafeK r hst' (hParts.2.2 r hst' hx) hSf) hWon
    fun r hst' stS' msgs' hx hMin' hRel' => hContK r hst' stS' msgs' (hParts.2.2 r hst' hx) hMin' hRel'

private theorem stepCoupling {S : Setup} {b : QueryBudget} {P : Primitives} {hP : CryptoWellFormedPrimitivesδ P}
    {ord : ℕ} {uSk sk : Bytes} {huSk : uSk.length = 32} {hvSk : sk.length = 32} {gq : KeyIndQuery S}
    {rem : ℕ} {hst : FgSt S} {stA : ActSt S} {msgs : List Bytes}
    (hRel : ActRel S b P hP ord uSk sk huSk hvSk (rem + 1) hst stA msgs)
    (k1 : KeyIndResponse × FgSt S → ProbComp Bool) (k2 : (KeyIndResponse × ActSt S) × List Bytes → ProbComp Bool)
    (hSafe : ∀ r hst' k, ord < hst'.base.principals.length → prinAtOrd? ord hst'.base.principals = some k →
      (keyIndSigLens S).Safe P k hst'.base → 𝒟[k1 (r, hst')] {true} = 0)
    (hWon : ∀ r stA' msgs', Sig1KeyWon P sk stA'.inner msgs' → 1 ≤ 𝒟[k2 ((r, stA'), msgs')] {true})
    (hCont : ∀ r hst' stA' msgs', ActRel S b P hP ord uSk sk huSk hvSk rem hst' stA' msgs' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 ((r, stA'), msgs')] {true}) :
    𝒟[(actPreImpl ord (some sk) S P gq).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (fullSig P P.isValidDhTriple sk) (sig1KeyActiveStep S b.q_total gq stA)).run msgs >>= k2] {true} := by
  rcases hRel with ⟨hOrd, hMin, ⟨hTp, hLenLe, hRelS⟩ | ⟨k, hTp, hkLt, hOrdLt, hPO, hRelS⟩⟩
  · by_cases hRet : ∃ u : Fin S.N_id, gq = .initPrin u ∧
        hst.base.principals.any (fun (idx, _) => idx == u.val) = false ∧ hst.base.principals.length = ord
    · rcases hRet with ⟨u, rfl, hAF, hLEq⟩
      rcases relSimPrins hRelS with ⟨hSL, hSA, _, _⟩
      have hm1 := preInitEqStat P ord u.val sk u hst (Or.inr (by simp [hLEq]))
      have hm2 := simMapFrom b P sk (some u.val) ord msgs
        (stepInitEqStat b ord u.val b.q_total (some u.val) u stA hOrd hRelS.1
          (Or.inr ⟨by rw [hSA]; exact hAF, by simp [hSL, hLEq], by simp⟩))
      have hSuppU (r) (hst') (hx : (r, hst') ∈ support ((pqxdhKeyInd1KeyFgPreImpl u.val (some sk) S P (.initPrin u)).run hst)) :
          ord < hst'.base.principals.length ∧ prinAtOrd? ord hst'.base.principals = some u.val := by
        rcases preInitSupp P u _ hst hx with ⟨hT, _⟩ | ⟨_, _, hB⟩
        · rw [hAF] at hT; cases hT
        · rw [hB]; exact ⟨by simp [hLEq], prinAtOrd?_cons_eq hLEq⟩
      exact applyStat hMin hm1 hm2 (relRetarget u hAF hRelS) k1 k2
        (fun r hst' hx hSf => hSafe r hst' u.val (hSuppU r hst' hx).1 (hSuppU r hst' hx).2 hSf) hWon
        fun r hst' stS' msgs' hx hMin' hRel' => hCont r hst' (fromStat b (some u.val) ord stS') msgs'
          ⟨rfl, hMin', Or.inr ⟨u.val, rfl, u.isLt, (hSuppU r hst' hx).1, (hSuppU r hst' hx).2, hRel'⟩⟩
    · exact stepNoRetarget hOrd hMin (Or.inl ⟨hTp, rfl⟩) hRelS
        (fun u hGq hA => ⟨fun hE => hRet ⟨u, hGq, hA, hE⟩, Nat.ne_of_lt u.isLt⟩)
        (fun base => base.principals.length ≤ ord) hLenLe
        (fun u _ hGq hA => by have : hst.base.principals.length ≠ ord := fun hE => hRet ⟨u, hGq, hA, hE⟩; simp; omega)
        (fun _ hL _ => by rw [hL]; exact hLenLe) k1 k2
        (fun _ _ _ ⟨hVP', ⟨_, hek⟩, _⟩ => absurd (hVP'.1 _ hek) (Nat.lt_irrefl _)) hWon
        fun r hst' stS' msgs' hLe' hMin' hRel' =>
          hCont r hst' (fromStat b stA.resolvedPrin? ord stS') msgs' ⟨rfl, hMin', Or.inl ⟨hTp, hLe', hRel'⟩⟩
  · exact stepNoRetarget hOrd hMin (Or.inr ⟨hkLt, hTp⟩) hRelS
      (fun u _ hA => ⟨Nat.ne_of_gt hOrdLt, fun hEq => by
        rcases Option.map_eq_some_iff.mp hPO with ⟨⟨k', e0⟩, hGet, hK⟩
        have hT : hst.base.principals.any (fun (idx, _) => idx == u.val) = true :=
          List.any_eq_true.mpr ⟨(k', e0), List.mem_reverse.mp (List.mem_of_getElem? hGet),
            beq_iff_eq.mpr (hK.trans hEq.symm)⟩
        rw [hA] at hT; cases hT⟩)
      (fun base => ord < base.principals.length ∧ prinAtOrd? ord base.principals = some k) ⟨hOrdLt, hPO⟩
      (fun _ _ _ _ => ⟨by simp; omega, by rw [prinAtOrd?_cons_lt hOrdLt]; exact hPO⟩)
      (fun _ hL hP' => ⟨by omega, hP'.trans hPO⟩) k1 k2
      (fun r hst' ⟨hLt', hPO'⟩ hSf => hSafe r hst' k hLt' hPO' hSf) hWon
      fun r hst' stS' msgs' ⟨hLt', hPO'⟩ hMin' hRel' =>
        hCont r hst' (fromStat b stA.resolvedPrin? ord stS') msgs' ⟨rfl, hMin', Or.inr ⟨k, hTp, hkLt, hLt', hPO', hRel'⟩⟩

/-! ## Simulation induction and active `G0_1 -> G2` bounds -/

private theorem simActiveLe {S : Setup} {α : Type} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {ord : ℕ} {uSk sk : Bytes} {huSk : uSk.length = 32}
    {hvSk : sk.length = 32} (oa : OracleComp (unifSpec + keyIndSpec S) α) (rem : ℕ)
    (hQb : IsQueryBoundP oa (fun q : ℕ ⊕ KeyIndQuery S => isGameQuery q = true) rem)
    (hst : FgSt S) (stA : ActSt S) (msgs : List Bytes)
    (hRel : ActRel S b P hP ord uSk sk huSk hvSk rem hst stA msgs) :
    𝒟[(simulateQ (unifFg S + actPreImpl ord (some sk) S P) oa).run hst >>= fun (_, s) => pure (badAtOrd S P ord s.base)] {true} ≤
    𝒟[(simulateQ (fullSig P P.isValidDhTriple sk) (runWithSigDdhStep (sig1KeyActiveStep S b.q_total) oa stA)).run msgs >>=
      fun res => pure (actWin P sk res)] {true} := by
  induction oa using OracleComp.inductionOn generalizing rem hst stA msgs with
  | pure _ =>
    rcases hRel with ⟨_, _, ⟨_, hLe, _⟩ | ⟨k, _, _, _, hPO, hRelS⟩⟩
    · simp [run_pure, badAtOrd, prinAtOrd?_none hLe]
    · simp [run_pure, badAtOrd, hasBadSigKeyIndAt, SigGameLens.badAt, keyIndSigLens, hPO,
        any_peerPartyIdx_eq_false_of_cleanPeers S P k hst.base.principals (badPeersKeyInd hst.base) hRelS.2.2.2.2.2.1]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hQb
    cases q with
    | inl n =>
      rcases hQb with ⟨_, hC⟩; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hC
      rw [runWithSigDdhStep_query_inl, simSig_query_inl]; simp only [simulateQ_run_query_inl, bind_assoc]
      exact evalDist_bind_true_mono_of_support _ _ _ fun u _ => ih u rem (hC u) hst stA msgs hRel
    | inr gq =>
      rcases hQb with ⟨hAbs | _, hC⟩; · exact absurd rfl hAbs
      cases rem with
      | zero => omega
      | succ rem' =>
        simp only [isGameQuery, ↓reduceIte, Nat.add_sub_cancel] at hC
        rw [simulateQ_run_query_inr, runWithSigDdhStep_query_inr]; simp only [simulateQ_bind, run_bind, bind_assoc]
        exact stepCoupling hRel
          (fun y => (simulateQ (unifFg S + actPreImpl ord (some sk) S P) (k y.1)).run y.2 >>= fun (_, s) => pure (badAtOrd S P ord s.base))
          (fun z => (simulateQ (fullSig P P.isValidDhTriple sk) (runWithSigDdhStep (sig1KeyActiveStep S b.q_total) (k z.1.1) z.1.2)).run z.2 >>=
            fun res => pure (actWin P sk res))
          (fun r hst' k' hLt' hO' hSf => safe_eq_zero P ord k' (some sk) (k r) hst' hLt' hO' hSf)
          (fun r stA' msgs' hW => one_le_won P P.isValidDhTriple sk b.q_total (k r) stA' msgs' hW)
          fun r hst' stA' msgs' hRel' => ih r rem' (hC r) hst' stA' msgs' hRel'

/-- Activity-bounded union bound on `badSigNoCollProbKeyInd1Key` via creation-order guessing. -/
theorem badSigNoCollProbKeyInd1Key_le_gapSigEufCma_active
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    badSigNoCollProbKeyInd1Key S P A.1 ≤ (activeIdCount S b.q_on : ℝ) *
      GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) := by
  have hAt (ord : ℕ) : badProbAtOrd S P ord A.1 ≤
      GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt ord S b A) := by
    unfold badProbAtOrd GapSigEufCmaReal GapSigEufCma
    refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
    rw [← evalDist_preSample ord P A.1 (badAtOrd S P ord), gapSigEufCmaExp_eq_fullImpl]
    unfold sigReductionKeyInd1KeyActiveAt sigReductionKeyInd1KeyActiveRunAt; dsimp only
    let uSk : Bytes := List.replicate 32 0
    refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun sk hSk => ?_
    simp only [simulateQ_bind, run_bind, simulateQ_unifSigDdh_run, simulateQ_pure, run_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind]
    refine evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
    have hInitEq : toStat b S.N_id (Sig1KeyActiveSimState.empty S b secb ord (P.sigPkGen sk)) =
        Sig1KeySimState.empty S secb S.N_id (P.sigPkGen sk) := by
      dsimp [toStat, Sig1KeyActiveSimState.empty, Sig1KeySimState.empty, slack, activeSigBudget]; congr 1; omega
    have hRel0 : Sig1KeyRel S b P hP S.N_id uSk sk (by simp [uSk]) (length_of_mem_support_sampleScalar32 hSk)
        b.q_total (KeyIndFgCutoffState.empty S secb)
        (toStat b S.N_id (Sig1KeyActiveSimState.empty S b secb ord (P.sigPkGen sk))) [] := by
      rw [hInitEq]; exact sig1KeyRel_empty S b P hP S.N_id uSk sk (by simp [uSk]) (length_of_mem_support_sampleScalar32 hSk) secb
    exact simActiveLe A.1.run b.q_total A.2.2.2.2.1 (KeyIndFgCutoffState.empty S secb)
      (Sig1KeyActiveSimState.empty S b secb ord (P.sigPkGen sk)) []
      ⟨rfl, by dsimp [Sig1KeyActiveSimState.empty, slack, activeSigBudget]; omega, Or.inl ⟨rfl, Nat.zero_le ord, hRel0⟩⟩
  have hSumEq : (∑ ord ∈ Finset.range (activeIdCount S b.q_on),
      GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt ord S b A)) =
      (activeIdCount S b.q_on : ℝ) * GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) := by
    by_cases hn : activeIdCount S b.q_on = 0
    · simp [hn]
    · have hSwap : 𝒟[gapSigEufCmaExp P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A)] =
          𝒟[RoKem.sampleIndexRange (activeIdCount S b.q_on) >>= fun ord =>
            gapSigEufCmaExp P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt ord S b A)] := by
        simp only [gapSigEufCmaExp_eq_fullImpl]; unfold sigReductionKeyInd1KeyActive sigReductionKeyInd1KeyActiveAt; dsimp only
        simp only [hn, ↓reduceIte, simulateQ_bind, run_bind, simulateQ_unifSigDdh_run, bind_map_left, bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap]
      unfold GapSigEufCmaReal GapSigEufCma; rw [hSwap]
      exact (mul_toReal_sampleIndexRange_bind_eq_sum (activeIdCount S b.q_on)
        fun ord => gapSigEufCmaExp P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt ord S b A)).symm
  calc badSigNoCollProbKeyInd1Key S P A.1
      ≤ ∑ ord ∈ Finset.range (activeIdCount S b.q_on), badProbAtOrd S P ord A.1 := badSigNoColl_le_sum_ord S b P A
    _ ≤ ∑ ord ∈ Finset.range (activeIdCount S b.q_on),
          GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActiveAt ord S b A) :=
        Finset.sum_le_sum fun ord _ => hAt ord
    _ = (activeIdCount S b.q_on : ℝ) * GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) := hSumEq

theorem keyInd1Key_hop_G0_1_G2_active_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    |keyInd1KeyAdvG0_1 S P A.1 - keyInd1KeyAdvG2 S P A.1| ≤ (activeIdCount S b.q_on : ℝ) *
      GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) := by
  rw [← keyInd1KeyAdvG1_eq_G2 S P A.1]
  exact (keyInd1Key_hop_G0_1_G1_le_noCollProb S P A.1).trans
    (badSigNoCollProbKeyInd1Key_le_gapSigEufCma_active S P hP b A)

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigHop
