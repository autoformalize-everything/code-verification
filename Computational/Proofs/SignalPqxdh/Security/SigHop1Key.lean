/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.SigHop1KeyA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHop -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkCoupling
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.ProbComp
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhC -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhD -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhF -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhIk -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# One-Key `KeyInd` Bad-Signature Hop Step Coupling (`SigHop1Key`)

**Checked by Lean.** Provides the pre-sampled one-key `KeyIndFgCutoffState` oracle, safe-branch
preservation, `Sig1KeyRel` coupling invariant, and wire-length-guarded `sig1KeyStepB5` per-query
coupling consumed by `KeyInd1KeyActiveSigHop`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open SignalPqxdh
open OracleSpec OracleComp ENNReal MeasureTheory BigOperators
open SignalPqxdh.Security.RoKem
open SignalPqxdh.Security.FgGapDh
open SignalPqxdh.Security.Sig1Key
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh.Ik

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self StateT_run_mk MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

/-! ## Support-restricted continuations and preservation bridges -/

private noncomputable def withSupp {α : Type} (m : ProbComp α) (k : α → ProbComp Bool) (x : α) :
    ProbComp Bool := by
  classical exact if x ∈ support m then k x else pure false

private theorem evalDist_bind_withSupp_eq {α : Type} (m : ProbComp α) (k : α → ProbComp Bool) :
    𝒟[m >>= k] = 𝒟[m >>= withSupp m k] :=
  OracleComp.evalDist_bind_congr_of_support m k (withSupp m k) fun x hx => by
    unfold withSupp; simp [hx]

private theorem pqxdhKeyIndImpl_other_pres_raw (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (st : KeyIndState S)
    (h_not_init : ∀ u, q ≠ .initPrin u) (h_not_corr : ∀ u, q ≠ .corruptIK u)
    (h_not_spk : ∀ u j, q ≠ .genSPK u j) (h_not_iopk : ∀ u i b, q ≠ .initiateOPK u i b)
    (h_not_inoopk : ∀ u i b, q ≠ .initiateNoOPK u i b) :
    ∀ x ∈ support ((pqxdhKeyIndImpl true S P q).run st),
      x.2.principals = st.principals ∧ SpksPreserved S st.spkBundles x.2.spkBundles ∧
      badPeersKeyInd x.2 = badPeersKeyInd st := by
  intro x hx
  have hcomm := pqxdhKeyIndCachedImpl_commutes_cache true S P q st
  unfold CommutesRel at hcomm
  have hmem : (x.1, cacheKeyIndAdvKeys S P x.2) ∈
      support ((pqxdhKeyIndCachedImpl true S P q).run (cacheKeyIndAdvKeys S P st)) := by
    rw [hcomm, support_map]; exact ⟨x, hx, rfl⟩
  simpa [cacheKeyIndAdvKeys, badPeersKeyInd] using
    pqxdhKeyIndImpl_other_pres true S P q (cacheKeyIndAdvKeys S P st)
      h_not_init h_not_corr h_not_spk h_not_iopk h_not_inoopk _ hmem

/-! ## Pre-sampled one-key `KeyIndFgCutoffState` implementation -/

@[expose] noncomputable def fg1KeyPreInitPrin (kIdx : ℕ) (optSk : Option Bytes)
    (S : Setup) (P : Primitives) (u : Fin S.N_id) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
  let sk ← liftM (match optSk with
    | some sk0 => if u.val == kIdx then pure sk0 else sampleScalar32
    | none => sampleScalar32)
  let pk := P.x25519Base sk
  let entry : PrincipalEntry := {
    secIKA0 := sk, ikAPk := pk, secIKAsign := sk, ikSignPk := pk, corrupted := false
  }
  set { st with principals := (u.val, entry) :: st.principals }
  return .initPrinResp pk pk

/-- Pre-sampled one-key `KeyIndFgCutoffState` implementation substituting `optSk` at principal
    `kIdx` during `.initPrin` and delegating all other queries to `pqxdhKeyIndFgImpl`. -/
@[expose] noncomputable def pqxdhKeyInd1KeyFgPreImpl (kIdx : ℕ) (optSk : Option Bytes)
    (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .initPrin u => liftFgBase (fg1KeyPreInitPrin kIdx optSk S P u)
  | q           => pqxdhKeyIndFgImpl S P q

theorem pqxdhKeyInd1KeyFgPreImpl_non_initPrin_eq_fgPre {S : Setup}
    (kIdx : ℕ) (optSk : Option Bytes) (uSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hq : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyInd1KeyFgPreImpl kIdx optSk S P q =
      pqxdhKeyIndFgPreImpl false S.N_send_tot (noSpkIdx S) (some uSk) none S P q := by
  have hfg := (pqxdhKeyIndFgPreImpl_none_none_eq (S := S) false S.N_send_tot (noSpkIdx S) P).symm
  cases q with
  | initPrin u => exact False.elim (hq u rfl)
  | initiateOPK u i bundle =>
    change pqxdhKeyIndFgImpl S P (.initiateOPK u i bundle) = _; rw [hfg]
    have hlt := initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial
    have hne : (initSessionSlotIdx (.sendOPK u i) == S.N_send_tot) = false := by cond_solve
    unfold pqxdhKeyIndFgPreImpl fgPreInitiate; simp [hne]
  | initiateNoOPK u i bundle =>
    change pqxdhKeyIndFgImpl S P (.initiateNoOPK u i bundle) = _; rw [hfg]
    have hlt := initSessionSlotIdx_lt_of_isSendSessionId (.sendNoOPK u i) trivial
    have hne : (initSessionSlotIdx (.sendNoOPK u i) == S.N_send_tot) = false := by cond_solve
    unfold pqxdhKeyIndFgPreImpl fgPreInitiate; simp [hne]
  | genSPK u j => change pqxdhKeyIndFgImpl S P (.genSPK u j) = _; rw [hfg]; rfl
  | _ => rfl

theorem pqxdhKeyInd1KeyFgPreImpl_non_initPrin_eq_fgPreIk {S : Setup}
    (kIdx : ℕ) (optSk : Option Bytes) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hq : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyInd1KeyFgPreImpl kIdx optSk S P q =
      pqxdhKeyIndFgPreImplIk S.N_send_tot kIdx (some uSk) (some vSk) S P q := by
  rw [pqxdhKeyInd1KeyFgPreImpl_non_initPrin_eq_fgPre kIdx optSk uSk P q hq]
  cases q with | initPrin u => exact False.elim (hq u rfl) | _ => rfl

theorem mem_support_pqxdhKeyIndFgImpl_base {S : Setup} (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgImpl S P q).run hst)) :
    (x.1, x.2.base) ∈ support ((pqxdhKeyIndImpl true S P q).run hst.base) := by
  cases q <;> (unfold pqxdhKeyIndFgImpl at hx; supp_solve)

/-! ## Absorbing forgery and corrupted branches -/

/-- Absorbing win condition for `sigReductionKeyInd1KeyAt`: `st.forgery` holds a valid signature
    under `P.sigPkGen sk` on a message `mStar` not in `msgs`. -/
@[expose] def Sig1KeyWon {S : Setup} (P : Primitives) (sk : Bytes)
    (st : Sig1KeySimState S) (msgs : List Bytes) : Prop :=
  ∃ mStar sigStar,
    st.forgery = some (mStar, sigStar) ∧
    P.sigVerify (P.sigPkGen sk) mStar sigStar = true ∧
    mStar ∉ msgs

@[expose] noncomputable def sig1KeyWinBool {S : Setup} {α : Type} (P : Primitives) (sk : Bytes)
    (res : (α × Sig1KeySimState S) × List Bytes) : Bool :=
  let (mStar, sigStar) := res.1.2.forgery.getD ([], [])
  P.sigVerify (P.sigPkGen sk) mStar sigStar && decide (mStar ∉ res.2)

theorem fg1KeyPreInitPrin_safe_step (S : Setup) (P : Primitives) (kIdx : ℕ)
    (optSk : Option Bytes) (u : Fin S.N_id) (st : KeyIndState S)
    (hSafe : (keyIndSigLens S).Safe P kIdx st) :
    ∀ x ∈ support ((fg1KeyPreInitPrin kIdx optSk S P u).run st),
      (keyIndSigLens S).Safe P kIdx x.2 := by
  rcases hSafe with ⟨hVP, ⟨ek, hek⟩, hCorr, hClean⟩
  intro x hx
  unfold fg1KeyPreInitPrin at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  cases hAny : st.principals.any (fun (idx, _) => idx == u.val) with
  | true => rw [hAny] at hx; supp_norm; exact ⟨hVP, ⟨ek, hek⟩, hCorr, hClean⟩
  | false =>
    rw [hAny] at hx
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨sk0, _, rfl⟩
    let entry : PrincipalEntry := {
      secIKA0 := sk0, ikAPk := P.x25519Base sk0,
      secIKAsign := sk0, ikSignPk := P.x25519Base sk0, corrupted := false }
    have hCons := validPrincipals_cons S u entry st.principals hVP hAny
    have hne : u.val ≠ kIdx := fun hEq => hCons.2 (hEq ▸ List.mem_map_of_mem hek)
    refine ⟨hCons.1, ⟨ek, List.mem_cons_of_mem _ hek⟩, fun e he => ?_,
      cleanPeers_cons_principal S P kIdx u.val entry st.principals (badPeersKeyInd st) hClean⟩
    rcases List.mem_cons.mp he with hEq | hmem
    · injection hEq with h1 _; exact False.elim (hne h1.symm)
    · exact hCorr e hmem

theorem pqxdhKeyInd1KeyFgPreImpl_safe_step (S : Setup) (P : Primitives) (kIdx : ℕ)
    (optSk : Option Bytes) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hSafe : (keyIndSigLens S).Safe P kIdx hst.base) :
    ∀ x ∈ support ((pqxdhKeyInd1KeyFgPreImpl kIdx optSk S P q).run hst),
      (keyIndSigLens S).Safe P kIdx x.2.base := by
  intro x hx
  cases q with
  | initPrin u =>
    unfold pqxdhKeyInd1KeyFgPreImpl at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    exact fg1KeyPreInitPrin_safe_step S P kIdx optSk u hst.base hSafe (x.1, x.2.base) hb
  | corruptIK u =>
    exact (keyIndSigLens S).safe_step_corruptIK P kIdx u hst.base hSafe (x.1, x.2.base)
      (mem_support_pqxdhKeyIndFgImpl_base P (.corruptIK u) hst x hx)
  | genSPK u j =>
    exact (keyIndSigLens S).safe_step_genSPK P kIdx u j hst.base hSafe (x.1, x.2.base)
      (mem_support_pqxdhKeyIndFgImpl_base P (.genSPK u j) hst x hx)
  | initiateOPK u i bnd =>
    exact (keyIndSigLens S).safe_step_initiate P kIdx bnd _ hst.base
      (pqxdhKeyIndImpl_initiateOPK_pres true S P u i bnd hst.base) hSafe (x.1, x.2.base)
      (mem_support_pqxdhKeyIndFgImpl_base P (.initiateOPK u i bnd) hst x hx)
  | initiateNoOPK u i bnd =>
    exact (keyIndSigLens S).safe_step_initiate P kIdx bnd _ hst.base
      (pqxdhKeyIndImpl_initiateNoOPK_pres true S P u i bnd hst.base) hSafe (x.1, x.2.base)
      (mem_support_pqxdhKeyIndFgImpl_base P (.initiateNoOPK u i bnd) hst x hx)
  | genOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
  | revealSessionKey _ | roQuery _ | revealDhSecrets | registerKey _ | revealSpkSk _ _ =>
    exact (keyIndSigLens S).safe_step_other P kIdx _ hst.base
      (pqxdhKeyIndImpl_other_pres_raw S P _ hst.base
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
      hSafe (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)

/-! ## Active coupling invariant and per-query step coupling -/

@[simp] private theorem simulateQ_primSigDdhQ_x25519Base_run (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk s : Bytes) (msgs : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) (primSigDdhQ (.x25519Base s))).run msgs =
      pure (P.x25519Base s, msgs) :=
  simulateQ_primSigDdhQ_run P ddh sk (.x25519Base s) msgs

@[simp] private theorem simulateQ_primSigDdhQ_kemKeyGen_run (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk seed : Bytes) (msgs : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) (primSigDdhQ (.kemKeyGen seed))).run msgs =
      pure (P.kemKeyGen seed, msgs) :=
  simulateQ_primSigDdhQ_run P ddh sk (.kemKeyGen seed) msgs

theorem sessDeadIk_N_send_tot_eq_false {S : Setup} (P : Primitives) (V : Bytes)
    (hst : KeyIndFgCutoffState S)
    (hValidSess : ValidSessionIds S ((sessPksKeyInd S hst.base).map Prod.fst)) :
    sessDeadIk P S.N_send_tot V hst = false := by
  unfold sessDeadIk
  have hNone : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == S.N_send_tot) = none := by
    rw [List.find?_eq_none]; intro s hs hBeq
    have hSidMem : s.sid ∈ (sessPksKeyInd S hst.base).map Prod.fst :=
      List.mem_map.mpr ⟨(s.sid, s.hdr.ekAPk), List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩
    have hLt := initSessionSlotIdx_lt_of_isSendSessionId s.sid (hValidSess.1 s.sid hSidMem)
    exact absurd (beq_iff_eq.mp hBeq) (Nat.ne_of_lt hLt)
  rw [hNone]

theorem deadDh2_N_send_tot_eq_deadDh1 {S : Setup} (P : Primitives) (kIdx : ℕ) (V : Bytes)
    (hst : KeyIndFgCutoffState S) (hTgtV : prinTargetIsV kIdx V hst = true)
    (hValidSess : ValidSessionIds S ((sessPksKeyInd S hst.base).map Prod.fst)) :
    deadDh2 P S.N_send_tot kIdx V hst = deadDh1 kIdx hst := by
  unfold deadDh2
  rw [hTgtV, sessDeadIk_N_send_tot_eq_false P V hst hValidSess, Bool.true_and, Bool.or_false]

/-- Active coupling relation between the pre-sampled one-key game state `hst` and the
    `GapSigEufCma` simulator state `(st, msgs)`. -/
@[expose] def Sig1KeyRel (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (kIdx : ℕ)
    (uSk sk : Bytes) (huSk : uSk.length = 32) (hvSk : sk.length = 32)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : Sig1KeySimState S) (msgs : List Bytes) : Prop :=
  st.forgery = none ∧
  st.targetParty = kIdx ∧
  st.targetPk = P.sigPkGen sk ∧
  (∃ st0 : FgKeyIndSimState S,
    st.fg = clearFgTargetSign kIdx st0 ∧
    FgSimInvDh2 S b P hP S.N_send_tot kIdx uSk sk huSk hvSk rem hst st0) ∧
  deadDh1 kIdx hst = false ∧
  CleanPeers S P kIdx hst.base.principals (badPeersKeyInd hst.base) ∧
  2 * min S.N_spk_tot S.N_recv ≤
    2 * st.signBudget + (bundleSignedMessages kIdx hst.base.spkBundles).length ∧
  (∀ m ∈ msgs, m ∈ bundleSignedMessages kIdx hst.base.spkBundles) ∧
  (∀ kv ∈ hst.base.principals,
    (kv.1 == kIdx) = true → kv.2.secIKAsign = sk ∧ kv.2.ikSignPk = P.sigPkGen sk)

theorem sig1KeyRel_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (kIdx : ℕ)
    (uSk sk : Bytes) (huSk : uSk.length = 32) (hvSk : sk.length = 32) (secb : Bool) :
    Sig1KeyRel S b P hP kIdx uSk sk huSk hvSk b.q_total
      (KeyIndFgCutoffState.empty S secb)
      (Sig1KeySimState.empty S secb kIdx (P.sigPkGen sk)) [] :=
  ⟨rfl, rfl, rfl,
    ⟨FgGapDh.FgKeyIndSimState.empty S secb, rfl,
      fgSimInvDh2_empty S b P hP S.N_send_tot kIdx uSk sk huSk hvSk secb⟩,
    rfl, cleanPeers_nil S P kIdx [], Nat.le_refl _,
    fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩

theorem sig1KeyRel_weaken_rem {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {kIdx : ℕ}
    {uSk sk : Bytes} {huSk : uSk.length = 32} {hvSk : sk.length = 32}
    {rem : ℕ} {hst : KeyIndFgCutoffState S} {st : Sig1KeySimState S} {msgs : List Bytes}
    (hRel : Sig1KeyRel S b P hP kIdx uSk sk huSk hvSk (rem + 1) hst st msgs) :
    Sig1KeyRel S b P hP kIdx uSk sk huSk hvSk rem hst st msgs := by
  rcases hRel with ⟨hFgNone, hParty, hPk, ⟨st0, hClear, hInv⟩, hDead1, hClean, hBud, hMsgs, hSign⟩
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨hFgNone, hParty, hPk,
    ⟨st0, hClear, ⟨h1, h2, h3, by bound_solve, by bound_solve, h6, h7, h8, h9, h10, h11⟩⟩,
    hDead1, hClean, hBud, hMsgs, hSign⟩

theorem sig1KeyStep_delegated_run {S : Setup} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (kIdx : ℕ) (uSk sk : Bytes) (maxLen : ℕ)
    (q : KeyIndQuery S) (st : Sig1KeySimState S) (st0 : FgKeyIndSimState S) (msgs : List Bytes)
    (hClear : st.fg = clearFgTargetSign kIdx st0) (hPk : st.targetPk = P.x25519Base sk)
    (hNoInit : ∀ u, q ≠ .initPrin u)
    (hNoTargetCorr : ∀ u, q = .corruptIK u → (u.val == kIdx) = false)
    (hNoTargetSpk : ∀ u j, q = .genSPK u j → (u.val == kIdx) = false) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk)
      (do
        let (out, fg') ← embedGdhSigDdh
          (fgKeyIndStep false S.N_send_tot S.N_spk_tot S maxLen [] st.targetPk q st.fg)
        return (out, { st with fg := fg' }))).run msgs =
    (fun p : KeyIndResponse × FgKeyIndSimState S =>
      ((p.1, { st with fg := clearFgTargetSign kIdx p.2 }), msgs)) <$>
      (fgKeyIndSimImplIk P ddh S.N_send_tot kIdx S maxLen
        (P.x25519Base uSk) (P.x25519Base sk) q).run st0 := by
  have hNoSpk : S.N_spk_tot = noSpkIdx S := rfl
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_embedGdhSigDdh_run,
    simulateQ_gapDhFullImpl_fgKeyIndStep, simulateQ_pure, StateT.run_pure,
    map_eq_bind_pure_comp, bind_assoc]
  have hStepIk :
      fgKeyIndStepPureIk P ddh S.N_send_tot kIdx S maxLen
        (P.x25519Base uSk) (P.x25519Base sk) q st0 =
      fgKeyIndStepPure P ddh false S.N_send_tot (noSpkIdx S) S maxLen
        (P.x25519Base uSk) (P.x25519Base sk) q st0 := by
    cases q with | initPrin u => exact False.elim (hNoInit u rfl) | _ => rfl
  rw [hClear, hPk, hNoSpk,
    fgKeyIndStepPure_false_N_send_tot_U_irrel P ddh (noSpkIdx S) S maxLen [] (P.x25519Base uSk),
    fgKeyIndStepPure_clearFgTargetSign P ddh (noSpkIdx S) kIdx S maxLen
      (P.x25519Base uSk) (P.x25519Base sk) q st0 hNoInit hNoTargetCorr hNoTargetSpk,
    fgKeyIndSimImplIk_run, hStepIk]
  simp [map_eq_bind_pure_comp, bind_assoc]

/-! ### Per-Query Step Coupling Lemmas -/

section StepCoupling

variable {S : Setup} {b : QueryBudget} {P : Primitives} {hP : CryptoWellFormedPrimitivesδ P}
  {kIdx : ℕ} {uSk sk : Bytes} {huSk : uSk.length = 32} {hvSk : sk.length = 32}

private abbrev Rel1 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (kIdx : ℕ) (uSk sk : Bytes)
    (huSk : uSk.length = 32) (hvSk : sk.length = 32) :=
  Sig1KeyRel S b P hP kIdx uSk sk huSk hvSk

private abbrev FullImpl1 (P : Primitives) (sk : Bytes) :=
  gapSigEufCmaFullImpl P P.isValidDhTriple sk

private noncomputable abbrev PreStep1 (S : Setup) (P : Primitives) (kIdx : ℕ) (sk : Bytes) :=
  pqxdhKeyInd1KeyFgPreImpl kIdx (some sk) S P

private abbrev DelegStep (S : Setup) (b : QueryBudget) (q : KeyIndQuery S)
    (st : Sig1KeySimState S) : OracleComp SigDdhSimSpec (KeyIndResponse × Sig1KeySimState S) := do
  let (out, fg') ← embedGdhSigDdh
    (fgKeyIndStep false S.N_send_tot S.N_spk_tot S b.q_total [] st.targetPk q st.fg)
  return (out, { st with fg := fg' })

private abbrev ContBound (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (kIdx : ℕ) (uSk sk : Bytes)
    (huSk : uSk.length = 32) (hvSk : sk.length = 32) (rem : ℕ)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : (KeyIndResponse × Sig1KeySimState S) × List Bytes → ProbComp Bool) : Prop :=
  ∀ r hst' st' msgs',
    Sig1KeyRel S b P hP kIdx uSk sk huSk hvSk rem hst' st' msgs' →
    𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 ((r, st'), msgs')] {true}

private theorem sig1Key_step_delegated_coupling {q : KeyIndQuery S} {rem : ℕ}
    {hst : KeyIndFgCutoffState S} {st : Sig1KeySimState S} {st0 : FgKeyIndSimState S}
    {msgs : List Bytes} (hPk : st.targetPk = P.sigPkGen sk)
    (hClear : st.fg = clearFgTargetSign kIdx st0)
    (hInv : FgSimInvDh2 S b P hP S.N_send_tot kIdx uSk sk huSk hvSk (rem + 1) hst st0)
    (hDead1 : deadDh1 kIdx hst = false)
    (hNoInit : ∀ u, q ≠ .initPrin u)
    (hNoTargetCorr : ∀ u, q = .corruptIK u → (u.val == kIdx) = false)
    (hNoTargetSpk : ∀ u j, q = .genSPK u j → (u.val == kIdx) = false)
    {k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool}
    {k2 : (KeyIndResponse × Sig1KeySimState S) × List Bytes → ProbComp Bool}
    (hAlive : ∀ r hst' st0',
      (r, hst'.base) ∈ support ((pqxdhKeyIndImpl true S P q).run hst.base) →
      deadDh1 kIdx hst' = false →
      FgSimInvDh2 S b P hP S.N_send_tot kIdx uSk sk huSk hvSk rem hst' st0' →
      𝒟[k1 (r, hst')] {true} ≤
        𝒟[k2 ((r, { st with fg := clearFgTargetSign kIdx st0' }), msgs)] {true})
    (hDeadContra : ∀ r hst',
      (r, hst'.base) ∈ support ((pqxdhKeyIndImpl true S P q).run hst.base) →
      deadDh2 P S.N_send_tot kIdx (P.x25519Base sk) hst' = true → False) :
    𝒟[(PreStep1 S P kIdx sk q).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (FullImpl1 P sk) (DelegStep S b q st)).run msgs >>= k2] {true} := by
  have hSigPk : P.sigPkGen sk = P.x25519Base sk :=
    congrFun hP.toWellFormedPrimitivesδ.sigPkGen_eq_x25519Base sk
  have hDead2 : deadDh2 P S.N_send_tot kIdx (P.x25519Base sk) hst = false := by
    rw [deadDh2_N_send_tot_eq_deadDh1 P kIdx (P.x25519Base sk) hst
      hInv.2.2.2.2.2.2.1 hInv.2.2.2.2.2.1.2.2.2.1]; exact hDead1
  let m1 := (pqxdhKeyIndFgPreImplIk S.N_send_tot kIdx (some uSk) (some sk) S P q).run hst
  have hm1Eq : (PreStep1 S P kIdx sk q).run hst = m1 := by
    unfold PreStep1; rw [pqxdhKeyInd1KeyFgPreImpl_non_initPrin_eq_fgPreIk kIdx (some sk) uSk sk P q hNoInit]
  have hFgEq : pqxdhKeyIndFgImpl S P q = PreStep1 S P kIdx sk q := by
    cases q with | initPrin u => exact False.elim (hNoInit u rfl) | _ => rfl
  rw [hm1Eq, evalDist_bind_withSupp_eq m1 k1,
    sig1KeyStep_delegated_run P P.isValidDhTriple kIdx uSk sk b.q_total q st st0 msgs
      hClear (hPk.trans hSigPk) hNoInit hNoTargetCorr hNoTargetSpk, bind_map_left]
  refine fgStepCoupling_dh2 S b P hP S.N_send_tot kIdx uSk sk huSk hvSk q rem hst st0
    hDead2 hInv (withSupp m1 k1)
    (fun p => k2 ((p.1, { st with fg := clearFgTargetSign kIdx p.2 }), msgs))
    (fun r hst' st0' hDead2' hInv' => ?_) (fun r hst' hDead2' => ?_)
  · unfold withSupp; split_ifs with hx
    · have hb := mem_support_pqxdhKeyIndFgImpl_base P q hst (r, hst') (by rw [hFgEq, hm1Eq]; exact hx)
      have hDead1' : deadDh1 kIdx hst' = false := by
        rw [← deadDh2_N_send_tot_eq_deadDh1 P kIdx (P.x25519Base sk) hst'
          hInv'.2.2.2.2.2.2.1 hInv'.2.2.2.2.2.1.2.2.2.1]; exact hDead2'
      exact hAlive r hst' st0' hb hDead1' hInv'
    · simp
  · unfold withSupp; split_ifs with hx
    · exact False.elim (hDeadContra r hst'
        (mem_support_pqxdhKeyIndFgImpl_base P q hst (r, hst') (by rw [hFgEq, hm1Eq]; exact hx))
        hDead2')
    · simp

private theorem deadDh2_contra_of_prinEq {q : KeyIndQuery S} {rem : ℕ}
    {hst hst' : KeyIndFgCutoffState S} {st0 : FgKeyIndSimState S}
    (hInv : FgSimInvDh2 S b P hP S.N_send_tot kIdx uSk sk huSk hvSk (rem + 1) hst st0)
    (hDead1 : deadDh1 kIdx hst = false) {r : KeyIndResponse}
    (hb : (r, hst'.base) ∈ support ((pqxdhKeyIndImpl true S P q).run hst.base))
    (hPrinEq : hst'.base.principals = hst.base.principals)
    (hDead2' : deadDh2 P S.N_send_tot kIdx (P.x25519Base sk) hst' = true) : False := by
  have hValidEc' := pqxdhKeyIndImpl_validKeyIndEc_step true S P q hst.base
    ⟨hInv.2.2.2.2.2.1.1, hInv.2.2.2.2.2.1.2.1, hInv.2.2.2.2.2.1.2.2.1,
      hInv.2.2.2.2.2.1.2.2.2.1⟩ (r, hst'.base) hb
  have hTgtV' : prinTargetIsV kIdx (P.x25519Base sk) hst' = true := by
    unfold prinTargetIsV; rw [hPrinEq]; exact hInv.2.2.2.2.2.2.1
  rw [deadDh2_N_send_tot_eq_deadDh1 P kIdx (P.x25519Base sk) hst' hTgtV'
    hValidEc'.2.2.2, deadDh1_eq_of_principals kIdx hPrinEq, hDead1] at hDead2'
  cases hDead2'

private theorem sig1Key_step_initPrin (u : Fin S.N_id) {rem : ℕ}
    {hst : KeyIndFgCutoffState S} {st : Sig1KeySimState S} {msgs : List Bytes}
    (hRel : Rel1 S b P hP kIdx uSk sk huSk hvSk (rem + 1) hst st msgs)
    {k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool}
    {k2 : (KeyIndResponse × Sig1KeySimState S) × List Bytes → ProbComp Bool}
    (hCont : ContBound S b P hP kIdx uSk sk huSk hvSk rem k1 k2) :
    𝒟[(PreStep1 S P kIdx sk (.initPrin u)).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (FullImpl1 P sk) (sig1KeyStep S b.q_total (.initPrin u) st)).run msgs >>= k2] {true} := by
  rcases st with ⟨fg, targetParty, targetPk, signBudget, forgery⟩
  have hRel0 := hRel
  rcases hRel with ⟨hFgNone, hParty, hPk, ⟨st0, hClear, hInv⟩, hDead1, hClean, hBud, hMsgs, hSign⟩
  dsimp only at hFgNone hParty hPk hClear hBud; subst forgery targetParty targetPk
  rcases hInv with ⟨hBaseEq, hAdvEq, hCache, hFgLen, hAdvLen, hValidEc, hTgtV, hPrins, hSpks, hOpks, hSess⟩
  have hSigPk : P.sigPkGen sk = P.x25519Base sk :=
    congrFun hP.toWellFormedPrimitivesδ.sigPkGen_eq_x25519Base sk
  have hAnySim : fg.base.principals.any (fun (idx, _) => idx == u.val) =
      hst.base.principals.any (fun (idx, _) => idx == u.val) := by
    rw [hClear]; dsimp only [clearFgTargetSign]
    rw [any_idx_clearPrincipalsTargetSign, hBaseEq]; exact any_idx_erasePrincipalsFg kIdx u.val _
  unfold PreStep1 pqxdhKeyInd1KeyFgPreImpl fg1KeyPreInitPrin liftFgBase sig1KeyStep
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hAnySim, StateT_run_mk,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val) with
  | true =>
    simp only [↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
    exact hCont .noneResp hst _ msgs (sig1KeyRel_weaken_rem hRel0)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hStep : ∀ (sk0 : Bytes) (entry1 entry0 entrySim : PrincipalEntry),
        sk0.length = 32 →
        entry1 = {
          secIKA0 := sk0, ikAPk := P.x25519Base sk0,
          secIKAsign := sk0, ikSignPk := P.x25519Base sk0, corrupted := false } →
        erasePrincipalEntryFg kIdx u.val entry1 = entry0 →
        (if u.val == kIdx then { entry0 with secIKAsign := [] } else entry0) = entrySim →
        ((u.val == kIdx) = true → sk0 = sk) →
        Sig1KeyRel S b P hP kIdx uSk sk huSk hvSk rem
          { hst with base := { hst.base with principals := (u.val, entry1) :: hst.base.principals } }
          { fg := { fg with base := { fg.base with principals := (u.val, entrySim) :: fg.base.principals } },
            targetParty := kIdx, targetPk := P.sigPkGen sk, signBudget := signBudget, forgery := none }
          msgs := by
      intro sk0 entry1 entry0 entrySim hLen hE1 hErase hSimE hSign0
      let st0' : FgKeyIndSimState S :=
        { st0 with base := { st0.base with principals := (u.val, entry0) :: st0.base.principals } }
      refine ⟨rfl, rfl, rfl, ⟨st0', ?_, ?_⟩, ?_,
        cleanPeers_cons_principal S P kIdx u.val entry1 hst.base.principals
          (badPeersKeyInd hst.base) hClean, hBud, hMsgs, ?_⟩
      · dsimp only [st0', clearFgTargetSign, clearPrincipalsTargetSign]
        rw [hClear]; dsimp only [clearFgTargetSign, clearPrincipalsTargetSign]
        congr 2; congr 1; by_cases h : (u.val == kIdx) = true <;> simp [h, ← hSimE]
      · refine ⟨by dsimp only [st0', eraseStateFgIk]; rw [hBaseEq]; simp [eraseStateFgIk, erasePrincipalsFg, hErase],
          hAdvEq, hCache, by dsimp [st0']; bound_solve, by dsimp; bound_solve,
          ⟨(validPrincipals_cons S u entry1 hst.base.principals hValidEc.1 hAny).1,
            hValidEc.2.1, hValidEc.2.2.1, hValidEc.2.2.2⟩,
          ?_, fun kv hkv => (List.mem_cons.mp hkv).elim
            (fun h => h ▸ hE1 ▸ ⟨hLen, rfl, fun hk => by rw [hSign0 hk]⟩) (hPrins kv),
          hSpks, hOpks, hSess⟩
        unfold prinTargetIsV at hTgtV ⊢; simp only [List.all_cons, Bool.and_eq_true]
        refine ⟨?_, hTgtV⟩
        by_cases hu : (u.val == kIdx) = true
        · simp [hu, hE1, hSign0 hu]
        · simp [Bool.eq_false_iff.mpr hu]
      · unfold deadDh1 at hDead1 ⊢; simp only [List.find?_cons]
        by_cases hu : (u.val == kIdx) = true
        · rw [beq_iff_eq.mp hu, beq_self_eq_true]; simp [hE1]
        · simp [Bool.eq_false_iff.mpr hu, hDead1]
      · intro kv hkv hk; rcases List.mem_cons.mp hkv with rfl | hMem
        · rw [hE1, hSign0 hk]; exact ⟨rfl, hSigPk.symm⟩
        · exact hSign kv hMem hk
    by_cases hTgt : (u.val == kIdx) = true
    · have huEq : u.val = kIdx := by cond_solve
      simp only [hTgt, ↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, StateT.run_set, bind_assoc, pure_bind, simulateQ_bind,
        simulateQ_unifSigDdh_run, simulateQ_pure, bind_map_left, hSigPk]
      conv_lhs => rw [← evalDist_sampleScalar32_const]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun x _ => ?_
      rw [simulateQ_primSigDdhQ_x25519Base_run, pure_bind]
      simpa only [hSigPk] using hCont (.initPrinResp (P.x25519Base sk) (P.x25519Base sk)) _ _ msgs
        (hStep sk _ {
            secIKA0 := [], ikAPk := P.x25519Base sk, secIKAsign := sk,
            ikSignPk := P.x25519Base sk, corrupted := false } _
          hvSk rfl (by simp [erasePrincipalEntryFg, huEq]) (by simp [huEq]) (fun _ => rfl))
    · have hTgtF : (u.val == kIdx) = false := Bool.eq_false_iff.mpr hTgt
      simp only [hTgtF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind,
        simulateQ_unifSigDdh_run, simulateQ_pure, bind_map_left]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun secIKA0 hSec0 => ?_
      rw [simulateQ_primSigDdhQ_x25519Base_run, pure_bind]
      let e0 : PrincipalEntry :=
        { secIKA0 := secIKA0, ikAPk := P.x25519Base secIKA0,
          secIKAsign := secIKA0, ikSignPk := P.x25519Base secIKA0, corrupted := false }
      exact hCont (.initPrinResp (P.x25519Base secIKA0) (P.x25519Base secIKA0)) _ _ msgs
        (hStep secIKA0 e0 e0 e0 (length_of_mem_support_sampleScalar32 hSec0) rfl
          (by simp [erasePrincipalEntryFg, hTgtF, e0]) (by simp [hTgtF])
          (fun h => by rw [hTgtF] at h; cases h))

private theorem sig1Key_step_target_genSPK (u : Fin S.N_id) (j : Fin S.N_recv)
    (hu : (u.val == kIdx) = true) {rem : ℕ}
    {hst : KeyIndFgCutoffState S} {st : Sig1KeySimState S} {msgs : List Bytes}
    (hRel : Rel1 S b P hP kIdx uSk sk huSk hvSk (rem + 1) hst st msgs)
    {k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool}
    {k2 : (KeyIndResponse × Sig1KeySimState S) × List Bytes → ProbComp Bool}
    (hCont : ContBound S b P hP kIdx uSk sk huSk hvSk rem k1 k2) :
    𝒟[(PreStep1 S P kIdx sk (.genSPK u j)).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (FullImpl1 P sk) (sig1KeyStep S b.q_total (.genSPK u j) st)).run msgs >>= k2] {true} := by
  rcases st with ⟨fg, targetParty, targetPk, signBudget, forgery⟩
  have hRel0 := hRel
  rcases hRel with ⟨hFgNone, hParty, hPk, ⟨st0, hClear, hInv⟩, hDead1, hClean, hBud, hMsgs, hSign⟩
  dsimp only at hFgNone hParty hPk hClear hBud; subst forgery targetParty targetPk
  rcases hInv with ⟨hBaseEq, hAdvEq, hCache, hFgLen, hAdvLen, hValidEc, hTgtV, hPrins, hSpks, hOpks, hSess⟩
  have huEq : u.val = kIdx := by cond_solve
  have hSpk0 : st0.base.spkBundles = hst.base.spkBundles := by rw [hBaseEq]; rfl
  have hSpkEq : fg.base.spkBundles = hst.base.spkBundles := by
    rw [hClear]; dsimp only [clearFgTargetSign]; exact hSpk0
  have hFindSim : fg.base.principals.find? (fun (idx, _) => idx == u.val) =
      ((hst.base.principals.find? (fun (idx, _) => idx == u.val)).map (fun (idx, e) =>
        (idx, erasePrincipalEntryFg kIdx idx e))).map
        (fun (idx, e) => if idx == kIdx then (idx, { e with secIKAsign := [] }) else (idx, e)) := by
    rw [hClear]; dsimp only [clearFgTargetSign]; rw [find?_idx_clearPrincipalsTargetSign, hBaseEq]
    dsimp only [eraseStateFgIk]; rw [find?_idx_erasePrincipalsFg]
  unfold PreStep1 pqxdhKeyInd1KeyFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl sampleKemKeyGen sig1KeyStep
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hu, hSpkEq, StateT_run_mk,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) with
  | true =>
    simp only [↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
    exact hCont .noneResp hst _ msgs (sig1KeyRel_weaken_rem hRel0)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hFP : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      rw [show fg.base.principals.find? (fun (idx, _) => idx == u.val) = none by rw [hFindSim, hFP]; rfl]
      simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      exact hCont .noneResp hst _ msgs (sig1KeyRel_weaken_rem hRel0)
    | some p =>
      rcases p with ⟨u0, uEntry⟩
      have hu0U : u0 = u.val := beq_iff_eq.mp (List.find?_some
        (p := fun x : Nat × PrincipalEntry => x.1 == u.val) hFP)
      have hu0K : (u0 == kIdx) = true := hu0U ▸ hu
      have hSignEq : uEntry.secIKAsign = sk := (hSign (u0, uEntry) (List.mem_of_find?_eq_some hFP) hu0K).1
      have hFSim : fg.base.principals.find? (fun (idx, _) => idx == u.val) =
          some (u0, { erasePrincipalEntryFg kIdx u0 uEntry with secIKAsign := [] }) := by
        rw [hFindSim, hFP]; simp [beq_iff_eq.mp hu0K]
      have hLenLt : (bundleSignedMessages kIdx hst.base.spkBundles).length + 2 ≤
          2 * min S.N_spk_tot S.N_recv :=
        huEq ▸ bundleSignedMessages_length_add_two_le S u j
          { spkSk := [], spkPk := [], spkSig := [], pqspkSk := [], pqspkPk := [], pqspkSig := [] }
          hst.base.spkBundles hValidEc.2.1 hAny
      obtain ⟨sb', hSbEq⟩ : ∃ sb', signBudget = sb' + 1 := ⟨signBudget - 1, by bound_solve⟩
      rw [hFSim, hSbEq]; dsimp only
      simp only [hSignEq, erasePrincipalEntryFg_ikAPk, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, simulateQ_bind, simulateQ_unifSigDdh_run,
        bind_map_left, bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun spkSk hSpkSk => ?_
      rw [simulateQ_primSigDdhQ_x25519Base_run, pure_bind]; simp only [simulateQ_sigChalQ_run, bind_map_left]
      refine evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun rSpk _ =>
        evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun seedKem _ => ?_
      rw [simulateQ_primSigDdhQ_kemKeyGen_run, pure_bind]; dsimp only
      refine evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun rPq _ => ?_
      let bEntry : SpkBundleEntry := {
        spkSk := spkSk, spkPk := P.x25519Base spkSk,
        spkSig := P.sigSign sk (encodeEC (P.x25519Base spkSk)) rSpk,
        pqspkSk := (P.kemKeyGen seedKem).2, pqspkPk := (P.kemKeyGen seedKem).1,
        pqspkSig := P.sigSign sk (encodeKEM (P.kemKeyGen seedKem).1) rPq }
      let st0' : FgKeyIndSimState S :=
        { st0 with base := { st0.base with spkBundles := ((u.val, j.val), bEntry) :: st0.base.spkBundles } }
      refine hCont _ _ _ _ ⟨rfl, rfl, rfl, ⟨st0', ?_, ?_⟩, hDead1, hClean, ?_, ?_, hSign⟩
      · dsimp only [st0', clearFgTargetSign]; rw [hClear]; dsimp only [clearFgTargetSign]; rw [hSpk0]
      · refine ⟨by dsimp only [st0', eraseStateFgIk]; rw [hBaseEq]; rfl, hAdvEq, hCache,
          by dsimp [st0']; bound_solve, by dsimp; bound_solve,
          ⟨hValidEc.1, (validSpkBundles_cons S u j bEntry hst.base.spkBundles hValidEc.2.1 hAny).1,
            hValidEc.2.2.1, hValidEc.2.2.2⟩,
          hTgtV, hPrins,
          fun kv hkv => (List.mem_cons.mp hkv).elim
            (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32 hSpkSk, rfl⟩) (hSpks kv),
          hOpks, hSess⟩
      · dsimp only; rw [huEq, bundleSignedMessages_cons_eq, List.length_cons, List.length_cons]; bound_solve
      · intro m hm; dsimp only; rw [huEq, bundleSignedMessages_cons_eq]
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hMsgs m hm2))

private theorem cleanPeers_cons_of_target_or_absent
    {hst : KeyIndFgCutoffState S} {bundle : PreKeyBundleInput}
    (hVP : ValidPrincipals S hst.base.principals) (hDead1 : deadDh1 kIdx hst = false)
    (hClean : CleanPeers S P kIdx hst.base.principals (badPeersKeyInd hst.base))
    (hSign : ∀ kv ∈ hst.base.principals,
      (kv.1 == kIdx) = true → kv.2.secIKAsign = sk ∧ kv.2.ikSignPk = P.sigPkGen sk)
    (hFresh : (isHonestUncorruptedPeer P hst.base.principals bundle.ikB).isSome = true)
    (hWhenMem : ∀ ek, (kIdx, ek) ∈ hst.base.principals → ek.secIKAsign = sk →
      ek.ikSignPk = P.sigPkGen sk → ek.corrupted = false →
      CleanPeers S P kIdx hst.base.principals (bundle.ikB :: badPeersKeyInd hst.base)) :
    CleanPeers S P kIdx hst.base.principals (bundle.ikB :: badPeersKeyInd hst.base) := by
  by_cases hkMem : ∃ e, (kIdx, e) ∈ hst.base.principals
  · rcases hkMem with ⟨ek, hekMem⟩
    have hekCorr : ek.corrupted = false := by
      unfold deadDh1 at hDead1
      rw [find?_idx_eq_some_of_mem hst.base.principals hVP.2 kIdx ek hekMem] at hDead1; exact hDead1
    have hekSign := hSign (kIdx, ek) hekMem (beq_self_eq_true kIdx)
    exact hWhenMem ek hekMem hekSign.1 hekSign.2 hekCorr
  · exact cleanPeers_cons_of_before S P kIdx hst.base.principals (badPeersKeyInd hst.base) bundle.ikB
      (fun p hp => ⟨hVP.1 p hp, fun hpEq => hkMem ⟨p.2, hpEq ▸ hp⟩⟩) hClean hFresh

private theorem sig1Key_step_other {q : KeyIndQuery S} {rem : ℕ}
    (hNoInit : ∀ u, q ≠ .initPrin u) (hNoCorr : ∀ u, q ≠ .corruptIK u)
    (hNoSpk : ∀ u j, q ≠ .genSPK u j) (hNoIOpk : ∀ u i bnd, q ≠ .initiateOPK u i bnd)
    (hNoINoOpk : ∀ u i bnd, q ≠ .initiateNoOPK u i bnd)
    {hst : KeyIndFgCutoffState S} {st : Sig1KeySimState S} {msgs : List Bytes}
    (hRel : Rel1 S b P hP kIdx uSk sk huSk hvSk (rem + 1) hst st msgs)
    {k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool}
    {k2 : (KeyIndResponse × Sig1KeySimState S) × List Bytes → ProbComp Bool}
    (hCont : ContBound S b P hP kIdx uSk sk huSk hvSk rem k1 k2) :
    𝒟[(PreStep1 S P kIdx sk q).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (FullImpl1 P sk) (sig1KeyStep S b.q_total q st)).run msgs >>= k2] {true} := by
  rcases hRel with ⟨hFgNone, hParty, hPk, ⟨st0, hClear, hInv⟩, hDead1, hClean, hBud, hMsgs, hSign⟩
  rw [show sig1KeyStep S b.q_total q st = DelegStep S b q st from by
    cases q with
    | initPrin u => exact False.elim (hNoInit u rfl)
    | genSPK u j => exact False.elim (hNoSpk u j rfl)
    | initiateOPK u i bnd => exact False.elim (hNoIOpk u i bnd rfl)
    | initiateNoOPK u i bnd => exact False.elim (hNoINoOpk u i bnd rfl)
    | _ => unfold sig1KeyStep; simp [hFgNone]]
  exact sig1Key_step_delegated_coupling hPk hClear hInv hDead1 hNoInit
    (fun u h => False.elim (hNoCorr u h)) (fun u j h => False.elim (hNoSpk u j h))
    (fun r hst' st0' hb hDead1' hInv' => by
      have hPres := pqxdhKeyIndImpl_other_pres_raw S P q hst.base
        hNoInit hNoCorr hNoSpk hNoIOpk hNoINoOpk (r, hst'.base) hb
      exact hCont r hst' { st with fg := clearFgTargetSign kIdx st0' } msgs
        ⟨hFgNone, hParty, hPk, ⟨st0', rfl, hInv'⟩, hDead1',
         by rw [hPres.1, hPres.2.2]; exact hClean, by rw [hPres.2.1.2.2.2 kIdx]; exact hBud,
         fun m hm => by rw [hPres.2.1.2.2.2 kIdx]; exact hMsgs m hm, by rw [hPres.1]; exact hSign⟩)
    (fun r hst' hb hDead2' =>
      deadDh2_contra_of_prinEq hInv hDead1 hb
        (pqxdhKeyIndImpl_other_pres_raw S P q hst.base
          hNoInit hNoCorr hNoSpk hNoIOpk hNoINoOpk (r, hst'.base) hb).1 hDead2')

end StepCoupling

/-! ## `G0_1 → G1` no-collision abort hop and B5 wire-length guarded coupling -/

@[expose] noncomputable def badSigNoCollProbKeyInd1Key (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ℝ :=
  (𝒟[runKeyInd1KeySim S P A >>= fun (_, _, finalSt) =>
    pure (hasBadSigKeyInd finalSt && noPrinPkColl P finalSt.principals)] {true}).toReal

theorem keyInd1Key_hop_G0_1_G1_le_noCollProb (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    |keyInd1KeyAdvG0_1 S P A - keyInd1KeyAdvG1 S P A| ≤ badSigNoCollProbKeyInd1Key S P A := by
  have h2 : keyInd1KeyExpG1 S P A =
      (runKeyInd1KeySim S P A >>= fun (secb, b', finalSt) =>
        if (!keyInd1KeyAllTestedClean P finalSt || hasEcPkCollisionKeyInd P finalSt) ||
           (hasBadSigKeyInd finalSt && noPrinPkColl P finalSt.principals) then $ᵗ Bool
        else pure (b' == secb)) := by
    unfold keyInd1KeyExpG1; congr 1; ext ⟨secb, b', finalSt⟩; dsimp only
    cases hnp : noPrinPkColl P finalSt.principals
    · have hdup : hasDuplicateBytes (finalSt.principals.map (fun (_, e) => P.pow8 e.ikAPk)) = true := by
        unfold noPrinPkColl at hnp; simpa using hnp
      have hcoll : hasDuplicateBytes (allHonestEcPksKeyInd P finalSt) = true := by
        unfold allHonestEcPksKeyInd
        simp only [HasKeyIndState.toKeyIndState, List.append_assoc]
        exact hasDuplicateBytes_append_of_left _ _ hdup
      simp [hasEcPkCollisionKeyInd, hcoll]
    · simp
  unfold keyInd1KeyAdvG0_1 keyInd1KeyAdvG1 badSigNoCollProbKeyInd1Key; rw [h2]
  exact abs_sub_boolBias_abort_or_le (runKeyInd1KeySim S P A)
    (fun (_, _, finalSt) => !keyInd1KeyAllTestedClean P finalSt || hasEcPkCollisionKeyInd P finalSt)
    (fun (_, _, finalSt) => hasBadSigKeyInd finalSt && noPrinPkColl P finalSt.principals)
    (fun (secb, b', _) => pure (b' == secb))

theorem extractBundleForgeryB5_clear_erase (P : Primitives) (kIdx : ℕ) (targetPk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (bundle : PreKeyBundleInput) :
    extractBundleForgeryB5 P kIdx targetPk
      (clearPrincipalsTargetSign kIdx (erasePrincipalsFg kIdx principals)) spkBundles bundle none =
      extractBundleForgeryB5 P kIdx targetPk principals spkBundles bundle none := by
  unfold extractBundleForgeryB5 extractBundleForgery
  rw [isHonestUncorruptedPeer_clearPrincipalsTargetSign, isHonestUncorruptedPeer_erasePrincipalsFg]

/-- Wire-length guarded `sig1KeyStep` variant using `extractBundleForgeryPrimB5`. -/
@[expose] def sig1KeyStepB5 (S : Setup) (maxLen : ℕ) (q : KeyIndQuery S) (st : Sig1KeySimState S) :
    OracleComp SigDdhSimSpec (KeyIndResponse × Sig1KeySimState S) := do
  if st.forgery.isSome then return (.noneResp, st)
  match q with
  | .initiateOPK u i bundle =>
    let forgery' ← embedPrim (spec := sigAndDdhSpec)
      (extractBundleForgeryPrimB5 S st.targetParty st.targetPk
        st.fg.base.principals st.fg.base.spkBundles bundle st.forgery)
    if forgery'.isSome then return (.noneResp, { st with forgery := forgery' })
    let (out, fg') ← embedGdhSigDdh
      (fgKeyIndStep false S.N_send_tot S.N_spk_tot S maxLen [] st.targetPk
        (.initiateOPK u i bundle) st.fg)
    return (out, { st with fg := fg' })
  | .initiateNoOPK u i bundle =>
    let forgery' ← embedPrim (spec := sigAndDdhSpec)
      (extractBundleForgeryPrimB5 S st.targetParty st.targetPk
        st.fg.base.principals st.fg.base.spkBundles bundle st.forgery)
    if forgery'.isSome then return (.noneResp, { st with forgery := forgery' })
    let (out, fg') ← embedGdhSigDdh
      (fgKeyIndStep false S.N_send_tot S.N_spk_tot S maxLen [] st.targetPk
        (.initiateNoOPK u i bundle) st.fg)
    return (out, { st with fg := fg' })
  | _ => sig1KeyStep S maxLen q st

private theorem sig1Key_step_initiate_b5 {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {kIdx : ℕ}
    {uSk sk : Bytes} {huSk : uSk.length = 32} {hvSk : sk.length = 32}
    {q : KeyIndQuery S} {rem : ℕ} {bundle : PreKeyBundleInput}
    {hst : KeyIndFgCutoffState S} {st : Sig1KeySimState S} {msgs : List Bytes}
    (hRel : Rel1 S b P hP kIdx uSk sk huSk hvSk (rem + 1) hst st msgs)
    (hInitQ : (∃ u i, q = .initiateOPK u i bundle) ∨ (∃ u i, q = .initiateNoOPK u i bundle))
    (hP0 : ∀ x ∈ support ((pqxdhKeyIndImpl true S P q).run hst.base),
      InitPostKeyIndB5 P bundle hst.base x.2)
    {k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool}
    {k2 : (KeyIndResponse × Sig1KeySimState S) × List Bytes → ProbComp Bool}
    (hWonCont : ∀ r st' msgs', Sig1KeyWon P sk st' msgs' → 1 ≤ 𝒟[k2 ((r, st'), msgs')] {true})
    (hCont : ContBound S b P hP kIdx uSk sk huSk hvSk rem k1 k2) :
    𝒟[(PreStep1 S P kIdx sk q).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (FullImpl1 P sk) (sig1KeyStepB5 S b.q_total q st)).run msgs >>= k2] {true} := by
  rcases hRel with ⟨hFgNone, hParty, hPk, ⟨st0, hClear, hInv⟩, hDead1, hClean, hBud, hMsgs, hSign⟩
  have hPrinLen : st.fg.base.principals.length ≤ S.N_dh := by
    rw [hClear]; dsimp only [clearFgTargetSign]; rw [length_clearPrincipalsTargetSign, hInv.1]
    dsimp only [eraseStateFgIk, erasePrincipalsFg]; rw [List.length_map]
    exact (validKeyIndEc_lengths_le_fg S P hst.base hInv.2.2.2.2.2.1).1
  have hSpkSimEq : st.fg.base.spkBundles = hst.base.spkBundles := by
    rw [hClear]; dsimp only [clearFgTargetSign]; rw [hInv.1]; rfl
  let f' := extractBundleForgeryB5 P kIdx (P.sigPkGen sk)
    hst.base.principals hst.base.spkBundles bundle none
  have hExtEq : extractBundleForgeryB5 P kIdx (P.sigPkGen sk) st.fg.base.principals
      st.fg.base.spkBundles bundle none = f' := by
    rw [hSpkSimEq, hClear]; dsimp only [clearFgTargetSign]; rw [hInv.1]
    exact extractBundleForgeryB5_clear_erase P kIdx (P.sigPkGen sk) _ _ bundle
  have hNoI : ∀ u, q ≠ .initPrin u := by rcases hInitQ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro _ h <;> cases h
  have hNoC : ∀ u, q ≠ .corruptIK u := by rcases hInitQ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro _ h <;> cases h
  have hNoS : ∀ u j, q ≠ .genSPK u j := by rcases hInitQ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro _ _ h <;> cases h
  have hU : (simulateQ (FullImpl1 P sk) (sig1KeyStepB5 S b.q_total q st)).run msgs =
      if f'.isSome then pure ((.noneResp, { st with forgery := f' }), msgs)
      else (simulateQ (FullImpl1 P sk) (DelegStep S b q st)).run msgs := by
    rcases hInitQ with ⟨u, i, rfl⟩ | ⟨u, i, rfl⟩ <;> (
      unfold sig1KeyStepB5 DelegStep
      simp only [hFgNone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hParty, hPk,
        simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_sigDdh_run,
        simulateQ_extractBundleForgeryPrimB5 S P kIdx (P.sigPkGen sk) _ _ bundle none hPrinLen,
        hExtEq, map_pure, pure_bind]
      cases f'.isSome <;> simp)
  rw [hU]
  cases hExt : f' with
  | some ms =>
    rcases ms with ⟨mStar, sigStar⟩; simp only [Option.isSome_some, ↓reduceIte, pure_bind]
    have hV := extractBundleForgeryB5_valid_euf_cma P kIdx (P.sigPkGen sk) _ _ bundle hExt
    exact prob_le_one.trans (hWonCont .noneResp _ msgs
      ⟨mStar, sigStar, rfl, hV.2.1, fun hm => hV.2.2 (hMsgs mStar hm)⟩)
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact sig1Key_step_delegated_coupling hPk hClear hInv hDead1 hNoI
      (fun u h => False.elim (hNoC u h)) (fun u j h => False.elim (hNoS u j h))
      (fun r hst' st0' hb hDead1' hInv' => by
        rcases hP0 (r, hst'.base) hb with
          ⟨hPE, hSE, hBp | ⟨opkE, kemC, hBpC, hKosk, hKem, hSEc, hSKem, hFr, hBd⟩⟩
        · exact hCont r hst' { st with fg := clearFgTargetSign kIdx st0' } msgs
            ⟨hFgNone, hParty, hPk, ⟨st0', rfl, hInv'⟩, hDead1',
             by rw [hPE, hBp]; exact hClean, hSE ▸ hBud, hSE ▸ hMsgs, hPE ▸ hSign⟩
        · have hLenOk := bundleLengthsOk_of_kosk_kem_sig hP hst.base.principals hst.base.spkBundles
            opkE hst.base.advKeys bundle kemC (resolveSigPk P hst.base.principals bundle.ikB)
            (fun kv hkv => ⟨kv.2.secIKA0, (hInv.2.2.2.2.2.2.2.1 kv hkv).2.1⟩)
            (fun kv hkv => ⟨kv.2.spkSk, (hInv.2.2.2.2.2.2.2.2.1 kv hkv).2⟩)
            (fun kv hkv => ⟨kv.1, (hInv.2.1.2.2 kv hkv).2⟩) hKosk hKem hSEc hSKem
          have hC' : CleanPeers S P kIdx hst'.base.principals (badPeersKeyInd hst'.base) := by
            rw [hPE, hBpC]
            exact cleanPeers_cons_of_target_or_absent hInv.2.2.2.2.2.1.1 hDead1 hClean hSign hFr
              fun ek hm hs1 hs2 hc =>
                cleanPeers_cons_of_extractBundleForgeryB5_eq_none S P kIdx sk hst.base.principals
                  hst.base.spkBundles opkE (badPeersKeyInd hst.base) bundle hLenOk
                  hInv.2.2.2.2.2.1.1 ⟨ek, hm, hs1, hs2, hc⟩ hClean hExt hSEc hSKem hFr hBd
          exact hCont r hst' { st with fg := clearFgTargetSign kIdx st0' } msgs
            ⟨hFgNone, hParty, hPk, ⟨st0', rfl, hInv'⟩, hDead1', hC', hSE ▸ hBud, hSE ▸ hMsgs,
             hPE ▸ hSign⟩)
      (fun r hst' hb hDead2' =>
        deadDh2_contra_of_prinEq hInv hDead1 hb (hP0 (r, hst'.base) hb).1 hDead2')

theorem sig1Key_step_coupling_b5 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (kIdx : ℕ)
    (uSk sk : Bytes) (huSk : uSk.length = 32) (hvSk : sk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ)
    (hst : KeyIndFgCutoffState S) (st : Sig1KeySimState S) (msgs : List Bytes)
    (hRel : Sig1KeyRel S b P hP kIdx uSk sk huSk hvSk (rem + 1) hst st msgs)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : (KeyIndResponse × Sig1KeySimState S) × List Bytes → ProbComp Bool)
    (hSafeCont : ∀ r hst', (keyIndSigLens S).Safe P kIdx hst'.base → 𝒟[k1 (r, hst')] {true} = 0)
    (hWonCont : ∀ r st' msgs', Sig1KeyWon P sk st' msgs' → 1 ≤ 𝒟[k2 ((r, st'), msgs')] {true})
    (hCont : ∀ r hst' st' msgs',
      Sig1KeyRel S b P hP kIdx uSk sk huSk hvSk rem hst' st' msgs' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 ((r, st'), msgs')] {true}) :
    𝒟[(pqxdhKeyInd1KeyFgPreImpl kIdx (some sk) S P q).run hst >>= k1] {true} ≤
    𝒟[(simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk)
        (sig1KeyStepB5 S b.q_total q st)).run msgs >>= k2] {true} := by
  have hOtherB5 : ∀ q0, (∀ u i bnd, q0 ≠ .initiateOPK u i bnd) →
      (∀ u i bnd, q0 ≠ .initiateNoOPK u i bnd) →
      sig1KeyStepB5 S b.q_total q0 st = sig1KeyStep S b.q_total q0 st := fun q0 h1 h2 => by
    cases q0 with
    | initiateOPK u i bnd => exact False.elim (h1 u i bnd rfl)
    | initiateNoOPK u i bnd => exact False.elim (h2 u i bnd rfl)
    | _ => unfold sig1KeyStepB5; simp only [hRel.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | initPrin u =>
    rw [hOtherB5 _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)]
    exact sig1Key_step_initPrin u hRel hCont
  | genSPK u j =>
    rw [hOtherB5 _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)]
    by_cases hu : (u.val == kIdx) = true
    · exact sig1Key_step_target_genSPK u j hu hRel hCont
    · have huF : (u.val == kIdx) = false := Bool.eq_false_iff.mpr hu
      rcases hRel with ⟨hFgNone, hParty, hPk, ⟨st0, hClear, hInv⟩, hDead1, hClean, hBud, hMsgs, hSign⟩
      rw [show sig1KeyStep S b.q_total (.genSPK u j) st = DelegStep S b (.genSPK u j) st from by
        unfold sig1KeyStep; simp [hFgNone, hParty, huF]]
      exact sig1Key_step_delegated_coupling hPk hClear hInv hDead1
        (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by injection h with h1 _; rw [← h1]; exact huF)
        (fun r hst' st0' hb hDead1' hInv' => by
          rcases (keyIndSigLens S).mem_support_realGenSPK P u j hst.base (r, hst'.base) hb with
            hNone | ⟨_, _, _, bEntry0, _, _, hSome⟩
          · have hB := (Prod.mk.inj hNone).2
            exact hCont r hst' { st with fg := clearFgTargetSign kIdx st0' } msgs
              ⟨hFgNone, hParty, hPk, ⟨st0', rfl, hInv'⟩, hDead1', hB ▸ hClean, hB ▸ hBud,
               hB ▸ hMsgs, hB ▸ hSign⟩
          · have hB : hst'.base = { hst.base with spkBundles := ((u.val, j.val), bEntry0) ::
                hst.base.spkBundles } := (Prod.mk.inj hSome).2
            exact hCont r hst' { st with fg := clearFgTargetSign kIdx st0' } msgs
              ⟨hFgNone, hParty, hPk, ⟨st0', rfl, hInv'⟩, hDead1', hB ▸ hClean,
               by rw [hB]; dsimp only; rw [bundleSignedMessages_cons_of_ne kIdx u.val j.val bEntry0 _ huF]; exact hBud,
               fun m hm => by rw [hB]; dsimp only; rw [bundleSignedMessages_cons_of_ne kIdx u.val j.val bEntry0 _ huF]; exact hMsgs m hm,
               hB ▸ hSign⟩)
        (fun r hst' hb hDead2' =>
          deadDh2_contra_of_prinEq hInv hDead1 hb
            (by rcases (keyIndSigLens S).mem_support_realGenSPK P u j hst.base (r, hst'.base) hb with
                  hNone | ⟨_, _, _, _, _, _, hSome⟩
                · exact congrArg KeyIndState.principals (Prod.mk.inj hNone).2
                · dsimp only [keyIndSigLens] at hSome; rw [(Prod.mk.inj hSome).2]) hDead2')
  | corruptIK u =>
    rw [hOtherB5 _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)]
    have hRel0 := hRel
    rcases hRel with ⟨hFgNone, hParty, hPk, ⟨st0, hClear, hInv⟩, hDead1, hClean, hBud, hMsgs, hSign⟩
    let prins' := hst.base.principals.map fun (i, e) =>
      if i == u.val then (i, { e with corrupted := true }) else (i, e)
    by_cases hu : (u.val == kIdx) = true
    · have huEq : u.val = kIdx := by cond_solve
      cases hFP : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        have hFindSim : st.fg.base.principals.find? (fun (idx, _) => idx == u.val) = none := by
          rw [hClear]; dsimp only [clearFgTargetSign]; rw [find?_idx_clearPrincipalsTargetSign, hInv.1]
          dsimp only [eraseStateFgIk]; rw [find?_idx_erasePrincipalsFg, hFP]; rfl
        rw [show (PreStep1 S P kIdx sk (.corruptIK u)).run hst = pure (.noneResp, hst) by
              unfold PreStep1 pqxdhKeyInd1KeyFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl
              simp [StateT.run_bind, StateT.run_get, hFP],
            show (simulateQ (FullImpl1 P sk) (sig1KeyStep S b.q_total (.corruptIK u) st)).run msgs =
              pure ((.noneResp, st), msgs) by
              unfold sig1KeyStep
              simp only [hFgNone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
                StateT.run_bind, simulateQ_embedGdhSigDdh_run, simulateQ_gapDhFullImpl_fgKeyIndStep,
                fgKeyIndStepPure, simulateQ_pure, StateT.run_pure, bind_map_left, hFindSim, pure_bind]
              cases st; simp_all,
            pure_bind, pure_bind]
        exact hCont .noneResp hst st msgs (sig1KeyRel_weaken_rem hRel0)
      | some p =>
        rcases p with ⟨u0, uEntry⟩
        rw [evalDist_bind_true_eq_zero_of_support _ _ fun ⟨r, hst'⟩ hx => by
          rcases (keyIndSigLens S).mem_support_realCorruptIK u hst.base (r, hst'.base)
              (mem_support_pqxdhKeyIndFgImpl_base P (.corruptIK u) hst (r, hst') hx) with
            ⟨hNone, _⟩ | ⟨_, _, _, hSome⟩
          · dsimp only [keyIndSigLens] at hNone; rw [hFP] at hNone; cases hNone
          · dsimp only [keyIndSigLens] at hSome
            have hB : hst'.base = { hst.base with principals := prins' } := (Prod.mk.inj hSome).2
            have hekMem : (kIdx, uEntry) ∈ hst.base.principals := by
              rw [← huEq, ← beq_iff_eq.mp (List.find?_some
                (p := fun x : Nat × PrincipalEntry => x.1 == u.val) hFP)]
              exact List.mem_of_find?_eq_some hFP
            refine hSafeCont r hst'
              ⟨hB ▸ validPrincipals_corrupt S u.val hst.base.principals hInv.2.2.2.2.2.1.1,
               hB ▸ ⟨{ uEntry with corrupted := true },
                 (mem_corrupt_map u.val kIdx _ hst.base.principals).mpr ⟨uEntry, hekMem, by simp [huEq]⟩⟩,
               fun e he => by
                 rw [hB] at he
                 rcases (mem_corrupt_map u.val kIdx e hst.base.principals).mp he with ⟨_, _, rfl⟩
                 simp [huEq],
               hB ▸ cleanPeers_corrupt S P kIdx u.val hst.base.principals (badPeersKeyInd hst.base)
                 hClean⟩]
        exact zero_le
    · have huF : (u.val == kIdx) = false := Bool.eq_false_iff.mpr hu
      rw [show sig1KeyStep S b.q_total (.corruptIK u) st = DelegStep S b (.corruptIK u) st from by
        unfold sig1KeyStep; simp [hFgNone]]
      exact sig1Key_step_delegated_coupling hPk hClear hInv hDead1
        (fun _ h => by cases h) (fun _ h => by injection h with h1; rw [← h1]; exact huF)
        (fun _ _ h => by cases h)
        (fun r hst' st0' hb hDead1' hInv' => by
          rcases (keyIndSigLens S).mem_support_realCorruptIK u hst.base (r, hst'.base) hb with
            ⟨_, hNone⟩ | ⟨_, _, _, hSome⟩
          · have hB := (Prod.mk.inj hNone).2
            exact hCont r hst' { st with fg := clearFgTargetSign kIdx st0' } msgs
              ⟨hFgNone, hParty, hPk, ⟨st0', rfl, hInv'⟩, hDead1', hB ▸ hClean, hB ▸ hBud,
               hB ▸ hMsgs, hB ▸ hSign⟩
          · dsimp only [keyIndSigLens] at hSome
            have hB : hst'.base = { hst.base with principals := prins' } := (Prod.mk.inj hSome).2
            exact hCont r hst' { st with fg := clearFgTargetSign kIdx st0' } msgs
              ⟨hFgNone, hParty, hPk, ⟨st0', rfl, hInv'⟩, hDead1',
               hB ▸ cleanPeers_corrupt S P kIdx u.val hst.base.principals (badPeersKeyInd hst.base) hClean,
               hB ▸ hBud, hB ▸ hMsgs, fun kv hkv hk => by
                rw [hB] at hkv; rcases List.mem_map.mp hkv with ⟨⟨idx0, e0⟩, hMem0, hEq0⟩
                by_cases hi : (idx0 == u.val) = true
                · simp only [hi, ↓reduceIte] at hEq0; subst hEq0
                  have hku : (idx0 == kIdx) = false := by rw [beq_iff_eq.mp hi]; exact huF
                  rw [hku] at hk; cases hk
                · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hEq0; subst hEq0
                  exact hSign (idx0, e0) hMem0 hk⟩)
        (fun r hst' hb hDead2' => by
          have hDead2 : deadDh2 P S.N_send_tot kIdx (P.x25519Base sk) hst = false := by
            rw [deadDh2_N_send_tot_eq_deadDh1 P kIdx (P.x25519Base sk) hst
              hInv.2.2.2.2.2.2.1 hInv.2.2.2.2.2.1.2.2.2.1]; exact hDead1
          rcases (keyIndSigLens S).mem_support_realCorruptIK u hst.base (r, hst'.base) hb with
            ⟨_, hNone⟩ | ⟨_, _, _, hSome⟩
          · exact deadDh2_contra_of_prinEq hInv hDead1 hb
              (congrArg KeyIndState.principals (Prod.mk.inj hNone).2) hDead2'
          · dsimp only [keyIndSigLens] at hSome
            have hB : hst'.base = { hst.base with principals := prins' } := (Prod.mk.inj hSome).2
            have hEqD : deadDh2 P S.N_send_tot kIdx (P.x25519Base sk) hst' =
                deadDh2 P S.N_send_tot kIdx (P.x25519Base sk) hst := by
              rw [deadDh2_eq_of_prin_sess P S.N_send_tot kIdx (P.x25519Base sk)
                (hst1 := { hst with base := hst'.base }) (hst2 := hst') rfl rfl]
              simpa [hB, prins'] using deadDh2_map_corrupted_of_ne P S.N_send_tot kIdx u.val
                (P.x25519Base sk) huF hst
            rw [hEqD, hDead2] at hDead2'; cases hDead2')
  | initiateOPK u i bundle =>
    exact sig1Key_step_initiate_b5 hRel (Or.inl ⟨u, i, rfl⟩)
      (pqxdhKeyIndImpl_initiateOPK_pres_b5 true S P u i bundle hst.base) hWonCont hCont
  | initiateNoOPK u i bundle =>
    exact sig1Key_step_initiate_b5 hRel (Or.inr ⟨u, i, rfl⟩)
      (pqxdhKeyIndImpl_initiateNoOPK_pres_b5 true S P u i bundle hst.base) hWonCont hCont
  | genOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
  | revealSessionKey _ | roQuery _ | revealDhSecrets | registerKey _ | revealSpkSk _ _ =>
    rw [hOtherB5 _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)]
    exact sig1Key_step_other (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hRel hCont

end SignalPqxdh.Security

namespace SignalPqxdh

export Security (
  badSigNoCollProbKeyInd1Key
)

end SignalPqxdh
