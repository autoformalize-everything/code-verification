/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaWire
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaEval -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaLeaves
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaMid -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaSend
public import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaEvalExp -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# One-Key `AeadIndCpa` `ReductionDsl` Program

Defines `aeadCpaRedProg1Key`, obtained from `aeadCpaRedProg` by replacing `.initPrin` with
`initPrin1KeyFixedB`, and proves experiment equivalence with `aeadCpaReductionAuthFixed1Key`
along with static cost, query-count, and `.Bounded` bounds.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthAead

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security
open SignalPqxdh.Security.ReductionDsl SignalPqxdh.Security.ReductionDsl.AuthPrf
open OracleSpec OracleComp RoKem

section Cpa1KeyBranches

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}

@[expose] def cpaNonSendSlot1KeyC {Γ₄ : List PT} (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
    (fhst : Var Γ₃ authHybridStateFixedTy) (q : Var Γ₄ authQueryTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (send : (opk : Bool) → {Δ' : List PT} → [Ext Γ₁ Δ'] → [Ext Γ₂ Δ'] → [Ext Γ₃ Δ'] →
      Var Δ' sendQTy → Comp pqxdhOps pqPrimIface Δ' cpaPreTy)
    (inl : {Δ' : List PT} → [Ext Γ₁ Δ'] → [Ext Γ₂ Δ'] →
      Comp pqxdhOps pqPrimIface Δ' (.prod authRespTy cpaStTy) →
      Comp pqxdhOps pqPrimIface Δ' cpaPreTy) : Comp pqxdhOps pqPrimIface Δ cpaPreTy :=
  caseSumV (v q) (fun u => inl (wrapCpaSlot idx ns (initPrin1KeyFixedB K fhst u))) fun q =>
  caseSumV (v q) (fun u => inl (wrapCpaSlot idx ns (corruptFixedB K fhst u))) fun q =>
  caseSumV (v q) (fun x => inl (wrapCpaSlot idx ns (genSpkFixedB K fhst x))) fun q =>
  caseSumV (v q) (fun x => inl (wrapCpaSlot idx ns (genOpkFixedB K fhst x))) fun q =>
  caseSumV (v q) (fun x => send true x) fun q =>
  caseSumV (v q) (fun x => send false x) fun q =>
  caseSumV (v q) (fun x => inl (wrapCpaSlot idx ns (cpaRecvC S K true fhst x))) fun q =>
  caseSumV (v q) (fun x => inl (wrapCpaSlot idx ns (cpaRecvC S K false fhst x))) fun q =>
  caseSumV (v q) (fun sec => inl (wrapCpaSlot idx ns (roFixedB K fhst sec))) fun q =>
  caseSumV (v q) (fun x => inl (wrapCpaSlot idx ns (roRootFixedB K fhst x))) fun q =>
  caseSumV (v q) (fun _ => inl (.ret (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))))) fun sk =>
  inl (wrapCpaSlot idx ns (registerFixedB fhst sk))

end Cpa1KeyBranches

section Prog1Key

variable (S : Setup) (K : Nat)

@[expose] def cpaStep1KeyC (allowPause : Bool) : Comp pqxdhOps pqPrimIface [cpaStTy, authQueryTy] cpaPreTy :=
  letV (.fst (.var .zero) : Expr pqxdhOps [cpaStTy, authQueryTy] .nat) fun idx =>
  letV (.fst (.snd (.var (.succ .zero))) :
      Expr pqxdhOps [.nat, cpaStTy, authQueryTy] .nat) fun ns =>
  letV (.snd (.snd (.var (.succ (.succ .zero)))) :
      Expr pqxdhOps [.nat, .nat, cpaStTy, authQueryTy] authHybridStateFixedTy) fun fhst =>
  cpaNonSendSlot1KeyC S K idx ns fhst
    (.succ (.succ (.succ (.succ .zero))) :
      Var [authHybridStateFixedTy, .nat, .nat, cpaStTy, authQueryTy] authQueryTy)
    (fun opk => fun x =>
      bindV (cpaSendSlotB S K opk allowPause idx ns fhst x) fun r =>
      caseSumV (v r)
        (fun d => .ret (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))))
        (fun p => if allowPause then
            .ret (.inr (.pair (.fst (v p)) (.pair (.fst (.snd (v p)))
              (.pair (v idx) (.snd (.snd (v p)))))))
          else .ret (.inl (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))))))
    (fun m => bindV m fun r => .ret (.inl (v r)))

@[expose] def cpaPre1KeyC : Comp pqxdhOps pqPrimIface [cpaStTy, authQueryTy] cpaPreTy := cpaStep1KeyC S K true

@[expose] def cpaPost1KeyC : Comp pqxdhOps pqPrimIface [cpaStTy, authQueryTy] (.prod authRespTy cpaStTy) :=
  bindV (cpaStep1KeyC S K false) fun r =>
  caseSumV (v r) (fun d => .ret (v d)) fun _ =>
    .ret (.pair aNone (.var (.succ (.succ .zero)) : Expr pqxdhOps _ cpaStTy))

/-- `ReductionDsl` program for `aeadCpaReductionAuthFixed1Key S b` at list bound `K`. -/
@[expose] def aeadCpaRedProg1Key :
    TwoStageCostedReduction pqxdhOps pqPrimIface (authSpec S) (authCodec S)
      .unit .unit .bool cpaChOutTy (.opt (B authMaxWireLen)) .bool where
  σ          := cpaStTy
  π          := cpaPayloadTy
  init       := cpaInitC S K
  handlePre  := cpaPre1KeyC S K
  chDone     := cpaDefaultChC
  resume     := cpaResumeC
  handlePost := cpaPost1KeyC S K
  finish     := cpaFinishC S K

end Prog1Key

theorem stepAuthCpaNonSendPrim1Key_eq_of_ne {S : Setup} (q : AuthQuery S)
    (hq : AuthQuery.NotInitPrin q) (hst : AuthHybridStateFixed S) :
    stepAuthCpaNonSendPrim1Key S q hst = stepAuthCpaNonSendPrim S q hst := by
  cases q <;> first | exact absurd rfl (hq _) | rfl

theorem stepAuthOtherPrim1Key_cpa_initPrin {S : Setup} (u : Fin S.N_id)
    (hst : AuthHybridStateFixed S) (hw : hst.toAuthHybridState.base.hasWonAuth = false) :
    SignalPqxdh.Security.stepAuthOtherPrim1Key true S (.initPrin u) hst =
      AuthSubHops1to3.stepAuthOtherPrim1Key S (.initPrin u) hst := by
  simp only [SignalPqxdh.Security.stepAuthOtherPrim1Key, AuthSubHops1to3.stepAuthOtherPrim1Key, hw,
    Bool.false_eq_true, ite_false]

theorem cpaStep1KeyC_eval_inr (S : Setup) (K : Nat) (ap : Bool) (sv : cpaStTy.denote) (y : _)
    (qv : authQueryTy.denote) (hq : qv = Sum.inr y) :
    (cpaStep1KeyC S K ap).eval (.cons sv (.cons qv .nil)) =
      (cpaStepC S K ap).eval (.cons sv (.cons qv .nil)) := by
  subst hq; simp only [cpaStep1KeyC, cpaStepC, cpaNonSendSlot1KeyC, cpaNonSendSlotC, letV, eval_letC,
    caseSumV, v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero]

theorem stepAuthCpaCutoffSlotPrim1Key_eq_of_ne {S : Setup} (cut : Nat) (q : AuthQuery S)
    (hq : AuthQuery.NotInitPrin q) (shst : CpaSlotSt S) :
    stepAuthCpaCutoffSlotPrim1Key cut S q shst = cpaStepCutoffSlotPrim cut S q shst := by
  cases q <;> first | exact absurd rfl (hq _) | rfl

def stepCpaSlotGen1Key (S : Setup) (ap : Bool) (idx : Nat) (q : AuthQuery S) (shst : CpaSlotSt S) :
    OracleComp PrimBaseSpec ((AuthResponse × CpaSlotSt S) ⊕
      ((Bytes × Bytes × Bytes) × (AuthCpaPausePayload S × CpaSlotSt S))) :=
  match q with
  | .sendOPK u i b m0 m1 =>
    cpaSendSlotCollapse ap shst <$> cpaSendSlotShOpk S ap idx u i b m0 m1 shst
  | .sendNoOPK u i b m0 m1 =>
    cpaSendSlotCollapse ap shst <$> cpaSendSlotShNoOpk S ap idx u i b m0 m1 shst
  | q' => (fun x => Sum.inl (x.1, (shst.1, x.2))) <$> stepAuthCpaNonSendPrim1Key S q' shst.2

theorem stepCpaSlotGen1Key_eq_of_ne (S : Setup) (ap : Bool) (idx : Nat) (q : AuthQuery S)
    (hq : AuthQuery.NotInitPrin q) (shst : CpaSlotSt S) :
    stepCpaSlotGen1Key S ap idx q shst = stepCpaSlotGen S ap idx q shst := by
  cases q <;> first | exact absurd rfl (hq _) | rfl

def stepMidCpaSlot1Key (S : Setup) (idx : Nat) (q : AuthQuery S) (shst : CpaSlotSt S) :
    OracleComp PrimBaseSpec
      (((authSpec S).Range q × CpaSlotSt S) ⊕
        ((Bytes × Bytes × Bytes) × (AuthCpaPausePayload S × CpaSlotSt S))) :=
  match q with
  | .sendOPK u i b m0 m1 => cpaSlotSendResToStep <$> cpaSendSlotShOpk S true idx u i b m0 m1 shst
  | .sendNoOPK u i b m0 m1 =>
    cpaSlotSendResToStep <$> cpaSendSlotShNoOpk S true idx u i b m0 m1 shst
  | q' => (fun x => Sum.inl (x.1, (shst.1, x.2))) <$> stepAuthCpaNonSendPrim1Key S q' shst.2

theorem stepCpaSlotGen1Key_true (S : Setup) (idx : Nat) (q : AuthQuery S) (shst : CpaSlotSt S) :
    stepCpaSlotGen1Key S true idx q shst = stepMidCpaSlot1Key S idx q shst := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    exact congrArg (· <$> _) (funext fun x => by rcases x with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl)
  | _ => rfl

theorem stepCpaSlotGen1Key_false (S : Setup) (idx : Nat) (q : AuthQuery S) (shst : CpaSlotSt S) :
    stepCpaSlotGen1Key S false idx q shst = Sum.inl <$> stepAuthCpaCutoffSlotPrim1Key idx S q shst := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    simp only [stepCpaSlotGen1Key, stepAuthCpaCutoffSlotPrim1Key, cpaSendSlotShOpk, cpaSendSlotShNoOpk,
      runAuthSendCpaCutoffSlotPrim]
    split
    · simp only [map_pure]
      rfl
    · simp only [map_eq_bind_pure_comp, bind_assoc]
      exact bind_congr fun x => by rcases x with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> simp [cpaSendSlotCollapse]
  | _ =>
    simp only [stepCpaSlotGen1Key, stepAuthCpaCutoffSlotPrim1Key, map_eq_bind_pure_comp, bind_assoc]
    exact bind_congr fun ⟨_, _⟩ => by simp only [Function.comp_apply, pure_bind]

theorem cpaStep1KeyC_slot_eval (S : Setup) (K : Nat) (ap : Bool) (idx n : Nat) (q : AuthQuery S)
    (shst : CpaSlotSt S) (hI : CpaSlotInv n shst) (hn : n + 1 ≤ K) :
    (cpaStep1KeyC S K ap).eval (.cons (cpaSlotStToVal idx shst) (.cons (authQueryToVal q) .nil)) =
      cpaSlotPreEnc idx <$> stepCpaSlotGen1Key S ap idx q shst := by
  by_cases hq : AuthQuery.NotInitPrin q
  · obtain ⟨y, hy⟩ : ∃ y, authQueryToVal q = Sum.inr y := by
      cases q <;> first | exact absurd rfl (hq _) | exact ⟨_, rfl⟩
    rw [cpaStep1KeyC_eval_inr S K ap (cpaSlotStToVal idx shst) y (authQueryToVal q) hy,
      cpaStepC_slot_eval S K ap idx n q shst hI hn, stepCpaSlotGen1Key_eq_of_ne S ap idx q hq shst]
  · obtain ⟨u, rfl⟩ : ∃ u, q = .initPrin u := by
      cases q <;> first | exact ⟨_, rfl⟩ | exact absurd (fun _ h => by cases h) hq
    rcases shst with ⟨ns, hst⟩
    simp only [cpaStep1KeyC, cpaNonSendSlot1KeyC, letV, eval_letC, caseSumV, v, Comp.eval,
      Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, authQueryToVal, authQenc]
    refine (cpaSlotInl_eval S _ _ _ idx ns ?_ ?_ _ _
      (initPrin1KeyFixedB_eval S K _ _ _ hst u ?_ ?_ (hI.inv.bnd.mono (by omega)))).trans ?_
    all_goals first | (rw [← stepAuthOtherPrim1Key_cpa_initPrin u hst hI.inv.won]; rfl) | rfl

private theorem initPrin1Key_leaves (S : Setup) (n : Nat) (u : Fin S.N_id) (hst : AuthHybridStateFixed S)
    (hI : CpaInv n hst) :
    AllLeaves (fun x =>
      CpaInv (n + 1) x.2 ∧ x.2.toAuthHybridState.idealSessions = hst.toAuthHybridState.idealSessions)
      (stepAuthCpaNonSendPrim1Key S (.initPrin u) hst) := by
  simp only [stepAuthCpaNonSendPrim1Key, stepAuthOtherPrim1Key_cpa_initPrin u hst hI.won]
  unfold AuthSubHops1to3.stepAuthOtherPrim1Key
  dsimp only
  have h0 : CpaInv (n + 1) hst ∧ hst.toAuthHybridState.idealSessions = hst.toAuthHybridState.idealSessions :=
    ⟨hI.mono (Nat.le_succ n), rfl⟩
  refine AllLeaves.ite _ (fun _ => AllLeaves.pure h0) fun _ => AllLeaves.ite _ (fun _ => AllLeaves.pure h0) fun _ =>
    AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => ?_
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩, hSalt'⟩ :=
    hI.bnd.mono (Nat.le_succ n)
  exact AllLeaves.pure ⟨⟨⟨by constructor <;> first
    | (simp only [List.length_cons]; exact Nat.succ_le_succ hI.bnd.principals_le)
    | assumption, hSalt'⟩, hI.won⟩, rfl⟩

theorem stepAuthCpaNonSendPrim1Key_leaves (S : Setup) (n : Nat) (q : AuthQuery S)
    (hst : AuthHybridStateFixed S) (hI : CpaInv n hst) :
    AllLeaves (fun x => CpaInv (n + 1) x.2) (stepAuthCpaNonSendPrim1Key S q hst) := by
  by_cases hq : AuthQuery.NotInitPrin q
  · rw [stepAuthCpaNonSendPrim1Key_eq_of_ne q hq hst]
    exact stepAuthCpaNonSendPrim_leaves S n q hst hI
  · obtain ⟨u, rfl⟩ : ∃ u, q = .initPrin u := by
      cases q <;> first | exact ⟨_, rfl⟩ | exact absurd (fun _ h => by cases h) hq
    exact (initPrin1Key_leaves S n u hst hI).mono fun _ h => h.1

theorem stepAuthCpaNonSendPrim1Key_ideal_leaves (S : Setup) (n : Nat) (q : AuthQuery S)
    (hst : AuthHybridStateFixed S) (hI : CpaInv n hst) (hIdeal : hst.toAuthHybridState.idealSessions.length ≤ n) :
    AllLeaves (fun x => CpaInv (n + 1) x.2 ∧ x.2.toAuthHybridState.idealSessions.length ≤ n + 1)
      (stepAuthCpaNonSendPrim1Key S q hst) := by
  by_cases hq : AuthQuery.NotInitPrin q
  · rw [stepAuthCpaNonSendPrim1Key_eq_of_ne q hq hst]
    exact stepAuthCpaNonSendPrim_ideal_leaves S n q hst hI hIdeal
  · obtain ⟨u, rfl⟩ : ∃ u, q = .initPrin u := by
      cases q <;> first | exact ⟨_, rfl⟩ | exact absurd (fun _ h => by cases h) hq
    exact (initPrin1Key_leaves S n u hst hI).mono fun _ ⟨h1, h2⟩ => ⟨h1, h2 ▸ Nat.le_trans hIdeal (Nat.le_succ n)⟩

theorem stepAuthCpaCutoffSlotPrim1Key_leaves (S : Setup) (cut n : Nat) (q : AuthQuery S)
    (shst : CpaSlotSt S) (hI : CpaSlotInv n shst) :
    AllLeaves (fun x => CpaSlotInv (n + 1) x.2) (stepAuthCpaCutoffSlotPrim1Key cut S q shst) := by
  by_cases hI' : AuthQuery.NotInitPrin q
  · rw [stepAuthCpaCutoffSlotPrim1Key_eq_of_ne cut q hI' shst]
    exact cpaStepCutoffSlotPrim_leaves S cut n q shst hI
  · obtain ⟨u, rfl⟩ : ∃ u, q = .initPrin u := by
      cases q <;> first | exact ⟨_, rfl⟩ | exact absurd (fun _ h => by cases h) hI'
    exact AllLeaves.bind (stepAuthCpaNonSendPrim1Key_ideal_leaves S n (.initPrin u) shst.2 hI.inv hI.ideal_le)
      fun ⟨_, _⟩ ⟨hinv, hideal⟩ => AllLeaves.pure ⟨hinv, hideal, Nat.le_trans hI.slot_le (Nat.le_succ n)⟩

theorem stepMidCpaSlot1Key_leaves (S : Setup) (idx n : Nat) (q : AuthQuery S)
    (shst : CpaSlotSt S) (hI : CpaSlotInv n shst) :
    HoldsOnLeaves (PreStepInvP (fun n sh => CpaSlotInv n sh) (CpaSlotPI S idx) n)
      (stepMidCpaSlot1Key S idx q shst) := by
  cases q with
  | sendOPK u _ b m0 m1 | sendNoOPK u _ b m0 m1 =>
    simp only [stepMidCpaSlot1Key, cpaSendSlotShOpk, cpaSendSlotShNoOpk]
    split
    · exact HoldsOnLeaves.pure (hI.mono (Nat.le_succ n))
    · exact HoldsOnLeaves.map _ (cpaTryPauseSendSlotPrim_leaves S true idx n _ u b m0 m1 shst hI).toHoldsOnLeaves
        (fun x hx => cpaSlotSendResToStep_leaf S idx n x hx)
  | _ =>
    exact HoldsOnLeaves.map _
      (stepAuthCpaNonSendPrim1Key_ideal_leaves S n _ shst.2 hI.inv hI.ideal_le).toHoldsOnLeaves
      fun _ ⟨hinv, hideal⟩ => ⟨hinv, hideal, Nat.le_trans hI.slot_le (Nat.le_succ n)⟩

def GcpaSlot1Key {S : Setup} :
    Option (Bytes × Bytes × Bytes) ×
      RedProg2State (authSpec S) Bool (AuthCpaPausePayload S) (CpaSlotSt S) →
    AuthCpaSlotPauseResult S Bool
  | (_, .done a sh) => .done a sh
  | (some c, .paused _ p sh k) => .paused c.1 c.2.1 c.2.2 p sh k
  | (none, .paused _ p sh k) => .paused p.ad p.m0 p.m1 p sh k

theorem stepUntilCpaSlot1Key_eq (S : Setup) (idx : Nat)
    (mx : OracleComp (unifSpec + authSpec S) Bool) (fuel : Nat) (shst : CpaSlotSt S) :
    stepUntilAuthCpaChallengeSlotPrim1Key idx S false mx fuel shst =
      GcpaSlot1Key <$> stepUntilPauseFuel false (stepMidCpaSlot1Key S idx) mx fuel shst := by
  refine stepUntilPauseFuel_char false (stepMidCpaSlot1Key S idx) GcpaSlot1Key
    (fun mx fuel sh => stepUntilAuthCpaChallengeSlotPrim1Key idx S false mx fuel sh) (fun _ _ _ => rfl)
    (fun _ _ _ _ => by simp only [stepUntilAuthCpaChallengeSlotPrim1Key]; rw [OracleComp.construct_query_bind]; rfl)
    (fun _ _ _ => by simp only [stepUntilAuthCpaChallengeSlotPrim1Key]; rw [OracleComp.construct_query_bind]; rfl)
    (fun gq _ _ _ => ?_) mx fuel shst
  simp only [stepUntilAuthCpaChallengeSlotPrim1Key]
  rw [OracleComp.construct_query_bind]
  cases gq with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    simp only [stepMidCpaSlot1Key, cpaSendSlotShOpk, cpaSendSlotShNoOpk]
    split
    · simp only [map_pure, pure_bind]
      rfl
    · rw [bind_map_left]
      exact bind_congr fun x => by rcases x with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl
  | _ =>
    simp only [stepMidCpaSlot1Key]
    rw [bind_map_left]

theorem runWithPrimStepFuelSlot1Key_eq (S : Setup) (idx : Nat)
    (mx : OracleComp (unifSpec + authSpec S) Bool) (fuel : Nat) (shst : CpaSlotSt S) :
    runWithPrimStepFuel false (stepAuthCpaCutoffSlotPrim1Key idx S) mx fuel shst =
      runWithFuelPrim false (stepAuthCpaCutoffSlotPrim1Key idx S) mx fuel shst := by
  have := runWithFuelPrim_char false (stepAuthCpaCutoffSlotPrim1Key idx S) id
    (fun mx fuel sh => runWithPrimStepFuel false (stepAuthCpaCutoffSlotPrim1Key idx S) mx fuel sh)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ => by simp only [runWithPrimStepFuel]; rw [OracleComp.construct_query_bind]; rfl)
    (fun _ _ _ => by simp only [runWithPrimStepFuel]; rw [OracleComp.construct_query_bind]; rfl)
    (fun _ _ _ _ => by simp only [runWithPrimStepFuel]; rw [OracleComp.construct_query_bind]) mx fuel shst
  rw [this, id_map]

theorem cpaInit_slot1Key_eval (S : Setup) (K : Nat) :
    (aeadCpaRedProg1Key S K).init.eval (.cons () .nil) =
      (do let idx ← embedUnif (sampleIndexRange (min K S.N_send_tot))
          pure ((), cpaSlotStToVal idx (0, AuthHybridStateFixed.empty S true))) :=
  cpaInit_slot_eval S K

theorem cpaPostStep_slot1Key_eq (S : Setup) (K n idx : Nat) (q : AuthQuery S)
    (shst : CpaSlotSt S) (hI : CpaSlotInv n shst) (hn : n + 1 ≤ K) :
    (do
      let p ← (aeadCpaRedProg1Key S K).handlePost.eval
        (.cons (cpaSlotStToVal idx shst) (.cons ((authCodec S).qenc q) .nil))
      return ((authCodec S).rdec q p.1, p.2) :
      OracleComp PrimBaseSpec ((authSpec S).Range q × cpaStTy.denote)) =
      Prod.map id (cpaSlotStToVal idx) <$> stepAuthCpaCutoffSlotPrim1Key idx S q shst := by
  dsimp only [aeadCpaRedProg1Key, authCodec, cpaPost1KeyC]
  rw [bindV_eval]
  erw [cpaStep1KeyC_slot_eval S K false idx n q shst hI hn, stepCpaSlotGen1Key_false]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  exact bind_congr fun x => by
    show (pure (valToAuthResp (authRespToVal x.1),
      cpaSlotStToVal idx x.2) : OracleComp PrimBaseSpec ((authSpec S).Range q × cpaStTy.denote)) = _
    rw [valToAuthResp_authRespToVal]
    rfl

theorem cpaResume_slot1Key_eval (S : Setup) (K idx : Nat) (c? : Option Bytes)
    (p : AuthCpaPausePayload S) (shst : CpaSlotSt S) :
    (aeadCpaRedProg1Key S K).resume.eval
      (.cons (cpaSlotStToVal idx shst) (.cons (cpaPayloadToVal p) (.cons c? .nil))) =
      pure (authRespToVal (finishAuthCpaSendFixedPure true true p (c?.getD []) shst.2).1,
        cpaSlotStToVal idx (idx + 1, (finishAuthCpaSendFixedPure true true p (c?.getD []) shst.2).2)) :=
  cpaResume_slot_eval S K idx c? p shst

theorem cpaFinish_slot1Key_eval (S : Setup) (K idx : Nat) (c? : Option Bytes) (b' : Bool)
    (shst : CpaSlotSt S) (hB : AuthListsBounded K shst.2) :
    (aeadCpaRedProg1Key S K).finish.eval (.cons (cpaSlotStToVal idx shst) (.cons b' (.cons c? .nil))) =
      AuthSubHops1to3.finalizeAuthFixedPrim S true b' shst.2.toAuthHybridState :=
  cpaFinish_slot_eval S K idx c? b' shst hB

/-- `AeadIndCpa` adversary obtained by running `aeadCpaRedProg1Key` at capacity and fuel `b.q_total`. -/
@[expose] def aeadCpaDsl1KeyAdv (S : Setup) (b : QueryBudget) (A : AuthAdversary S) : AeadIndCpaAdv where
  State := Mid (authSpec S) Bool (aeadCpaRedProg1Key S b.q_total).π.denote
    (aeadCpaRedProg1Key S b.q_total).σ.denote cpaChOutTy.denote
  choose := do
    let r ← (aeadCpaRedProg1Key S b.q_total).eval1 (fun _ => A.run) () b.q_total false
    pure (r.1.1, r.1.2.1, r.1.2.2, r.2)
  dist st c? := (aeadCpaRedProg1Key S b.q_total).eval2 st c? b.q_total false
  q_prim := primQueryBudget S b

def FcpaB1Key (S : Setup) (b : QueryBudget) (A : AuthAdversary S) (x : CpaMid S) :
    Bytes × Bytes × Bytes × (aeadCpaDsl1KeyAdv S b A).State :=
  ((x.2.1.getD ([], [0], [0])).1, (x.2.1.getD ([], [0], [0])).2.1,
    (x.2.1.getD ([], [0], [0])).2.2,
    midOfStepUntilPause ([], ([0], [0]))
      (x.2.1, x.2.2.mapSt cpaPayloadToVal (cpaStToVal x.1)))

def cpaSlotOutA1Key {S : Setup} : AuthCpaSlotPauseResult S Bool → Bytes × Bytes × Bytes
  | .paused ad m0 m1 _ _ _ => if m0.length == m1.length then (ad, m0, m1) else ([], [0], [0])
  | .done _ _ => ([], [0], [0])

def FcpaSlotA1Key {S : Setup} (x : CpaSlotMid S) :
    Bytes × Bytes × Bytes × (Nat × AuthCpaSlotPauseResult S Bool) :=
  ((cpaSlotOutA1Key (GcpaSlot1Key x.2)).1, (cpaSlotOutA1Key (GcpaSlot1Key x.2)).2.1,
    (cpaSlotOutA1Key (GcpaSlot1Key x.2)).2.2, (x.1, GcpaSlot1Key x.2))

def FcpaSlotB1Key (S : Setup) (b : QueryBudget) (A : AuthAdversary S) (x : CpaSlotMid S) :
    Bytes × Bytes × Bytes × (aeadCpaDsl1KeyAdv S b A).State :=
  ((x.2.1.getD ([], [0], [0])).1, (x.2.1.getD ([], [0], [0])).2.1,
    (x.2.1.getD ([], [0], [0])).2.2,
    midOfStepUntilPause ([], ([0], [0]))
      (x.2.1, x.2.2.mapSt cpaPayloadToVal (cpaSlotStToVal x.1)))

theorem aeadCpaDsl1KeyAdv_aeadIndCpaExp_slot_eq_core (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : AuthAdversary S) (hA : IsQueryBoundP A.run (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) b.q_total) :
    aeadIndCpaExp P (aeadCpaDsl1KeyAdv S b A) =
      aeadIndCpaExp P
        { State := Nat × AuthCpaSlotPauseResult S Bool
          choose := aeadCpaReductionAuthSlotChoose1Key S b.q_total A
          dist := aeadCpaReductionAuthSlotDist1Key S b.q_total
          q_prim := b.q_total * perQueryAuthPrimBudget S + S.N_dh * 5 } := by
  have hr := valToAuthResp_authRespToVal
  have hMono : ∀ {n m : Nat} {st : CpaSlotSt S}, n ≤ m → CpaSlotInv n st → CpaSlotInv m st := fun hnm hI =>
    hI.mono hnm
  have hL : ∀ idx : Nat,
      HoldsOnLeaves (Stage1InvP (fun n sh => CpaSlotInv n sh) (CpaSlotPI S idx) b.q_total)
        (stepUntilPauseFuel false (stepMidCpaSlot1Key S idx) A.run b.q_total (0,
          AuthHybridStateFixed.empty S true)) := fun idx =>
    (stepUntilPauseFuel_map_boundedP false id id (fun n sh => CpaSlotInv n sh) (CpaSlotPI S idx)
      hMono (stepMidCpaSlot1Key S idx) (stepMidCpaSlot1Key S idx) b.q_total (fun _ _ _ _ _ => by simp)
      (fun n q st hI => stepMidCpaSlot1Key_leaves S idx n q st hI) A.run b.q_total hA b.q_total 0
      (0, AuthHybridStateFixed.empty S true) (cpaSlotInv_empty S) (by omega)).1
  let m : OracleComp PrimBaseSpec (CpaSlotMid S) := do
    let idx ← embedUnif (sampleIndexRange (min b.q_total S.N_send_tot))
    let r ← stepUntilPauseFuel false (stepMidCpaSlot1Key S idx) A.run b.q_total (0, AuthHybridStateFixed.empty S true)
    pure (idx, r)
  let shallowAdv1Key : AeadIndCpaAdv :=
    { State := Nat × AuthCpaSlotPauseResult S Bool, choose := aeadCpaReductionAuthSlotChoose1Key S b.q_total A,
      dist := aeadCpaReductionAuthSlotDist1Key S b.q_total, q_prim :=
        b.q_total * perQueryAuthPrimBudget S + S.N_dh * 5 }
  refine aeadIndCpaExp_congr P shallowAdv1Key (aeadCpaDsl1KeyAdv S b A) m
    (fun x => Stage1InvP (fun n sh => CpaSlotInv n sh) (CpaSlotPI S x.1) b.q_total x.2)
    (HoldsOnLeaves.bind_const _ fun idx => HoldsOnLeaves.bind (hL idx) fun _ hx => HoldsOnLeaves.pure hx)
    FcpaSlotA1Key (FcpaSlotB1Key S b A) ?_ ?_ ?_ ?_
  · show aeadCpaReductionAuthSlotChoose1Key S b.q_total A = _
    simp only [aeadCpaReductionAuthSlotChoose1Key, aeadCpaReductionAuthSlotAtChoose1Key, m, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_def, pure_bind]
    refine bind_congr fun idx => ?_; rw [stepUntilCpaSlot1Key_eq]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    exact bind_congr fun r => by
      rcases r with ⟨_ | c, ⟨a, sh⟩ | ⟨q, p, sh, k⟩⟩ <;> simp only [GcpaSlot1Key, FcpaSlotA1Key,
        cpaSlotOutA1Key] <;> (try split) <;> rfl
  · show (do
        let r ← (aeadCpaRedProg1Key S b.q_total).eval1 (fun _ => A.run) () b.q_total false
        pure (r.1.1, r.1.2.1, r.1.2.2, r.2)) = _
    simp only [TwoStageCostedReduction.eval1, m]; erw [cpaInit_slot1Key_eval]; simp only [bind_assoc, pure_bind,
      map_bind]
    refine bind_congr fun idx => ?_
    erw [GRed2_run1_eq_stepUntilPauseFuel (aeadCpaRedProg1Key S b.q_total) false ([],
      ([0], [0]))]; simp only [bind_map_left]
    refine (congrArg (fun x => x >>= _) (stepUntilPauseFuel_map_boundedP false cpaPayloadToVal (cpaSlotStToVal idx)
      (fun n sh => CpaSlotInv n sh) (CpaSlotPI S idx) hMono (stepMidCpaSlot1Key S idx) _ b.q_total ?hstep
      (fun n q st hI => stepMidCpaSlot1Key_leaves S idx n q st hI) A.run b.q_total hA b.q_total 0
      (0, AuthHybridStateFixed.empty S true) (cpaSlotInv_empty S) (by omega)).2).trans ?_
    case hstep =>
      intro n q st hn hI; dsimp only [aeadCpaRedProg1Key, authCodec, cpaPre1KeyC]
      erw [cpaStep1KeyC_slot_eval S _ true idx n q st hI hn, stepCpaSlotGen1Key_true]
      refine (bind_map_left _ _ _).trans ?_; rw [map_eq_bind_pure_comp]
      exact bind_congr fun x => by
        rcases x with ⟨r, sh'⟩ | ⟨c, p, sh'⟩
        · show (pure (Sum.inl (valToAuthResp (authRespToVal r), cpaSlotStToVal idx sh')) :
              OracleComp PrimBaseSpec
                (((authSpec S).Range q × cpaStTy.denote) ⊕
                ((Bytes × Bytes × Bytes) × (cpaPayloadTy.denote × cpaStTy.denote)))) = _
          rw [hr]; rfl
        · rfl
    · exact (bind_map_left _ _ _).trans ((hL idx).bind_congr _ _ fun x hx => by
        rcases x with ⟨c, ⟨a, sh⟩ | ⟨q, p, sh, k⟩⟩
        · obtain ⟨rfl, -⟩ := hx; rfl
        · obtain ⟨c', n, rr, rfl, -⟩ := hx; rfl)
  · rintro ⟨idx, c, ⟨a, sh⟩ | ⟨q, p, sh, k⟩⟩ hx
    · obtain ⟨rfl, -⟩ := hx; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨⟨c1, c2, c3⟩, n, rr, rfl, hP, -, -⟩ := hx
      have h0 := hP.pause.m0_eq; have h1 := hP.pause.m1_eq; dsimp only at h0 h1
      have hl : (c2.length == c3.length) = true := by
          rw [h0, h1, hP.pause.len_eq]
          exact beq_self_eq_true _
      simp only [FcpaSlotB1Key, FcpaSlotA1Key, GcpaSlot1Key, cpaSlotOutA1Key, hl, ite_true,
        Option.getD_some]; exact ⟨trivial, trivial, trivial⟩
  · rintro ⟨idx, c, ⟨a, sh⟩ | ⟨q, p, sh, k⟩⟩ hx c?
    · obtain ⟨rfl, hI⟩ := hx
      simp only [aeadCpaDsl1KeyAdv, shallowAdv1Key, FcpaSlotA1Key, FcpaSlotB1Key, GcpaSlot1Key,
        aeadCpaReductionAuthSlotDist1Key, TwoStageCostedReduction.eval2, midOfStepUntilPause,
        RedProg2State.mapSt, resumeAuthCpaAfterChallengeSlotPrim1Key, pure_bind]
      erw [cpaFinish_slot1Key_eval S _ idx c? a sh hI.inv.bnd, finalizeAuthFixedPrim_true_eq S a _ hI.inv.won]
    · obtain ⟨⟨c1, c2, c3⟩, n, rr, rfl, hP, hb, hc⟩ := hx
      simp only [aeadCpaDsl1KeyAdv, shallowAdv1Key, FcpaSlotA1Key, FcpaSlotB1Key, GcpaSlot1Key,
        aeadCpaReductionAuthSlotDist1Key, TwoStageCostedReduction.eval2, midOfStepUntilPause,
        RedProg2State.mapSt, resumeAuthCpaAfterChallengeSlotPrim1Key]
      erw [cpaResume_slot1Key_eval]
      have hI' := finishAuthCpaSendFixedPure_slot_inv S n (idx + 1) true true p (c?.getD []) sh.2
        hP.pause.inv hP.ideal_le (by have := hP.slot_eq; have := hP.slot_le; omega) hP.pause.ro_le hP.pause.root_le
      rcases hfin : finishAuthCpaSendFixedPure true true p (c?.getD []) sh.2 with ⟨resp, h'⟩; rw [hfin] at hI'
      refine (pure_bind _ _).trans ?_
      erw [runFuel_pqPrimIface_eq_runWithFuelPrim, show (authCodec S).rdec q (authRespToVal resp) = resp from hr resp]
      rw [runWithPrimStepFuelSlot1Key_eq]
      refine (congrArg (fun x => x >>= _)
        (runWithFuelPrim_map_boundedP false (cpaSlotStToVal idx) (fun n sh => CpaSlotInv n sh)
        hMono (stepAuthCpaCutoffSlotPrim1Key idx S) _ b.q_total (fun n q st hn hI =>
          cpaPostStep_slot1Key_eq S b.q_total n idx q st hI hn)
        (fun n q st hI => (stepAuthCpaCutoffSlotPrim1Key_leaves S idx n q st hI).toHoldsOnLeaves)
        (k resp) rr (hc resp) b.q_total (n + 1) (idx + 1,
          h') hI' (by omega)).2).trans ((bind_map_left _ _ _).trans ?_)
      exact (runWithFuelPrim_map_boundedP false id (fun n sh => CpaSlotInv n sh) hMono
        (stepAuthCpaCutoffSlotPrim1Key idx S) (stepAuthCpaCutoffSlotPrim1Key idx S) b.q_total (fun _ _ _ _ _ => by
          simp)
        (fun n q st hI => (stepAuthCpaCutoffSlotPrim1Key_leaves S idx n q st hI).toHoldsOnLeaves)
        (k resp) rr (hc resp) b.q_total (n + 1) (idx + 1, h') hI' (by omega)).1.bind_congr _ _ fun ⟨b', fs⟩ hy => by
          erw [cpaFinish_slot1Key_eval S _ idx c? b' fs hy.inv.bnd, finalizeAuthFixedPrim_true_eq S b' _ hy.inv.won]

/-- `aeadCpaDsl1KeyAdv` and `aeadCpaReductionAuthFixed1Key` induce the same `AeadIndCpa` experiment. -/
theorem aeadCpaDsl1KeyAdv_aeadIndCpaExp_eq (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    aeadIndCpaExp P (aeadCpaDsl1KeyAdv S b A.1) = aeadIndCpaExp P (aeadCpaReductionAuthFixed1Key S b A) :=
  aeadCpaDsl1KeyAdv_aeadIndCpaExp_slot_eq_core P S b A.1 (by
    convert SignalPqxdh.QueryBounded.auth_total A.2 using 1
    funext q
    cases q <;> rfl)

theorem aeadCpaDsl1KeyAdv_aeadIndCpa_eq (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    AeadIndCpa P (aeadCpaDsl1KeyAdv S b A.1) = AeadIndCpa P (aeadCpaReductionAuthFixed1Key S b A) := by
  unfold AeadIndCpa
  rw [aeadCpaDsl1KeyAdv_aeadIndCpaExp_eq]

section Cpa1KeyCost

variable (S : Setup) (K : Nat)

theorem cpaStep1KeyC_cost_le (ap : Bool) : (cpaStep1KeyC S K ap).cost ≤ (cpaStepC S K ap).cost := by
  simp only [cpaStep1KeyC, cpaStepC, cpaNonSendSlot1KeyC, cpaNonSendSlotC, letV, Comp.letC, caseSumV, wrapCpaSlot,
    bindV, Comp.cost]
  gcongr
  exact initPrin1KeyFixedB_cost_le K _ _

theorem cpaStep1KeyC_queries_le (ap : Bool) (w : pqPrimIface.Tag → ℕ) (ws : pqPrimIface.smp.Samp → ℕ) :
    (cpaStep1KeyC S K ap).queries w ws ≤ (cpaStepC S K ap).queries w ws := by
  simp only [cpaStep1KeyC, cpaStepC, cpaNonSendSlot1KeyC, cpaNonSendSlotC, letV, Comp.letC, caseSumV, wrapCpaSlot,
    bindV, Comp.queries]
  gcongr
  exact initPrin1KeyFixedB_queries_le K _ _ w ws

theorem cpaPost1KeyC_cost_le : (cpaPost1KeyC S K).cost ≤ (cpaPostC S K).cost := by
  have := cpaStep1KeyC_cost_le S K false
  simp only [cpaPost1KeyC, cpaPostC, bindV, Comp.cost]
  gcongr

theorem cpaPost1KeyC_queries_le (w : pqPrimIface.Tag → ℕ) (ws : pqPrimIface.smp.Samp → ℕ) :
    (cpaPost1KeyC S K).queries w ws ≤ (cpaPostC S K).queries w ws := by
  have := cpaStep1KeyC_queries_le S K false w ws
  simp only [cpaPost1KeyC, cpaPostC, bindV, Comp.queries]
  gcongr

theorem aeadCpaRedProg1Key_totalCost_le (q : Nat) :
    (aeadCpaRedProg1Key S K).totalCost q ≤ (aeadCpaRedProg S K).totalCost q := by
  simp only [TwoStageCostedReduction.totalCost, aeadCpaRedProg1Key, aeadCpaRedProg]
  gcongr
  exacts [cpaStep1KeyC_cost_le S K true, cpaPost1KeyC_cost_le S K]

theorem aeadCpaRedProg1Key_totalQueries_le (w : pqPrimIface.Tag → ℕ) (ws : pqPrimIface.smp.Samp → ℕ) (q : Nat) :
    (aeadCpaRedProg1Key S K).totalQueries w ws q ≤ (aeadCpaRedProg S K).totalQueries w ws q := by
  simp only [TwoStageCostedReduction.totalQueries, aeadCpaRedProg1Key, aeadCpaRedProg]
  gcongr
  exacts [cpaStep1KeyC_queries_le S K true w ws, cpaPost1KeyC_queries_le S K w ws]

end Cpa1KeyCost

/-- Primitive-query budget for `aeadCpaRedProg1Key`. -/
theorem aeadCpaRedProg1Key_totalQueries_budget (S : Setup) (b : QueryBudget) :
    (aeadCpaRedProg1Key S b.q_total).totalQueries primW primWS b.q_total ≤ primQueryBudget S b :=
  (aeadCpaRedProg1Key_totalQueries_le S b.q_total primW primWS b.q_total).trans (aeadCpaRedProg_totalQueries_le S b)

/-- `aeadCpaDsl1KeyAdv` satisfies `AeadIndCpaAdv.Bounded`. -/
theorem aeadCpaDsl1KeyAdv_bounded (S : Setup) (b : QueryBudget) (A : AuthAdversary S) :
    (aeadCpaDsl1KeyAdv S b A).Bounded :=
  ⟨(isQueryBoundP_bind (queryBound_eval1 (aeadCpaRedProg1Key S b.q_total) (fun q => isPrimQuery₀ q = true)
      primW primWS pqPrimIface_hw pqPrimIface_hU (fun _ => A.run) () b.q_total false)
      (fun _ _ => isQueryBoundP_pure (spec := PrimBaseSpec) _ _ 0)).mono (by
        dsimp only [aeadCpaDsl1KeyAdv]
        have := aeadCpaRedProg1Key_totalQueries_budget S b
        omega),
   fun st c? => (queryBound_eval2 (aeadCpaRedProg1Key S b.q_total) (fun q => isPrimQuery₀ q = true)
      primW primWS pqPrimIface_hw pqPrimIface_hU st c? b.q_total false).mono
        (aeadCpaRedProg1Key_totalQueries_budget S b)⟩

end SignalPqxdh.Security.ReductionDsl.AuthAead
