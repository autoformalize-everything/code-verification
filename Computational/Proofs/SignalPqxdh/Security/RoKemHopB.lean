/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.RoKemHopA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHop -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ProbabilityTheory ENNReal
open scoped BigOperators
open SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure support_map
  Set.mem_singleton_iff Set.mem_image pure_bind bind_assoc

section Accept

variable {S : Setup} {Base Resp : Type} (P : Primitives)
  (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
  (isNoneResp : Resp → Bool)
  (baseAccept : StateT Base ProbComp Resp)
  (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr)

theorem runShCrAcceptGeneric_clearFalse (hst : ShCrState S Base) (hClear : clearShCrTarget hst = hst) :
    ∀ x ∈ support ((runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr).run hst),
      clearShCrTarget x.2 = x.2 := fun x hx => by
  unfold runShCrAcceptGeneric at hx; simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨y, hy, hx⟩
  exact recordAcceptKemGeneric_clearFalse P getBundles isNoneResp k j hdr y.1 y.2
    (liftShCrBase_clearFalse baseAccept hst hClear y hy) x hx

theorem runShCrAcceptGeneric_setShCrTarget (hst : ShCrState S Base) (bIdx : Nat) :
    ShCrSetTargetComm (runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr)
      (runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr) hst bIdx := fun pk sk => by
  unfold runShCrAcceptGeneric
  simp only [StateT.run_bind, liftShCrBase_setShCrTarget, bind_map_left, map_bind]
  exact bind_congr fun y =>
    recordAcceptKemGeneric_setShCrTarget P getBundles isNoneResp k j hdr y.1 y.2 bIdx pk sk

theorem runShCrAcceptGeneric_preserves_bundles (hst : ShCrState S Base)
    (hm : ∀ y ∈ support (baseAccept.run hst.base), getBundles y.2 = getBundles hst.base) :
    ∀ x ∈ support ((runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr).run hst),
      getBundles x.2.base = getBundles hst.base := fun x hx => by
  unfold runShCrAcceptGeneric at hx; simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨y, hy, hx⟩
  rw [(recordAcceptKemGeneric_preserves_base_and_send P getBundles isNoneResp k j hdr y.1 y.2 x hx).1]
  exact liftShCrBase_preserves_bundles getBundles baseAccept hst hm y hy

theorem runShCrAcceptGeneric_validStep (bIdx : Nat) (pk sk : Bytes) (hst : ShCrState S Base)
    (hm : ∀ y ∈ support (baseAccept.run hst.base), getBundles y.2 = getBundles hst.base)
    (hV : ValidTargetRecv getBundles bIdx pk sk hst) :
    ∀ x ∈ support ((runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr).run hst),
      ValidTargetRecv getBundles bIdx pk sk x.2 := fun x hx => by
  unfold runShCrAcceptGeneric at hx; simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨y, hy, hx⟩
  exact recordAcceptKemGeneric_validStep P getBundles isNoneResp k j hdr y.1 bIdx pk sk y.2
    (liftShCrBase_validStep getBundles baseAccept bIdx pk sk hst hm hV y hy) x hx

theorem runShCrAcceptGeneric_sendStep (hst : ShCrState S Base) :
    ∀ x ∈ support ((runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr).run hst),
      x.2.sendCount = hst.sendCount ∧ x.2.initKemRecs = hst.initKemRecs := fun x hx => by
  unfold runShCrAcceptGeneric at hx; simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨y, hy, hx⟩
  have hx_s := recordAcceptKemGeneric_preserves_base_and_send P getBundles isNoneResp k j hdr y.1 y.2 x hx
  unfold liftShCrBase StateT.run at hy; supp_norm
  exact ⟨hx_s.2.1, hx_s.2.2⟩

theorem runShCrAcceptGeneric_afterGen (bIdx : Nat) (hst : ShCrState S Base)
    (hm : ∀ y ∈ support (baseAccept.run hst.base), getBundles y.2 = getBundles hst.base)
    (hGen : hasGeneratedTargetBundle S bIdx (getBundles hst.base)) :
    ShCrAfterGenStep getBundles
      (runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr)
      (runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr) bIdx hst :=
  ⟨runShCrAcceptGeneric_setShCrTarget P getBundles isNoneResp baseAccept k j hdr hst bIdx,
   fun x hx => runShCrAcceptGeneric_preserves_bundles P getBundles isNoneResp baseAccept k j hdr hst hm x hx ▸ hGen⟩

theorem runShCrAcceptGeneric_sendStep' (hst : ShCrState S Base) :
    ∀ x ∈ support ((runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr).run hst),
      ShCrSendPost hst x := fun x hx => by
  rcases runShCrAcceptGeneric_sendStep P getBundles isNoneResp baseAccept k j hdr hst x hx with ⟨h1, h2⟩
  exact ⟨by bound_solve, fun _ hi => Or.inl (h2 ▸ hi)⟩

theorem runShCrAcceptGeneric_pauseNone (sIdx : Nat) (hst : ShCrState S Base) (hLe : hst.sendCount ≤ sIdx) :
    ∀ x ∈ support ((runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr).run hst),
      x.2.sendCount ≤ sIdx := fun x hx => by
  have h1 := (runShCrAcceptGeneric_sendStep P getBundles isNoneResp baseAccept k j hdr hst x hx).1
  bound_solve

theorem map_base_runShCrAcceptGeneric (hst : ShCrState S Base) :
    (Prod.map id ShCrState.base <$>
      (runShCrAcceptGeneric P getBundles isNoneResp baseAccept k j hdr).run hst) = baseAccept.run hst.base := by
  have hrec : ∀ out (s : ShCrState S Base), (Prod.map id ShCrState.base <$>
      (recordAcceptKemGeneric P getBundles isNoneResp k j hdr out).run s) = pure (out, s.base) := by
    intro out s; unfold recordAcceptKemGeneric StateT.run; dsimp only
    cases isNoneResp out
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (getBundles s.base).find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp [Prod.map]
      | some p => rcases p with ⟨_, bEntry⟩; dsimp only; cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> simp [Prod.map]
    · simp [Prod.map]
  unfold runShCrAcceptGeneric
  simp only [StateT.run_bind, map_bind, hrec]
  simp [liftShCrBase, StateT.run]

end Accept

@[simp] theorem applyShCrFinish_setShCrTarget {S : Setup} {Base Resp : Type}
    (sid : SessionId S) (pqspkPk ss kemCt : Bytes) (hst : ShCrState S Base)
    (bIdx : Nat) (pk sk : Bytes) (out : Resp × Option Base) :
    applyShCrFinish sid pqspkPk ss kemCt (setShCrTarget hst bIdx pk sk) out =
      Prod.map id (fun s' => setShCrTarget s' bIdx pk sk)
        (applyShCrFinish sid pqspkPk ss kemCt hst out) := by
  rcases out with ⟨_, none | _⟩ <;> rfl

theorem applyShCrFinish_bundles {S : Setup} {Base Resp : Type}
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (sid : SessionId S) (pqspkPk ss kemCt : Bytes) (hst : ShCrState S Base)
    (out : Resp × Option Base)
    (hb : ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base) :
    getBundles (applyShCrFinish sid pqspkPk ss kemCt hst out).2.base = getBundles hst.base := by
  rcases out with ⟨_, none | base'⟩
  · rfl
  · exact hb base' rfl

theorem applyShCrFinish_send {S : Setup} {Base Resp : Type}
    (sid : SessionId S) (pqspkPk ss kemCt : Bytes) (hst : ShCrState S Base)
    (out : Resp × Option Base) :
    (applyShCrFinish sid pqspkPk ss kemCt hst out).2.sendCount = hst.sendCount + 1 ∧
    ∀ i ∈ (applyShCrFinish sid pqspkPk ss kemCt hst out).2.initKemRecs,
      i ∈ hst.initKemRecs ∨
      (i.sendIdx = hst.sendCount ∧ i.pqspkPk = pqspkPk ∧ i.kemCt = kemCt ∧ i.kemSs = ss) := by
  rcases out with ⟨_, none | _⟩
  · exact ⟨rfl, fun _ hi => Or.inl hi⟩
  · exact ⟨rfl, fun _ hi => (List.mem_cons.mp hi).elim (fun h => Or.inr (h ▸ ⟨rfl, rfl, rfl, rfl⟩)) Or.inl⟩

@[expose] def checkBundleSigs (P : Primitives) (principals : List (Nat × PrincipalEntry))
    (bundle : PreKeyBundleInput) : Bool :=
  let sigPkB := resolveSigPk P principals bundle.ikB
  P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
  P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig

/-! ### Shared generic support/pause framework for 2-rand and 4-rand initiate -/

abbrev MemSupportInit {S : Setup} {Base Resp U Aux : Type} (P : Primitives)
    (getPrincipals : Base → List (Nat × PrincipalEntry)) (noneResp : Resp)
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finish : U → Aux → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (m : StateT (ShCrState S Base) ProbComp Resp) (hst : ShCrState S Base) : Prop :=
  ∀ x ∈ support (m.run hst),
    (x = (noneResp, hst) ∧ (preCheck hst.base = none ∨
      checkBundleSigs P (getPrincipals hst.base) bundle = false)) ∨
    (∃ uInfo, preCheck hst.base = some uInfo ∧
      checkBundleSigs P (getPrincipals hst.base) bundle = true ∧
      (x = (noneResp, { hst with sendCount := hst.sendCount + 1 }) ∨
       ∃ aux ss kemCt out,
         out ∈ support (finish uInfo aux ss kemCt hst.base) ∧
         x = applyShCrFinish sid bundle.pqspkB ss kemCt hst out))

abbrev tryPauseCore {S : Setup} {Base Resp U ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives) (getPrincipals : Base → List (Nat × PrincipalEntry))
    (implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp))
    (preCheck : Base → Option U) (bundle : PreKeyBundleInput)
    (postKem : U → Bytes → Bytes → ProbComp (Resp × ShCrState S Base))
    (targetSendIdx : Nat) (cont : Resp → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base) : Option (PausedShCrKem S Base) :=
  match preCheck hst.base with
  | none => none
  | some uInfo =>
    if !checkBundleSigs P (getPrincipals hst.base) bundle then none
    else if hst.sendCount == targetSendIdx then
      some {
        bundle := bundle
        resume := fun ss kemCt =>
          postKem uInfo ss kemCt >>= fun y => (simulateQ (liftUnifImpl implTrue) (cont y.1)).run y.2
      }
    else none

section InitCore

variable {S : Setup} {Base Resp U Aux : Type} {P : Primitives}
  {getPrincipals : Base → List (Nat × PrincipalEntry)} {noneResp : Resp}
  {preCheck : Base → Option U} {sid : SessionId S} {bundle : PreKeyBundleInput}
  {finish : U → Aux → Bytes → Bytes → Base → ProbComp (Resp × Option Base)}
  {m : StateT (ShCrState S Base) ProbComp Resp} {hst : ShCrState S Base}

private theorem init_clearFalse_of_supp
    (hSupp : MemSupportInit P getPrincipals noneResp preCheck sid bundle finish m hst)
    (hClear : clearShCrTarget hst = hst) :
    ∀ x ∈ support (m.run hst), clearShCrTarget x.2 = x.2 := fun x hx => by
  rcases hSupp x hx with ⟨rfl, _⟩ | ⟨_, _, _, rfl | ⟨_, _, _, ⟨_, none | _⟩, _, rfl⟩⟩ <;>
    (rw [clearShCrTarget_eq_iff] at hClear ⊢; exact hClear)

private theorem init_bundles_of_supp
    {getBundles : Base → List ((Nat × Nat) × SpkBundleEntry)}
    (hSupp : MemSupportInit P getPrincipals noneResp preCheck sid bundle finish m hst)
    (hFinishB : ∀ uInfo aux ss kemCt out, out ∈ support (finish uInfo aux ss kemCt hst.base) →
      ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base) :
    ∀ x ∈ support (m.run hst), getBundles x.2.base = getBundles hst.base := fun x hx => by
  rcases hSupp x hx with ⟨rfl, _⟩ | ⟨uInfo, _, _, rfl | ⟨aux, ss, kemCt, out, hout, rfl⟩⟩
  · rfl
  · rfl
  · exact applyShCrFinish_bundles getBundles sid bundle.pqspkB ss kemCt hst out (hFinishB uInfo aux ss kemCt out hout)

private theorem init_validStep_of_supp
    {getBundles : Base → List ((Nat × Nat) × SpkBundleEntry)} {bIdx : Nat} {pk sk : Bytes}
    (hSupp : MemSupportInit P getPrincipals noneResp preCheck sid bundle finish m hst)
    (hFinishB : ∀ uInfo aux ss kemCt out, out ∈ support (finish uInfo aux ss kemCt hst.base) →
      ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base)
    (hV : ValidTargetRecv getBundles bIdx pk sk hst) :
    ∀ x ∈ support (m.run hst), ValidTargetRecv getBundles bIdx pk sk x.2 := fun x hx => by
  rcases hSupp x hx with ⟨rfl, _⟩ | ⟨uInfo, _, _, rfl | ⟨aux, ss, kemCt, ⟨resp, none | base'⟩, hout, rfl⟩⟩
  · exact hV
  · exact hV
  · exact hV
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, fun p hp => hV.2.2.2.1 p (hFinishB uInfo aux ss kemCt _ hout base' rfl ▸ hp), hV.2.2.2.2⟩

private theorem init_sendStep_of_supp
    (hSupp : MemSupportInit P getPrincipals noneResp preCheck sid bundle finish m hst) :
    ∀ x ∈ support (m.run hst), ShCrSendPost hst x := fun x hx => by
  rcases hSupp x hx with ⟨rfl, _⟩ | ⟨_, _, _, rfl | ⟨_, ss, kemCt, out, _, rfl⟩⟩
  · exact ⟨le_rfl, fun _ hi => Or.inl hi⟩
  · exact ⟨Nat.le_succ _, fun _ hi => Or.inl hi⟩
  · rcases applyShCrFinish_send sid bundle.pqspkB ss kemCt hst out with ⟨hcnt, hinit⟩
    exact ⟨by bound_solve, fun i hi => (hinit i hi).elim Or.inl fun h => Or.inr ⟨h.1, by bound_solve⟩⟩

private theorem init_pauseNone_of_supp {ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    {implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp)}
    {postKem : U → Bytes → Bytes → ProbComp (Resp × ShCrState S Base)}
    {sIdx : Nat} {cont : Resp → OracleComp (unifSpec + QSpec) Bool}
    (hSupp : MemSupportInit P getPrincipals noneResp preCheck sid bundle finish m hst)
    (hLe : hst.sendCount ≤ sIdx)
    (hNone : tryPauseCore P getPrincipals implTrue preCheck bundle postKem sIdx cont hst = none) :
    ∀ x ∈ support (m.run hst), x.2.sendCount ≤ sIdx := fun x hx => by
  rcases hSupp x hx with ⟨rfl, _⟩ | ⟨uInfo, hpre, hsig, hrest⟩
  · exact hLe
  · unfold tryPauseCore at hNone; rw [hpre, hsig] at hNone
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff,
      reduceCtorEq, imp_false, Bool.not_eq_true, beq_eq_false_iff_ne] at hNone
    rcases hrest with rfl | ⟨_, ss, kemCt, out, _, rfl⟩
    · dsimp only; bound_solve
    · have hcnt := (applyShCrFinish_send sid bundle.pqspkB ss kemCt hst out).1; bound_solve

private theorem init_pauseSome_of_core {ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    {getBundles : Base → List ((Nat × Nat) × SpkBundleEntry)}
    {implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp)}
    {postKem : U → Bytes → Bytes → ProbComp (Resp × ShCrState S Base)}
    {bIdx sIdx : Nat} {pk sk : Bytes}
    {cont : Resp → OracleComp (unifSpec + QSpec) Bool} {paused : PausedShCrKem S Base}
    (hFinishB : ∀ uInfo aux ss kemCt out, out ∈ support (finish uInfo aux ss kemCt hst.base) →
      ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base)
    (hV : ValidTargetRecv getBundles bIdx pk sk hst)
    (hDist : ∀ uInfo, preCheck hst.base = some uInfo → checkBundleSigs P (getPrincipals hst.base) bundle = true →
      hst.sendCount = sIdx → ∀ obs : Resp × ShCrState S Base → ProbComp Bool,
        𝒟[m.run hst >>= obs] =
        𝒟[sampleCoins32 >>= fun r =>
          match P.kemEncaps bundle.pqspkB r with
          | none => obs (noneResp, { hst with sendCount := sIdx + 1 })
          | some (ss, ct) => postKem uInfo ss ct >>= obs])
    (hPostSupp : ∀ uInfo ss ct y, y ∈ support (postKem uInfo ss ct) →
      ∃ aux out, out ∈ support (finish uInfo aux ss ct hst.base) ∧
        y = applyShCrFinish sid bundle.pqspkB ss ct hst out)
    (hSome : tryPauseCore P getPrincipals implTrue preCheck bundle postKem sIdx cont hst = some paused) :
    ShCrPauseSomeAt P getBundles implTrue m bIdx sIdx pk sk cont hst paused := by
  unfold tryPauseCore at hSome
  cases hpre : preCheck hst.base with
  | none => rw [hpre] at hSome; cases hSome
  | some uInfo =>
    rw [hpre] at hSome; dsimp only at hSome
    cases hsig : checkBundleSigs P (getPrincipals hst.base) bundle
    · rw [hsig] at hSome; simp at hSome
    · rw [hsig] at hSome; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
      cases hcnt : (hst.sendCount == sIdx)
      · rw [hcnt] at hSome; simp at hSome
      · rw [hcnt] at hSome; simp only [↓reduceIte, Option.some.injEq] at hSome; subst hSome
        have hsIdx : hst.sendCount = sIdx := beq_iff_eq.mp hcnt
        refine ⟨noneResp, postKem uInfo, fun _ _ => rfl, hDist uInfo hpre hsig hsIdx, fun ss ct y hy => ?_⟩
        rcases hPostSupp uInfo ss ct y hy with ⟨aux, ⟨resp, none | base'⟩, hout, rfl⟩
        · exact ⟨hV, by dsimp only [applyShCrFinish]; bound_solve, fun _ hi => Or.inl hi⟩
        · rcases applyShCrFinish_send sid bundle.pqspkB ss ct hst (resp, some base') with ⟨hSend, hInit⟩
          exact ⟨⟨hV.1, hV.2.1, hV.2.2.1, fun p hp => hV.2.2.2.1 p (hFinishB uInfo aux ss ct _ hout base' rfl ▸ hp),
            hV.2.2.2.2⟩, by bound_solve, fun i hi => (hInit i hi).elim Or.inl fun h => Or.inr ⟨h.1.trans hsIdx, h.2⟩⟩

end InitCore

/-! ### 2-randomness initiate (`KeyInd`) -/

section Init2

variable {S : Setup} {Base Resp U : Type} (P : Primitives)
  (getPrincipals : Base → List (Nat × PrincipalEntry)) (noneResp : Resp)
  (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
  (finishBase : U → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))

@[expose] def runShCrInitiate2 : StateT (ShCrState S Base) ProbComp Resp := fun hst => do
  let st := hst.base
  let some uInfo := preCheck st | return (noneResp, hst)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  if !checkBundleSigs P (getPrincipals st) bundle then return (noneResp, hst)
  match P.kemEncaps bundle.pqspkB kemCoins with
  | none => return (noneResp, { hst with sendCount := hst.sendCount + 1 })
  | some (ss, kemCt) =>
    applyShCrFinish sid bundle.pqspkB ss kemCt hst <$> finishBase uInfo ekASk ss kemCt st

theorem mem_support_runShCrInitiate2 (hst : ShCrState S Base) :
    MemSupportInit P getPrincipals noneResp preCheck sid bundle finishBase
      (runShCrInitiate2 P getPrincipals noneResp preCheck sid bundle finishBase) hst := fun x hx => by
  unfold runShCrInitiate2 StateT.run at hx; dsimp only at hx; revert hx
  cases preCheck hst.base
  · intro hx; left; simp only [support_pure, Set.mem_singleton_iff] at hx; exact ⟨hx, Or.inl rfl⟩
  · rename_i uInfo; dsimp only; simp only [MonadAttach.mem_support_bind]
    rintro ⟨ekASk, _, kemCoins, _, hx⟩; revert hx
    cases checkBundleSigs P (getPrincipals hst.base) bundle
    · simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff]
      intro hx; exact Or.inl ⟨hx, Or.inr trivial⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none =>
        simp only [support_pure, Set.mem_singleton_iff]; intro hx; exact Or.inr ⟨uInfo, rfl, trivial, Or.inl hx⟩
      | some kp =>
        rcases kp with ⟨ss, kemCt⟩; simp only [support_map, Set.mem_image]
        rintro ⟨out, hout, hx⟩; exact Or.inr ⟨uInfo, rfl, trivial, Or.inr ⟨ekASk, ss, kemCt, out, hout, hx.symm⟩⟩

theorem runShCrInitiate2_setShCrTarget (hst : ShCrState S Base) (bIdx : Nat) :
    ShCrSetTargetComm (runShCrInitiate2 P getPrincipals noneResp preCheck sid bundle finishBase)
      (runShCrInitiate2 P getPrincipals noneResp preCheck sid bundle finishBase) hst bIdx := fun pk sk => by
  unfold runShCrInitiate2 StateT.run; dsimp only [setShCrTarget]
  cases preCheck hst.base
  · simp [Prod.map]
  · simp only [map_bind]
    refine bind_congr fun _ => bind_congr fun kemCoins => ?_
    cases checkBundleSigs P (getPrincipals hst.base) bundle
    · simp [Prod.map]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp [Prod.map]
      | some kp =>
        rcases kp with ⟨ss, kemCt⟩; simp only [Functor.map_map]
        exact congrArg (· <$> _) (funext fun out => applyShCrFinish_setShCrTarget sid bundle.pqspkB ss kemCt hst bIdx pk sk out)

end Init2

@[expose] def postKem2 {S : Setup} {Base Resp U : Type}
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uInfo : U)
    (finishBase : U → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (hst : ShCrState S Base) (ss kemCt : Bytes) : ProbComp (Resp × ShCrState S Base) := do
  let ekASk ← sampleScalar32
  applyShCrFinish sid bundle.pqspkB ss kemCt hst <$> finishBase uInfo ekASk ss kemCt hst.base

@[expose] def tryPause2 {S : Setup} {Base Resp U ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives) (getPrincipals : Base → List (Nat × PrincipalEntry))
    (implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp))
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (targetSendIdx : Nat) (cont : Resp → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base) : Option (PausedShCrKem S Base) :=
  match preCheck hst.base with
  | none => none
  | some uInfo =>
    if !checkBundleSigs P (getPrincipals hst.base) bundle then none
    else if hst.sendCount == targetSendIdx then
      some {
        bundle := bundle
        resume := fun ss kemCt =>
          postKem2 sid bundle uInfo finishBase hst ss kemCt >>= fun y =>
            (simulateQ (liftUnifImpl implTrue) (cont y.1)).run y.2
      }
    else none

theorem runShCrInitiate2_preserves_bundles {S : Setup} {Base Resp U : Type} (P : Primitives)
    (getPrincipals : Base → List (Nat × PrincipalEntry))
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry)) (noneResp : Resp)
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (hst : ShCrState S Base)
    (hFinishB : ∀ uInfo ekASk ss kemCt out, out ∈ support (finishBase uInfo ekASk ss kemCt hst.base) →
      ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base) :
    ∀ x ∈ support ((runShCrInitiate2 P getPrincipals noneResp preCheck sid bundle finishBase).run hst),
      getBundles x.2.base = getBundles hst.base :=
  init_bundles_of_supp (mem_support_runShCrInitiate2 P _ _ _ _ _ _ hst) hFinishB

theorem runShCrInitiate2_pauseNone {S : Setup} {Base Resp U ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives) (getPrincipals : Base → List (Nat × PrincipalEntry))
    (implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp)) (noneResp : Resp)
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (sIdx : Nat) (cont : Resp → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base) (hLe : hst.sendCount ≤ sIdx)
    (hNone : tryPause2 P getPrincipals implTrue preCheck sid bundle finishBase sIdx cont hst = none) :
    ∀ x ∈ support ((runShCrInitiate2 P getPrincipals noneResp preCheck sid bundle finishBase).run hst),
      x.2.sendCount ≤ sIdx :=
  init_pauseNone_of_supp (postKem := fun uInfo => postKem2 sid bundle uInfo finishBase hst)
    (mem_support_runShCrInitiate2 P _ _ _ _ _ _ hst) hLe hNone

theorem runShCrInitiate2_pauseSome {S : Setup} {Base Resp U ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives) (getPrincipals : Base → List (Nat × PrincipalEntry))
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp)) (noneResp : Resp)
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (bIdx sIdx : Nat) (pk sk : Bytes) (cont : Resp → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base) (paused : PausedShCrKem S Base)
    (hFinishB : ∀ uInfo ekASk ss kemCt out, out ∈ support (finishBase uInfo ekASk ss kemCt hst.base) →
      ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base)
    (hV : ValidTargetRecv getBundles bIdx pk sk hst)
    (hSome : tryPause2 P getPrincipals implTrue preCheck sid bundle finishBase sIdx cont hst = some paused) :
    ShCrPauseSomeAt P getBundles implTrue
      (runShCrInitiate2 P getPrincipals noneResp preCheck sid bundle finishBase) bIdx sIdx pk sk cont hst paused :=
  init_pauseSome_of_core (finish := finishBase) (postKem := fun uInfo => postKem2 sid bundle uInfo finishBase hst)
    hFinishB hV
    (fun uInfo hpre hsig hsIdx obs => by
      unfold runShCrInitiate2 StateT.run postKem2; dsimp only; rw [hpre]; dsimp only
      simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap sampleScalar32 sampleCoins32]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
      cases P.kemEncaps bundle.pqspkB r with
      | none => simp only [pure_bind, hsIdx]; exact OracleComp.evalDist_bind_const _ _
      | some kp => rcases kp with ⟨ss, ct⟩; simp only [bind_map_left])
    (fun uInfo ss ct y hy => by
      unfold postKem2 at hy; simp only [MonadAttach.mem_support_bind, support_map, Set.mem_image] at hy
      rcases hy with ⟨ekASk, _, out, hout, rfl⟩; exact ⟨ekASk, out, hout, rfl⟩)
    hSome

/-! ### 4-randomness initiate (`Auth`) -/

section Init4

variable {S : Setup} {Base Resp U : Type} (P : Primitives)
  (getPrincipals : Base → List (Nat × PrincipalEntry))

section Init4Core

variable (noneResp : Resp) (preCheck : Base → Option U)
  (sid : SessionId S) (bundle : PreKeyBundleInput)
  (finishBase : U → Bytes → Bytes → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))

@[expose] def runShCrInitiate4 : StateT (ShCrState S Base) ProbComp Resp := fun hst => do
  let st := hst.base
  let some uInfo := preCheck st | return (noneResp, hst)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  if !checkBundleSigs P (getPrincipals st) bundle then return (noneResp, hst)
  match P.kemEncaps bundle.pqspkB kemCoins with
  | none => return (noneResp, { hst with sendCount := hst.sendCount + 1 })
  | some (ss, kemCt) =>
    applyShCrFinish sid bundle.pqspkB ss kemCt hst <$>
      finishBase uInfo ekASk ephASk spqrCoins ss kemCt st

theorem mem_support_runShCrInitiate4 (hst : ShCrState S Base) (x : Resp × ShCrState S Base)
    (hx : x ∈ support ((runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase).run hst)) :
    (x = (noneResp, hst) ∧ (preCheck hst.base = none ∨
      checkBundleSigs P (getPrincipals hst.base) bundle = false)) ∨
    (∃ uInfo, preCheck hst.base = some uInfo ∧
      checkBundleSigs P (getPrincipals hst.base) bundle = true ∧
      (x = (noneResp, { hst with sendCount := hst.sendCount + 1 }) ∨
       ∃ ekASk ephASk spqrCoins ss kemCt out,
         out ∈ support (finishBase uInfo ekASk ephASk spqrCoins ss kemCt hst.base) ∧
         x = applyShCrFinish sid bundle.pqspkB ss kemCt hst out)) := by
  unfold runShCrInitiate4 StateT.run at hx; dsimp only at hx; revert hx
  cases preCheck hst.base
  · intro hx; left; simp only [support_pure, Set.mem_singleton_iff] at hx; exact ⟨hx, Or.inl rfl⟩
  · rename_i uInfo; dsimp only; simp only [MonadAttach.mem_support_bind]
    rintro ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hx⟩; revert hx
    cases checkBundleSigs P (getPrincipals hst.base) bundle
    · simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff]
      intro hx; exact Or.inl ⟨hx, Or.inr trivial⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none =>
        simp only [support_pure, Set.mem_singleton_iff]; intro hx; exact Or.inr ⟨uInfo, rfl, trivial, Or.inl hx⟩
      | some kp =>
        rcases kp with ⟨ss, kemCt⟩; simp only [support_map, Set.mem_image]
        rintro ⟨out, hout, hx⟩
        exact Or.inr ⟨uInfo, rfl, trivial, Or.inr ⟨ekASk, ephASk, spqrCoins, ss, kemCt, out, hout, hx.symm⟩⟩

private theorem mem_support_runShCrInitiate4_aux (hst : ShCrState S Base) :
    MemSupportInit P getPrincipals noneResp preCheck sid bundle
      (fun u (a : Bytes × Bytes × Bytes) => finishBase u a.1 a.2.1 a.2.2)
      (runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase) hst := fun x hx => by
  rcases mem_support_runShCrInitiate4 P _ _ _ _ _ _ hst x hx with
    h | ⟨u, hpre, hsig, h | ⟨a, b, c, ss, ct, out, hout, hEq⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, hpre, hsig, Or.inl h⟩
  · exact Or.inr ⟨u, hpre, hsig, Or.inr ⟨(a, b, c), ss, ct, out, hout, hEq⟩⟩

theorem runShCrInitiate4_setShCrTarget (hst : ShCrState S Base) (bIdx : Nat) :
    ShCrSetTargetComm (runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase)
      (runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase) hst bIdx := fun pk sk => by
  unfold runShCrInitiate4 StateT.run; dsimp only [setShCrTarget]
  cases preCheck hst.base
  · simp [Prod.map]
  · simp only [map_bind]
    refine bind_congr fun _ => bind_congr fun kemCoins => bind_congr fun _ => bind_congr fun _ => ?_
    cases checkBundleSigs P (getPrincipals hst.base) bundle
    · simp [Prod.map]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp [Prod.map]
      | some kp =>
        rcases kp with ⟨ss, kemCt⟩; simp only [Functor.map_map]
        exact congrArg (· <$> _) (funext fun out => applyShCrFinish_setShCrTarget sid bundle.pqspkB ss kemCt hst bIdx pk sk out)

theorem runShCrInitiate4_clearFalse (hst : ShCrState S Base) (hClear : clearShCrTarget hst = hst) :
    ∀ x ∈ support ((runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase).run hst),
      clearShCrTarget x.2 = x.2 :=
  init_clearFalse_of_supp (mem_support_runShCrInitiate4_aux P _ _ _ _ _ _ hst) hClear

theorem runShCrInitiate4_sendStep (hst : ShCrState S Base) :
    ∀ x ∈ support ((runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase).run hst),
      ShCrSendPost hst x :=
  init_sendStep_of_supp (mem_support_runShCrInitiate4_aux P _ _ _ _ _ _ hst)

end Init4Core

theorem runShCrInitiate4_validStep
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry)) (noneResp : Resp)
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (bIdx : Nat) (pk sk : Bytes) (hst : ShCrState S Base)
    (hFinishB : ∀ uInfo ekASk ephASk spqrCoins ss kemCt out,
      out ∈ support (finishBase uInfo ekASk ephASk spqrCoins ss kemCt hst.base) →
      ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base)
    (hV : ValidTargetRecv getBundles bIdx pk sk hst) :
    ∀ x ∈ support ((runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase).run hst),
      ValidTargetRecv getBundles bIdx pk sk x.2 :=
  init_validStep_of_supp (mem_support_runShCrInitiate4_aux P _ _ _ _ _ _ hst)
    (fun uInfo a => hFinishB uInfo a.1 a.2.1 a.2.2) hV

theorem runShCrInitiate4_afterGen
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry)) (noneResp : Resp)
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (bIdx : Nat) (hst : ShCrState S Base)
    (hFinishB : ∀ uInfo ekASk ephASk spqrCoins ss kemCt out,
      out ∈ support (finishBase uInfo ekASk ephASk spqrCoins ss kemCt hst.base) →
      ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base)
    (hGen : hasGeneratedTargetBundle S bIdx (getBundles hst.base)) :
    ShCrAfterGenStep getBundles
      (runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase)
      (runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase) bIdx hst :=
  ⟨runShCrInitiate4_setShCrTarget P _ _ _ _ _ _ hst bIdx,
   fun x hx => init_bundles_of_supp (mem_support_runShCrInitiate4_aux P _ _ _ _ _ _ hst)
     (fun uInfo a => hFinishB uInfo a.1 a.2.1 a.2.2) x hx ▸ hGen⟩

end Init4

@[expose] def postKem4 {S : Setup} {Base Resp U : Type}
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uInfo : U)
    (finishBase : U → Bytes → Bytes → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (hst : ShCrState S Base) (ss kemCt : Bytes) : ProbComp (Resp × ShCrState S Base) := do
  let ekASk ← sampleScalar32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  applyShCrFinish sid bundle.pqspkB ss kemCt hst <$>
    finishBase uInfo ekASk ephASk spqrCoins ss kemCt hst.base

@[expose] def tryPause4 {S : Setup} {Base Resp U ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives) (getPrincipals : Base → List (Nat × PrincipalEntry))
    (implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp))
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (targetSendIdx : Nat) (cont : Resp → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base) : Option (PausedShCrKem S Base) :=
  match preCheck hst.base with
  | none => none
  | some uInfo =>
    if !checkBundleSigs P (getPrincipals hst.base) bundle then none
    else if hst.sendCount == targetSendIdx then
      some {
        bundle := bundle
        resume := fun ss kemCt =>
          postKem4 sid bundle uInfo finishBase hst ss kemCt >>= fun y =>
            (simulateQ (liftUnifImpl implTrue) (cont y.1)).run y.2
      }
    else none

theorem runShCrInitiate4_pauseNone {S : Setup} {Base Resp U ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives) (getPrincipals : Base → List (Nat × PrincipalEntry))
    (implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp)) (noneResp : Resp)
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (sIdx : Nat) (cont : Resp → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base) (hLe : hst.sendCount ≤ sIdx)
    (hNone : tryPause4 P getPrincipals implTrue preCheck sid bundle finishBase sIdx cont hst = none) :
    ∀ x ∈ support ((runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase).run hst),
      x.2.sendCount ≤ sIdx :=
  init_pauseNone_of_supp (postKem := fun uInfo => postKem4 sid bundle uInfo finishBase hst)
    (mem_support_runShCrInitiate4_aux P _ _ _ _ _ _ hst) hLe hNone

theorem runShCrInitiate4_pauseSome {S : Setup} {Base Resp U ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives) (getPrincipals : Base → List (Nat × PrincipalEntry))
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp)) (noneResp : Resp)
    (preCheck : Base → Option U) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finishBase : U → Bytes → Bytes → Bytes → Bytes → Bytes → Base → ProbComp (Resp × Option Base))
    (bIdx sIdx : Nat) (pk sk : Bytes) (cont : Resp → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base) (paused : PausedShCrKem S Base)
    (hFinishB : ∀ uInfo ekASk ephASk spqrCoins ss kemCt out,
      out ∈ support (finishBase uInfo ekASk ephASk spqrCoins ss kemCt hst.base) →
      ∀ base', out.2 = some base' → getBundles base' = getBundles hst.base)
    (hV : ValidTargetRecv getBundles bIdx pk sk hst)
    (hSome : tryPause4 P getPrincipals implTrue preCheck sid bundle finishBase sIdx cont hst = some paused) :
    ShCrPauseSomeAt P getBundles implTrue
      (runShCrInitiate4 P getPrincipals noneResp preCheck sid bundle finishBase) bIdx sIdx pk sk cont hst paused :=
  init_pauseSome_of_core (finish := fun u (a : Bytes × Bytes × Bytes) => finishBase u a.1 a.2.1 a.2.2)
    (postKem := fun uInfo => postKem4 sid bundle uInfo finishBase hst)
    (fun uInfo a => hFinishB uInfo a.1 a.2.1 a.2.2) hV
    (fun uInfo hpre hsig hsIdx obs => by
      unfold runShCrInitiate4 StateT.run postKem4; dsimp only; rw [hpre]; dsimp only
      simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap sampleScalar32 sampleCoins32]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
      cases P.kemEncaps bundle.pqspkB r with
      | none =>
        simp only [pure_bind, hsIdx]
        rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]
      | some kp => rcases kp with ⟨ss, ct⟩; simp only [bind_map_left])
    (fun uInfo ss ct y hy => by
      unfold postKem4 at hy; simp only [MonadAttach.mem_support_bind, support_map, Set.mem_image] at hy
      rcases hy with ⟨ekASk, _, ephASk, _, spqrCoins, _, out, hout, rfl⟩
      exact ⟨(ekASk, ephASk, spqrCoins), out, hout, rfl⟩)
    hSome

theorem liftShCrBase_afterGen {S : Setup} {Base α : Type}
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (m : StateT Base ProbComp α) (bIdx : Nat) (hst : ShCrState S Base)
    (hm : ∀ y ∈ support (m.run hst.base), getBundles y.2 = getBundles hst.base)
    (hGen : hasGeneratedTargetBundle S bIdx (getBundles hst.base)) :
    ShCrAfterGenStep getBundles (liftShCrBase m) (liftShCrBase m) bIdx hst :=
  ⟨liftShCrBase_setShCrTarget m hst bIdx,
   fun x hx => liftShCrBase_preserves_bundles getBundles m hst hm x hx ▸ hGen⟩

theorem runShCrGenSPKGeneric_sendStep' {S : Setup} {Base Resp : Type} (P : Primitives)
    (getPrincipals : Base → List (Nat × PrincipalEntry))
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (setBundles : Base → List ((Nat × Nat) × SpkBundleEntry) → Base)
    (noneResp : Resp) (bundleResp : PreKeyBundleInput → Resp)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hst : ShCrState S Base) :
    ∀ x ∈ support ((runShCrGenSPKGeneric true P getPrincipals getBundles setBundles noneResp bundleResp u j).run hst),
      ShCrSendPost hst x := fun x hx => by
  rcases runShCrGenSPKGeneric_sendStep P getPrincipals getBundles setBundles noneResp bundleResp u j hst x hx with ⟨h1, h2⟩
  exact ⟨by bound_solve, fun _ hi => Or.inl (h2 ▸ hi)⟩

theorem runShCrGenSPKGeneric_pauseNone {S : Setup} {Base Resp : Type} (P : Primitives)
    (getPrincipals : Base → List (Nat × PrincipalEntry))
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (setBundles : Base → List ((Nat × Nat) × SpkBundleEntry) → Base)
    (noneResp : Resp) (bundleResp : PreKeyBundleInput → Resp)
    (u : Fin S.N_id) (j : Fin S.N_recv) (sIdx : Nat) (hst : ShCrState S Base) (hLe : hst.sendCount ≤ sIdx) :
    ∀ x ∈ support ((runShCrGenSPKGeneric true P getPrincipals getBundles setBundles noneResp bundleResp u j).run hst),
      x.2.sendCount ≤ sIdx := fun x hx => by
  have h1 := (runShCrGenSPKGeneric_sendStep P getPrincipals getBundles setBundles noneResp bundleResp u j hst x hx).1
  bound_solve

/-! ### `PreservesAt` for `spkBundles` on Base Queries -/

macro "prove_preserves_at_rokem" : tactic =>
  `(tactic| repeat (first
    | with_reducible apply PreservesAt.pure
    | (rw [pure_bind])
    | with_reducible apply PreservesAt.get_bind
    | (with_reducible apply PreservesAt.liftM_bind; intro _)
    | ((with_reducible apply PreservesAt.recordKeyIndResp_pure); intro _; rfl)
    | (with_reducible apply PreservesAt.set_bind; rfl)
    | (with_reducible apply PreservesAt.set_eq; rfl)
    | (split; try dsimp only)))

theorem map_base_liftShCrBase {S : Setup} {Base α : Type}
    (m : StateT Base ProbComp α) (hst : ShCrState S Base) :
    (Prod.map id ShCrState.base <$> (liftShCrBase m).run hst) = m.run hst.base := by
  simp [liftShCrBase, StateT.run, Prod.map]

/-! ### `KeyInd` Instantiation -/

abbrev liftKeyIndShCrBase {S : Setup} {α : Type}
    (m : StateT (KeyIndState S) ProbComp α) : StateT (KeyIndShCrState S) ProbComp α :=
  liftShCrBase m

@[expose] def preCheckKeyInd (S : Setup) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) : Option PrincipalEntry :=
  if st.sessions.any (fun e => e.sid == sid) then none
  else match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => none
    | some (_, uEntry) =>
      if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then none
      else some uEntry

@[expose] def finishKeyIndBase (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt : Bytes) (st : KeyIndState S) : ProbComp (KeyIndResponse × Option (KeyIndState S)) := do
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKeyReal, roCache') ← evalHkdfOrRo true P st.roCache secrets
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) := checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
    ekASk := ekASk, fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal,
    hdr := hdr, tested := false }
  let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
    | some k => pure k
    | none   => sampleDRKey96
  let base' : KeyIndState S :=
    { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions, roCache := roCache' }
  let resp : KeyIndResponse := match findHonestPrincipal P st.principals bundle.ikB with
    | some _ => .hdrResp hdr
    | none   => .initUnfreshResp drKeyReal hdr
  return (resp, some base')

abbrev runKeyIndShCrInitiate (_checkG2 : Bool) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) :
    StateT (KeyIndShCrState S) ProbComp KeyIndResponse :=
  runShCrInitiate2 P KeyIndState.principals KeyIndResponse.noneResp
    (preCheckKeyInd S P sid u bundle) sid bundle (finishKeyIndBase S P sid bundle)

abbrev runKeyIndShCrGenSPK (embedTarget : Bool) (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) : StateT (KeyIndShCrState S) ProbComp KeyIndResponse :=
  runShCrGenSPKGeneric embedTarget P KeyIndState.principals KeyIndState.spkBundles
    (fun st bs => { st with spkBundles := bs }) KeyIndResponse.noneResp KeyIndResponse.bundleResp u j

@[expose] def pqxdhKeyIndShCrImpl (checkG2 : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndShCrState S) ProbComp)
  | .genSPK u j => runKeyIndShCrGenSPK checkG2 S P u j
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then pure .noneResp else runKeyIndShCrInitiate checkG2 S P (.sendOPK u i) u bundle
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then pure .noneResp else runKeyIndShCrInitiate checkG2 S P (.sendNoOPK u i) u bundle
  | .acceptOPK k j o hdr =>
    runShCrAcceptGeneric P KeyIndState.spkBundles isNoneKeyIndResp (pqxdhKeyIndImpl true S P (.acceptOPK k j o hdr)) k j hdr
  | .acceptNoOPK k j l hdr =>
    runShCrAcceptGeneric P KeyIndState.spkBundles isNoneKeyIndResp (pqxdhKeyIndImpl true S P (.acceptNoOPK k j l hdr)) k j hdr
  | q_other => liftKeyIndShCrBase (pqxdhKeyIndImpl true S P q_other)

@[expose] def pqxdhKeyIndShCrCachedImpl (checkG2 : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndShCrState S) ProbComp)
  | .genSPK u j => runKeyIndShCrGenSPK checkG2 S P u j
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then pure .noneResp else runKeyIndShCrInitiate checkG2 S P (.sendOPK u i) u bundle
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then pure .noneResp else runKeyIndShCrInitiate checkG2 S P (.sendNoOPK u i) u bundle
  | .acceptOPK k j o hdr =>
    runShCrAcceptGeneric P KeyIndState.spkBundles isNoneKeyIndResp (pqxdhKeyIndCachedImpl true S P (.acceptOPK k j o hdr)) k j hdr
  | .acceptNoOPK k j l hdr =>
    runShCrAcceptGeneric P KeyIndState.spkBundles isNoneKeyIndResp (pqxdhKeyIndCachedImpl true S P (.acceptNoOPK k j l hdr)) k j hdr
  | q_other => liftKeyIndShCrBase (pqxdhKeyIndCachedImpl true S P q_other)

section KeyInd

variable (S : Setup) (P : Primitives)

theorem finishKeyIndBase_spkBundles (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt : Bytes) (st : KeyIndState S) (out : KeyIndResponse × Option (KeyIndState S))
    (hout : out ∈ support (finishKeyIndBase S P sid bundle uEntry ekASk ss kemCt st)) :
    ∀ base', out.2 = some base' → base'.spkBundles = st.spkBundles := by
  intro base' hbase
  unfold finishKeyIndBase at hout; dsimp only at hout
  simp only [MonadAttach.mem_support_bind] at hout
  rcases hout with ⟨⟨_, _⟩, _, hout⟩; dsimp only at hout
  split at hout <;> supp_norm

@[expose] def cacheShCrAdvKeys (hst : KeyIndShCrState S) : KeyIndShCrState S :=
  { hst with base := cacheKeyIndAdvKeys S P hst.base }

theorem CommutesRel.liftKeyIndShCrBase_cache (hst : KeyIndShCrState S)
    (m1 m2 : StateT (KeyIndState S) ProbComp KeyIndResponse)
    (hm : CommutesRel (cacheKeyIndAdvKeys S P) hst.base m1 m2) :
    CommutesRel (cacheShCrAdvKeys S P) hst (liftKeyIndShCrBase m1) (liftKeyIndShCrBase m2) := by
  unfold CommutesRel at hm ⊢
  unfold liftKeyIndShCrBase liftShCrBase StateT.run; dsimp only [cacheShCrAdvKeys]
  rw [hm, bind_map_left, map_bind]
  exact bind_congr fun _ => by simp [Prod.map, cacheShCrAdvKeys]

private theorem runKeyIndShCrInitiate_false_commutes_cache (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (hst : KeyIndShCrState S) :
    CommutesRel (cacheShCrAdvKeys S P) hst
      (runKeyIndShCrInitiate false S P sid u bundle) (runKeyIndShCrInitiate false S P sid u bundle) := by
  have hPre : preCheckKeyInd S P sid u bundle (cacheKeyIndAdvKeys S P hst.base) =
      preCheckKeyInd S P sid u bundle hst.base := by
    unfold preCheckKeyInd cacheKeyIndAdvKeys; dsimp only
    cases hst.base.sessions.any (fun e => e.sid == sid)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rfl
      | some p => rcases p with ⟨_, _⟩; dsimp only; rw [koskBundleOk_map_cache]
    · rfl
  unfold CommutesRel runKeyIndShCrInitiate runShCrInitiate2 StateT.run; dsimp only [cacheShCrAdvKeys]
  rw [hPre]
  cases preCheckKeyInd S P sid u bundle hst.base with
  | none => simp [Prod.map, cacheShCrAdvKeys]
  | some _ =>
    dsimp only; simp only [map_bind]
    refine bind_congr fun _ => bind_congr fun kemCoins => ?_
    change (if !checkBundleSigs P hst.base.principals bundle then _ else _) =
      Prod.map id (cacheShCrAdvKeys S P) <$> (if !checkBundleSigs P hst.base.principals bundle then _ else _)
    split_ifs
    · simp [Prod.map, cacheShCrAdvKeys]
    · cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp [Prod.map, cacheShCrAdvKeys]
      | some sc =>
        rcases sc with ⟨_, _⟩; unfold finishKeyIndBase
        dsimp only [cacheKeyIndAdvKeys]; simp only [map_bind, Functor.map_map]
        refine bind_congr fun ⟨_, _⟩ => ?_
        cases keyIndPartnerRandKey? P hst.base.respSessions _ with
        | some _ =>
          dsimp only; simp only [pure_bind, map_pure]
          cases findHonestPrincipal P hst.base.principals bundle.ikB <;>
            simp [applyShCrFinish, Prod.map, cacheShCrAdvKeys, cacheKeyIndAdvKeys]
        | none =>
          dsimp only; simp only [map_bind]
          exact bind_congr fun _ => by
            cases findHonestPrincipal P hst.base.principals bundle.ikB <;>
              simp [applyShCrFinish, Prod.map, cacheShCrAdvKeys, cacheKeyIndAdvKeys]

private theorem runKeyIndShCrAccept_commutes_cache (k : Fin S.N_id) (j : Fin S.N_recv)
    (hdr : HandshakeHdr) (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    CommutesRel (cacheShCrAdvKeys S P) hst
      (runShCrAcceptGeneric P KeyIndState.spkBundles isNoneKeyIndResp (pqxdhKeyIndCachedImpl true S P q) k j hdr)
      (runShCrAcceptGeneric P KeyIndState.spkBundles isNoneKeyIndResp (pqxdhKeyIndImpl true S P q) k j hdr) := by
  have hBase := CommutesRel.liftKeyIndShCrBase_cache S P hst _ _ (pqxdhKeyIndCachedImpl_commutes_cache true S P q hst.base)
  unfold CommutesRel at hBase ⊢
  unfold runShCrAcceptGeneric
  simp only [StateT.run_bind, hBase, bind_map_left, map_bind]
  refine bind_congr fun ⟨_, hst'⟩ => ?_
  dsimp only [Prod.map, id]
  unfold recordAcceptKemGeneric StateT.run; dsimp only [cacheShCrAdvKeys, cacheKeyIndAdvKeys]
  split_ifs
  · simp [Prod.map, cacheShCrAdvKeys, cacheKeyIndAdvKeys]
  · cases hst'.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp [Prod.map, cacheShCrAdvKeys, cacheKeyIndAdvKeys]
    | some bp =>
      rcases bp with ⟨_, bEntry⟩; dsimp only
      cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> simp [Prod.map, cacheShCrAdvKeys, cacheKeyIndAdvKeys]

theorem pqxdhKeyIndShCrCachedImpl_false_commutes_cache (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    CommutesRel (cacheShCrAdvKeys S P) hst
      (pqxdhKeyIndShCrCachedImpl false S P q) (pqxdhKeyIndShCrImpl false S P q) := by
  cases q with
  | genSPK u j =>
    exact CommutesRel.liftKeyIndShCrBase_cache S P hst (pqxdhKeyIndCachedImpl true S P (.genSPK u j))
      (pqxdhKeyIndImpl true S P (.genSPK u j)) (pqxdhKeyIndCachedImpl_commutes_cache true S P (.genSPK u j) hst.base)
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl, pqxdhKeyIndShCrImpl]; split_ifs
    · exact CommutesRel.pure (cacheShCrAdvKeys S P) hst KeyIndResponse.noneResp
    · exact runKeyIndShCrInitiate_false_commutes_cache S P (.sendOPK u i) u bundle hst
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl, pqxdhKeyIndShCrImpl]; split_ifs
    · exact CommutesRel.pure (cacheShCrAdvKeys S P) hst KeyIndResponse.noneResp
    · exact runKeyIndShCrInitiate_false_commutes_cache S P (.sendNoOPK u i) u bundle hst
  | acceptOPK k j o hdr => exact runKeyIndShCrAccept_commutes_cache S P k j hdr (.acceptOPK k j o hdr) hst
  | acceptNoOPK k j l hdr => exact runKeyIndShCrAccept_commutes_cache S P k j hdr (.acceptNoOPK k j l hdr) hst
  | _ => exact CommutesRel.liftKeyIndShCrBase_cache S P hst _ _ (pqxdhKeyIndCachedImpl_commutes_cache true S P _ hst.base)

@[expose] def tryPauseKeyIndQuery (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) : Option (PausedShCrKem S (KeyIndState S)) :=
  match gq, cont with
  | .initiateOPK u i bundle, cont =>
    if bundle.opkB?.isNone then none
    else tryPause2 P KeyIndState.principals (pqxdhKeyIndShCrCachedImpl true S P)
      (preCheckKeyInd S P (.sendOPK u i) u bundle) (.sendOPK u i) bundle
      (finishKeyIndBase S P (.sendOPK u i) bundle) sIdx cont hst
  | .initiateNoOPK u i bundle, cont =>
    if bundle.opkB?.isSome then none
    else tryPause2 P KeyIndState.principals (pqxdhKeyIndShCrCachedImpl true S P)
      (preCheckKeyInd S P (.sendNoOPK u i) u bundle) (.sendNoOPK u i) bundle
      (finishKeyIndBase S P (.sendNoOPK u i) bundle) sIdx cont hst
  | _, _ => none

@[expose] def runKeyIndShCrSim (A : KeyIndAdversary S) : ProbComp (Bool × Bool × KeyIndShCrState S) := do
  let secb ← $ᵗ Bool
  let (b', finalHst) ← (simulateQ (liftUnifImpl (pqxdhKeyIndShCrImpl false S P)) A.run).run
    { base := KeyIndState.empty S secb }
  return (secb, b', finalHst)

theorem pqxdhKeyIndCachedImpl_preserves_spkBundles (q : KeyIndQuery S) (st : KeyIndState S)
    (hNotGen : ∀ u j, q ≠ .genSPK u j) (hNotRev : ∀ u j, q ≠ .revealSpkSk u j) :
    ∀ y ∈ support ((pqxdhKeyIndCachedImpl true S P q).run st), y.2.spkBundles = st.spkBundles := by
  change PreservesAt KeyIndState.spkBundles st (pqxdhKeyIndCachedImpl true S P q)
  cases q with
  | genSPK u j => exact False.elim (hNotGen u j rfl)
  | revealSpkSk u j => exact False.elim (hNotRev u j rfl)
  | _ =>
    unfold pqxdhKeyIndCachedImpl; try unfold pqxdhKeyIndImpl
    try unfold runKeyIndInitiate; dsimp only; prove_preserves_at_rokem

private theorem keyInd_init_supp (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hst : KeyIndShCrState S) :
    MemSupportInit P KeyIndState.principals KeyIndResponse.noneResp (preCheckKeyInd S P sid u bundle) sid bundle
      (finishKeyIndBase S P sid bundle) (runKeyIndShCrInitiate false S P sid u bundle) hst :=
  mem_support_runShCrInitiate2 P KeyIndState.principals KeyIndResponse.noneResp
    (preCheckKeyInd S P sid u bundle) sid bundle (finishKeyIndBase S P sid bundle) hst

private theorem keyInd_revealSpkSk_supp (u : Fin S.N_id) (j : Fin S.N_recv) (hst : KeyIndShCrState S)
    {x : KeyIndResponse × KeyIndShCrState S}
    (hx : x ∈ support ((pqxdhKeyIndShCrCachedImpl true S P (.revealSpkSk u j)).run hst)) :
    x.2 = hst ∨
    x.2 = { hst with base := { hst.base with spkBundles := hst.base.spkBundles.map (fun (idx, b) =>
      if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) } } := by
  unfold pqxdhKeyIndShCrCachedImpl liftKeyIndShCrBase liftShCrBase StateT.run at hx; supp_norm
  rename_i y1 y2 hy
  unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl at hy; dsimp only at hy
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy; revert hy
  cases hst.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
  | none => intro hy; supp_solve
  | some bp => rcases bp with ⟨_, _⟩; intro hy; dsimp only at hy; supp_norm; exact Or.inr trivial

theorem pqxdhKeyIndShCrCachedImpl_clearFalse (q : KeyIndQuery S) (hst : KeyIndShCrState S)
    (hClear : clearShCrTarget hst = hst) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl false S P q).run hst), clearShCrTarget x.2 = x.2 := by
  cases q with
  | genSPK u j => exact runShCrGenSPKGeneric_clearFalse P _ _ _ _ _ u j hst hClear
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · intro x hx; supp_solve
    · exact init_clearFalse_of_supp (keyInd_init_supp S P (.sendOPK u i) u bundle hst) hClear
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · intro x hx; supp_solve
    · exact init_clearFalse_of_supp (keyInd_init_supp S P (.sendNoOPK u i) u bundle hst) hClear
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    exact runShCrAcceptGeneric_clearFalse P _ _ _ k j hdr hst hClear
  | _ => exact liftShCrBase_clearFalse _ hst hClear

theorem pqxdhKeyIndShCrCachedImpl_afterGen (bIdx : Nat) (q : KeyIndQuery S) (hst : KeyIndShCrState S)
    (hClear : clearShCrTarget hst = hst) (hGen : hasGeneratedTargetBundle S bIdx hst.base.spkBundles) :
    ShCrAfterGenStep KeyIndState.spkBundles
      (pqxdhKeyIndShCrCachedImpl true S P q) (pqxdhKeyIndShCrCachedImpl false S P q) bIdx hst := by
  have hInit : ∀ sid u bundle, ShCrAfterGenStep KeyIndState.spkBundles
      (runKeyIndShCrInitiate true S P sid u bundle) (runKeyIndShCrInitiate false S P sid u bundle) bIdx hst :=
    fun sid u bundle =>
      ⟨runShCrInitiate2_setShCrTarget P _ _ _ _ _ _ hst bIdx,
       fun x hx => init_bundles_of_supp (keyInd_init_supp S P sid u bundle hst)
        (fun uInfo ekASk ss kemCt out hout => finishKeyIndBase_spkBundles S P sid bundle uInfo ekASk ss kemCt hst.base out hout) x hx ▸ hGen⟩
  cases q with
  | genSPK u j => exact runShCrGenSPKGeneric_afterGen P _ _ _ (fun _ _ => rfl) _ _ u j bIdx hst hClear hGen
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · exact ⟨fun _ _ => by simp [StateT.run_pure, Prod.map], fun x hx => by supp_solve⟩
    · exact hInit (.sendOPK u i) u bundle
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · exact ⟨fun _ _ => by simp [StateT.run_pure, Prod.map], fun x hx => by supp_solve⟩
    · exact hInit (.sendNoOPK u i) u bundle
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    exact runShCrAcceptGeneric_afterGen P _ _ _ k j hdr bIdx hst
      (pqxdhKeyIndCachedImpl_preserves_spkBundles S P _ hst.base (by simp) (by simp)) hGen
  | revealSpkSk u j =>
    refine ⟨liftShCrBase_setShCrTarget _ hst bIdx, fun x hx => ?_⟩
    rcases keyInd_revealSpkSk_supp S P u j hst hx with heq | heq
    · rw [heq]; exact hGen
    · rw [heq]; rcases hGen with ⟨u₀, j₀, hidx₀, hany₀⟩
      refine ⟨u₀, j₀, hidx₀, ?_⟩
      rw [List.any_map, List.any_congr rfl]
      · exact hany₀
      · intro ⟨_, _⟩; dsimp only [Function.comp_def]; split_ifs <;> rfl
  | _ =>
    exact liftShCrBase_afterGen _ _ bIdx hst
      (pqxdhKeyIndCachedImpl_preserves_spkBundles S P _ hst.base (by simp) (by simp)) hGen

theorem pqxdhKeyIndShCrCachedImpl_beforeGen (bIdx : Nat) (q : KeyIndQuery S) (hst : KeyIndShCrState S)
    (hClear : clearShCrTarget hst = hst) (hNotGen : ¬ hasGeneratedTargetBundle S bIdx hst.base.spkBundles) :
    ShCrBeforeGenStep P KeyIndState.spkBundles
      (pqxdhKeyIndShCrCachedImpl true S P q) (pqxdhKeyIndShCrCachedImpl false S P q) bIdx hst := by
  cases q with
  | genSPK u j => exact runShCrGenSPKGeneric_beforeGen P _ _ _ (fun _ _ => rfl) _ _ u j bIdx hst hClear hNotGen
  | initiateOPK u i bundle =>
    left; intro pk sk; dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · simp [StateT.run_pure, Prod.map]
    · exact runShCrInitiate2_setShCrTarget P _ _ _ _ _ _ hst bIdx pk sk
  | initiateNoOPK u i bundle =>
    left; intro pk sk; dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · simp [StateT.run_pure, Prod.map]
    · exact runShCrInitiate2_setShCrTarget P _ _ _ _ _ _ hst bIdx pk sk
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    left; exact runShCrAcceptGeneric_setShCrTarget P _ _ _ k j hdr hst bIdx
  | _ => left; exact liftShCrBase_setShCrTarget _ hst bIdx

theorem pqxdhKeyIndShCrCachedImpl_validStep (bIdx : Nat) (pk sk : Bytes)
    (q : KeyIndQuery S) (hst : KeyIndShCrState S) (hV : ValidTargetRecv KeyIndState.spkBundles bIdx pk sk hst) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl true S P q).run hst),
      ValidTargetRecv KeyIndState.spkBundles bIdx pk sk x.2 := by
  have hInit : ∀ sid u bundle, ∀ x ∈ support ((runKeyIndShCrInitiate true S P sid u bundle).run hst),
      ValidTargetRecv KeyIndState.spkBundles bIdx pk sk x.2 := fun sid u bundle =>
    init_validStep_of_supp (keyInd_init_supp S P sid u bundle hst)
      (fun uInfo ekASk ss kemCt out hout => finishKeyIndBase_spkBundles S P sid bundle uInfo ekASk ss kemCt hst.base out hout) hV
  cases q with
  | genSPK u j => exact runShCrGenSPKGeneric_validStep P _ _ _ (fun _ _ => rfl) _ _ u j bIdx pk sk hst hV
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · intro x hx; supp_solve
    · exact hInit (.sendOPK u i) u bundle
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · intro x hx; supp_solve
    · exact hInit (.sendNoOPK u i) u bundle
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    exact runShCrAcceptGeneric_validStep P _ _ _ k j hdr bIdx pk sk hst
      (pqxdhKeyIndCachedImpl_preserves_spkBundles S P _ hst.base (by simp) (by simp)) hV
  | revealSpkSk u j =>
    intro x hx
    rcases keyInd_revealSpkSk_supp S P u j hst hx with heq | heq
    · rw [heq]; exact hV
    · rw [heq]; refine ⟨hV.1, hV.2.1, hV.2.2.1, fun p hp hidx => ?_, hV.2.2.2.2⟩
      rcases List.mem_map.mp hp with ⟨⟨idx, b⟩, hmem, hp_eq⟩
      dsimp only at hp_eq; split_ifs at hp_eq <;> (subst hp_eq; exact hV.2.2.2.1 (idx, b) hmem hidx)
  | _ =>
    exact liftShCrBase_validStep _ _ bIdx pk sk hst
      (pqxdhKeyIndCachedImpl_preserves_spkBundles S P _ hst.base (by simp) (by simp)) hV

theorem pqxdhKeyIndShCrCachedImpl_sendStep (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl true S P q).run hst), ShCrSendPost hst x := by
  cases q with
  | genSPK u j => exact runShCrGenSPKGeneric_sendStep' P _ _ _ _ _ u j hst
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · intro x hx; supp_norm; exact ⟨le_rfl, fun _ hi => Or.inl hi⟩
    · exact init_sendStep_of_supp (keyInd_init_supp S P (.sendOPK u i) u bundle hst)
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrCachedImpl]; split_ifs
    · intro x hx; supp_norm; exact ⟨le_rfl, fun _ hi => Or.inl hi⟩
    · exact init_sendStep_of_supp (keyInd_init_supp S P (.sendNoOPK u i) u bundle hst)
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr => exact runShCrAcceptGeneric_sendStep' P _ _ _ k j hdr hst
  | _ => exact liftShCrBase_sendStep _ hst

theorem pqxdhKeyIndShCrCachedImpl_pauseNone (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (hLe : hst.sendCount ≤ sIdx)
    (hNone : tryPauseKeyIndQuery S P sIdx gq cont hst = none) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl true S P gq).run hst), x.2.sendCount ≤ sIdx := by
  cases gq with
  | genSPK u j => exact runShCrGenSPKGeneric_pauseNone P _ _ _ _ _ u j sIdx hst hLe
  | initiateOPK u i bundle =>
    dsimp only [tryPauseKeyIndQuery] at hNone; dsimp only [pqxdhKeyIndShCrCachedImpl]
    cases hopk : bundle.opkB?.isNone
    · rw [hopk] at hNone; simp only [Bool.false_eq_true, ↓reduceIte] at hNone ⊢
      exact init_pauseNone_of_supp (keyInd_init_supp S P (.sendOPK u i) u bundle hst) hLe hNone
    · intro x hx; supp_solve
  | initiateNoOPK u i bundle =>
    dsimp only [tryPauseKeyIndQuery] at hNone; dsimp only [pqxdhKeyIndShCrCachedImpl]
    cases hopk : bundle.opkB?.isSome
    · rw [hopk] at hNone; simp only [Bool.false_eq_true, ↓reduceIte] at hNone ⊢
      exact init_pauseNone_of_supp (keyInd_init_supp S P (.sendNoOPK u i) u bundle hst) hLe hNone
    · intro x hx; supp_solve
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr => exact runShCrAcceptGeneric_pauseNone P _ _ _ k j hdr sIdx hst hLe
  | _ => exact liftShCrBase_pauseNone _ sIdx hst hLe

end KeyInd

end Proofs.SignalPqxdh.Security
