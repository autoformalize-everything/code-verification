/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SoundnessTwoClass -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq

/-!
# Session-Split Primitive-Query Bound for `fgKeyInd1KeyGapDhProg`

**Checked by Lean.** Proves the `gdhPrimQueryBudget S b` primitive-query bound for
`fgKeyInd1KeyGapDhProg` via `CostedReduction.queryBound_eval₂`, separating the four
list-scanning session arms from non-session arms that make at most `32` primitive queries.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh SignalPqxdh.Security.FgGapDh1Key
open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh.LegacyCosted
open OracleSpec OracleComp

namespace SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh

open SignalPqxdh.Security.ReductionDsl.KeyInd
open SignalPqxdh.Security.ReductionDsl.KeyIndGapDh

/-- Predicate identifying session-creating `KeyInd` queries (`initiate*` and `accept*`). -/
@[expose] def isSessionQ {S : Setup} : KeyIndQuery S → Bool
  | .initiateOPK _ _ _   => true
  | .initiateNoOPK _ _ _ => true
  | .acceptOPK _ _ _ _   => true
  | .acceptNoOPK _ _ _ _ => true
  | _                    => false

theorem keyIndAdv_sessionBound (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    A.1.run.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessionQ t = true)) S.N_sess_tot := by
  obtain ⟨_, hS, hR, _⟩ := A.2
  refine isQueryBoundP_or_add (p₁ := isKeyIndSendQuery) (p₂ := isKeyIndRecvQuery) ?_ hS hR
  rintro (_ | t) ht
  · exact ht.elim
  · cases t <;> simp_all [onGame, isSessionQ, isKeyIndSendQuery, isKeyIndRecvQuery]

/-- A `b`-bounded `KeyInd` adversary makes at most `min b.q_on S.N_sess_tot` session queries. -/
theorem keyIndAdv_sessionBound_on (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    A.1.run.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessionQ t = true)) (min b.q_on S.N_sess_tot) := by
  by_cases h : b.q_on ≤ S.N_sess_tot
  · obtain ⟨_, _, _, _, hOn⟩ := A.2
    simpa [Nat.min_eq_left h] using isQueryBoundP_of_imp (fun t ht => by
      rcases t with _ | t
      · exact ht.elim
      · cases t <;> simp_all [onGame, isSessionQ, isKeyIndOnlineQuery]) hOn
  · simpa [Nat.min_eq_right (Nat.le_of_not_le h)] using keyIndAdv_sessionBound S b A

/-- Variant of `gdhHandle` with the four session arms replaced by no-ops, used to bound
    non-session primitive queries. -/
@[expose] def gdhHandleNS (S : Setup) (K : Nat) :
    Comp pqxdhOps pqGapDhIface [gdhStateTy, keyIndQueryTy] (.prod keyIndRespTy gdhStateTy) :=
  let st : Var [gdhStateTy, keyIndQueryTy] gdhStateTy := .zero
  let q : Var [gdhStateTy, keyIndQueryTy] keyIndQueryTy := .succ .zero
  letV (.fst (v st)) fun pa =>
  letV (.snd (v st)) fun sm =>
  letV (smBase (v sm)) fun bSt =>
  caseSumV (v q) (fun u => wrapSim pa (initPrinGdhB K pa sm bSt u)) fun r1 =>
  caseSumV (v r1) (fun u => wrapBase pa sm (corruptB K bSt u)) fun r2 =>
  caseSumV (v r2) (fun x => wrapSim pa (genSpkGdhB S K pa sm bSt x)) fun r3 =>
  caseSumV (v r3) (fun x => wrapSim pa (genOpkGdhB S K pa sm bSt x)) fun r4 =>
  caseSumV (v r4) (fun _ => .ret (.pair rNone (v st))) fun r5 =>
  caseSumV (v r5) (fun _ => .ret (.pair rNone (v st))) fun r6 =>
  caseSumV (v r6) (fun _ => .ret (.pair rNone (v st))) fun r7 =>
  caseSumV (v r7) (fun _ => .ret (.pair rNone (v st))) fun r8 =>
  caseSumV (v r8) (fun sid => wrapBase pa sm (testB K bSt sid)) fun r9 =>
  caseSumV (v r9) (fun sec => wrapSim pa (roParsedC K sm sec)) fun r10 =>
  caseSumV (v r10) (fun _ => .ret (.pair rNone (v st))) fun r11 =>
  caseSumV (v r11) (fun sid => wrapBase pa sm (revealB K bSt sid)) fun r12 =>
  caseSumV (v r12) (fun sk => wrapSim pa (registerGdhB sm bSt sk))
                   (fun x => wrapBase pa sm (revealSpkB K bSt x))

theorem gdhHandleNS_primUB (S : Setup) (K : Nat) :
    (gdhHandleNS S K).queriesUB wPrimGdh wsZero ≤ 32 := by
  simp only [gdhHandleNS, initPrinGdhB, corruptB, genSpkGdhB, genOpkGdhB, testB, roParsedC,
    roRawFallbackC, revealB, registerGdhB, revealSpkB, wrapBase_primUB, wrapSim_primUB,
    letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, caseSumV_queriesUB, gPrim_queriesUB_wPrimGdh,
    mkSecretPosC_primUB, fgPatchC_primUB, sBytes32_queriesUB, sRandom64_queriesUB, sDrKey96_queriesUB,
    qX25519Base_queriesUB, qPow8_queriesUB, qSigPkGen_queriesUB, qSigSign_queriesUB, qKemKeyGen_queriesUB,
      Comp.queriesUB]
  omega

theorem gdhHandleNS_primQueries_le (S : Setup) (K : Nat) :
    (gdhHandleNS S K).queries wPrimGdh wsZero ≤ 32 :=
  (Comp.queries_le_queriesUB _ _ _).trans (gdhHandleNS_primUB S K)

/-- `callGdhHandle` with `gdhHandleNS` in place of `gdhHandle`. -/
def callGdhHandleNS (S : Setup) (K : Nat) {Δ : List PT}
    (st1 : Var Δ gdh1KeyStateTy) (q : Var Δ keyIndQueryTy) :
    Comp pqxdhOps pqSigAndDdhIface Δ (.prod keyIndRespTy gdh1KeyStateTy) :=
  letV (.fst (v st1)) fun gst =>
  bindV (renameComp (twoVarRen gst (.succ q)) (liftGdhComp (gdhHandleNS S K))) fun res =>
  .ret (.pair (.fst (v res)) (.pair (.snd (v res)) (.snd (v st1))))

theorem callGdhHandleNS_queries_prim_le (S : Setup) (K : Nat) {Δ : List PT}
    (st1 : Var Δ gdh1KeyStateTy) (q : Var Δ keyIndQueryTy) :
    (callGdhHandleNS S K st1 q).queries wPrim1Key wsZero1Key ≤ 32 := by
  simpa [callGdhHandleNS, Comp.queries] using gdhHandleNS_primQueries_le S K

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Env.get Ext.wk

theorem gdhHandle_eval_NS (S : Setup) (K : Nat) (q : KeyIndQuery S)
    (hq : isSessionQ q = false) (st : gdhStateTy.denote) :
    (gdhHandle S K).eval (.cons st (.cons (keyIndQenc q) .nil)) =
      (gdhHandleNS S K).eval (.cons st (.cons (keyIndQenc q) .nil)) := by
  cases q <;> simp only [isSessionQ, Bool.true_eq_false] at hq <;> rfl

theorem callGdhHandle_eval_NS (S : Setup) (K : Nat) {Δ : List PT}
    (st1 : Var Δ gdh1KeyStateTy) (qV : Var Δ keyIndQueryTy) (env : Env Δ) (q : KeyIndQuery S)
    (hq : env.get qV = keyIndQenc q) (hns : isSessionQ q = false) :
    (callGdhHandle S K st1 qV).eval env = (callGdhHandleNS S K st1 qV).eval env := by
  unfold callGdhHandle callGdhHandleNS
  simp only [letV_eval, bindV, Comp.eval, v, Expr.eval, Ext.step_wk', Ext.refl_wk',
    Env.get_zero', Env.get_succ', renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval, hq,
      gdhHandle_eval_NS S K q hns]

/-- Primitive-query soundness for one `Comp` evaluation over `pqSigAndDdhIface`. -/
theorem comp_primBound {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqSigAndDdhIface Γ t)
    (ρ : Env Γ) {n : ℕ} (h : c.queries wPrim1Key wsZero1Key ≤ n) :
    (c.eval ρ).IsQueryBoundP (fun q => isPrimQuery q = true) n := by
  refine (Comp.queryBound_eval (fun q => isPrimQuery q = true)
    SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ?_ ?_ c ρ).mono
      h
  · rintro (_ | _) _ hx
    · simp [SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    · simp [pqSigAndDdhIface, pqChalIface, isPrimQuery] at hx
  · intro k
    change IsQueryBoundP
      (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhOracle.spec) (Sum.inl (Sum.inl k)))) (fun q =>
      isPrimQuery q = true) 0
    rw [isQueryBoundP_query_iff]
    simp [isPrimQuery]

theorem ite_eval_queryBound {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT}
    {t : PT} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps I Γ t) (ρ : Env Γ)
    {P : ι → Prop} [DecidablePred P] {n : ℕ}
    (hc : b.eval ρ = true → (c.eval ρ).IsQueryBoundP P n)
    (hd : b.eval ρ = false → (d.eval ρ).IsQueryBoundP P n) :
    ((Comp.ite b c d).eval ρ).IsQueryBoundP P n := by
  simp only [Comp.eval]
  split
  · rename_i h
    exact hc h
  · rename_i h
    exact hd (by simpa using h)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Env.get Ext.wk
end

theorem split_prim_eq_gdhPrimQueryBudget (S : Setup) (b : QueryBudget) :
    32 * (b.q_total - min b.q_total (min b.q_on S.N_sess_tot)) +
      16 * (min b.q_total (min b.q_on S.N_sess_tot) + 1) * (5 * S.N_dh + S.N_sess_tot + 12) =
    gdhPrimQueryBudget S b := by
  unfold gdhPrimQueryBudget
  dsimp only
  rw [show min b.q_total (min b.q_on S.N_sess_tot) = min (min b.q_on b.q_total) S.N_sess_tot by omega]

theorem keyIndAdv_gameBound (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    ∀ _ : Unit, (A.1.run).IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := keyIndSpec S)) b.q_total := by
  intro _
  obtain ⟨_, _, _, h, _⟩ := A.2
  convert h using 1
  funext q
  cases q
  · exact propext ⟨False.elim, Bool.noConfusion⟩
  · exact propext ⟨fun _ => rfl, fun _ => trivial⟩

end SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
