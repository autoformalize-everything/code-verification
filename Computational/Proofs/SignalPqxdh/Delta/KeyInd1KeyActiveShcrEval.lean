/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyShcr
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
import Computational.Proofs.SignalPqxdh.Security.SigHopA
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCoreHol
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Two-Stage `ReductionDsl` Advantage Equivalence for Active One-Key `KemShCr`

Proves `KemShCrReal` advantage equality between `(pqxdhKeyInd1KeyActiveCostedSims S).eval.shcr b A`
and the shallow creation-order reduction `shcrReductionKeyInd1KeyActive S b A`.
-/

set_option autoImplicit false

open OracleSpec OracleComp
open scoped ENNReal
open ReductionDsl (Ty Var Env Comp Expr TwoStageCostedReduction Mid)
open SignalPqxdh SignalPqxdh.LegacyCosted
open SignalPqxdh.Security (embedUnif simulateQ_embedUnif pqxdhKeyIndImplPrim)
open SignalPqxdh.Security.RoKem
open SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves Stage1InvC RedProg2State
  GRed2_run1_eq_stepUntilPauseFuel runFuel_pqPrimIface_eq_runWithFuelPrim stepUntilPauseFuel
  stepUntilPauseFuel_char stepUntilPauseFuel_map_boundedC runWithFuelPrim runWithFuelPrim_char
  runWithFuelPrim_map_bounded kemShCrExp_congr)
open SignalPqxdh.Security.ReductionDsl.KeyInd
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds (shcrActive_unsupported)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlPrimKeyInd liftKeyInd2Stage embedVal embedMid
  liftKeyInd2Stage_eval1 liftKeyInd2Stage_eval2 kemShCr_eq_of_state_map)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrEval

public section
attribute [local simp] bundleV hdrV drKeyV sidV keyIndRenc keyIndQenc

/-! ## Scaling invariant and creation-order `genSPK` evaluation -/

private abbrev ShSt (S : Setup) := KeyIndShCrState S
private abbrev dslP := shcrKeyInd1KeyActiveDslProg

private def scaleTB (S : Setup) (h : ShSt S) : ShSt S :=
  { h with targetBIdx? := h.targetBIdx?.map (· * S.N_recv) }

private def stVal {S : Setup} (h : ShSt S) (sIdx : Nat) (chosen : Bytes) : shcrStTy.denote :=
  shcrStToVal (scaleTB S h) sIdx chosen

private def encRS {S : Setup} (sIdx : Nat) (chosen : Bytes) (p : KeyIndResponse × ShSt S) : SCS.denote :=
  (keyIndRespToVal p.1, stVal p.2 sIdx chosen)

private def encMidA {S : Setup} (pk : Bytes)
    (x : ℕ × (Option Bytes × RedProg2State (keyIndSpec S) Bool (PauseMid S) (ShSt S))) :
    Mid (keyIndSpec S) Bool pauseTy.denote shcrStTy.denote Bytes :=
  match x.2.2 with
  | .done a h => .done a (stVal h x.1 pk)
  | .paused q d h c => .paused q d.2.1.pqspkB (encPause d) (stVal h x.1 pk) c

private structure ShInvAct {S : Setup} (pk sk : Bytes) (n : ℕ) (h : ShSt S) : Prop where
  sh : ShInv pk sk n h
  tv : h.targetBIdx?.isSome = true → 0 < S.N_recv

private abbrev HoL := @HoldsOnLeaves

private theorem hol_and {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {P Q : α → Prop} {m : OracleComp spec α} (hP : HoldsOnLeaves P m) (hQ : HoldsOnLeaves Q m) :
    HoldsOnLeaves (fun a => P a ∧ Q a) m :=
  ⟨fun {β} f g hfg => by
    classical
    let mid : α → OracleComp spec β := fun a => if P a then f a else g a
    exact (hP.bind_congr f mid fun a hp => by simp [mid, hp]).trans
      (hQ.bind_congr mid g fun a hq => by by_cases hp : P a <;> [simp [mid, hp, hfg a ⟨hp, hq⟩]; simp [mid, hp]])⟩

private theorem scaleTB_map_div_mod {S : Setup} (h : KeyIndShCrState S)
    (htv : h.targetBIdx?.isSome = true → 0 < S.N_recv) :
    (scaleTB S h).targetBIdx?.map (fun bIdx => (bIdx / S.N_recv, bIdx % S.N_recv)) =
      h.targetBIdx?.map (fun spkOrd => (spkOrd, 0)) := by
  rcases ht : h.targetBIdx? with _ | spkOrd
  · simp [scaleTB, ht]
  · have hN := htv (by simp [ht]); simp [scaleTB, ht, Nat.mul_div_cancel _ hN, Nat.mul_mod_left]

private theorem liftBase_scaleTB {S : Setup} {R : Type}
    (m : StateT (KeyIndState S) (OracleComp PrimBaseSpec) R) (h : KeyIndShCrState S) :
    (liftShCrBasePrim m).run (scaleTB S h) = Prod.map id (scaleTB S) <$> (liftShCrBasePrim m).run h := by
  dsimp only [liftShCrBasePrim, StateT.run, scaleTB]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def]; exact bind_congr fun _ => rfl

private theorem initPrim_scaleTB (S : Setup) (sid : SessionId S) (u : Fin S.N_id)
    (bu : PreKeyBundleInput) (h : KeyIndShCrState S) :
    (runKeyIndShCrInitiatePrim S sid u bu).run (scaleTB S h) =
      Prod.map id (scaleTB S) <$> (runKeyIndShCrInitiatePrim S sid u bu).run h := by
  dsimp only [runKeyIndShCrInitiatePrim, StateT.run]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
  refine bind_congr fun o => ?_; rcases o with _ | _
  · rfl
  · simp only [bind_assoc]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun sigOk => ?_
    by_cases hs : (!sigOk) = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine bind_congr fun km => ?_; rcases km with _ | ⟨_, _⟩
      · rfl
      · simp only [bind_assoc, pure_bind]; exact bind_congr fun out => by rcases out with ⟨_, _ | _⟩ <;> rfl

private theorem accPrim_scaleTB (S : Setup) (k : Fin S.N_id) (j : Fin S.N_recv)
    (hdr : HandshakeHdr) (gq : KeyIndQuery S) (h : KeyIndShCrState S) :
    (runKeyIndShCrAcceptPrim S k j hdr gq).run (scaleTB S h) =
      Prod.map id (scaleTB S) <$> (runKeyIndShCrAcceptPrim S k j hdr gq).run h := by
  change ((liftShCrBasePrim (pqxdhKeyIndImplPrim true S gq)).run (scaleTB S h) >>= fun x =>
      recordAcceptKemGenericPrim KeyIndState.spkBundles isNoneKeyIndResp k j hdr x.1 x.2) =
    Prod.map id (scaleTB S) <$> ((liftShCrBasePrim (pqxdhKeyIndImplPrim true S gq)).run h >>= fun x =>
      recordAcceptKemGenericPrim KeyIndState.spkBundles isNoneKeyIndResp k j hdr x.1 x.2)
  rw [liftBase_scaleTB, bind_map_left]; simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
  refine bind_congr fun ⟨out, h'⟩ => ?_; dsimp only [Prod.map, id, recordAcceptKemGenericPrim, scaleTB]
  by_cases hn : isNoneKeyIndResp out = true; · simp [hn]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  rcases hfd : h'.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, _⟩
  · simp [hfd]
  · simp only [hfd, bind_assoc]; exact bind_congr fun dm => by rcases dm with _ | _ <;> rfl

private theorem postKem_scaleTB (S : Setup) (sid : SessionId S) (bu : PreKeyBundleInput)
    (uE : SignalPqxdh.PrincipalEntry) (h : KeyIndShCrState S) (ss kemCt : Bytes) :
    postKemKeyIndPrim S sid bu uE (scaleTB S h) ss kemCt =
      Prod.map id (scaleTB S) <$> postKemKeyIndPrim S sid bu uE h ss kemCt := by
  simp only [postKemKeyIndPrim, scaleTB, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
  exact bind_congr fun _ => bind_congr fun out => by rcases out with ⟨_, _ | _⟩ <;> rfl

private theorem postKem_inv_act (S : Setup) (pk sk : Bytes) (n : ℕ) (d : PauseMid S)
    (h : KeyIndShCrState S) (hI : ShInvAct pk sk n h) (ss kemCt : Bytes) :
    HoldsOnLeaves (fun x : KeyIndResponse × KeyIndShCrState S => ShInvAct pk sk (n + 1) x.2)
      (postKemKeyIndPrim S d.1 d.2.1 d.2.2.2 h ss kemCt) := by
  have htb : HoldsOnLeaves (fun x : KeyIndResponse × KeyIndShCrState S => x.2.targetBIdx? = h.targetBIdx?)
      (postKemKeyIndPrim S d.1 d.2.1 d.2.2.2 h ss kemCt) := by
    simp only [postKemKeyIndPrim]
    exact .bind_const _ fun _ => .bind_const _ fun out => by rcases out with ⟨_, _ | _⟩ <;> exact .pure rfl
  exact (hol_and (postKem_inv S pk sk n d h hI.sh ss kemCt) htb).mono fun _ ⟨hS, heq⟩ => ⟨hS, heq ▸ hI.tv⟩

private theorem primImpl_inv_act (S : Setup) (pk sk : Bytes) (n : ℕ)
    (q : KeyIndQuery S) (h : KeyIndShCrState S) (hI : ShInvAct pk sk n h) :
    HoldsOnLeaves (fun x : KeyIndResponse × KeyIndShCrState S => ShInvAct pk sk (n + 1) x.2)
      ((pqxdhKeyIndShCrActivePrimImpl1Key true S q).run h) := by
  have hLiftTb {R : Type} (m : StateT (KeyIndState S) (OracleComp PrimBaseSpec) R) :
      HoldsOnLeaves (fun x : R × KeyIndShCrState S => x.2.targetBIdx? = h.targetBIdx?) ((liftShCrBasePrim m).run h) := by
    simp only [liftShCrBasePrim, StateT.run]; exact .bind_const _ fun _ => .pure rfl
  have hLift (gq : KeyIndQuery S) :
      HoldsOnLeaves (fun x : KeyIndResponse × KeyIndShCrState S => ShInvAct pk sk (n + 1) x.2)
        ((liftShCrBasePrim (pqxdhKeyIndImplPrim true S gq)).run h) :=
    (hol_and (liftShCrBasePrim_inv S pk sk n h hI.sh gq) (hLiftTb _)).mono fun _ ⟨hS, heq⟩ => ⟨hS, heq ▸ hI.tv⟩
  have hInitTb (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) :
      HoldsOnLeaves (fun x : KeyIndResponse × KeyIndShCrState S => x.2.targetBIdx? = h.targetBIdx?)
        ((runKeyIndShCrInitiatePrim S sid u bu).run h) := by
    dsimp only [runKeyIndShCrInitiatePrim, StateT.run]
    refine .bind_const _ fun o => ?_; rcases o with _ | _; · exact .pure rfl
    refine .bind_const _ fun _ => .bind_const _ fun _ => .bind_const _ fun _ => ?_; split; · exact .pure rfl
    refine .bind_const _ fun km => ?_; rcases km with _ | ⟨_, _⟩; · exact .pure rfl
    exact .bind_const _ fun out => by rcases out with ⟨_, _ | _⟩ <;> exact .pure rfl
  have hAccTb (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr) (gq : KeyIndQuery S) :
      HoldsOnLeaves (fun x : KeyIndResponse × KeyIndShCrState S => x.2.targetBIdx? = h.targetBIdx?)
        ((runKeyIndShCrAcceptPrim S k j hdr gq).run h) := by
    change HoldsOnLeaves _ ((liftShCrBasePrim (pqxdhKeyIndImplPrim true S gq)).run h >>= fun x =>
      recordAcceptKemGenericPrim KeyIndState.spkBundles isNoneKeyIndResp k j hdr x.1 x.2)
    refine .bind (hLiftTb _) fun ⟨_, h'⟩ hh' => ?_
    dsimp only [recordAcceptKemGenericPrim]; split; · exact .pure hh'
    rcases hfd : h'.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, _⟩
    · simp only [hfd]; exact .pure hh'
    · simp only [hfd]; exact .bind_const _ fun dm => by rcases dm with _ | _ <;> exact .pure hh'
  cases q with
  | initPrin u =>
    exact (hol_and (pqxdhKeyIndShCrPrimImpl1Key_inv S pk sk n (.initPrin u) h hI.sh) (hLiftTb _)).mono
      fun _ ⟨hS, heq⟩ => ⟨hS, heq ▸ hI.tv⟩
  | genSPK u j =>
    change HoldsOnLeaves _ (runKeyIndShCrActiveGenSPKPrim true S u j h)
    unfold runKeyIndShCrActiveGenSPKPrim; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ht : h.targetBIdx? with
    | none => exact hLift (.genSPK u j)
    | some _ =>
      dsimp only; split
      · have hI1 : ShInvAct pk sk (n + 1) h := ⟨hI.sh.mono (Nat.le_succ n), hI.tv⟩
        obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, htp, hts⟩ := hI.sh
        simp only [genSpkTargetKeyIndPrim, StateT.run]
        split
        · exact .pure (P := fun x : KeyIndResponse × KeyIndShCrState S => ShInvAct pk sk (n + 1) x.2) hI1
        split; swap
        · exact .pure (P := fun x : KeyIndResponse × KeyIndShCrState S => ShInvAct pk sk (n + 1) x.2) hI1
        refine .bind_const _ fun _ => .bind_const _ fun _ => .bind_const _ fun _ =>
          .bind_const _ fun _ => .bind_const _ fun _ => .bind_const _ fun _ => .pure ⟨⟨?_, htp, hts⟩, hI.tv⟩
        khol_leaf
      · exact hLift (.genSPK u j)
  | initiateOPK u i bu =>
    have hS := pqxdhKeyIndShCrPrimImpl_inv S pk sk n (.initiateOPK u i bu) h hI.sh
    dsimp only [pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl] at hS ⊢
    refine (hol_and hS (?_ : HoldsOnLeaves (fun x => x.2.targetBIdx? = h.targetBIdx?) _)).mono
      fun _ ⟨h1, h2⟩ => ⟨h1, h2 ▸ hI.tv⟩
    split; · exact .pure rfl
    · exact hInitTb (.sendOPK u i) u bu
  | initiateNoOPK u i bu =>
    have hS := pqxdhKeyIndShCrPrimImpl_inv S pk sk n (.initiateNoOPK u i bu) h hI.sh
    dsimp only [pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl] at hS ⊢
    refine (hol_and hS (?_ : HoldsOnLeaves (fun x => x.2.targetBIdx? = h.targetBIdx?) _)).mono
      fun _ ⟨h1, h2⟩ => ⟨h1, h2 ▸ hI.tv⟩
    split; · exact .pure rfl
    · exact hInitTb (.sendNoOPK u i) u bu
  | acceptOPK k j o hdr =>
    have hS := pqxdhKeyIndShCrPrimImpl_inv S pk sk n (.acceptOPK k j o hdr) h hI.sh
    dsimp only [pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl] at hS ⊢
    exact (hol_and hS (hAccTb k j hdr (.acceptOPK k j o hdr))).mono fun _ ⟨h1, h2⟩ => ⟨h1, h2 ▸ hI.tv⟩
  | acceptNoOPK k j l hdr =>
    have hS := pqxdhKeyIndShCrPrimImpl_inv S pk sk n (.acceptNoOPK k j l hdr) h hI.sh
    dsimp only [pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl] at hS ⊢
    exact (hol_and hS (hAccTb k j hdr (.acceptNoOPK k j l hdr))).mono fun _ ⟨h1, h2⟩ => ⟨h1, h2 ▸ hI.tv⟩
  | _ => exact hLift _

private theorem genSpkB_act_eval (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sV : Var Γ₁ shcrStTy) (env : Env Δ) (h : KeyIndShCrState S)
    (sIdx : Nat) (chosen : Bytes) (hs : env.get (Ext.wk sV) = stVal h sIdx chosen)
    (htv : h.targetBIdx?.isSome = true → 0 < S.N_recv) (hB : KeyIndListsBounded h.base K)
    (xV : Var Γ₂ (.prod .nat .nat)) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hx : env.get (Ext.wk xV) = (u.val, j.val)) :
    (shcrActiveGenSpkB S K sV xV).eval env =
      encRS sIdx chosen <$> (pqxdhKeyIndShCrActivePrimImpl1Key true S (.genSPK u j)).run h := by
  have hgen {Δ' : List PT} [Ext Γ₁ Δ'] [Ext Γ₂ Δ'] (env' : Env Δ')
      (hs' : env'.get (Ext.wk sV) = stVal h sIdx chosen) (hx' : env'.get (Ext.wk xV) = (u.val, j.val)) :
      (onBase sV fun g => genSpkB K g xV).eval env' =
        encRS sIdx chosen <$> liftShCrBasePrim (pqxdhKeyIndImplPrim true S (.genSPK u j)) h := by
    rw [onBase_eval S env' sV (scaleTB S h) sIdx chosen hs' (fun g => genSpkB K g xV) _
      (genSpkB_eval (Γ₁ := keyIndStateTy :: _) true S K .zero (.cons (keyIndStateToVal h.base) env')
        h.base rfl hB xV u j (by simpa [Ext.wk, Env.get] using hx'))]
    exact (liftBase_scaleTB (pqxdhKeyIndImplPrim true S (.genSPK u j)) h ▸
      (Functor.map_map (Prod.map id (scaleTB S)) (encSCS sIdx chosen)
        (liftShCrBasePrim (pqxdhKeyIndImplPrim true S (.genSPK u j)) h)).symm).symm.trans rfl
  have hMap := scaleTB_map_div_mod h htv
  unfold shcrActiveGenSpkB
  simp only [pqxdhKeyIndShCrActivePrimImpl1Key, runKeyIndShCrActiveGenSPKPrim,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run]
  rcases ht : h.targetBIdx? with _ | spkOrd
  · simp only [caseOptV, Comp.eval, Expr.eval, v, hs, scTB, stVal, shcrStToVal, hMap, ht, Option.map_none]
    exact hgen env hs hx
  · simp only [caseOptV, Comp.eval, Expr.eval, v, hs, scTB, stVal, shcrStToVal, hMap, ht, Option.map_some]
    have ha : (h.base.spkBundles.any fun x => x.1 == (↑u, ↑j)) =
        (h.base.spkBundles.any fun x => x.1.1 == ↑u && x.1.2 == ↑j) := by congr 1
    by_cases hc : (h.base.spkBundles.length == spkOrd) = true
    · simp only [hc, ↓reduceIte, genSpkTargetKeyIndPrim]
      core_simp [hs, hx, scBase, scUpd, scTPk, scTSk, scTB, scCnt, scIR, scRR, scSIdx, scChosen,
        stVal, shcrStToVal, scaleTB, List.take_of_length_le, hB.spkBundles_le, hB.principals_le, Prod.map, id]
      rw [ha]
      by_cases hDup : (h.base.spkBundles.any fun x => x.1.1 == ↑u && x.1.2 == ↑j) = true
      · simp [hDup, encRS, stVal, shcrStToVal, scaleTB, keyIndStateToVal, keyIndRespToVal, ht]
      · simp only [hDup, Bool.false_eq_true, ↓reduceIte]
        rcases hfd : h.base.principals.find? (fun x => x.1 == u.val) with _ | ⟨i, e⟩
        · simp [hfd, encRS, stVal, shcrStToVal, scaleTB, keyIndStateToVal, keyIndRespToVal, ht]
        · simp only [hfd, Option.map_some, Prod.map, id, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, sampleScalar32]
          erw [hs]
          simp [encRS, stVal, shcrStToVal, scaleTB, keyIndStateToVal, keyIndRespToVal,
            ht, encodeEC, encodeKEM, map_eq_bind_pure_comp]
    · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hCond1 : (eAny K (stSpks (scBase (Expr.var (Ext.wk sV)))) fun e =>
          nat2Eq (Expr.var (Ext.wk e)).fst (Expr.var (Ext.wk xV))).eval
          (Env.cons (t := .prod .nat .nat) (spkOrd, 0) env) =
          h.base.spkBundles.any (fun x => x.1.1 == ↑u && x.1.2 == ↑j) := by
        core_simp [hs, hx, scBase, stVal, shcrStToVal, scaleTB, List.take_of_length_le,
          hB.spkBundles_le, Prod.map, id]
      by_cases hDup : (h.base.spkBundles.any fun x => x.1.1 == ↑u && x.1.2 == ↑j) = true
      · rw [← hgen env hs hx]; unfold onBase genSpkB
        core_simp [hs, hx, scBase, scUpd, scTPk, scTSk, scTB, scCnt, scIR, scRR, scSIdx, scChosen,
          stVal, shcrStToVal, scaleTB, List.take_of_length_le, hB.spkBundles_le, Prod.map, id]; simp [hDup]
      · simp only [Bool.not_eq_true] at hDup
        rcases hfd : h.base.principals.find? (fun x => x.1 == u.val) with _ | ⟨i, e⟩
        · rw [← hgen env hs hx]; unfold onBase genSpkB
          core_simp [hs, hx, scBase, scUpd, scTPk, scTSk, scTB, scCnt, scIR, scRR, scSIdx, scChosen,
            stVal, shcrStToVal, scaleTB, List.take_of_length_le, hB.spkBundles_le, hB.principals_le, Prod.map, id]
          simp [hDup, hfd]
        · have hFind : (eFind K (stPrin (scBase (Expr.var (Ext.wk sV)))) fun e =>
              natEq (Expr.var (Ext.wk e)).fst (Expr.var (Ext.wk xV)).fst).eval
              (Env.cons (t := .prod .nat .nat) (spkOrd, 0) env) = some (i, principalEntryToVal e) := by
            core_simp [hs, hx, scBase, stVal, shcrStToVal, scaleTB, List.take_of_length_le,
              hB.principals_le, Prod.map, id]; simp [hfd]
          simp only [hCond1, hDup, Bool.false_eq_true, ↓reduceIte, hFind]
          have hCond2 : (natEq (stSpks (scBase (Expr.var (Ext.wk sV)))).len
              (Expr.var (Ext.wk (Γ := .prod .nat .nat :: Δ) Var.zero)).fst).eval
              (Env.cons (t := .prod .nat principalEntryTy) (i, principalEntryToVal e)
                (Env.cons (t := .prod .nat .nat) (spkOrd, 0) env)) = false := by
            simp [Expr.eval, natEq_eval, Ext.wk, hs, scBase, stVal, shcrStToVal, scaleTB, keyIndStateToVal, hc]
          simp only [hCond2, Bool.not_false, ↓reduceIte]
          exact hgen _ (by simpa [Ext.wk, Env.get] using hs) (by simpa [Ext.wk, Env.get] using hx)

private theorem postC_eval (S : Setup) (K n : Nat) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sV : Var Γ₁ shcrStTy) (qV : Var Γ₂ keyIndQueryTy) (env : Env Δ)
    (q : KeyIndQuery S) (h : KeyIndShCrState S) (sIdx : Nat) (chosen : Bytes)
    (hs : env.get (Ext.wk sV) = stVal h sIdx chosen)
    (htv : h.targetBIdx?.isSome = true → 0 < S.N_recv) (hq : env.get (Ext.wk qV) = keyIndQueryToVal q)
    (hB : KeyIndListsBounded h.base n) (hn : n + 1 ≤ K) :
    (shcr1KeyActivePostC S K sV qV).eval env =
      encRS sIdx chosen <$> (pqxdhKeyIndShCrActivePrimImpl1Key true S q).run h := by
  have hPost := shcr1KeyPostC_eval S K n sV qV env q (scaleTB S h) sIdx chosen hs hq hB hn
  have hNonGen (hng : ∀ u j, q ≠ .genSPK u j) :
      (shcr1KeyActivePostC S K sV qV).eval env = (shcr1KeyPostC S K sV qV).eval env := by
    cases q with
    | genSPK u j => exact absurd rfl (hng u j)
    | _ =>
      unfold shcr1KeyActivePostC shcr1KeyPostC shcrActivePostTailC shcrPostTailC
      simp [caseSumV, Comp.eval, Expr.eval, v, hq, keyIndQueryToVal]
  cases q with
  | genSPK u j =>
    unfold shcr1KeyActivePostC shcrActivePostTailC
    simp only [caseSumV, Comp.eval, Expr.eval, v, hq, keyIndQueryToVal, Env.get, Ext.wk]
    exact genSpkB_act_eval S K sV _ h sIdx chosen (by simpa [Ext.wk, Env.get] using hs) htv (hB.mono (by omega)) .zero u j rfl
  | initiateOPK u i bu | initiateNoOPK u i bu =>
    rw [hNonGen (fun _ _ h => by cases h), hPost]
    dsimp only [pqxdhKeyIndShCrPrimImpl1Key, pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl]
    split
    · rfl
    · change encSCS sIdx chosen <$> (runKeyIndShCrInitiatePrim S _ u bu).run (scaleTB S h) = _
      rw [initPrim_scaleTB, Functor.map_map]; rfl
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    rw [hNonGen (fun _ _ h => by cases h), hPost]
    change encSCS sIdx chosen <$> (runKeyIndShCrAcceptPrim S k j hdr _).run (scaleTB S h) = _
    rw [accPrim_scaleTB, Functor.map_map]; rfl
  | _ =>
    rw [hNonGen (fun _ _ h => by cases h), hPost]
    change encSCS sIdx chosen <$> (liftShCrBasePrim _).run (scaleTB S h) = _
    rw [liftBase_scaleTB, Functor.map_map]; rfl

/-! ## Stage 1 & Stage 2 simulation -/

private def initShOpt (S : Setup) (secb : Bool) (tb? : Option ℕ) (pk sk : Bytes) : KeyIndShCrState S where
  base := KeyIndState.empty S secb; targetBIdx? := tb?; targetPk := pk; targetSk := sk

private theorem nRecv_pos_of_prod {S : Setup} {q_on : ℕ}
    (h0 : activeSpkCount S q_on * activeSendCount S q_on ≠ 0) : 0 < S.N_recv := by
  have h1 := left_ne_zero_of_mul h0
  by_contra hN; simp [activeSpkCount, Setup.N_spk_tot, show S.N_recv = 0 by omega] at h1

private def midStep (S : Setup) (sIdx : ℕ) (q : KeyIndQuery S) (h : KeyIndShCrState S) :
    OracleComp PrimBaseSpec ((KeyIndResponse × KeyIndShCrState S) ⊕ (Bytes × (PauseMid S × KeyIndShCrState S))) := do
  match ← tryPauseMid S sIdx q h with
  | some d => pure (.inr (d.2.1.pqspkB, (d, h)))
  | none => Sum.inl <$> (pqxdhKeyIndShCrActivePrimImpl1Key true S q).run h

private theorem stepUntil_eq (S : Setup) (sIdx : ℕ) (mx : OracleComp (unifSpec + keyIndSpec S) Bool)
    (h : KeyIndShCrState S) (fuel : ℕ) :
    stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx mx h fuel =
      Gsh S <$> stepUntilPauseFuel false (midStep S sIdx) mx fuel h := by
  refine stepUntilPauseFuel_char false (midStep S sIdx) (Gsh S)
    (fun mx fuel h => stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx mx h fuel) (fun _ _ _ => rfl)
    (fun _ _ _ _ => by simp only [stepUntilShCrFuelKeyInd1KeyActivePrim]; rw [construct_query_bind])
    (fun _ _ _ => by simp only [stepUntilShCrFuelKeyInd1KeyActivePrim]; rw [construct_query_bind]; rfl)
    (fun _ _ _ _ => by
      simp only [stepUntilShCrFuelKeyInd1KeyActivePrim]; rw [construct_query_bind]
      dsimp only; rw [tryPauseMid_shallow, bind_map_left]; simp only [midStep, bind_assoc]
      refine bind_congr fun o => ?_; rcases o with _ | _
      · simp [map_eq_bind_pure_comp, bind_assoc]
      · simp [Gsh]) mx fuel h

private theorem runFuel_eq (S : Setup) (mx : OracleComp (unifSpec + keyIndSpec S) Bool)
    (h : KeyIndShCrState S) (fuel : ℕ) :
    runWithFuelKeyInd1KeyActiveShCrPrim S mx h fuel =
      runWithFuelPrim false (fun q s => (pqxdhKeyIndShCrActivePrimImpl1Key true S q).run s) mx fuel h := by
  have := runWithFuelPrim_char false (fun q s => (pqxdhKeyIndShCrActivePrimImpl1Key true S q).run s) id
    (fun mx fuel h => runWithFuelKeyInd1KeyActiveShCrPrim S mx h fuel) (fun _ _ _ => rfl)
    (fun _ _ _ _ => by simp only [runWithFuelKeyInd1KeyActiveShCrPrim]; rw [construct_query_bind])
    (fun _ _ _ => by simp only [runWithFuelKeyInd1KeyActiveShCrPrim]; rw [construct_query_bind]; rfl)
    (fun _ _ _ _ => by simp only [runWithFuelKeyInd1KeyActiveShCrPrim]; rw [construct_query_bind]) mx fuel h
  rw [this, id_map]

private def midRun (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) (pk sk : Bytes) :
    OracleComp PrimBaseSpec (ℕ × (Option Bytes × RedProg2State (keyIndSpec S) Bool (PauseMid S) (KeyIndShCrState S))) :=
  let n_spk := activeSpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  if n_spk * n_send = 0 then do
    let secb ← embedUnif ($ᵗ Bool)
    let r ← stepUntilPauseFuel false (midStep S (b.q_total + 1)) A.run b.q_total (initShOpt S secb none pk sk)
    pure (b.q_total + 1, r)
  else do
    let spkOrd ← embedUnif (sampleIndexRange n_spk); let sIdx ← embedUnif (sampleIndexRange n_send)
    let secb ← embedUnif ($ᵗ Bool)
    let r ← stepUntilPauseFuel false (midStep S sIdx) A.run b.q_total (initShOpt S secb (some spkOrd) pk sk)
    pure (sIdx, r)

private def midAdv (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) : KemShCrAdv where
  State := Bytes × Bytes × ℕ × (Option Bytes × RedProg2State (keyIndSpec S) Bool (PauseMid S) (KeyIndShCrState S))
  choosePk := fun pk sk => (fun x => (chosenOf pk x.2.2, (pk, sk, x))) <$> midRun S b A.1 pk sk
  findCollision := fun st => findCollisionKeyInd1KeyActivePrim S b (toShallow st)
  q_prim := primQueryBudget S b

private theorem kemShCr_mid_eq (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    KemShCr P (shcrReductionKeyInd1KeyActive S b A) = KemShCr P (midAdv S b A) := by
  let n_spk := activeSpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  let h1 (tb? : Option ℕ) (sIdx : ℕ) (pk sk : Bytes) : OracleComp PrimBaseSpec (Bytes × (midAdv S b A).State) := do
    let secb ← embedUnif ($ᵗ Bool)
    let r ← stepUntilPauseFuel false (midStep S sIdx) A.1.run b.q_total (initShOpt S secb tb? pk sk)
    pure (chosenOf pk r.2, (pk, sk, sIdx, r))
  let body (tb? : Option ℕ) (sIdx : ℕ) (x : Bytes × Bytes) : ProbComp Bool := do
    let (pk', st) ← simulateQ (primBaseImpl P) (h1 tb? sIdx x.1 x.2)
    let r ← sampleCoins32
    let some (ss, ct) := P.kemEncaps pk' r | return false
    let ct' ← simulateQ (primBaseImpl P) ((midAdv S b A).findCollision st ss ct)
    return (decide (P.kemDecaps x.2 ct' = some ss) && decide (ct' ≠ ct ∨ pk' ≠ x.1) &&
            decide (ct'.length = kyberCtLen ∧ pk'.length = kyberPkLen))
  have hc1 (pk sk : Bytes) : (shcrReductionKeyInd1KeyActive S b A).choosePk pk sk = (do
      let idx ← embedUnif (sampleIndexRange (n_spk * n_send))
      let y ← h1 (if n_spk * n_send = 0 then none else some (idx / n_send))
                 (if n_spk * n_send = 0 then b.q_total + 1 else idx % n_send) pk sk
      pure (y.1, toShallow y.2)) := by
    dsimp only [shcrReductionKeyInd1KeyActive, shcrReductionKeyInd1KeyActiveCore,
      choosePkKeyInd1KeyActivePrimAt, initShOpt, h1, n_spk, n_send]
    simp only [bind_assoc, pure_bind]; refine bind_congr fun _ => bind_congr fun _ => ?_
    rw [stepUntil_eq, bind_map_left]
    exact bind_congr fun r => by rcases r with ⟨_, ⟨_, _⟩ | ⟨_, _, _, _⟩⟩ <;> rfl
  have hExp1 : kemShCrExp P (shcrReductionKeyInd1KeyActive S b A) = (do
      let x ← sampleKemKeyGen P; let idx ← sampleIndexRange (n_spk * n_send)
      body (if n_spk * n_send = 0 then none else some (idx / n_send))
           (if n_spk * n_send = 0 then b.q_total + 1 else idx % n_send) x) := by
    unfold kemShCrExp; refine bind_congr fun ⟨pk, sk⟩ => ?_; dsimp only [body]; rw [hc1 pk sk]
    simp only [simulateQ_bind, simulateQ_embedUnif, simulateQ_pure, bind_assoc, pure_bind]
    exact bind_congr fun _ => bind_congr fun ⟨pk', _⟩ => bind_congr fun r => by cases P.kemEncaps pk' r <;> rfl
  unfold KemShCr
  by_cases h0 : n_spk * n_send = 0
  · rw [show kemShCrExp P (shcrReductionKeyInd1KeyActive S b A) = (sampleKemKeyGen P >>= body none (b.q_total + 1)) from by
          rw [hExp1]; exact bind_congr fun _ => by simp [h0, sampleIndexRange],
        show kemShCrExp P (midAdv S b A) = (sampleKemKeyGen P >>= body none (b.q_total + 1)) from by
          unfold kemShCrExp; refine bind_congr fun ⟨_, _⟩ => ?_
          simp only [midAdv, midRun, h0, ↓reduceIte, n_spk, n_send, h1, body,
            map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl]
  · let sample2 : ProbComp (ℕ × ℕ) :=
      sampleIndexRange n_spk >>= fun spkOrd => sampleIndexRange n_send >>= fun sIdx => pure (spkOrd, sIdx)
    have hExp2 : kemShCrExp P (midAdv S b A) =
        (sampleKemKeyGen P >>= fun x => sample2 >>= fun q => body (some q.1) q.2 x) := by
      unfold kemShCrExp; refine bind_congr fun ⟨_, _⟩ => ?_
      simp only [midAdv, midRun, h0, ↓reduceIte, n_spk, n_send, h1, body, sample2,
        map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_embedUnif, bind_assoc, pure_bind]; rfl
    have hExp1' : kemShCrExp P (shcrReductionKeyInd1KeyActive S b A) =
        (sampleKemKeyGen P >>= fun x => sampleIndexRange (n_spk * n_send) >>= fun idx =>
          body (some (idx / n_send)) (idx % n_send) x) := by
      rw [hExp1]; exact bind_congr fun _ => bind_congr fun _ => by simp [h0]
    rw [show 𝒟[kemShCrExp P (shcrReductionKeyInd1KeyActive S b A)] =
          𝒟[sampleIndexRange (n_spk * n_send) >>= fun idx => sampleKemKeyGen P >>= body (some (idx / n_send)) (idx % n_send)] from by
          rw [hExp1', OracleComp.evalDist_bind_bind_swap],
        show 𝒟[kemShCrExp P (midAdv S b A)] =
          𝒟[sample2 >>= fun q => sampleKemKeyGen P >>= body (some q.1) q.2] from by
          rw [hExp2, OracleComp.evalDist_bind_bind_swap]]
    simp only [sample2, bind_assoc, pure_bind]
    have hB : ∀ {K : ℕ} (hK : 0 < K) (f : ℕ → ProbComp Bool),
        𝒟[sampleIndexRange K >>= f] {true} = ∑ k ∈ Finset.range K, 𝒟[f k] {true} * (K : ℝ≥0∞)⁻¹ := fun {K} hK f => by
      let : NeZero K := ⟨Nat.ne_of_gt hK⟩; let : MeasurableSpace (Fin K) := ⊤
      simp only [sampleIndexRange, hK, ↓reduceDIte, bind_assoc, pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true)
        (Measurable.of_discrete).aemeasurable, MeasureTheory.lintegral_fintype]
      simp_rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range (fun k => 𝒟[f k] {true} * (K : ℝ≥0∞)⁻¹) K
    have hSum : ∀ (m : ℕ) (f : ℕ → ℕ → ℝ≥0∞),
        ∑ k ∈ Finset.range (m * n_send), f (k / n_send) (k % n_send) = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n_send, f i j := by
      intro m f; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]; congr 1
        refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
        rw [Nat.add_comm (m * n_send) j, Nat.add_mul_div_right j m (by omega), Nat.div_eq_of_lt hj,
          Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hMN := Nat.pos_of_ne_zero h0
    have hM := Nat.pos_of_mul_pos_right hMN; have hN := Nat.pos_of_mul_pos_left hMN
    rw [hB hMN, hSum n_spk (fun i j => 𝒟[sampleKemKeyGen P >>= body (some i) j] {true} * ((n_spk * n_send : ℕ) : ℝ≥0∞)⁻¹), hB hM]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [hB hN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)))
      (.inl (ENNReal.natCast_ne_top n_spk)), mul_assoc, mul_comm (n_spk : ℝ≥0∞)⁻¹]

private def preStep (S : Setup) (b : QueryBudget) (q : KeyIndQuery S) (st : shcrStTy.denote) :
    OracleComp PrimBaseSpec ((KeyIndResponse × shcrStTy.denote) ⊕ (Bytes × (pauseTy.denote × shcrStTy.denote))) :=
  (shcrKeyInd1KeyActiveDslProg S b).handlePre.eval (.cons st (.cons (keyIndQueryToVal q) .nil)) >>=
    fun (x : SCS.denote ⊕ (Bytes × (pauseTy.denote × shcrStTy.denote))) => match x with
    | .inl (rVal, st') => pure (.inl (valToKeyIndResp rVal, st'))
    | .inr (ch1Val, (pVal, st')) => pure (.inr (ch1Val, (pVal, st')))

private def postStep (S : Setup) (b : QueryBudget) (q : KeyIndQuery S) (st : shcrStTy.denote) :
    OracleComp PrimBaseSpec (KeyIndResponse × shcrStTy.denote) :=
  (shcrKeyInd1KeyActiveDslProg S b).handlePost.eval (.cons st (.cons (keyIndQueryToVal q) .nil)) >>=
    fun (x : SCS.denote) => pure (valToKeyIndResp x.1, x.2)

private theorem preStep_eq (S : Setup) (b : QueryBudget) (K' sIdx : ℕ) (pk sk : Bytes)
    (q : KeyIndQuery S) (h : KeyIndShCrState S) (hI : ShInvAct pk sk K' h) (hK : K' + 1 ≤ keyIndLoopBound b) :
    preStep S b q (stVal h sIdx pk) =
      Sum.map (Prod.map id (stVal · sIdx pk)) (Prod.map id (Prod.map encPause (stVal · sIdx pk))) <$>
        midStep S sIdx q h := by
  have hpre : (shcr1KeyActivePreC S (keyIndLoopBound b) (Γ₁ := [shcrStTy, keyIndQueryTy])
      (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy, keyIndQueryTy]) .zero .zero).eval
      (.cons (stVal h sIdx pk) (.cons (keyIndQueryToVal q) .nil)) =
      Sum.map (encRS sIdx pk) (Prod.map id (Prod.map encPause (stVal · sIdx pk))) <$> midStep S sIdx q h := by
    unfold shcr1KeyActivePreC; dsimp only [stVal]
    simp only [bindV, caseOptV, Comp.eval]
    erw [pauseCheckC_eval S (keyIndLoopBound b) (Γ₁ := [shcrStTy, keyIndQueryTy])
      (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy, keyIndQueryTy]) .zero
      (.cons (shcrStToVal (scaleTB S h) sIdx pk) (.cons (keyIndQueryToVal q) .nil))
      (scaleTB S h) sIdx pk rfl (hI.sh.bnd.mono (by omega : K' ≤ keyIndLoopBound b)) .zero q rfl,
      show tryPauseMid S sIdx q (scaleTB S h) = tryPauseMid S sIdx q h by cases q <;> rfl]
    simp only [midStep, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun o => ?_; rcases o with _ | ⟨_, _, _, _⟩
    · simp only [Option.map_none, v, Expr.eval, Env.get_zero', Ext.refl_wk']
      erw [postC_eval S (keyIndLoopBound b) K' (Γ₁ := [shcrStTy, keyIndQueryTy])
        (Γ₂ := [keyIndQueryTy]) (Δ := (.opt pauseTy) :: [shcrStTy, keyIndQueryTy])
        .zero .zero _ q h sIdx pk rfl hI.tv rfl hI.sh.bnd hK]
      simp [map_eq_bind_pure_comp]
    · rfl
  unfold preStep
  change (shcr1KeyActivePreC S (keyIndLoopBound b) (Γ₁ := [shcrStTy, keyIndQueryTy])
    (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy, keyIndQueryTy]) .zero .zero).eval _ >>= _ = _
  erw [hpre]; rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]; erw [bind_assoc]
  refine bind_congr fun x => ?_; rcases x with ⟨r, _⟩ | ⟨_, _, _⟩
  · simp only [Function.comp_apply, Sum.map_inl, encRS, Prod.map, id]; erw [pure_bind]
    simp only [keyIndRdec_keyIndRenc r]
  · rfl

private theorem postStep_eq (S : Setup) (b : QueryBudget) (Ks sIdx : ℕ) (pk sk chosen : Bytes)
    (q : KeyIndQuery S) (h : KeyIndShCrState S) (hI : ShInvAct pk sk Ks h) (hK : Ks + 1 ≤ keyIndLoopBound b) :
    postStep S b q (stVal h sIdx chosen) =
      Prod.map id (stVal · sIdx chosen) <$> (pqxdhKeyIndShCrActivePrimImpl1Key true S q).run h := by
  unfold postStep
  have hpost : (shcrKeyInd1KeyActiveDslProg S b).handlePost.eval
      (.cons (stVal h sIdx chosen) (.cons (keyIndQueryToVal q) .nil)) = _ :=
    postC_eval S (keyIndLoopBound b) Ks (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy])
      (Δ := [shcrStTy, keyIndQueryTy]) .zero .zero _ q h sIdx chosen rfl hI.tv rfl hI.sh.bnd hK
  rw [hpost, map_eq_bind_pure_comp, map_eq_bind_pure_comp]; erw [bind_assoc]
  refine bind_congr fun x => ?_
  simp only [Function.comp_apply, encRS, Prod.map, id]; erw [pure_bind]; simp only [keyIndRdec_keyIndRenc x.1]

private theorem stepRun_bnd (S : Setup) (b : QueryBudget) (sIdx : ℕ) (pk sk : Bytes)
    (A : KeyIndAdversary S) (h0 : KeyIndShCrState S) (hI0 : ShInvAct pk sk 0 h0)
    (hA : IsQueryBoundP A.run (fun q : ℕ ⊕ KeyIndQuery S => q.isRight = true) b.q_total) :
    HoldsOnLeaves (Stage1InvC (ShInvAct pk sk) (fun d : PauseMid S => d.2.1.pqspkB) b.q_total)
        (stepUntilPauseFuel false (midStep S sIdx) A.run b.q_total h0) ∧
      stepUntilPauseFuel false (preStep S b) A.run b.q_total (stVal h0 sIdx pk) =
        Prod.map id (RedProg2State.mapSt encPause (stVal · sIdx pk)) <$>
          stepUntilPauseFuel false (midStep S sIdx) A.run b.q_total h0 :=
  stepUntilPauseFuel_map_boundedC false encPause (stVal · sIdx pk) (ShInvAct pk sk)
    (fun d : PauseMid S => d.2.1.pqspkB) (fun hnm hI => ⟨hI.sh.mono hnm, hI.tv⟩)
    (midStep S sIdx) (preStep S b) b.q_total
    (fun _ q st _ hI => preStep_eq S b _ sIdx pk sk q st hI (by change _ ≤ 2 * b.q_total + 1; omega))
    (fun n q st hI => by
      unfold midStep; refine .bind_const _ fun o => ?_; rcases o with _ | _
      · exact .map _ (primImpl_inv_act S pk sk n q st hI) fun _ hx => hx
      · exact .pure ⟨rfl, hI⟩)
    A.run b.q_total hA b.q_total 0 h0 hI0 (by omega)

private def dslAdv (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) : KemShCrAdv where
  State := Mid (keyIndSpec S) Bool (dslP S b).π.denote (dslP S b).σ.denote Bytes
  choosePk pk sk := (dslP S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false
  findCollision st ss ct := (dslP S b).eval2 st (ss, ct) b.q_total false
  q_prim := primQueryBudget S b

private theorem eval1_eq (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) (pk sk : Bytes)
    (hA : IsQueryBoundP A.run (fun q : ℕ ⊕ KeyIndQuery S => q.isRight = true) b.q_total) :
    (dslP S b).eval1 (fun _ => A.run) (pk, sk) b.q_total false =
      (fun x => (chosenOf pk x.2.2, encMidA pk x)) <$> midRun S b A pk sk := by
  have hUnfold : (dslP S b).eval1 (fun _ => A.run) (pk, sk) b.q_total false =
      (((dslP S b).init.eval (.cons (pk, sk) .nil) : OracleComp PrimBaseSpec _) >>=
        fun (x : Unit × shcrStTy.denote) =>
        stepUntilPauseFuel false (preStep S b) A.run b.q_total x.2 >>= fun r =>
          match r with
          | (_, .done aOut stFinal) =>
            (dslP S b).chDone.eval (.cons stFinal (.cons aOut .nil)) >>= fun v => pure (v, .done aOut stFinal)
          | (c?, .paused gq p stPaused c) => pure (c?.getD pk, .paused gq (c?.getD pk) p stPaused c)) := by
    unfold TwoStageCostedReduction.eval1
    refine bind_congr (m := OracleComp PrimBaseSpec) fun ⟨_, st0⟩ => ?_
    dsimp only; rw [GRed2_run1_eq_stepUntilPauseFuel (dslP S b) false pk A.run b.q_total st0, bind_map_left]
    refine bind_congr2 ?_ fun r => by rcases r with ⟨_, ⟨_, _⟩ | ⟨_, _, _, _⟩⟩ <;> rfl
    congr 1; funext _ _; unfold preStep
    exact bind_congr fun x => by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl
  have hInit : (dslP S b).init.eval (.cons (pk, sk) .nil) =
      if activeSpkCount S b.q_on * activeSendCount S b.q_on = 0 then
        embedUnif ($ᵗ Bool) >>= fun secb => pure ((), stVal (initShOpt S secb none pk sk) (b.q_total + 1) pk)
      else embedUnif (sampleIndexRange (activeSpkCount S b.q_on)) >>= fun spkOrd =>
        embedUnif (sampleIndexRange (activeSendCount S b.q_on)) >>= fun sIdx =>
        embedUnif ($ᵗ Bool) >>= fun secb => pure ((), stVal (initShOpt S secb (some spkOrd) pk sk) sIdx pk) := by
    dsimp only [dslP, shcrKeyInd1KeyActiveDslProg]; split_ifs with h0
    · simp only [bindV, Comp.eval, sBool_eval]
      exact bind_congr fun _ => by simp [Expr.eval, v, emptyStE, stVal, shcrStToVal, scaleTB, initShOpt, keyIndStateToVal, KeyIndState.empty]
    · have hN := nRecv_pos_of_prod h0
      simp only [bindV, Comp.eval, sIndex_eval, sBool_eval]
      change (embedUnif (sampleIndexRange _) >>= fun _ => embedUnif (sampleIndexRange _) >>= fun _ => _) = _
      exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by
        simp [Expr.eval, v, emptyStE, stVal, shcrStToVal, scaleTB, initShOpt, keyIndStateToVal,
          KeyIndState.empty, Nat.mul_div_cancel _ hN, Nat.mul_mod_left]
  have hBody (tb? : Option ℕ) (sIdx : ℕ) (secb : Bool) (hI0 : ShInvAct pk sk 0 (initShOpt S secb tb? pk sk)) :
      (stepUntilPauseFuel false (preStep S b) A.run b.q_total (stVal (initShOpt S secb tb? pk sk) sIdx pk) >>= fun r =>
        match r with
        | (_, .done aOut stFinal) => (dslP S b).chDone.eval (.cons stFinal (.cons aOut .nil)) >>= fun v => pure (v, .done aOut stFinal)
        | (c?, .paused gq p stPaused c) => pure (c?.getD pk, .paused gq (c?.getD pk) p stPaused c)) =
      (stepUntilPauseFuel false (midStep S sIdx) A.run b.q_total (initShOpt S secb tb? pk sk) >>= fun r =>
        pure (chosenOf pk r.2, encMidA pk (sIdx, r))) := by
    obtain ⟨hInv, hEq⟩ := stepRun_bnd S b sIdx pk sk A _ hI0 hA
    erw [hEq, bind_map_left]; refine hInv.bind_congr _ _ fun r hr => ?_
    rcases r with ⟨_, ⟨_, _⟩ | ⟨_, _, _, _⟩⟩
    · obtain ⟨rfl, hI⟩ := hr
      simp [dslP, shcrKeyInd1KeyActiveDslProg, Comp.eval, Expr.eval, stVal, shcrStToVal, scaleTB, chosenOf, encMidA, RedProg2State.mapSt, hI.sh.tpk]
    · obtain ⟨rfl, -⟩ := hr; rfl
  rw [hUnfold, hInit]; dsimp only [midRun]
  split_ifs with h0
  · erw [bind_assoc]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact bind_congr fun secb => hBody none (b.q_total + 1) secb
      ⟨⟨by constructor <;> simp [initShOpt, KeyIndState.empty], rfl, rfl⟩, by simp [initShOpt]⟩
  · erw [bind_assoc]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun spkOrd => ?_; erw [bind_assoc]; refine bind_congr fun sIdx => ?_
    erw [bind_assoc]; refine bind_congr fun secb => ?_; erw [pure_bind]
    exact hBody (some spkOrd) sIdx secb
      ⟨⟨by constructor <;> simp [initShOpt, KeyIndState.empty], rfl, rfl⟩, fun _ => nRecv_pos_of_prod h0⟩

private theorem kemShCrExp_dsl_mid (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    kemShCrExp P (dslAdv S b A) = kemShCrExp P (midAdv S b A) := by
  have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ KeyIndQuery S => q.isRight = true) b.q_total := by
    have h := A.2.2.2.2.1; convert h using 1; funext q; cases q <;> rfl
  have hK : b.q_total + 1 ≤ keyIndLoopBound b := by change b.q_total + 1 ≤ 2 * b.q_total + 1; omega
  refine kemShCrExp_congr P (midAdv S b A) (dslAdv S b A)
    (fun st => Stage1InvC (ShInvAct st.1 st.2.1) (fun d : PauseMid S => d.2.1.pqspkB) b.q_total st.2.2.2)
    (fun st => encMidA st.1 st.2.2)
    (fun pk sk => by simp only [dslAdv, midAdv]; rw [eval1_eq S b A.1 pk sk hA, Functor.map_map]; rfl)
    (fun pk sk => .map _ (by
      dsimp only [midRun]; split_ifs with h0
      · exact .bind_const _ fun secb => .bind
          (stepRun_bnd S b (b.q_total + 1) pk sk A.1 (initShOpt S secb none pk sk)
            ⟨⟨by constructor <;> simp [initShOpt, KeyIndState.empty], rfl, rfl⟩, by simp [initShOpt]⟩ hA).1
          fun _ hr => .pure hr
      · exact .bind_const _ fun spkOrd => .bind_const _ fun sIdx => .bind_const _ fun secb => .bind
          (stepRun_bnd S b sIdx pk sk A.1 (initShOpt S secb (some spkOrd) pk sk)
            ⟨⟨by constructor <;> simp [initShOpt, KeyIndState.empty], rfl, rfl⟩, fun _ => nRecv_pos_of_prod h0⟩ hA).1
          fun _ hr => .pure hr) fun _ hx => hx) ?_
  rintro ⟨pk, sk, sIdx, _, ⟨a, h⟩ | ⟨q, d, h, k⟩⟩ ⟨_, hI⟩ ss ct
  · have hI' : ShInvAct pk sk b.q_total h := hI
    have hDone : (dslP S b).eval2 (.done a (stVal h sIdx pk)) (ss, ct) b.q_total false =
        (shcrKeyIndProg S b.q_total (keyIndLoopBound b)).finish.eval (.cons (stVal h sIdx pk) (.cons a (.cons (ss, ct) .nil))) := by
      simp only [TwoStageCostedReduction.eval2, pure_bind]; rfl
    show (dslP S b).eval2 (.done a (stVal h sIdx pk)) (ss, ct) b.q_total false =
      findCollisionKeyInd1KeyActivePrim S b (pk, sk, pk, .inl (a, h)) ss ct
    erw [hDone, shcrFinish_eval]
    simp only [findCollisionKeyInd1KeyActivePrim, pure_bind, scaleTB, hI'.sh.tpk, hI'.sh.tsk]
  · obtain ⟨n, r, hIn, hnr, hk⟩ := hI
    have hPau : (dslP S b).eval2 (.paused q d.2.1.pqspkB (encPause d) (stVal h sIdx pk) k) (ss, ct) b.q_total false =
        ((shcrKeyIndProg S b.q_total (keyIndLoopBound b)).resume.eval (.cons (stVal h sIdx pk) (.cons (encPause d) (.cons (ss, ct) .nil))) >>=
          fun (x : SCS.denote) => runWithFuelPrim false (postStep S b) (k (valToKeyIndResp x.1)) b.q_total x.2 >>=
          fun (y : Bool × shcrStTy.denote) => (shcrKeyIndProg S b.q_total (keyIndLoopBound b)).finish.eval (.cons y.2 (.cons y.1 (.cons (ss, ct) .nil)))) := by
      simp only [TwoStageCostedReduction.eval2]; refine bind_congr fun _ => ?_; rw [runFuel_pqPrimIface_eq_runWithFuelPrim]; rfl
    show (dslP S b).eval2 (.paused q d.2.1.pqspkB (encPause d) (stVal h sIdx pk) k) (ss, ct) b.q_total false =
      findCollisionKeyInd1KeyActivePrim S b (pk, sk, d.2.1.pqspkB, .inr (toPaused h k d)) ss ct
    erw [hPau, shcrResume_eval S _ (keyIndLoopBound b) d (scaleTB S h) sIdx pk ss ct (hIn.sh.bnd.mono (by omega))]
    rw [postKem_scaleTB, Functor.map_map]; erw [bind_map_left]
    simp only [findCollisionKeyInd1KeyActivePrim, resumePausedKeyInd1KeyActivePrim, toPaused, bind_assoc, Prod.map, id]
    refine (postKem_inv_act S pk sk n d h hIn ss ct).bind_congr _ _ fun ⟨resp, h'⟩ hp => ?_
    have hr : valToKeyIndResp (keyIndRespToVal resp) = resp := keyIndRdec_keyIndRenc resp
    dsimp only [encSCS]; rw [hr]
    obtain ⟨hInvR, hEqR⟩ := runWithFuelPrim_map_bounded false (stVal · sIdx d.2.1.pqspkB)
      (fun n h => ShInvAct pk sk n h) (fun hnm hI => ⟨hI.sh.mono hnm, hI.tv⟩)
      (fun q s => (pqxdhKeyIndShCrActivePrimImpl1Key true S q).run s) (postStep S b) b.q_total
      (fun q st hI => postStep_eq S b b.q_total sIdx pk sk _ q st hI hK)
      (fun n q st hI => primImpl_inv_act S pk sk n q st hI) (k resp) r (hk resp) b.q_total (n + 1) h' hp (by omega)
    dsimp only [stVal] at hEqR; rw [hEqR, bind_map_left, runFuel_eq]
    refine hInvR.bind_congr _ _ fun ⟨_, _⟩ hy => ?_
    dsimp only [Prod.map, id]; erw [shcrFinish_eval]; dsimp only [scaleTB]; rw [hy.sh.tpk, hy.sh.tsk]

/-- Real-valued `KemShCrReal` advantage equality between `(pqxdhKeyInd1KeyActiveCostedSims S).eval.shcr b A`
    and `shcrReductionKeyInd1KeyActive S b A`. -/
theorem kemShCrReal_shcrKeyInd1KeyActiveAtomicProg_eq (S : Setup) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    KemShCrReal P ((pqxdhKeyInd1KeyActiveCostedSims S).eval.shcr b A) =
      KemShCrReal P (shcrReductionKeyInd1KeyActive S b A) := by
  have hU := shcrActive_unsupported S b
  have hLift : KemShCr P ((pqxdhKeyInd1KeyActiveCostedSims S).eval.shcr b A) = KemShCr P (dslAdv S b A) :=
    kemShCr_eq_of_state_map P (dslAdv S b A) _ (embedMid (π := (dslP S b).π) (σ := (dslP S b).σ) (ch := B 1568))
      (fun pk sk => liftKeyInd2Stage_eval1 tlPrimKeyInd S (dslP S b) hU.1 hU.2.1 hU.2.2.1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun st ss ct => by
        have hId : embedVal (B 1568) = id := rfl
        have h := liftKeyInd2Stage_eval2 tlPrimKeyInd S (dslP S b) hU.2.2.2.1 hU.2.2.2.2.1 hU.2.2.2.2.2 st (ss, ct) b.q_total false
        rwa [hId, id_map] at h)
  refine congrArg ENNReal.toReal (hLift.trans ?_)
  rw [kemShCr_mid_eq]; unfold KemShCr; exact congrArg (fun m => 𝒟[m] {true}) (kemShCrExp_dsl_mid P S b A)

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrEval
