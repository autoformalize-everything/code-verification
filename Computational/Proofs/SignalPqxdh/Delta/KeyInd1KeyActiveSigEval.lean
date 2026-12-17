/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigEval
import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhGrow
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhStep
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigProg
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCore
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigEval
import VCVio.EvalDist.Monad.Basic

/-!
# Evaluation Equivalence for `sigKeyInd1KeyActiveAtomicProg`

Proves `GapSigEufCmaReal` advantage equality between `(pqxdhKeyInd1KeyActiveCostedSims S).eval.sig`
and `sigReductionKeyInd1KeyActive`.
-/

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Ty Var Env Expr Comp CostedReduction)
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security.Sig1Key
open SignalPqxdh.Security (embedPrim KeyIndCostedReductionFamily primQ)
open SignalPqxdh.Security.FgGapDh (FgKeyIndSimState fgKeyIndStep)
open SignalPqxdh.Security.ReductionDsl (embedPrim_bind embedPrim_pure)
open SignalPqxdh.Security.ReductionDsl.KeyInd
open SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (FgSimListsBounded AllOut Grow Inv
  emptySimE_eval fgKeyIndStep_grow InBoundsParams2 gdhHandle2_eval_map_eq paramsDhVal
  gdhHandle_eval_dh encGdhRS)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds (sigActiveAtomic_eval_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigEval

public section

private def stVal {S : Setup} (st : Sig1KeyActiveSimState S) : sig1KeyActiveStTy.denote :=
  (st.resolvedPrin?, sig1KeyStToVal st.inner)

private def encRS {S : Setup} (p : KeyIndResponse × Sig1KeyActiveSimState S) : S1ARS.denote :=
  (keyIndRespToVal p.1, stVal p.2)

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Env.get Ext.wk sigAndDdhOracle

@[local simp] private theorem optNatMatchesE_eval {Γ : List PT}
    (tpOpt : Expr pqxdhOps Γ (.opt .nat)) (u : Expr pqxdhOps Γ .nat) (env : Env Γ) :
    (optNatMatchesE tpOpt u).eval env = optNatMatches (tpOpt.eval env) (u.eval env) := by
  simp only [optNatMatchesE, eLet2, eLet, eCaseOpt, v, natEq_eval, Expr.eval,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
  cases tpOpt.eval env <;> rfl

private theorem extractC_eval (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (stV : Var Γ₁ sig1KeyActiveStTy) (buV : Var Γ₂ preKeyBundleTy) (env : Env Δ)
    (st : Sig1KeyActiveSimState S) (bu : PreKeyBundleInput)
    (hst : env.get (Ext.wk stV) = stVal st) (hbu : env.get (Ext.wk buV) = preKeyBundleToVal bu)
    (hB : KeyIndListsBounded st.inner.fg.base K) :
    (extract1KeyActiveC S K stV buV).eval env =
      embedPrim (spec := sigAndDdhSpec)
        (extractBundleForgeryActivePrim S st.resolvedPrin? st.inner.targetPk
          st.inner.fg.base.principals st.inner.fg.base.spkBundles bu st.inner.forgery) := by
  rcases st with ⟨tp?, ⟨fgSt, tp, tpk, bud, fg⟩⟩
  unfold extract1KeyActiveC extractBundleForgeryActivePrim
  simp only [bindV, letV_eval, Comp.eval, s1Prim_eval]
  core_simp [hst, hbu, saTP, saInner, optNatMatchesE_eval, s1Base, s1Fg, s1Forgery, s1Target,
    s1Pk, smBase, stVal, sig1KeyStToVal, simStateToVal, decPrin_enc, preKeyBundleToVal, bundleV,
    List.take_of_length_le, hB.spkBundles_le, widenEC_eval, lenB_eval,
    buIkB, buSpkB, buPqspkB, buSpkSig, buPqspkSig]
  split_ifs with hLen
  · rw [honestPeerC_eval]
    core_simp [hst, hbu, saTP, saInner, optNatMatchesE_eval, s1Base, s1Fg, s1Forgery, s1Target,
      s1Pk, smBase, stVal, sig1KeyStToVal, simStateToVal, decPrin_enc,
      preKeyBundleToVal, List.take_of_length_le, hB.spkBundles_le, widenEC_eval]
    simp only [embedPrim_bind, embedPrim_pure, Prod.map, id]
    rw [decPrin_enc, List.take_of_length_le hB.principals_le]
    refine bind_congr2 rfl fun peer =>
      bind_congr2 (by rw [hbu]; rfl) fun _ => bind_congr2 (by rw [hbu]; rfl) fun _ => ?_
    congr 1; rcases fg with _ | fg
    · rcases peer with _ | k
      · rfl
      · simp only [encodeEC, encodeKEM, spkBundleEntryToVal]; cases optNatMatches tp? k <;> rfl
    · rfl
  · simp only [embedPrim_pure]; cases fg <;> rfl

private theorem initPrinB_eval (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (stV : Var Γ₁ sig1KeyActiveStTy) (uV : Var Γ₂ .nat) (env : Env Δ)
    (st : Sig1KeyActiveSimState S) (u : Fin S.N_id)
    (hst : env.get (Ext.wk stV) = stVal st) (hu : env.get (Ext.wk uV) = u.val)
    (hfg : st.inner.forgery = none) (hB : KeyIndListsBounded st.inner.fg.base K) :
    (sig1KeyActiveInitPrinB K stV uV).eval env = encRS <$> sig1KeyActiveStep S K (.initPrin u) st := by
  rcases st with ⟨tp?, ⟨fgSt, tp, tpk, bud, fg⟩⟩; subst hfg
  have hsa : (saInner (v stV)).eval env = sig1KeyStToVal ⟨fgSt, tp, tpk, bud, none⟩ := by
    simp [v, Expr.eval, hst, stVal]
  unfold sig1KeyActiveInitPrinB; rw [letV_eval, hsa]
  have c1 : (eAny K (stPrin (s1Base (v (Var.zero : Var (sig1KeyStTy :: Δ) sig1KeyStTy)))) fun e =>
        natEq (.fst (v e)) (v uV)).eval (.cons (sig1KeyStToVal ⟨fgSt, tp, tpk, bud, none⟩) env) =
      fgSt.base.principals.any (fun x => x.1 == u.val) := by
    simp only [Expr.eval, v, eAny, hu, stPrin, s1Base, s1Fg, smBase, natEq_eval, Env.get_zero',
      Env.get_succ', Ext.step_wk', Ext.refl_wk', keyIndStateToVal, simStateToVal, sig1KeyStToVal,
      List.any_map, Function.comp_def, List.take_of_length_le, List.length_map, hB.principals_le,
      Prod.map, id]
  simp only [Comp.eval, c1]
  by_cases h1 : (fgSt.base.principals.any fun x => x.1 == u.val) = true
  · simp only [h1, ↓reduceIte, sig1KeyActiveStep, Option.isSome_none, Bool.false_eq_true, map_pure,
      Expr.eval, v, hst, rNone, encRS, stVal, keyIndRespToVal, keyIndRenc, Env.get_succ', Ext.step_wk']
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, sig1KeyActiveStep, Option.isSome_none]
    core_simp [hst, hu, saTP, s1Pk, s1Upd, s1Mk, s1Fg, s1Base, s1Target, s1Budget, s1Forgery,
      smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows, stVal, sig1KeyStToVal,
      simStateToVal, s1Prim_eval, List.length_map]
    simp only [unifSigDdh, primSigDdhQ, primQ, sampleScalar32, bind_assoc, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def, encRS, stVal, sig1KeyStToVal, simStateToVal,
      keyIndStateToVal, keyIndRespToVal, keyIndRenc, List.map_cons]
    refine bind_congr fun _ => bind_congr fun _ => ?_
    cases (fgSt.base.principals.length == tp) <;> rfl

private theorem genSpkB_eval (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (sV : Var Γ₁ sig1KeyStTy) (xV : Var Γ₂ (.prod .nat .nat)) (env : Env Δ)
    (st : Sig1KeySimState S) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hs : env.get (Ext.wk sV) = sig1KeyStToVal st) (hx : env.get (Ext.wk xV) = (u.val, j.val))
    (hB : KeyIndListsBounded st.fg.base K) :
    (sig1KeyTargetGenSpkB K sV xV).eval env = encSig1KeyRS <$> sig1KeyTargetGenSpk S u j st := by
  rcases st with ⟨fgSt, tp, tpk, bud, fg⟩; unfold sig1KeyTargetGenSpkB sig1KeyTargetGenSpk
  have c3 : (eAny K (stSpks (s1Base (v sV))) fun e => nat2Eq (.fst (v e)) (v xV)).eval env =
      fgSt.base.spkBundles.any (fun x => x.1.1 == u.val && x.1.2 == j.val) := by
    core_simp [hs, hx, s1Base, s1Fg, smBase, sig1KeyStToVal, simStateToVal, List.take_of_length_le,
      hB.spkBundles_le, Prod.map, id]
  simp only [Comp.eval, c3, nat2_beq]
  by_cases h3 : (fgSt.base.spkBundles.any fun x => x.1.1 == u.val && x.1.2 == j.val) = true
  · simp only [h3, ↓reduceIte, map_pure, Expr.eval, v, hs, rNone, encSig1KeyRS, keyIndRespToVal, keyIndRenc]
  · simp only [h3, Bool.false_eq_true, ↓reduceIte]
    core_simp [hs, hx, s1Base, s1Fg, s1Upd, s1Mk, s1Pk, s1Target, s1Budget, s1Forgery,
      smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows, sig1KeyStToVal, simStateToVal,
      List.take_of_length_le, hB.principals_le, s1Prim_eval, qSigDdhSign_eval]
    rcases hfd : fgSt.base.principals.find? (fun x => x.1 == u.val) with _ | ⟨i, e⟩
    · simp [hfd, encSig1KeyRS, sig1KeyStToVal, simStateToVal, keyIndStateToVal, keyIndRespToVal, keyIndRenc]
    · have hfd' : List.find? (fun x : Nat × SignalPqxdh.PrincipalEntry =>
          (Prod.map id principalEntryToVal x).1 == u.val) fgSt.base.principals = some (i, e) := hfd
      rw [hfd', hfd]
      cases bud with
      | zero => simp [encSig1KeyRS, sig1KeyStToVal, simStateToVal, keyIndStateToVal, keyIndRespToVal, keyIndRenc]
      | succ bud' =>
        simp only [Option.map, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, unifSigDdh,
          sampleScalar32, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def, encSig1KeyRS,
          sig1KeyStToVal, simStateToVal, keyIndStateToVal, bundleV, keyIndRespToVal, keyIndRenc, List.map_cons,
          encodeEC, encodeKEM]; rfl

private theorem initCheckC_eval (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (stV : Var Γ₁ sig1KeyActiveStTy) (xV : Var Γ₂ initQTy) (env : Env Δ)
    (st : Sig1KeyActiveSimState S) (uVal iVal : Nat) (bu : PreKeyBundleInput)
    (hst : env.get (Ext.wk stV) = stVal st) (hx : env.get (Ext.wk xV) = (uVal, (iVal, preKeyBundleToVal bu)))
    (hB : KeyIndListsBounded st.inner.fg.base K) :
    (sig1KeyActiveInitiateCheckC S K stV xV).eval env =
      (do let fg' ← embedPrim (spec := sigAndDdhSpec)
            (extractBundleForgeryActivePrim S st.resolvedPrin? st.inner.targetPk
              st.inner.fg.base.principals st.inner.fg.base.spkBundles bu st.inner.forgery)
          if fg'.isSome then pure (.inl (encRS (.noneResp, { st with inner := { st.inner with forgery := fg' } })))
          else pure (.inr ())) := by
  have hE := extractC_eval S K stV (Γ₂ := preKeyBundleTy :: Δ) .zero (.cons (preKeyBundleToVal bu) env)
    st bu (by simp [hst]) rfl hB
  unfold sig1KeyActiveInitiateCheckC; simp only [letV_eval, bindV, Comp.eval, Expr.eval, v, hx]; rw [hE]
  refine bind_congr fun fg' => ?_
  cases fg' <;> simp [isSomeE, Expr.eval, hst, encRS, stVal, sig1KeyStToVal, rNone, keyIndRespToVal, keyIndRenc]

private theorem delFg_eval (S : Setup) (K : Nat) (st : Sig1KeyActiveSimState S)
    (q : KeyIndQuery S) (hB : FgSimListsBounded st.inner.fg K) :
    (let stV : Var [sig1KeyActiveStTy, keyIndQueryTy] sig1KeyActiveStTy := .zero
     let qV : Var [sig1KeyActiveStTy, keyIndQueryTy] keyIndQueryTy := .succ .zero
     let Δ : List PT := [.unit, .sum S1ARS .unit, sig1KeyActiveStTy, keyIndQueryTy]
     (letV (saInner (v (Δ := Δ) stV)) fun s =>
      letV (.pair (pa2Mk (litB 32 []) (s1Pk (v s)) (litB 32 []) .none (.bool false) .none .none
        (.bool false) .none (.nat 1)) (s1Fg (v s))) fun gdhSt2 =>
      bindV (liftGdhToSigDdh ((gdhHandle2 S K).rename (renamePair gdhSt2 (Ext.wk qV)))) fun r =>
      .ret (.pair (.fst (v r)) (.pair (saTP (v stV)) (s1Upd (v s) (fg := .snd (.snd (v r))))))).eval
       (.cons () (.cons (.inr ()) (.cons (stVal st) (.cons (keyIndQueryToVal q) .nil))))) =
    (fun p => encRS (p.1, { st with inner := { st.inner with fg := p.2 } })) <$>
      embedGdhSigDdh (fgKeyIndStep false S.N_send_tot S.N_spk_tot S K [] st.inner.targetPk q st.inner.fg) := by
  simp only [letV_eval, bindV, Comp.eval, liftGdhToSigDdh_eval, ReductionDsl.Comp.rename_eval,
    pa2Mk, litB_eval, v, Expr.eval, stVal, saTP, saInner, sig1KeyStToVal,
    s1Pk, s1Fg, s1Upd, s1Mk, s1Target, s1Budget, s1Forgery, ReductionDsl.Env.ofRename, renamePair,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
  have hB2 : InBoundsParams2 S (pa2ZeroVal st.inner.targetPk) :=
    _root_.Or.inr ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  have hGdh2 := congrArg (Functor.map (fun r : keyIndRespTy.denote × gdhStateTy.denote => (r.1, r.2.2)))
    (gdhHandle2_eval_map_eq S K (pa2ZeroVal st.inner.targetPk) hB2 (simStateToVal st.inner.fg) q).1
  dsimp only [keyIndCodec] at hGdh2
  rw [show params2ToFlat S (pa2ZeroVal st.inner.targetPk) =
      paramsDhVal S false S.N_send_tot S.N_spk_tot [] st.inner.targetPk from rfl,
    gdhHandle_eval_dh S K false S.N_send_tot S.N_spk_tot [] st.inner.targetPk q st.inner.fg hB] at hGdh2
  have hMap := congrArg embedGdhSigDdh hGdh2
  unfold pa2ZeroVal at hMap
  simp only [encGdhRS, keyIndQueryToVal, map_eq_bind_pure_comp, embedGdhSigDdh_bind, embedGdhSigDdh_pure,
    bind_assoc, Function.comp_def, pure_bind] at hMap ⊢
  calc _ = ((embedGdhSigDdh ((gdhHandle2 S K).eval
        (.cons (([], (st.inner.targetPk, ([], (none, (false, (none, (none, (false, (none, 1))))))))),
          simStateToVal st.inner.fg) (.cons (keyIndQenc q) .nil))) >>=
        fun x : keyIndRespTy.denote × gdhState2Ty.denote => pure (x.1, x.2.2)) >>=
      fun y => pure (y.1, (st.resolvedPrin?, (y.2, (st.inner.targetParty, (st.inner.targetPk,
        (st.inner.signBudget, st.inner.forgery))))))) := by simp only [bind_assoc, pure_bind]
    _ = _ := by rw [hMap]; simp only [bind_assoc, pure_bind, encRS, stVal, sig1KeyStToVal]

private theorem handleC_eval (S : Setup) (K : Nat) (q : KeyIndQuery S)
    (st : Sig1KeyActiveSimState S) (hB : FgSimListsBounded st.inner.fg K) :
    (sig1KeyActiveHandleC S K).eval (.cons (stVal st) (.cons (keyIndQueryToVal q) .nil)) =
      encRS <$> sig1KeyActiveStep S K q st := by
  rcases hfg : st.inner.forgery with _ | fgVal
  · have hIsSome : ∀ qVal : keyIndQueryTy.denote,
        (isSomeE (s1Forgery (saInner (.var .zero)))).eval (.cons (stVal st) (.cons qVal .nil)) = false :=
      fun _ => by simp [isSomeE, s1Forgery, saInner, stVal, sig1KeyStToVal, hfg, Expr.eval]
    simp only [sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, bindV, Comp.eval, v, hIsSome,
      Bool.false_eq_true, ↓reduceIte, Ext.refl_wk']
    have hDel := delFg_eval S K st q hB
    have hDft : sig1KeyActiveStep S K q st = (do
        let (out, fg') ← embedGdhSigDdh (fgKeyIndStep false S.N_send_tot S.N_spk_tot S K [] st.inner.targetPk q st.inner.fg)
        pure (out, { st with inner := { st.inner with fg := fg' } })) →
        (fun p => encRS (p.1, { st with inner := { st.inner with fg := p.2 } })) <$>
          embedGdhSigDdh (fgKeyIndStep false S.N_send_tot S.N_spk_tot S K [] st.inner.targetPk q st.inner.fg) =
        encRS <$> sig1KeyActiveStep S K q st := fun hSt => by
      rw [hSt]; simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    cases q with
    | initPrin u =>
      simp only [caseSumV, Comp.eval, keyIndQueryToVal, keyIndQenc, Expr.eval,
        Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
      rw [initPrinB_eval S K .zero .zero _ st u rfl rfl hfg hB.1]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    | genSPK u j =>
      simp only [caseSumV, Comp.eval, keyIndQueryToVal, keyIndQenc, optNatMatchesE_eval, saTP, saInner,
        stVal, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
      by_cases htgt : optNatMatches st.resolvedPrin? u.val = true
      · simp only [htgt, ↓reduceIte, letV_eval, Comp.eval, Expr.eval, Env.get_zero', Env.get_succ', bind_assoc]
        rw [genSpkB_eval S K .zero .zero _ st.inner u j rfl rfl hB.1]
        simp only [sig1KeyActiveStep, hfg, Option.isSome_none, htgt, Bool.false_eq_true, ↓reduceIte,
          encSig1KeyRS, encRS, stVal, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      · simp only [htgt, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact hDel.trans (hDft (by simp only [sig1KeyActiveStep, hfg, Option.isSome_none, htgt, Bool.false_eq_true, ↓reduceIte]))
    | initiateOPK u i bu | initiateNoOPK u i bu =>
      simp only [caseSumV, Comp.eval, keyIndQueryToVal, keyIndQenc, saTP, saInner, stVal,
        Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
      rw [initCheckC_eval S K .zero .zero _ st u.val i.val bu rfl rfl hB.1]
      simp only [sig1KeyActiveStep, hfg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc,
        map_eq_bind_pure_comp, Function.comp_def]
      refine bind_congr fun fg' => ?_
      by_cases hfg' : fg'.isSome = true
      · simp only [hfg', ↓reduceIte, pure_bind]
      · simp only [hfg', Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact hDel.trans (by simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, hfg])
    | _ =>
      simp only [caseSumV, Comp.eval, keyIndQueryToVal, keyIndQenc, Expr.eval,
        Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', pure_bind]
      exact hDel.trans (hDft (by simp only [sig1KeyActiveStep, hfg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]))
  · have hIsSome : ∀ qVal : keyIndQueryTy.denote,
        (isSomeE (s1Forgery (saInner (.var .zero)))).eval (.cons (stVal st) (.cons qVal .nil)) = true :=
      fun _ => by simp [isSomeE, s1Forgery, saInner, stVal, sig1KeyStToVal, hfg, Expr.eval]
    simp only [sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, bindV, Comp.eval, v, hIsSome,
      ↓reduceIte, pure_bind, Ext.refl_wk']
    simp only [caseSumV, Comp.eval, sig1KeyActiveStep, hfg, Option.isSome_some, ↓reduceIte,
      map_pure, Expr.eval, Env.get_zero', rNone, encRS, stVal, keyIndRespToVal, keyIndRenc]

end

/-! ## Growth bound and `GapSigEufCmaReal` advantage equality -/

private theorem step_grow {S : Setup} (K : Nat) (q : KeyIndQuery S) (st : Sig1KeyActiveSimState S) :
    AllOut (sig1KeyActiveStep S K q st) (fun x => Grow st.inner.fg x.2.inner.fg) := by
  unfold sig1KeyActiveStep; split
  · exact AllOut.pure_of (grow_refl st.inner.fg)
  · have hDel : ∀ q', AllOut
        (embedGdhSigDdh (fgKeyIndStep false S.N_send_tot S.N_spk_tot S K [] st.inner.targetPk q' st.inner.fg) >>=
          fun p => pure (p.1, { st with inner := { st.inner with fg := p.2 } }))
        (fun x => Grow st.inner.fg x.2.inner.fg) := fun q' x hx => by
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟨_, _⟩, hmem, rfl⟩
      exact AllOut_embedGdhSigDdh (fgKeyIndStep_grow false S.N_send_tot S.N_spk_tot K [] st.inner.targetPk q' st.inner.fg) _ hmem
    cases q with
    | initPrin _ =>
      dsimp only; split
      · exact AllOut.pure_of (grow_refl _)
      · exact AllOut.bind_of fun _ => AllOut.bind_of fun _ => AllOut.pure_of (by simp only [Grow, List.length_cons]; omega)
    | genSPK u j =>
      dsimp only; split
      · intro x hx
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, _⟩, hmem, rfl⟩
        have hTgt : AllOut (sig1KeyTargetGenSpk S u j st.inner) (fun x => Grow st.inner.fg x.2.fg) := by
          unfold sig1KeyTargetGenSpk; split
          · exact AllOut.pure_of (grow_refl _)
          · split
            · split
              · exact AllOut.pure_of (grow_refl _)
              · exact AllOut.bind_of fun _ => AllOut.bind_of fun _ => AllOut.bind_of fun _ =>
                  AllOut.bind_of fun _ => AllOut.bind_of fun _ => AllOut.bind_of fun _ =>
                  AllOut.pure_of (by simp only [Grow, List.length_cons]; omega)
            · exact AllOut.pure_of (grow_refl _)
        exact hTgt _ hmem
      · exact hDel _
    | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
      dsimp only; refine AllOut.bind_of fun _ => ?_; split
      · exact AllOut.pure_of (grow_refl _)
      · exact hDel _
    | _ => exact hDel _

private theorem dsl_eval_eq (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    (sigKeyInd1KeyActiveDslProg S b).eval (fun _ => A.1.run) pk = (sigReductionKeyInd1KeyActive S b A).run pk := by
  have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ KeyIndQuery S => q.isRight = true) b.q_total := by
    obtain ⟨_, _, _, h, _⟩ := A.2; convert h using 1; funext q; cases q <;> rfl
  simp only [CostedReduction.eval, CostedReduction.impl, sigKeyInd1KeyActiveDslProg,
    sigReductionKeyInd1KeyActive, sigReductionKeyInd1KeyActiveRunAt, bindV, Comp.eval,
    s1Prim_eval, sIndex_eval, sBool_eval, emptySimE_eval (S := S), s1Mk, v, Expr.eval,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', bind_assoc, pure_bind]
  refine bind_congr fun k => bind_congr fun secb => ?_
  let n_id := activeIdCount S b.q_on
  let targetOrd := if n_id = 0 then b.q_total + 1 else k
  have hOrd : (if n_id = 0 then Expr.nat (O := pqxdhOps) (b.q_total + 1) else Expr.var Var.zero.succ).eval
      (.cons (t := .bool) secb (.cons (t := .nat) k (.cons (t := B 32) pk .nil))) = targetOrd := by
    by_cases hn : n_id = 0 <;> simp [hn, targetOrd, Expr.eval]
  rw [hOrd]
  refine simulateQ_handlerImpl_bind_eq_runWithSigDdhStep_bind (C := keyIndCodec S) (σ := sig1KeyActiveStTy) (α := Bool)
    (sig1KeyActiveHandleC S b.q_total) (sig1KeyActiveStep S b.q_total) stVal
    (fun n st => Inv b.q_total n st.inner.fg) (fun n st h => Inv.mono b.q_total n st.inner.fg h)
    (fun n q st h => by
      dsimp only [keyIndCodec, keyIndQueryToVal]
      rw [handleC_eval S b.q_total q st (Inv.bnd b.q_total (n + 1) st.inner.fg h)]
      simp only [encRS, keyIndRespToVal, keyIndRdec_keyIndRenc, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind])
    (fun n q st h x hx => Inv.of_grow b.q_total n st.inner.fg x.2.inner.fg h (step_grow b.q_total q st x hx))
    (fun p => pure ((eCaseOpt (s1Forgery (saInner (.var .zero))) (.pair (litB 1569 []) (litB 64 [])) fun fg => v fg).eval
      (.cons p.2 (.cons (t := .bool) p.1 .nil))))
    (fun p => pure (p.2.inner.forgery.getD ([], [])))
    (fun _ st _ => by rcases hfg : st.inner.forgery with _ | _ <;> simp [eCaseOpt, s1Forgery, saInner,
      stVal, sig1KeyStToVal, hfg, litB_eval, Expr.eval, v])
    A.1.run b.q_total hA (Sig1KeyActiveSimState.empty S b secb targetOrd pk) (Inv.empty S b.q_total secb)

/-- `GapSigEufCmaReal` advantage equality between `(pqxdhKeyInd1KeyActiveCostedSims S).eval.sig b A`
    and `sigReductionKeyInd1KeyActive S b A`. -/
theorem gapSigEufCmaReal_sigKeyInd1KeyActiveAtomicProg_eq (S : Setup) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    GapSigEufCmaReal P P.isValidDhTriple ((pqxdhKeyInd1KeyActiveCostedSims S).eval.sig b A) =
      GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) := by
  have hEq : (pqxdhKeyInd1KeyActiveCostedSims S).eval.sig b A = sigReductionKeyInd1KeyActive S b A := by
    dsimp only [KeyIndCostedReductionFamily.eval, pqxdhKeyInd1KeyActiveCostedSims]
    cases h : sigReductionKeyInd1KeyActive S b A with
    | mk run q_sig q_ddh q_prim =>
      have hq : q_sig = 2 * min S.N_spk_tot S.N_recv ∧ q_ddh = gdhQueryBudget S b ∧ q_prim = gdhPrimQueryBudget S b := by
        injection h with _ h1 h2 h3; exact ⟨h1.symm, h2.symm, h3.symm⟩
      have hrun : (fun pk => (sigKeyInd1KeyActiveAtomicProg S b).eval (fun _ => A.1.run) pk) = run := by
        funext pk; rw [sigActiveAtomic_eval_eq S b _ pk, dsl_eval_eq S b A pk, h]
      rw [hq.1, hq.2.1, hq.2.2, hrun]
  rw [hEq]

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigEval
