/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhStep -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.TwoKeyAndAuthGames
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhStepInit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.ReductionDsl.Size
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Handler and Extractor Dispatch Equivalence for `fgKeyIndGapDhProg`

Proves that `gdhHandle` and `gdhFinish` evaluate to the shallow per-mode `GapDH` simulator steps
and CDH extractors, and establishes syntactic size/cost bounds and `evalDist` equivalence for
the tuple-keyed variant `fgKeyIndGapDh2Prog`.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh
open SignalPqxdh.Security.FgGapDh.Ik SignalPqxdh.Security.FgGapDh.Opk
open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh.LegacyCosted
open OracleSpec OracleComp
open scoped ENNReal

namespace SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
open SignalPqxdh.Security.ReductionDsl.KeyInd

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Env.get Ext.wk

/-! ## Parameter Tuple Values -/

@[expose] def paramsDhVal (S : Setup) (useDh1 : Bool) (tIdx spkIdx : Nat) (U V : Bytes) :
    paramsTy.denote :=
  (U, (V, (U, (useDh1, (tIdx, (useDh1, (tIdx, (spkIdx, (false, (S.N_opk_tot,
    if useDh1 then 0 else 1))))))))))

@[expose] def paramsIkVal (S : Setup) (tIdx pIdx : Nat) (U V : Bytes) : paramsTy.denote :=
  (U, (V, (V, (true, (pIdx, (false, (tIdx, (S.N_spk_tot, (false, (S.N_opk_tot, 2))))))))))

@[expose] def paramsOpkVal (S : Setup) (tIdx oIdx : Nat) (U V : Bytes) : paramsTy.denote :=
  (U, (V, (U, (false, (S.N_id, (false, (tIdx, (S.N_spk_tot, (true, (oIdx, 3))))))))))

@[simp] theorem initParamsDh_eval (S : Setup) {Γ : List PT}
    (useDh1 : Expr pqxdhOps Γ .bool) (tIdx spkIdx : Expr pqxdhOps Γ .nat)
    (U V : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (initParamsDh S useDh1 tIdx spkIdx U V).eval env =
      paramsDhVal S (useDh1.eval env) (tIdx.eval env) (spkIdx.eval env) (U.eval env) (V.eval env) := by
  simp [initParamsDh, paMk, paramsDhVal, Expr.eval]

@[simp] theorem initParamsIk_eval (S : Setup) {Γ : List PT}
    (tIdx pIdx : Expr pqxdhOps Γ .nat) (U V : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (initParamsIk S tIdx pIdx U V).eval env =
      paramsIkVal S (tIdx.eval env) (pIdx.eval env) (U.eval env) (V.eval env) := by
  simp [initParamsIk, paMk, paramsIkVal, Expr.eval]

@[simp] theorem initParamsOpk_eval (S : Setup) {Γ : List PT}
    (tIdx oIdx : Expr pqxdhOps Γ .nat) (U V : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (initParamsOpk S tIdx oIdx U V).eval env =
      paramsOpkVal S (tIdx.eval env) (oIdx.eval env) (U.eval env) (V.eval env) := by
  simp [initParamsOpk, paMk, paramsOpkVal, Expr.eval]

/-! ## `wrapSim` Simplification -/

@[simp] theorem wrapSim_eval {S : Setup} {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (paV : Var Γ₁ paramsTy) (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy))
    (env : Env Δ) (pa : paramsTy.denote) (m : OracleComp GdhSimSpec (KeyIndResponse × FgKeyIndSimState S))
    (hpa : env.get (Ext.wk paV) = pa) (hc : c.eval env = encSimRS <$> m) :
    (wrapSim paV c).eval env = encGdhRS pa <$> m := by
  unfold wrapSim
  simp only [bindV, Comp.eval, v, Expr.eval, Env.get, Ext.step_wk', Ext.refl_wk', hc, hpa,
    map_eq_bind_pure_comp, bind_assoc]; rfl

private theorem eval_letV_fst0 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β τ : PT}
    (k : Var (α :: (.prod α β) :: Γ) α → Comp pqxdhOps I (α :: (.prod α β) :: Γ) τ)
    (a : α.denote) (b : β.denote) (ρ : Env Γ) :
    (letV (.fst (v (.zero : Var ((.prod α β) :: Γ) (.prod α β)))) k).eval (.cons (a, b) ρ) =
      (k .zero).eval (.cons a (.cons (a, b) ρ)) := by
  rw [letV_eval]; rfl

private theorem eval_letV_snd1 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {γ α β τ : PT}
    (k : Var (β :: γ :: (.prod α β) :: Γ) β → Comp pqxdhOps I (β :: γ :: (.prod α β) :: Γ) τ)
    (c : γ.denote) (a : α.denote) (b : β.denote) (ρ : Env Γ) :
    (letV (.snd (v (.zero : Var ((.prod α β) :: Γ) (.prod α β)))) k).eval (.cons c (.cons (a, b) ρ)) =
      (k .zero).eval (.cons b (.cons c (.cons (a, b) ρ))) := by
  rw [letV_eval]; rfl

private theorem eval_letV_smBase0 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {τ : PT}
    (k : Var (keyIndStateTy :: simTy :: Γ) keyIndStateTy →
      Comp pqxdhOps I (keyIndStateTy :: simTy :: Γ) τ)
    (sm : simTy.denote) (ρ : Env Γ) :
    (letV (smBase (v (.zero : Var (simTy :: Γ) simTy))) k).eval (.cons sm ρ) =
      (k .zero).eval (.cons sm.1 (.cons sm ρ)) := by
  rw [letV_eval]; rfl

private theorem eval_caseSumV_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β τ : PT} (e : Expr pqxdhOps Γ (.sum α β)) (a : α.denote)
    (cL : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) τ)
    (cR : Var (β :: Γ) β → Comp pqxdhOps I (β :: Γ) τ) (ρ : Env Γ)
    (he : e.eval ρ = Sum.inl a) :
    (caseSumV e cL cR).eval ρ = (cL .zero).eval (.cons a ρ) := by
  simp only [caseSumV, Comp.eval, he]

private theorem eval_caseSumV_inr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β τ : PT} (e : Expr pqxdhOps Γ (.sum α β)) (b : β.denote)
    (cL : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) τ)
    (cR : Var (β :: Γ) β → Comp pqxdhOps I (β :: Γ) τ) (ρ : Env Γ)
    (he : e.eval ρ = Sum.inr b) :
    (caseSumV e cL cR).eval ρ = (cR .zero).eval (.cons b ρ) := by
  simp only [caseSumV, Comp.eval, he]

/-! ## Full Query Handler Dispatch -/

theorem gdhHandle_eval_step (S : Setup) (K : Nat) (pa : paramsTy.denote)
    (q : KeyIndQuery S) (st : FgKeyIndSimState S) (hB : FgSimListsBounded st K) :
    (gdhHandle S K).eval (.cons (pa, simStateToVal st) (.cons (keyIndQueryToVal q) .nil)) =
      encGdhRS pa <$>
        match q with
        | .initPrin u =>
          fgKeyIndStep pa.2.2.2.1 pa.2.2.2.2.1 pa.2.2.2.2.2.2.2.1 S K pa.2.2.1 pa.2.1 (.initPrin u) st
        | .genOPK u j o =>
          if pa.2.2.2.2.2.2.2.2.1 then fgGenOPKGdhOpk pa.2.2.2.2.2.2.2.2.2.1 S pa.2.1 u j o st
          else fgKeyIndStep pa.2.2.2.2.2.1 pa.2.2.2.2.2.2.1 pa.2.2.2.2.2.2.2.1 S K pa.1 pa.2.1 (.genOPK u j o) st
        | .acceptOPK k j o hdr =>
          if pa.2.2.2.2.2.2.2.2.1 then fgRunAcceptOPKGdhOpk S K k j o hdr st else fgRunAcceptOPKGdh S K k j o hdr st
        | q => fgKeyIndStep pa.2.2.2.2.2.1 pa.2.2.2.2.2.2.1 pa.2.2.2.2.2.2.2.1 S K pa.1 pa.2.1 q st := by
  cases q <;> (
    dsimp only [gdhHandle, keyIndQueryToVal, keyIndQenc]
    rw [eval_letV_fst0, eval_letV_snd1, eval_letV_smBase0]
    repeat rw [eval_caseSumV_inr _ _ _ _ _ rfl]
    try rw [eval_caseSumV_inl _ _ _ _ _ rfl])
  · exact wrapSim_eval _ _ _ pa _ rfl (initPrinGdhB_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ rfl)
  · exact corruptGdh_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ rfl
  · exact wrapSim_eval _ _ _ pa _ rfl (genSpkGdhB_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ _ rfl)
  · exact wrapSim_eval _ _ _ pa _ rfl (genOpkGdhB_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ _ _ rfl)
  · exact wrapSim_eval _ _ _ pa _ rfl (initiateOpkGdhB_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ _ _ rfl)
  · exact wrapSim_eval _ _ _ pa _ rfl (initiateNoOpkGdhB_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ _ _ rfl)
  · cases hOpk : pa.2.2.2.2.2.2.2.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact wrapSim_eval _ _ _ pa _ rfl (acceptOpkGdhB_eval_dh S K _ _ _ _ pa st rfl rfl rfl hB _ _ _ _ _ rfl hOpk)
    · simp only [↓reduceIte]
      exact wrapSim_eval _ _ _ pa _ rfl (acceptOpkGdhB_eval_opk S K _ _ _ _ pa st rfl rfl rfl hB _ _ _ _ _ rfl hOpk)
  · exact wrapSim_eval _ _ _ pa _ rfl (acceptNoOpkGdhB_eval S K _ _ _ st rfl rfl hB _ _ _ _ _ rfl)
  · exact testGdh_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ rfl
  · exact wrapSim_eval _ _ _ pa _ rfl (roParsedC_eval K _ _ _ st _ rfl rfl hB)
  · simp only [rNone]
    rfl
  · exact revealGdh_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ rfl
  · exact wrapSim_eval _ _ _ pa _ rfl (registerGdhB_eval S _ _ _ _ pa st rfl rfl _ _ rfl)
  · exact revealSpkGdh_eval S K _ _ _ _ pa st rfl rfl rfl hB _ _ _ rfl

/-- `gdhHandle` under `paramsDhVal` evaluates to `fgKeyIndStep`. -/
theorem gdhHandle_eval_dh (S : Setup) (K : Nat) (useDh1 : Bool) (tIdx spkIdx : Nat)
    (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyIndSimState S) (hB : FgSimListsBounded st K) :
    (gdhHandle S K).eval (.cons (paramsDhVal S useDh1 tIdx spkIdx U V,
      simStateToVal st) (.cons (keyIndQueryToVal q) .nil)) =
      encGdhRS (paramsDhVal S useDh1 tIdx spkIdx U V) <$> fgKeyIndStep useDh1 tIdx spkIdx S K U V q st := by
  rw [gdhHandle_eval_step S K _ q st hB]
  cases q <;> rfl

/-- `gdhHandle` under `paramsIkVal` evaluates to `fgKeyIndStepIk`. -/
theorem gdhHandle_eval_ik (S : Setup) (K : Nat) (tIdx pIdx : Nat)
    (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyIndSimState S) (hB : FgSimListsBounded st K) :
    (gdhHandle S K).eval (.cons (paramsIkVal S tIdx pIdx U V, simStateToVal st) (.cons (keyIndQueryToVal q) .nil)) =
      encGdhRS (paramsIkVal S tIdx pIdx U V) <$> fgKeyIndStepIk tIdx pIdx S K U V q st := by
  rw [gdhHandle_eval_step S K _ q st hB]
  cases q <;> rfl

/-- `gdhHandle` under `paramsOpkVal` evaluates to `fgKeyIndStepOpk`. -/
theorem gdhHandle_eval_opk (S : Setup) (K : Nat) (tIdx oIdx : Nat)
    (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyIndSimState S) (hB : FgSimListsBounded st K) :
    (gdhHandle S K).eval (.cons (paramsOpkVal S tIdx oIdx U V, simStateToVal st) (.cons (keyIndQueryToVal q) .nil)) =
      encGdhRS (paramsOpkVal S tIdx oIdx U V) <$> fgKeyIndStepOpk tIdx oIdx S K U V q st := by
  rw [gdhHandle_eval_step S K _ q st hB]
  cases q <;> rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Env.get Ext.wk
end

/-! ## Extractor Equivalence -/

@[expose] def findMapStep {α : Type} (f : α → OracleComp GdhSimSpec Bytes) (U V : Bytes) (x : α)
    (acc : Option Bytes) : OracleComp GdhSimSpec (Option Bytes) :=
  match acc with
  | none => do let z ← f x; let ok ← ddhGdhQ U V z; pure (if ok then some z else none)
  | some _ => pure acc

theorem foldML_findMapStep_some {α : Type} (f : α → OracleComp GdhSimSpec Bytes) (U V : Bytes)
    (z : Bytes) (L : List α) : foldML (findMapStep f U V) (some z) L = pure (some z) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [foldML, findMapStep, pure_bind, ih]

theorem foldML_findMapStep {α : Type} (f : α → OracleComp GdhSimSpec Bytes) (U V : Bytes) (L : List α) :
    foldML (findMapStep f U V) none L = findMapMGdh f U V L := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
    simp only [foldML, findMapStep, findMapMGdh, bind_assoc]
    exact bind_congr fun _ => bind_congr fun ok => by
      cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ih, foldML_findMapStep_some]

theorem mem_support_mapML_length {α β : Type} (f : α → OracleComp GdhSimSpec β) (L : List α)
    (ys : List β) (h : ys ∈ support (mapML f L)) : ys.length = L.length := by
  induction L generalizing ys with
  | nil =>
    simp only [mapML] at h
    change ys ∈ support (pure [] : OracleComp GdhSimSpec (List β)) at h
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl
  | cons x xs ih =>
    simp only [mapML] at h
    change ys ∈ support (f x >>= fun y => mapML f xs >>= fun zs => pure (y :: zs)) at h
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
    obtain ⟨_, _, zs, hzs, rfl⟩ := h
    simp [ih zs hzs]

theorem foldML_map {α α' β : Type} (g : α' → α) (f : α → β → OracleComp GdhSimSpec β) (b : β) (L : List α') :
    foldML f b (L.map g) = foldML (fun x acc => f (g x) acc) b L := by
  induction L generalizing b with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, foldML, ih]

theorem spkPowsGdh_eq (L : List ((Nat × Nat) × SpkBundleEntry)) :
    spkPowsGdh L = mapML
      (fun x : (Ty.prod (.prod .nat .nat) spkBundleEntryTy).denote => do
        let w ← embedPrim (spec := gapDhOracleSpec) (primQ (.pow8 x.2.2.1)); pure (x.2.1, w))
      (L.map (Prod.map id spkBundleEntryToVal)) := by
  induction L with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨_, _⟩ := x
    simp only [spkPowsGdh, List.map_cons, mapML, ih, bind_assoc, pure_bind]
    rfl

theorem gPrim_qX25519_pair_eval {Γ : List PT} (a b : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (gPrim (qX25519 (.pair a b))).eval env = primGdhQ (.x25519 (a.eval env) (b.eval env)) := by
  simp only [gPrim_eval, qX25519_eval, Expr.eval]
  rfl

theorem respDh1CandC_eval (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spksV : Var Γ₁ (.list (.prod (.prod .nat .nat) spkBundleEntryTy))) (rV : Var Γ₂ keyIndRespEntryTy)
    (env : Env Δ) (spks : List ((Nat × Nat) × SpkBundleEntry)) (r : KeyIndRespEntry S)
    (hspks : env.get (Ext.wk spksV) = spks.map (Prod.map id spkBundleEntryToVal))
    (hr : env.get (Ext.wk rV) = keyIndRespEntryToVal r) (hlen : spks.length ≤ K) :
    (respDh1CandC S K spksV rV).eval env = respDh1CandGdh S spks r := by
  unfold respDh1CandC respDh1CandGdh
  rw [gPrim_qX25519_pair_eval]
  let fo := (spks.take S.N_dh).find? (fun x => x.1 == respBundleKey r.sid)
  have h1 : (eCaseOpt (eFind (min K S.N_dh) (v spksV) fun sb =>
      nat2Eq (.fst (v sb)) (respBundleKeyE (reSid (v rV)))) (litB 32 []) fun sb => sbSpkSk (.snd (v sb))).eval env =
      (match fo with | some (_, b) => b.spkSk | none => []) := by
    dsimp only [eCaseOpt, eFind, litB_eval, sbSpkSk, v, Expr.eval, Env.get, Ext.step_wk', Ext.refl_wk']
    have hfind : List.find? (fun x =>
      (nat2Eq (Expr.var Var.zero).fst (respBundleKeyE (reSid (Expr.var (Ext.wk rV).succ)))).eval (Env.cons x env))
        (List.take (min K S.N_dh) (env.get (Ext.wk spksV))) = Option.map (Prod.map id spkBundleEntryToVal) fo := by
      rw [hspks, ← List.map_take, take_minK, List.take_of_length_le hlen, List.find?_map]
      congr 2
      funext ⟨idx, b⟩
      simp only [Function.comp_def, nat2Eq, Expr.eval, natEq_eval, Env.get_zero', Prod.map_fst, id_eq]
      rw [respBundleKeyE_eval _ _ r.sid (by simp only [Expr.eval, Env.get_succ', hr, keyIndRespEntryToVal]),
        ← nat2_beq]
    rw [hfind]
    clear hfind
    rcases fo with _ | ⟨_, _⟩ <;> rfl
  have h2 : (hdIkAPk (reHdr (v rV))).eval env = r.hdr.ikAPk := by
    simp only [v, Expr.eval, hr, keyIndRespEntryToVal, hdrV]
  rw [h1, h2]
  rfl

macro "finish_simp" : tactic => `(tactic| gdh_simp [gdhFinish, logFindC, extractMode0C,
    spkPowsC, lookupFromPowsE, initDh1CandC, findMapStepC,
    extractCdh2FromAdvRoLog, extractCdh4FromAdvRoLog, extractCdhFromAdvRoLog,
    extractCdhFromSimState, FgGapDh.extractDh2, FgGapDh.extractDh3, FgGapDh.extractDh4,
    List.map_take, Nat.reduceBEq, Bool.false_eq_true, List.take_take, min_self])

local macro "finish_mode_tac" hmode:ident : tactic =>
  `(tactic| (
    simp only [simStateToVal]; generalize keyIndStateToVal _ = b
    finish_simp; simp only [$hmode:ident, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact congrArg (fun h => _ >>= h) (funext fun o => by cases o <;> rfl)))

theorem gdhFinish_eval_mode2 (S : Setup) (K : Nat) (a : Bool) (pa : paramsTy.denote)
    (st : FgKeyIndSimState S) (hmode : pa.2.2.2.2.2.2.2.2.2.2 = 2) :
    (gdhFinish S K).eval (.cons (pa, simStateToVal st) (.cons a .nil)) =
      extractCdh2FromAdvRoLog K pa.1 pa.2.1 st.advRoLog := by finish_mode_tac hmode

theorem gdhFinish_eval_mode3 (S : Setup) (K : Nat) (a : Bool) (pa : paramsTy.denote)
    (st : FgKeyIndSimState S) (hmode : pa.2.2.2.2.2.2.2.2.2.2 = 3) :
    (gdhFinish S K).eval (.cons (pa, simStateToVal st) (.cons a .nil)) =
      extractCdh4FromAdvRoLog K pa.1 pa.2.1 st.advRoLog := by finish_mode_tac hmode

theorem gdhFinish_eval_mode1 (S : Setup) (K : Nat) (a : Bool) (pa : paramsTy.denote)
    (st : FgKeyIndSimState S) (hmode : pa.2.2.2.2.2.2.2.2.2.2 = 1) :
    (gdhFinish S K).eval (.cons (pa, simStateToVal st) (.cons a .nil)) =
      extractCdhFromSimState S false K pa.1 pa.2.1 st := by finish_mode_tac hmode

theorem gdhFinish_eval_mode0 (S : Setup) (K : Nat) (a : Bool) (pa : paramsTy.denote)
    (st : FgKeyIndSimState S) (hmode : pa.2.2.2.2.2.2.2.2.2.2 = 0)
    (hPows : st.advKeyPows.length ≤ K) (hB : KeyIndListsBounded st.base K) :
    (gdhFinish S K).eval (.cons (pa, simStateToVal st) (.cons a .nil)) =
      extractCdhFromSimState S true K pa.1 pa.2.1 st := by
  simp only [simStateToVal, keyIndStateToVal]
  finish_simp
  simp only [hmode, beq_self_eq_true, ↓reduceIte]
  refine bind_congr fun o => ?_
  rcases o with _ | z
  swap
  · rfl
  simp only [spkPowsGdh_eq, List.map_take]
  simp only [← List.map_take, take_minK, List.take_of_length_le hB.spkBundles_le,
    List.take_of_length_le hB.sessions_le, List.take_of_length_le hB.respSessions_le]
  simp only [List.map_take]
  refine bind_congr_of_forall_mem_support _ fun pows hpows => ?_
  have hlen := mem_support_mapML_length _ _ _ hpows
  simp only [List.length_take, List.length_map] at hlen
  have hsl := hB.spkBundles_le
  rw [List.take_of_length_le (by omega : pows.length ≤ min K S.N_dh), List.take_of_length_le (by
    omega : st.advKeyPows.length ≤ K)]
  simp only [← List.map_take, foldML_map, ← foldML_findMapStep]
  congr 1
  · congr 1
    funext x acc
    cases acc
    · simp only [findMapStep, initDh1CandWithPowsGdh, lookupSpkSkFromPows, primGdhQ, bind_assoc]
      refine bind_congr fun w => ?_
      cases List.find? (fun x => x.2 == w) pows with
      | some _ => rfl
      | none => cases List.find? (fun x => x.2 == w) st.advKeyPows <;> rfl
    · rfl
  · funext o
    cases o
    · simp only
      congr 1
      · congr 1
        funext r acc
        cases acc
        · rw [respDh1CandC_eval S K _ _ _ st.base.spkBundles r rfl rfl hB.spkBundles_le]
          rfl
        · rfl
      · funext o
        cases o <;> rfl
    · rfl

/-! ## Tuple-Keyed Program (`fgKeyIndGapDh2Prog`) Bounds & Equivalence -/

section TupleKeyedProg

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] gapDhDdhOracle

/-! ### Syntactic Query Bounds (`wDdhGdh` and `wPrimGdh`) -/

@[simp] private theorem wrapBase2_chal {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queries wDdhGdh wsZero = 0 := by simp [wrapBase2, Comp.queries]

@[simp] private theorem wrapSim2_chal {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty) (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queries wDdhGdh wsZero = c.queries wDdhGdh wsZero := by simp [wrapSim2, Comp.queries]

@[simp] private theorem wrapBase2_primUB {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queriesUB wPrimGdh wsZero = c.queriesUB wPrimBase wsZeroBase := by
  simp [wrapBase2, bindV_queriesUB, gPrim_queriesUB_wPrimGdh, Comp.queriesUB]

@[simp] private theorem wrapSim2_primUB {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty) (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queriesUB wPrimGdh wsZero = c.queriesUB wPrimGdh wsZero := by
  simp [wrapSim2, bindV_queriesUB, Comp.queriesUB]

private theorem fgKeyIndGapDh2Prog_init_queries_zero (w : pqGapDhIface.Tag → ℕ) (S : Setup) (K : Nat) :
    (fgKeyIndGapDh2Prog S K).init.queries w wsZero = 0 := by
  have hSI : ∀ {Δ} N, (gPrim (sIndex (Γ := Δ) N)).queries w wsZero = 0 := fun _ => by
    rw [gPrim, liftBase_queries]
    simp [sIndex, Comp.queries, wsZero]
  have hSB : ∀ {Δ}, (gPrim (sBool (Γ := Δ))).queries w wsZero = 0 := fun {_} => by
    rw [gPrim, liftBase_queries]
    simp [sBool, Comp.queries, wsZero]
  have hBern : ∀ {Δ} A B, (bernoulliRatioGdhC (Δ := Δ) A B).queries w wsZero = 0 := fun _ _ => by
    unfold bernoulliRatioGdhC
    split_ifs <;> simp [hSI, Comp.queries]
  have hCh : ∀ {Γ₁ Δ α} [Ext Γ₁ Δ] w1 w2 (c1 c2 : ∀ {Δ'} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α),
      (∀ {Δ'} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).queries w wsZero = 0) →
      (∀ {Δ'} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).queries w wsZero = 0) →
      (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).queries w wsZero = 0 := fun _ _ _ _ h1 h2 => by
    unfold chooseArm2C
    split_ifs
    exacts [h2, h1, by simp [bindV_queries, hBern, Comp.queries, h1, h2]]
  have hC : ∀ {Δ}, (samplePrin2C S (Δ := Δ)).queries w wsZero = 0 ∧ (sampleSpkPair2C S (Δ := Δ)).queries w wsZero =
    0 ∧
      (sampleOpkTriple2C S (Δ := Δ)).queries w wsZero = 0 ∧ (sampleSendOpkTarget2C S (Δ := Δ)).queries w wsZero = 0 ∧
      (sampleSendNoOpkTarget2C S (Δ := Δ)).queries w wsZero = 0 := fun {_} =>
    ⟨by unfold samplePrin2C; split_ifs <;> simp [hSI, Comp.queries],
     by
       unfold sampleSpkPair2C
       split_ifs <;> simp [hSI, Comp.queries],
     by
       unfold sampleOpkTriple2C
       split_ifs <;> simp [hSI, Comp.queries],
     by
       unfold sampleSendOpkTarget2C
       split_ifs <;> simp [hSI, Comp.queries],
     by unfold sampleSendNoOpkTarget2C; split_ifs <;> simp [hSI, Comp.queries]⟩
  have hST : ∀ {Δ}, (sampleSendTarget2C S (Δ := Δ)).queries w wsZero = 0 := fun {_} => by
    unfold sampleSendTarget2C
    split_ifs
    exacts [by simp [Comp.queries], hCh _ _ _ _ (fun {_} [_] => hC.2.2.2.1) (fun {_} [_] => hC.2.2.2.2)]
  have hP : ∀ {Γ₁ Δ} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32))), (initParams2C S (Δ := Δ) uv).queries w wsZero =
    0 := fun _ => by
    unfold initParams2C
    split_ifs
    · simp [Comp.queries]
    · exact hCh _ _ _ _
        (fun {_} [_] => hCh _ _ _ _ (fun {_} [_] => by simp [bindV_queries, hC.1, hC.2.1,
          Comp.queries]) (fun {_} [_] => by simp [bindV_queries, hST, hC.2.1, Comp.queries]))
        (fun {_} [_] => hCh _ _ _ _ (fun {_} [_] => by simp [bindV_queries, hST, hC.1,
          Comp.queries]) (fun {_} [_] => by simp [bindV_queries, hC.2.2.2.1, hC.2.2.1, Comp.queries]))
  simp [fgKeyIndGapDh2Prog, initAdv4_2, bindV_queries, letV_queries, hP, hSB, Comp.queries]

theorem fgKeyIndGapDh2Prog_init_chalQueries (S : Setup) (K : Nat) :
    (fgKeyIndGapDh2Prog S K).init.queries wDdhGdh wsZero = 0 := fgKeyIndGapDh2Prog_init_queries_zero wDdhGdh S K

theorem fgKeyIndGapDh2Prog_init_primQueries (S : Setup) (K : Nat) :
    (fgKeyIndGapDh2Prog S K).init.queries wPrimGdh wsZero = 0 := fgKeyIndGapDh2Prog_init_queries_zero wPrimGdh S K

theorem gdhHandle2_chalQueries (S : Setup) (K : Nat) : (gdhHandle2 S K).queries wDdhGdh wsZero = 4 * K := by
  simp [gdhHandle2, initPrinGdh2B, genSpkGdh2B, genOpkGdh2B, initiateGdh2B, finishAcceptGdhC,
    acceptOpkGdh2B, acceptNoOpkGdhB, roParsedC, roRawFallbackC, registerGdhB, Comp.queries]

theorem gdhFinish2_chalQueries (S : Setup) (K : Nat) :
    (gdhFinish2 S K).queries wDdhGdh wsZero = K + (min K S.N_dh) + (min K S.N_sess_tot) := by
  simp only [gdhFinish2, extractMode0_2C, logFind2C, spkPowsC, findMapStep2C, initDh1CandC, respDh1CandC,
    letV_queries, bindV_queries, caseOptV_queries, findMV_queries, mapMV_queries, foldMV_queries,
    ddhQ_queries_wDdhGdh, gPrim_queries_wDdhGdh, Comp.queries, Nat.mul_one, Nat.mul_zero,
    Nat.add_zero, Nat.zero_add, Nat.max_zero, max_self]; omega

theorem gdhHandle2_primUB (S : Setup) (K : Nat) :
    (gdhHandle2 S K).queriesUB wPrimGdh wsZero = 153 + 72 * (min K S.N_dh) + 16 * (min K S.N_sess_tot) := by
  simp only [gdhHandle2, initPrinGdh2B, corruptB, genSpkGdh2B, genOpkGdh2B, initiateGdh2B, finishAcceptGdhC,
    acceptOpkGdh2B, acceptNoOpkGdhB, testB, roParsedC, roRawFallbackC, revealB, registerGdhB, revealSpkB,
    wrapBase2_primUB, wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, caseSumV_queriesUB,
    gPrim_queriesUB_wPrimGdh, koskBundleOkPowsC_primUB, koskSenderOkPowsC_primUB, resolveSigPkC_primUB,
    lookupSpkSkC_primUB, honestPeerC_primUB, checkProvC_primUB, findHonestC_primUB, chooseInitRandC_primUB,
    chooseRespRandC_primUB, computePosC_primUB, computeOptPosInitC_primUB, mkSecretPosC_primUB, fgPatchC_primUB,
    sBytes32_queriesUB, sRandom64_queriesUB, sDrKey96_queriesUB, qX25519_queriesUB, qX25519Base_queriesUB,
    qIsCanonical_queriesUB, qPow8_queriesUB, qSigPkGen_queriesUB, qSigSign_queriesUB, qSigVerify_queriesUB,
    qKemKeyGen_queriesUB, qKemEncaps_queriesUB, qKemDecaps_queriesUB, Comp.queriesUB]; ring

theorem gdhFinish2_primUB (S : Setup) (K : Nat) :
    (gdhFinish2 S K).queriesUB wPrimGdh wsZero = 3 * (min K S.N_dh) + (min K S.N_sess_tot) := by
  simp only [gdhFinish2, extractMode0_2C, logFind2C, spkPowsC, findMapStep2C, initDh1CandC, respDh1CandC,
    letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, findMV_queriesUB, mapMV_queriesUB, foldMV_queriesUB,
    ddhQ_queriesUB_wPrimGdh, gPrim_queriesUB_wPrimGdh, qPow8_queriesUB, qX25519_queriesUB, Comp.queriesUB]; ring

theorem gdhHandle2_primQueries_le (S : Setup) (K : Nat) :
    (gdhHandle2 S K).queries wPrimGdh wsZero ≤ 153 + 72 * S.N_dh + 16 * S.N_sess_tot := by
  have h := (gdhHandle2 S K).queries_le_queriesUB wPrimGdh wsZero
  rw [gdhHandle2_primUB] at h
  have := Nat.min_le_right K S.N_dh
  have := Nat.min_le_right K S.N_sess_tot
  omega

theorem gdhFinish2_primQueries_le (S : Setup) (K : Nat) :
    (gdhFinish2 S K).queries wPrimGdh wsZero ≤ 3 * S.N_dh + S.N_sess_tot := by
  have h := (gdhFinish2 S K).queries_le_queriesUB wPrimGdh wsZero
  rw [gdhFinish2_primUB] at h
  have := Nat.min_le_right K S.N_dh
  have := Nat.min_le_right K S.N_sess_tot
  omega

theorem fgKeyIndGapDh2Prog_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (fgKeyIndGapDh2Prog S b.q_total).totalQueries wPrimGdh wsZero b.q_total ≤ primQueryBudget S b := by
  have h0 : (fgKeyIndGapDh2Prog S b.q_total).totalQueries wPrimGdh wsZero b.q_total ≤
      b.q_total * (153 + 72 * S.N_dh + 16 * S.N_sess_tot) + 3 * S.N_dh + S.N_sess_tot := by
    simp only [CostedReduction.totalQueries, fgKeyIndGapDh2Prog_init_primQueries]
    have := Nat.mul_le_mul_left b.q_total (gdhHandle2_primQueries_le S b.q_total)
    have := gdhFinish2_primQueries_le S b.q_total
    change 0 + b.q_total * (gdhHandle2 S b.q_total).queries wPrimGdh wsZero +
      (gdhFinish2 S b.q_total).queries wPrimGdh wsZero ≤ _
    omega
  unfold primQueryBudget
  nlinarith

theorem fgKeyIndGapDh2Prog_totalChalQueries_eq (S : Setup) (K q : Nat) :
    (fgKeyIndGapDh2Prog S K).totalQueries wDdhGdh wsZero q = 4 * q * K + K + min K S.N_dh + min K S.N_sess_tot := by
  simp only [CostedReduction.totalQueries, fgKeyIndGapDh2Prog_init_chalQueries]
  change 0 + q * (gdhHandle2 S K).queries wDdhGdh wsZero + (gdhFinish2 S K).queries wDdhGdh wsZero = _
  rw [gdhHandle2_chalQueries, gdhFinish2_chalQueries]
  ring

theorem fgKeyIndGapDh2Prog_totalChalQueries_le (S : Setup) (b : QueryBudget) :
    (fgKeyIndGapDh2Prog S b.q_total).totalQueries wDdhGdh wsZero b.q_total ≤
    4 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  rw [fgKeyIndGapDh2Prog_totalChalQueries_eq]
  have := Nat.min_le_right b.q_total S.N_dh
  have := Nat.min_le_right b.q_total S.N_sess_tot
  nlinarith

theorem fgKeyIndGapDh2Prog_chalBounded (S : Setup) (K q : Nat)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (ReductionDsl.isGameQuery (G := keyIndSpec S)) q) (U V : Bytes) :
    ((fgKeyIndGapDh2Prog S K).eval A (U, V)).IsQueryBoundP
      (fun q => q.isRight = true) (4 * q * K + K + min K S.N_dh + min K S.N_sess_tot) := by
  rw [← fgKeyIndGapDh2Prog_totalChalQueries_eq S K q]
  refine CostedReduction.queryBound_eval (fgKeyIndGapDh2Prog S K) (fun q => q.isRight = true)
    wDdhGdh wsZero ?_ (fun _ => by simp [pqGapDhIface, pqChalIface]) A q hA (U, V)
  rintro (_ | ⟨⟩) _ hx
  exacts [by simp [pqGapDhIface, pqChalIface] at hx, by simp [wDdhGdh_inr]]

theorem fgKeyIndGapDh2Prog_primBounded (S : Setup) (K q : Nat)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (ReductionDsl.isGameQuery (G := keyIndSpec S)) q) (U V : Bytes) :
    ((fgKeyIndGapDh2Prog S K).eval A (U, V)).IsQueryBoundP
      (fun q => isPrimQuery q = true) ((fgKeyIndGapDh2Prog S K).totalQueries wPrimGdh wsZero q) := by
  refine CostedReduction.queryBound_eval (fgKeyIndGapDh2Prog S K) (fun q => isPrimQuery q = true)
    wPrimGdh wsZero ?_ (fun n => by
      change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + gapDhDdhOracle.spec) (.inl (.inl n)))) _ 0
      rw [isQueryBoundP_query_iff]; simp [isPrimQuery]) A q hA (U, V)
  rintro (_ | _) _ hx
  exacts [by simp [wPrimGdh], by simp [pqGapDhIface, pqChalIface, isPrimQuery] at hx]

/-! ### Syntactic Cost Bounds -/

@[simp] private theorem wrapBase2_costUB {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).costUB = c.costUB + 30 := by
  simp only [wrapBase2, smUpd, smMk, bindV_costUB, gPrim_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB,
    smPows_costUB, v_costUB, Comp.costUB, Expr.costUB]

@[simp] private theorem wrapSim2_costUB {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty) (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).costUB = c.costUB + 9 := rfl

private theorem bernoulliRatioGdhC_costUB_le {Δ : List PT} (A B : Nat) :
    (bernoulliRatioGdhC (Δ := Δ) A B).costUB ≤ if A = 0 ∨ B = 0 then 2 else 3 * bits (A + B) + 25 := by
  unfold bernoulliRatioGdhC
  by_cases hA : A = 0
  · simp [hA, Comp.costUB, Expr.costUB]
  by_cases hB : B = 0
  · simp [hA, hB, Comp.costUB, Expr.costUB]
  simp only [hA, hB, or_self, ↓reduceIte]
  split_ifs <;> (
    simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB, bits_1]
    have := bits_mono (by omega : A ≤ A + B); have := bits_mono (by omega : B ≤ A + B); omega)

private theorem coordSamplers2_costUB_le (S : Setup) {Δ : List PT} :
    (samplePrin2C S (Δ := Δ)).costUB ≤ bits S.N_dh + 10 ∧
    (sampleSpkPair2C S (Δ := Δ)).costUB ≤ 2 * bits S.N_dh + 15 ∧
    (sampleOpkTriple2C S (Δ := Δ)).costUB ≤ 3 * bits S.N_dh + 20 ∧
    (sampleSendOpkTarget2C S (Δ := Δ)).costUB ≤ 2 * bits S.N_dh + 20 ∧
    (sampleSendNoOpkTarget2C S (Δ := Δ)).costUB ≤ 2 * bits S.N_dh + 20 := by
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hs : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
  have hbm : ∀ x, x ≤ S.N_dh → bits x ≤ bits S.N_dh := fun _ => bits_mono
  have hPosR : ∀ a b, a * b ≠ 0 → 0 < a ∧ b ≤ a * b := fun a b h =>
    have ha : 0 < a := Nat.pos_of_ne_zero fun hc => h (by simp [hc])
    ⟨ha, Nat.le_mul_of_pos_left _ ha⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold samplePrin2C
    split_ifs
    · simp [Comp.costUB, Expr.costUB]
    · simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB]
      have := hbm S.N_id (by omega)
      omega
  · unfold sampleSpkPair2C
    split_ifs with h0
    · simp [Comp.costUB, Expr.costUB]
    · have hR : S.N_recv ≤ S.N_spk_tot := (hPosR S.N_id S.N_recv h0).2
      simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB]
      have := hbm S.N_id (by omega)
      have := hbm S.N_recv (by omega)
      omega
  · unfold sampleOpkTriple2C
    split_ifs with h0
    · simp [Comp.costUB, Expr.costUB]
    · obtain ⟨hSpk, hO⟩ := hPosR S.N_spk_tot S.N_opk h0
      have hO' : S.N_opk ≤ S.N_opk_tot := hO
      have hR : S.N_recv ≤ S.N_spk_tot := (hPosR S.N_id S.N_recv (Nat.ne_of_gt hSpk)).2
      simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB]
      have := hbm S.N_id (by omega)
      have := hbm S.N_recv (by omega)
      have := hbm S.N_opk (by omega)
      omega
  · unfold sampleSendOpkTarget2C
    split_ifs with h0
    · simp [Comp.costUB, Expr.costUB]
    · have hS : S.N_send_opk ≤ S.N_send_opk_tot := (hPosR S.N_id S.N_send_opk h0).2
      simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB]
      have := hbm S.N_id (by omega)
      have := hbm S.N_send_opk (by omega)
      omega
  · unfold sampleSendNoOpkTarget2C
    split_ifs with h0
    · simp [Comp.costUB, Expr.costUB]
    · have hS : S.N_send_no_opk ≤ S.N_send_no_opk_tot := (hPosR S.N_id S.N_send_no_opk h0).2
      simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB]
      have := hbm S.N_id (by omega)
      have := hbm S.N_send_no_opk (by omega)
      omega

private theorem chooseArm2C_costUB_le_arms {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT} (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' τ) (B1 B2 : Nat)
    (hc1 : ∀ {Δ'} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).costUB ≤ B1) (hc2 : ∀ {Δ'} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).costUB ≤ B2) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).costUB ≤ 3 * bits (w1 + w2) + B1 + B2 + 30 := by
  unfold chooseArm2C
  split_ifs with hw1 hw2
  · exact le_trans hc2 (by omega)
  · exact le_trans hc1 (by omega)
  · dsimp only [bindV]
    simp only [Comp.costUB, v_costUB]
    have hb := bernoulliRatioGdhC_costUB_le (Δ := Δ) w1 w2
    simp only [hw1, hw2, or_self, ↓reduceIte] at hb
    have := hc1 (Δ' := .bool :: Δ)
    have := hc2 (Δ' := .bool :: Δ)
    omega

private theorem sampleSendTarget2C_costUB_le (S : Setup) {Δ : List PT} :
    (sampleSendTarget2C S (Δ := Δ)).costUB ≤ 7 * bits S.N_dh + 75 := by
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hs : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
  unfold sampleSendTarget2C
  split_ifs
  · simp [Comp.costUB, Expr.costUB]
  · have hc := chooseArm2C_costUB_le_arms (Γ₁ := Δ) (Δ := Δ) S.N_send_opk_tot S.N_send_no_opk_tot _ _
      (2 * bits S.N_dh + 20) (2 * bits S.N_dh + 20) (fun {_} [_] =>
        (coordSamplers2_costUB_le S).2.2.2.1) (fun {_} [_] => (coordSamplers2_costUB_le S).2.2.2.2)
    have := bits_mono (by omega : S.N_send_opk_tot + S.N_send_no_opk_tot ≤ S.N_dh)
    omega

theorem fgKeyIndGapDh2Prog_init_cost_le (S : Setup) (K : Nat) :
    (fgKeyIndGapDh2Prog S K).init.cost ≤ 45 * bits S.N_dh + 620 := by
  refine le_trans (fgKeyIndGapDh2Prog S K).init.cost_le_costUB ?_
  have hs : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hsq : ∀ x, x ≤ S.N_dh * S.N_dh → bits x ≤ 2 * bits S.N_dh + 1 := fun x hx =>
    le_trans (bits_mono hx) (by have := bits_mul S.N_dh S.N_dh; omega)
  have hInitP : ∀ {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32))),
      (initParams2C S (Δ := Δ) uv).costUB ≤ 43 * bits S.N_dh + 505 := by
    intro Γ₁ Δ _ uv
    unfold initParams2C
    split_ifs
    · simp only [pa2Mk, v_costUB, Comp.costUB, Expr.costUB, bits_0, bits_3]
      omega
    · refine le_trans (chooseArm2C_costUB_le_arms (Γ₁ := Γ₁) _ _ _ _ (18 * bits S.N_dh + 230) (19 * bits S.N_dh + 240)
        (fun {_} [_] =>
          le_trans (chooseArm2C_costUB_le_arms (Γ₁ := Γ₁) _ _ _ _ (3 * bits S.N_dh + 60) (9 * bits S.N_dh + 135)
          (fun {Δ''} [_] => by
            simp only [bindV_costUB, pa2Mk, v_costUB, Comp.costUB, Expr.costUB, bits_0]
            have := (coordSamplers2_costUB_le S (Δ := Δ'')).1
            have := (coordSamplers2_costUB_le S (Δ := .opt .nat :: Δ'')).2.1
            omega)
          (fun {Δ''} [_] => by
            simp only [bindV_costUB, pa2Mk, v_costUB, Comp.costUB, Expr.costUB, bits_1]
            have := sampleSendTarget2C_costUB_le S (Δ := Δ'')
            have := (coordSamplers2_costUB_le S (Δ := .opt ephTargetTy :: Δ'')).2.1
            omega))
          (by have := hsq (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot) (by nlinarith); omega))
        (fun {_} [_] =>
          le_trans (chooseArm2C_costUB_le_arms (Γ₁ := Γ₁) _ _ _ _ (8 * bits S.N_dh + 130) (5 * bits S.N_dh + 75)
          (fun {Δ''} [_] => by
            simp only [bindV_costUB, pa2Mk, v_costUB, Comp.costUB, Expr.costUB, bits_2]
            have := sampleSendTarget2C_costUB_le S (Δ := Δ'')
            have := (coordSamplers2_costUB_le S (Δ := .opt ephTargetTy :: Δ'')).1
            omega)
          (fun {Δ''} [_] => by
            simp only [bindV_costUB, pa2Mk, v_costUB, Comp.costUB, Expr.costUB, bits_3]
            have := (coordSamplers2_costUB_le S (Δ := Δ'')).2.2.2.1
            have := (coordSamplers2_costUB_le S (Δ := .opt ephTargetTy :: Δ'')).2.2.1
            omega))
          (by
            have := hsq (S.N_send_tot * S.N_id + S.N_send_opk_tot * S.N_opk_tot) (by
              nlinarith [Nat.zero_le (S.N_send_no_opk_tot * S.N_opk_tot)])
            omega))) ?_
      have := hsq ((S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot) +
        (S.N_send_tot * S.N_id + S.N_send_opk_tot * S.N_opk_tot))
        (by nlinarith [Nat.zero_le (S.N_send_no_opk_tot * S.N_opk_tot)])
      linarith
  simp only [fgKeyIndGapDh2Prog, initAdv4_2, emptySimE, smMk, emptyStE, stMk,
    letV_costUB, bindV_costUB, gPrim_costUB, sBool_costUB, v_costUB, Comp.costUB, Expr.costUB]
  have := hInitP (Γ₁ := [.prod (B 32) (B 32), .prod (B 32) (B 32)]) (Δ := [.prod (B 32) (B 32),
    .prod (B 32) (B 32)]) .zero
  linarith

set_option maxRecDepth 100000 in
theorem gdhHandle2_cost_le_min (S : Setup) (K : Nat) :
    (gdhHandle2 S K).cost ≤ 28015 * K + 27165 * min K S.N_dh + 14742 * min K S.N_sess_tot + 62000 := by
  refine le_trans (gdhHandle2 S K).cost_le_costUB ?_
  simp only [gdhHandle2, initPrinGdh2B, corruptB, genSpkGdh2B, genOpkGdh2B, initiateGdh2B, finishAcceptGdhC_costUB,
    acceptOpkGdh2B, acceptNoOpkGdhB, testB, roParsedC, roRawFallbackC, revealB, registerGdhB, revealSpkB,
    wrapBase2_costUB, wrapSim2_costUB, pa2U, pa2V, pa2Up, pa2PrinTarget, pa2DhFlag, pa2EphTarget, pa2SpkTarget,
    pa2OpkMode, pa2OpkTarget, ephSidMatchesE, stMk, stUpd, peMk, peUpd, sbMk, sbUpd, oeMk, oeUpd, buMk, hdMk,
    seMk, seUpd, reUpd, smMk, smUpd, qKJO, rs, slice32_costUB, qK_costUB, qJ_costUB, qO_costUB, qHdr_costUB,
    rNone_costUB, rInitPrin_costUB, rPk_costUB, rCorr_costUB, rBundle_costUB, rHdr_costUB, rInitUnfresh_costUB,
    rDrKey_costUB, rSpkSk_costUB, smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB, initSidE,
    natEq, nat2Eq, nat3Eq, sidEq, kyberEq, kyberCheckE, freshE, optU32Eq, isSomeE, optFst, optSnd, nonZero32,
    encEC_costUB, encKEM_costUB, eLet2, reMk, letV_costUB, bindV_costUB, caseOptV_costUB, caseSumV_costUB,
    eLet_costUB, eCaseOpt_costUB, eCaseSum_costUB, eFind_costUB, eAny_costUB, eMap_costUB, gPrim_costUB,
    koskBundleOkPowsC_costUB, koskSenderOkPowsC_costUB, resolveSigPkC_costUB, lookupSpkSkC_costUB,
    honestPeerC_costUB, checkProvC_costUB, findHonestC_costUB, chooseInitRandC_costUB, computePosC_costUB,
    computeOptPosInitC_costUB, mkSecretPosC_costUB, fgPatchC_costUB, sBytes32_costUB, sRandom64_costUB,
    sDrKey96_costUB, qX25519_costUB, qX25519Base_costUB, qIsCanonical_costUB, qPow8_costUB, qSigPkGen_costUB,
    qSigSign_costUB, qSigVerify_costUB, qKemKeyGen_costUB, qKemEncaps_costUB, qKemDecaps_costUB, litB_costUB,
    takeKB_costUB, lenB_costUB, eqB_costUB, u32OfNat_costUB, eqU32_costUB, v_costUB, Comp.costUB, Expr.costUB,
    List.length_nil, List.length_replicate, F_X25519_length', PNat.val_ofNat, bits_32, bits_64, bits_96,
    bits_128, bits_160, bits_192, ↓reduceIte, Bool.false_eq_true]
  set md := min K S.N_dh
  set ms := min K S.N_sess_tot
  omega

theorem gdhFinish2_cost_le_min (S : Setup) (K : Nat) :
    (gdhFinish2 S K).cost ≤ 69 * (min K S.N_dh) ^ 2 + 69 * K * (min K S.N_dh) +
      66 * (min K S.N_dh) * (min K S.N_sess_tot) + 423 * (min K S.N_dh) + 263 *
    (min K S.N_sess_tot) + 2132 * K + 409 := by
  refine le_trans (gdhFinish2 S K).cost_le_costUB ?_
  simp only [gdhFinish2, extractMode0_2C, logFind2C, spkPowsC_costUB, findMapStep2C, initDh1CandC_costUB,
    respDh1CandC_costUB, slice32_costUB, smBase_costUB, smLog_costUB, smPows_costUB, pa2U, pa2V, pa2Mode,
    natEq, letV_costUB, bindV_costUB, caseOptV_costUB, findMV_costUB, foldMV_costUB, eCaseOpt_costUB,
    eMap_costUB, ddhQ_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB, List.length_replicate,
    PNat.val_ofNat, bits_0, bits_1, bits_2, bits_32, bits_64, bits_96, bits_128]
  have : 69 * (min K S.N_dh) ^ 2 = 69 * (min K S.N_dh * min K S.N_dh) := by ring
  nlinarith

theorem fgKeyIndGapDh2Prog_totalCost_le (S : Setup) (b : QueryBudget) :
    (fgKeyIndGapDh2Prog S b.q_total).totalCost b.q_total ≤ stepCostBudget S b := by
  have hI := fgKeyIndGapDh2Prog_init_cost_le S b.q_total
  have hH := gdhHandle2_cost_le_min S b.q_total
  have hF := gdhFinish2_cost_le_min S b.q_total
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
  change (fgKeyIndGapDh2Prog S b.q_total).init.cost + b.q_total * max 1 ((gdhHandle2 S b.q_total).cost + 32) +
    (gdhFinish2 S b.q_total).cost ≤ _
  have hbits : bits S.N_dh = Nat.log 2 S.N_dh + 1 := rfl
  rw [hbits] at hI
  generalize (fgKeyIndGapDh2Prog S b.q_total).init.cost = cI at hI ⊢
  generalize (gdhHandle2 S b.q_total).cost = cH at hH ⊢
  generalize (gdhFinish2 S b.q_total).cost = cF at hF ⊢
  have hq := Nat.mul_le_mul_left b.q_total (show max 1 (cH + 32) ≤
      28015 * b.q_total + 27165 * min b.q_total S.N_dh + 14742 * min b.q_total S.N_sess_tot + 62032 from
    Nat.max_le.mpr ⟨by omega, Nat.add_le_add_right hH 32⟩)
  set q := b.q_total
  set md := min b.q_total S.N_dh
  set ms := min b.q_total S.N_sess_tot
  set ld := Nat.log 2 S.N_dh
  set ls := Nat.log 2 S.N_sess_tot
  have hdiff : 2 ^ 16 * (q + 1) * (q + 1) + 2 ^ 15 * (q + 1) * (md + ms) + 2 ^ 10 * (q + 1) * (ld + ls) +
      2 ^ 11 * md ^ 2 + 2 ^ 8 * md * ms = (q * (28015 * q + 27165 * md + 14742 * ms + 62032) +
      69 * md ^ 2 + 69 * q * md + 66 * md * ms + 423 * md + 263 * ms + 45 * (ld + 1) + 2132 * q + 1029) +
      (37521 * q ^ 2 + 66908 * q + 64462 + 5534 * q * md + 32345 * md + 18026 * q * ms + 32505 * ms +
      1024 * q * ld + 979 * ld + 1024 * q * ls + 1024 * ls + 1979 * md ^ 2 + 190 * md * ms) := by ring
  omega

/-! ### Syntactic Program-Size Bounds -/

section SizeSimp

private theorem chooseArm2C_size_le_arms {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT} (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ'} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' τ) (B1 B2 : Nat)
    (hc1 : ∀ {Δ'} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).size ≤ B1) (hc2 : ∀ {Δ'} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).size ≤ B2) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).size ≤ B1 + B2 + 25 := by
  have hb : (bernoulliRatioGdhC (Δ := Δ) w1 w2).size ≤ 20 := by
    unfold bernoulliRatioGdhC
    split_ifs <;> simp [Comp.size, Expr.size]
  unfold chooseArm2C
  split_ifs
  · exact le_trans hc2 (by omega)
  · exact le_trans hc1 (by omega)
  · dsimp only [bindV]
    simp only [Comp.size, KeyInd1KeyGapDh.v_size]
    have := hc1 (Δ' := .bool :: Δ)
    have := hc2 (Δ' := .bool :: Δ)
    omega

theorem fgKeyIndGapDh2Prog_init_size_le (S : Setup) (K : Nat) : (fgKeyIndGapDh2Prog S K).init.size ≤ 600 := by
  have hC : ∀ {Δ}, (samplePrin2C S (Δ := Δ)).size ≤ 12 ∧ (sampleSpkPair2C S (Δ := Δ)).size ≤ 18 ∧
      (sampleOpkTriple2C S (Δ := Δ)).size ≤ 24 ∧ (sampleSendOpkTarget2C S (Δ := Δ)).size ≤ 20 ∧
      (sampleSendNoOpkTarget2C S (Δ := Δ)).size ≤ 20 := fun {_} =>
    ⟨by
      unfold samplePrin2C
      split_ifs <;> simp [Comp.size, Expr.size],
     by
      unfold sampleSpkPair2C
      split_ifs <;> simp [Comp.size, Expr.size],
     by
      unfold sampleOpkTriple2C
      split_ifs <;> simp [Comp.size, Expr.size],
     by
      unfold sampleSendOpkTarget2C
      split_ifs <;> simp [Comp.size, Expr.size],
     by
      unfold sampleSendNoOpkTarget2C
      split_ifs <;> simp [Comp.size, Expr.size]⟩
  have hST : ∀ {Δ}, (sampleSendTarget2C S (Δ := Δ)).size ≤ 65 := fun {_} => by
    unfold sampleSendTarget2C
    split_ifs
    exacts [by simp [Comp.size, Expr.size],
      chooseArm2C_size_le_arms _ _ _ _ 20 20 (fun {_} [_] => hC.2.2.2.1) (fun {_} [_] => hC.2.2.2.2)]
  have hInitP : ∀ {Γ₁ Δ} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32))), (initParams2C S (Δ := Δ) uv).size ≤ 455 := by
    intro Γ₁ Δ _ uv
    unfold initParams2C
    split_ifs
    · simp only [pa2Mk, KeyInd1KeyGapDh.v_size, Comp.size, Expr.size, bits_0, bits_3]
      omega
    · exact chooseArm2C_size_le_arms (Γ₁ := Γ₁) _ _ _ _ 210 220
        (fun {_} [_] => chooseArm2C_size_le_arms (Γ₁ := Γ₁) _ _ _ _ 65 120
          (fun {Δ''} [_] => by
            simp only [KeyInd1KeyGapDh.bindV_size, pa2Mk, KeyInd1KeyGapDh.v_size, Comp.size, Expr.size, bits_0]
            have := (hC (Δ := Δ'')).1
            have := (hC (Δ := .opt .nat :: Δ'')).2.1
            omega)
          (fun {Δ''} [_] => by
            simp only [KeyInd1KeyGapDh.bindV_size, pa2Mk, KeyInd1KeyGapDh.v_size, Comp.size, Expr.size, bits_1]
            have := hST (Δ := Δ'')
            have := (hC (Δ := .opt ephTargetTy :: Δ'')).2.1
            omega))
        (fun {_} [_] => chooseArm2C_size_le_arms (Γ₁ := Γ₁) _ _ _ _ 115 80
          (fun {Δ''} [_] => by
            simp only [KeyInd1KeyGapDh.bindV_size, pa2Mk, KeyInd1KeyGapDh.v_size, Comp.size, Expr.size, bits_2]
            have := hST (Δ := Δ'')
            have := (hC (Δ := .opt ephTargetTy :: Δ'')).1
            omega)
          (fun {Δ''} [_] => by
            simp only [KeyInd1KeyGapDh.bindV_size, pa2Mk, KeyInd1KeyGapDh.v_size, Comp.size, Expr.size, bits_3]
            have := (hC (Δ := Δ'')).2.2.2.1
            have := (hC (Δ := .opt ephTargetTy :: Δ'')).2.2.1
            omega))
  simp only [fgKeyIndGapDh2Prog, initAdv4_2, emptySimE, smMk, emptyStE, stMk, KeyInd1KeyGapDh.letV_size,
    KeyInd1KeyGapDh.bindV_size, KeyInd1KeyGapDh.gPrim_size, KeyInd1KeyGapDh.sBool_size, KeyInd1KeyGapDh.v_size,
    Comp.size, Expr.size]
  have := hInitP (Γ₁ := [.prod (B 32) (B 32), .prod (B 32) (B 32)]) (Δ := [.prod (B 32) (B 32),
    .prod (B 32) (B 32)]) .zero
  linarith

theorem gdhFinish2_size_le (S : Setup) (K : Nat) : (gdhFinish2 S K).size ≤ 30 * bits K + 1500 := by
  have := KeyInd1KeyGapDh.gdhFinish2_size_le S K
  omega

theorem gdhHandle2_size_le (S : Setup) (K : Nat) : (gdhHandle2 S K).size ≤ 250 * bits K + 25000 := by
  have := KeyInd1KeyGapDh.gdhHandle2_size_le S K
  omega

/-- Syntactic AST size bound on `fgKeyIndGapDh2Prog` independent of `S.N_*`. -/
theorem fgKeyIndGapDh2Prog_size_le (S : Setup) (K : Nat) : (fgKeyIndGapDh2Prog S K).size ≤ 280 * bits K + 28000 := by
  have := KeyInd1KeyGapDh.fgKeyIndGapDh2Prog_size_le S K
  omega

/-- AST size bound on `fgKeyIndGapDh2Prog` in terms of `bits (stepCostBudget S b)`. -/
theorem fgKeyIndGapDh2Prog_size_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (fgKeyIndGapDh2Prog S b.q_total).size ≤ 28000 + 280 * bits (_root_.SignalPqxdh.Security.stepCostBudget S b) := by
  have := KeyInd1KeyGapDh.fgKeyIndGapDh2Prog_size_le_stepCostBudget S b
  omega

end SizeSimp

/-! ### Simulation Homomorphism (`params2ToFlat`), Bilinear `gdhQueryBudget`, & `GapDH` Equality -/

/-- Well-formedness of a sampled `params2Ty.denote` tuple: either `fgTotalIndexCount S = 0`, or
    every `some` target coordinate lies strictly within its `Setup` range. -/
@[expose] def InBoundsParams2 (S : Setup) (p : params2Ty.denote) : Prop :=
  fgTotalIndexCount S = 0 ∨
    ((∀ u, p.2.2.2.1 = some u → u < S.N_id) ∧
     (∀ b u i, p.2.2.2.2.2.1 = some (b, (u, i)) →
       u < S.N_id ∧ (if b then i < S.N_send_opk else i < S.N_send_no_opk)) ∧
     (∀ u j, p.2.2.2.2.2.2.1 = some (u, j) → u < S.N_id ∧ j < S.N_recv) ∧
     (∀ u j o, p.2.2.2.2.2.2.2.2.1 = some (u, (j, o)) →
       u < S.N_id ∧ j < S.N_recv ∧ o < S.N_opk))

/-! ### Shared Distribution & Coordinate-Match Helpers -/

namespace DistHelpers

theorem nat_mul_add_eq_iff {N u₁ j₁ u₂ j₂ : ℕ} (hj₁ : j₁ < N) (hj₂ : j₂ < N) :
    u₁ * N + j₁ = u₂ * N + j₂ ↔ u₁ = u₂ ∧ j₁ = j₂ := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hu : u₁ = u₂ := by
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · have := Nat.mul_le_mul_right N hlt
      nlinarith
    · rfl
    · have := Nat.mul_le_mul_right N hgt
      nlinarith
  subst hu
  exact ⟨rfl, by omega⟩

theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) : a * d + b < c * d := by
  have := Nat.mul_le_mul_right d ha
  nlinarith

theorem min_mul_left_pos {a b : ℕ} (ha : 0 < a) : Nat.min b (a * b) = b :=
  Nat.min_eq_left (Nat.le_mul_of_pos_left _ ha)

theorem spkTarget_match_eq (S : Setup) (pa2 : params2Ty.denote) (hB : InBoundsParams2 S pa2)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    (match pa2.2.2.2.2.2.2.1 with | none => false | some sp => decide (u.val = sp.1) && decide (j.val = sp.2)) =
      decide (Nat.min S.N_recv S.N_spk_tot * u.val + j.val = (params2ToFlat S pa2).2.2.2.2.2.2.2.1) := by
  simp only [Nat.mul_comm (Nat.min S.N_recv S.N_spk_tot) u.val]
  have hIdPos : 0 < S.N_id := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hTotNe : fgTotalIndexCount S ≠ 0 := by
    unfold fgTotalIndexCount Setup.N_spk_tot
    have := Nat.mul_pos hIdPos (Nat.mul_pos hIdPos (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))
    omega
  have hMinR : Nat.min S.N_recv S.N_spk_tot = S.N_recv := min_mul_left_pos hIdPos
  rcases pa2 with ⟨_, _, _, _, _, _, st, _, _, _⟩
  have hSt := (hB.resolve_left hTotNe).2.2.1
  cases st with
  | none => simp [params2ToFlat, hMinR,
      show u.val * S.N_recv + j.val ≠ S.N_spk_tot from Nat.ne_of_lt (mul_add_lt_mul u.isLt j.isLt)]
  | some sp =>
    rcases sp with ⟨uT, jT⟩
    obtain ⟨_, hjT⟩ := hSt uT jT rfl
    simp only [params2ToFlat, hMinR]
    by_cases hEq : u.val = uT ∧ j.val = jT
    · rcases hEq with ⟨rfl, rfl⟩
      simp
    · have hNe : u.val * S.N_recv + j.val ≠ uT * S.N_recv + jT := fun h => hEq ((nat_mul_add_eq_iff j.isLt hjT).mp h)
      simp only [hNe, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      tauto

theorem unifGdh_pure {α : Type} (a : α) : unifGdh (pure a) = (pure a : OracleComp GdhSimSpec α) := rfl

theorem unifGdh_query_bind {α : Type} (q : unifSpec.Domain) (c : unifSpec.Range q → ProbComp α) :
    unifGdh (liftM (OracleSpec.query (spec := unifSpec) q) >>= c) =
      (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl q))) >>= fun u => unifGdh (c u)) := rfl

theorem unifGdh_bind {α β : Type} (m : ProbComp α) (f : α → ProbComp β) :
    unifGdh (m >>= f) = (unifGdh m >>= fun x => unifGdh (f x)) := by
  induction m using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih =>
    rw [bind_assoc, unifGdh_query_bind, unifGdh_query_bind, bind_assoc]
    exact bind_congr ih

theorem unifGdh_map {α β : Type} (f : α → β) (m : ProbComp α) : unifGdh (f <$> m) = f <$> unifGdh m := by
  simp only [map_eq_bind_pure_comp, unifGdh_bind, Function.comp_def, unifGdh_pure]

@[expose] def bernoulliRatioProb (A B : Nat) : ProbComp Bool :=
  if A = 0 then pure false else if B = 0 then pure true
  else if A ≤ B then do
    let x ← FgGapDh.sampleIndexRange (A + B); let y1 ← FgGapDh.sampleIndexRange A; let y2 ← FgGapDh.sampleIndexRange A
    pure (decide (x < y1 + y2 + 1))
  else do
    let x ← FgGapDh.sampleIndexRange (A + B); let y1 ← FgGapDh.sampleIndexRange B; let y2 ← FgGapDh.sampleIndexRange B
    pure (!decide (x < y1 + y2 + 1))

@[expose] def chooseArm2Prob {α : Type} (w1 w2 : Nat) (m1 m2 : ProbComp α) : ProbComp α :=
  if w1 = 0 then m2 else if w2 = 0 then m1 else do let b ← bernoulliRatioProb w1 w2; if b then m1 else m2

@[expose] def samplePrin2Prob (S : Setup) : ProbComp (Option Nat) :=
  if S.N_id = 0 then pure none else do let u ← FgGapDh.sampleIndexRange S.N_id; pure (some u)

@[expose] def sampleSpkPair2Prob (S : Setup) : ProbComp (Option (Nat × Nat)) :=
  if S.N_spk_tot = 0 then pure none
  else do
    let u ← FgGapDh.sampleIndexRange S.N_id
    let j ← FgGapDh.sampleIndexRange S.N_recv
    pure (some (u, j))

@[expose] def sampleOpkTriple2Prob (S : Setup) : ProbComp (Option (Nat × (Nat × Nat))) :=
  if S.N_opk_tot = 0 then pure none else do
    let u ← FgGapDh.sampleIndexRange S.N_id; let j ← FgGapDh.sampleIndexRange S.N_recv
    let o ← FgGapDh.sampleIndexRange S.N_opk; pure (some (u, (j, o)))

@[expose] def sampleSendOpkTarget2Prob (S : Setup) : ProbComp (Option (Bool × (Nat × Nat))) :=
  if S.N_send_opk_tot = 0 then pure none
  else do
    let u ← FgGapDh.sampleIndexRange S.N_id
    let i ← FgGapDh.sampleIndexRange S.N_send_opk
    pure (some (true, (u, i)))

@[expose] def sampleSendNoOpkTarget2Prob (S : Setup) : ProbComp (Option (Bool × (Nat × Nat))) :=
  if S.N_send_no_opk_tot = 0 then pure none
  else do
    let u ← FgGapDh.sampleIndexRange S.N_id
    let i ← FgGapDh.sampleIndexRange S.N_send_no_opk
    pure (some (false, (u, i)))

@[expose] def sampleSendTarget2Prob (S : Setup) : ProbComp (Option (Bool × (Nat × Nat))) :=
  if S.N_send_tot = 0 then pure none
  else chooseArm2Prob S.N_send_opk_tot S.N_send_no_opk_tot (sampleSendOpkTarget2Prob S) (sampleSendNoOpkTarget2Prob S)

section SamplerEval
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Env.get Ext.wk

theorem gPrim_sIndex_eval {Δ : List PT} (N : Nat) (env : Env Δ) :
    (gPrim (sIndex N)).eval env = unifGdh (FgGapDh.sampleIndexRange N) := by simp [sIndex_eval, unifGdh]

local macro "dh_smp_eval" c:ident p:ident : tactic =>
  `(tactic| (unfold $c $p; split_ifs <;> (simp only [bindV, v, gPrim_sIndex_eval, Comp.eval, Expr.eval,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', unifGdh_bind, unifGdh_pure]; try rfl)))

theorem bernoulliRatioGdhC_eval {Δ : List PT} (A B : Nat) (env : Env Δ) :
    (bernoulliRatioGdhC (Δ := Δ) A B).eval env = unifGdh (bernoulliRatioProb A B) := by
  dh_smp_eval bernoulliRatioGdhC bernoulliRatioProb
theorem samplePrin2C_eval (S : Setup) {Δ : List PT} (env : Env Δ) :
    (samplePrin2C S (Δ := Δ)).eval env = unifGdh (samplePrin2Prob S) := by
  dh_smp_eval samplePrin2C samplePrin2Prob
theorem sampleSpkPair2C_eval (S : Setup) {Δ : List PT} (env : Env Δ) :
    (sampleSpkPair2C S (Δ := Δ)).eval env = unifGdh (sampleSpkPair2Prob S) := by
  dh_smp_eval sampleSpkPair2C sampleSpkPair2Prob
theorem sampleOpkTriple2C_eval (S : Setup) {Δ : List PT} (env : Env Δ) :
    (sampleOpkTriple2C S (Δ := Δ)).eval env = unifGdh (sampleOpkTriple2Prob S) := by
  dh_smp_eval sampleOpkTriple2C sampleOpkTriple2Prob
theorem sampleSendOpkTarget2C_eval (S : Setup) {Δ : List PT} (env : Env Δ) :
    (sampleSendOpkTarget2C S (Δ := Δ)).eval env = unifGdh (sampleSendOpkTarget2Prob S) := by
  dh_smp_eval sampleSendOpkTarget2C sampleSendOpkTarget2Prob
theorem sampleSendNoOpkTarget2C_eval (S : Setup) {Δ : List PT} (env : Env Δ) :
    (sampleSendNoOpkTarget2C S (Δ := Δ)).eval env = unifGdh (sampleSendNoOpkTarget2Prob S) := by
  dh_smp_eval sampleSendNoOpkTarget2C sampleSendNoOpkTarget2Prob

theorem chooseArm2C_eval {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (m1 m2 : ProbComp α.denote) (env : Env Δ)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (env' : Env Δ'),
      (∀ {τ} (x : Var Γ₁ τ), env'.get (Ext.wk x) = env.get (Ext.wk x)) → (c1 (Δ' := Δ')).eval env' = unifGdh m1)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (env' : Env Δ'),
      (∀ {τ} (x : Var Γ₁ τ), env'.get (Ext.wk x) = env.get (Ext.wk x)) → (c2 (Δ' := Δ')).eval env' = unifGdh m2) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).eval env = unifGdh (chooseArm2Prob w1 w2 m1 m2) := by
  unfold chooseArm2C chooseArm2Prob
  split_ifs with h1 h2
  · exact hc2 env (fun _ => rfl)
  · exact hc1 env (fun _ => rfl)
  · simp only [bindV, v, Comp.eval, Expr.eval, bernoulliRatioGdhC_eval, Env.get_zero', Ext.refl_wk', unifGdh_bind]
    refine bind_congr fun b => ?_
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hc2 _ fun _ => by simp [Ext.step_wk', Env.get_succ']
    · exact hc1 _ fun _ => by simp [Ext.step_wk', Env.get_succ']

theorem sampleSendTarget2C_eval (S : Setup) {Δ : List PT} (env : Env Δ) :
    (sampleSendTarget2C S (Δ := Δ)).eval env = unifGdh (sampleSendTarget2Prob S) := by
  unfold sampleSendTarget2C sampleSendTarget2Prob
  split_ifs
  · simp [Comp.eval, Expr.eval, unifGdh_pure]
  · exact chooseArm2C_eval (Γ₁ := _) (Δ := _) _ _ _ _ _ _ env (fun e _ => sampleSendOpkTarget2C_eval S e) (fun e _ =>
      sampleSendNoOpkTarget2C_eval S e)

end SamplerEval

theorem mem_support_sampleIndexRange_lt {N x : ℕ} (hN : 0 < N) (hx : x ∈ support (FgGapDh.sampleIndexRange N)) :
    x < N := by
  simp only [FgGapDh.sampleIndexRange, hN, ↓reduceDIte, MonadAttach.mem_support_bind, support_pure,
    Set.mem_singleton_iff] at hx
  rcases hx with ⟨i, _, rfl⟩
  exact i.isLt

theorem mem_support_sampleIndexRange_of_lt {N x : ℕ} (hx : x < N) : x ∈ support (FgGapDh.sampleIndexRange N) := by
  simp only [FgGapDh.sampleIndexRange, (by omega : 0 < N), ↓reduceDIte, MonadAttach.mem_support_bind, support_pure,
    Set.mem_singleton_iff]
  exact ⟨⟨x, hx⟩, by simp, rfl⟩

theorem mem_support_chooseArm2Prob {α : Type} {w1 w2 : Nat} {c1 c2 : ProbComp α} {x : α}
    (hx : x ∈ support (chooseArm2Prob w1 w2 c1 c2)) : x ∈ support c1 ∨ x ∈ support c2 := by
  unfold chooseArm2Prob at hx
  split_ifs at hx
  · exact Or.inr hx
  · exact Or.inl hx
  · rw [mem_support_bind_iff] at hx
    obtain ⟨b, _, hbx⟩ := hx
    cases b
    exacts [Or.inr hbx, Or.inl hbx]

local instance instMeasurableSpaceFinDH (N : ℕ) : MeasurableSpace (Fin N) := ⊤

theorem evalDist_sampleIndexRange_bind {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {N : ℕ} (hN : 0 < N) (g : ℕ → ProbComp α) (z : α) :
    𝒟[FgGapDh.sampleIndexRange N >>= g] {z} = ∑ k ∈ Finset.range N, 𝒟[g k] {z} * (N : ℝ≥0∞)⁻¹ := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  simp only [FgGapDh.sampleIndexRange, hN, ↓reduceDIte, bind_assoc, pure_bind]
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply (MeasurableSet.singleton z)
    (Measurable.of_discrete).aemeasurable, MeasureTheory.lintegral_fintype]
  simp_rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k => 𝒟[g k] {z} * (N : ℝ≥0∞)⁻¹) N

theorem mul_evalDist_sampleIndexRange {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {N : ℕ} (hN : 0 < N) (f : ℕ → ProbComp α) (z : α) :
    (N : ℝ≥0∞) * 𝒟[FgGapDh.sampleIndexRange N >>= f] {z} = ∑ i ∈ Finset.range N, 𝒟[f i] {z} := by
  rw [evalDist_sampleIndexRange_bind hN, ← Finset.sum_mul, ← mul_assoc, mul_comm (N : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) (ENNReal.natCast_ne_top N), mul_one]

theorem sum_range_mul_div_mod_ennreal (M N : ℕ) (g : ℕ → ℕ → ℝ≥0∞) :
    ∑ k ∈ Finset.range (M * N), g (k / N) (k % N) = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, g i j := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Nat.add_comm (m * N) j, Nat.add_mul_div_right j m (by omega), Nat.div_eq_of_lt hj,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem evalDist_pair_scaled {α β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {M N : ℕ} (f : ℕ → ℕ → α) (k : Option α → ProbComp β) (z : β) :
    ((M * N : ℕ) : ℝ≥0∞) *
      𝒟[(if M * N = 0 then pure none else FgGapDh.sampleIndexRange M >>= fun a => FgGapDh.sampleIndexRange N >>=
        fun b => pure (some (f a b))) >>= k] {z} =
      ∑ idx ∈ Finset.range (M * N), 𝒟[k (some (f (idx / N) (idx % N)))] {z} := by
  by_cases h0 : M * N = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, bind_assoc, pure_bind]
    have hPos := Nat.pos_of_ne_zero h0
    rw [Nat.cast_mul, mul_comm (M : ℝ≥0∞), mul_assoc, mul_evalDist_sampleIndexRange (Nat.pos_of_mul_pos_right hPos),
      Finset.mul_sum]
    simp_rw [mul_evalDist_sampleIndexRange (Nat.pos_of_mul_pos_left hPos)]
    exact (sum_range_mul_div_mod_ennreal M N _).symm

theorem evalDist_bernoulliCube_scaled {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {M K : ℕ} (hM : 0 < M) (hMK : M + M ≤ K) (pT pF : ProbComp α) (z : α) :
    (K : ℝ≥0∞) * 𝒟[FgGapDh.sampleIndexRange K >>= fun x => FgGapDh.sampleIndexRange M >>= fun y1 =>
        FgGapDh.sampleIndexRange M >>= fun y2 => if decide (x < y1 + y2 + 1) = true then pT else pF] {z} =
      (M : ℝ≥0∞) * 𝒟[pT] {z} + ((K - M : ℕ) : ℝ≥0∞) * 𝒟[pF] {z} := by
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hSplitLt : ∀ c ≤ K, (∑ y ∈ Finset.range K, if y < c then 𝒟[pT] {z} else 𝒟[pF] {z}) =
      (c : ℝ≥0∞) * 𝒟[pT] {z} + ((K - c : ℕ) : ℝ≥0∞) * 𝒟[pF] {z} := fun c hc => by
    conv_lhs => rw [show K = c + (K - c) from (Nat.add_sub_of_le hc).symm]
    rw [Finset.sum_range_add]
    congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => 𝒟[pT] {z}) fun y hy => by simp [Finset.mem_range.mp hy]]
      simp
    · rw [Finset.sum_congr rfl (g := fun _ => 𝒟[pF] {z}) fun y _ => by simp [show ¬(c + y < c) by omega]]
      simp
  have hSq : ∀ m, (∑ y1 ∈ Finset.range m, ∑ y2 ∈ Finset.range m, (y1 + y2 + 1)) = m * m * m := by
    have hOdd : ∀ n, ∑ x ∈ Finset.range n, (2 * x + 1) = n * n := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib, ih]
      have hC : (∑ x ∈ Finset.range k, (x + k + 1)) + ∑ x ∈ Finset.range k, (k + x + 1) =
          (∑ x ∈ Finset.range k, (2 * x + 1)) + ∑ _x ∈ Finset.range k, (2 * k + 1) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by omega
      have := hOdd k
      have : ∑ _x ∈ Finset.range k, (2 * k + 1) = k * (2 * k + 1) := by simp
      nlinarith
  have hSubSq : (∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M, (K - (y1 + y2 + 1))) = M * M * (K - M) := by
    have hAdd : (∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M, (K - (y1 + y2 + 1))) +
        (∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M, (y1 + y2 + 1)) = M * M * K := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M * K) fun y1 hy1 => by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => K) fun y2 hy2 =>
          show K - (y1 + y2 + 1) + (y1 + y2 + 1) = K by
            have := Finset.mem_range.mp hy1; have := Finset.mem_range.mp hy2; omega]; simp]
      simp [Nat.mul_assoc]
    rw [hSq M] at hAdd
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [mul_evalDist_sampleIndexRange (by omega : 0 < K)]
  have hInner : ∀ x ∈ Finset.range K,
      𝒟[FgGapDh.sampleIndexRange M >>= fun y1 => FgGapDh.sampleIndexRange M >>= fun y2 =>
          if decide (x < y1 + y2 + 1) = true then pT else pF] {z} =
        ∑ y1 ∈ Finset.range M, (∑ y2 ∈ Finset.range M,
          (if x < y1 + y2 + 1 then 𝒟[pT] {z} else 𝒟[pF] {z}) * (M : ℝ≥0∞)⁻¹) * (M : ℝ≥0∞)⁻¹ := fun x _ => by
    rw [evalDist_sampleIndexRange_bind hM]
    refine Finset.sum_congr rfl fun y1 _ => congrArg (· * (M : ℝ≥0∞)⁻¹) ?_
    rw [evalDist_sampleIndexRange_bind hM]
    exact Finset.sum_congr rfl fun y2 _ => by by_cases hlt : x < y1 + y2 + 1 <;> simp [hlt]
  rw [Finset.sum_congr rfl hInner, Finset.sum_comm]
  have hSwap2 : (∑ y1 ∈ Finset.range M, ∑ x ∈ Finset.range K,
      (∑ y2 ∈ Finset.range M, (if x < y1 + y2 + 1 then 𝒟[pT] {z} else 𝒟[pF] {z}) * (M : ℝ≥0∞)⁻¹) * (M : ℝ≥0∞)⁻¹) =
      ∑ y1 ∈ Finset.range M, (∑ y2 ∈ Finset.range M,
        (((y1 + y2 + 1 : ℕ) : ℝ≥0∞) * 𝒟[pT] {z} + ((K - (y1 + y2 + 1) : ℕ) : ℝ≥0∞) * 𝒟[pF] {z}) * (M : ℝ≥0∞)⁻¹) *
          (M : ℝ≥0∞)⁻¹ :=
    Finset.sum_congr rfl fun y1 hy1 => by
      simp_rw [← Finset.sum_mul]
      refine congrArg (· * (M : ℝ≥0∞)⁻¹) (congrArg (· * (M : ℝ≥0∞)⁻¹) ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y2 hy2 =>
        hSplitLt (y1 + y2 + 1) (by have := Finset.mem_range.mp hy1; have := Finset.mem_range.mp hy2; omega)
  rw [hSwap2]
  simp_rw [← Finset.sum_mul]
  have hSplit : (∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
      (((y1 + y2 + 1 : ℕ) : ℝ≥0∞) * 𝒟[pT] {z} + ((K - (y1 + y2 + 1) : ℕ) : ℝ≥0∞) * 𝒟[pF] {z})) =
      ((M * M * M : ℕ) : ℝ≥0∞) * 𝒟[pT] {z} + ((M * M * (K - M) : ℕ) : ℝ≥0∞) * 𝒟[pF] {z} := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum (R := ℝ≥0∞)]
    rw [hSq M, hSubSq]
  rw [hSplit]
  have hCancel : ∀ c : ℝ≥0∞, (M : ℝ≥0∞) * (M : ℝ≥0∞) * (c * (M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) = c := fun c => by
    rw [← mul_assoc, ← mul_assoc, mul_comm ((M : ℝ≥0∞) * (M : ℝ≥0∞)) c, mul_assoc c,
      mul_assoc (M : ℝ≥0∞) (M : ℝ≥0∞) (M : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel hM0 hMtop, mul_one,
      mul_assoc c, ENNReal.mul_inv_cancel hM0 hMtop, mul_one]
  simp only [Nat.cast_mul, add_mul, mul_assoc ((M : ℝ≥0∞) * (M : ℝ≥0∞)), hCancel]

theorem evalDist_bernoulliRatioProb_scaled {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (pT pF : ProbComp α) (z : α) :
    ((A + B : ℕ) : ℝ≥0∞) * 𝒟[bernoulliRatioProb A B >>= fun u => if u = true then pT else pF] {z} =
      (A : ℝ≥0∞) * 𝒟[pT] {z} + (B : ℝ≥0∞) * 𝒟[pF] {z} := by
  unfold bernoulliRatioProb
  simp only [Nat.ne_of_gt hA, Nat.ne_of_gt hB, ↓reduceIte]
  by_cases hAB : A ≤ B
  · simp only [hAB, ↓reduceIte, bind_assoc, pure_bind]
    rw [evalDist_bernoulliCube_scaled hA (by omega), Nat.add_sub_cancel_left]
  · simp only [hAB, ↓reduceIte, bind_assoc, pure_bind]
    have hRew : (FgGapDh.sampleIndexRange (A + B) >>= fun x => FgGapDh.sampleIndexRange B >>= fun y1 =>
        FgGapDh.sampleIndexRange B >>= fun y2 => if (!decide (x < y1 + y2 + 1)) = true then pT else pF) =
        (FgGapDh.sampleIndexRange (A + B) >>= fun x => FgGapDh.sampleIndexRange B >>= fun y1 =>
          FgGapDh.sampleIndexRange B >>= fun y2 => if decide (x < y1 + y2 + 1) = true then pF else pT) :=
      bind_congr fun x => bind_congr fun y1 => bind_congr fun y2 => by cases decide (x < y1 + y2 + 1) <;> rfl
    rw [hRew, evalDist_bernoulliCube_scaled hB (by omega), Nat.add_sub_cancel_right, add_comm]

theorem evalDist_chooseArm2Prob_bind_scaled {α β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (w1 w2 : ℕ) (c1 c2 : ProbComp α) (k : α → ProbComp β) (z : β) :
    ((w1 + w2 : ℕ) : ℝ≥0∞) * 𝒟[chooseArm2Prob w1 w2 c1 c2 >>= k] {z} =
      (w1 : ℝ≥0∞) * 𝒟[c1 >>= k] {z} + (w2 : ℝ≥0∞) * 𝒟[c2 >>= k] {z} := by
  unfold chooseArm2Prob
  split_ifs with hw1 hw2
  · subst hw1
    simp
  · subst hw2
    simp
  · have hBind : ((bernoulliRatioProb w1 w2 >>= fun b => if b = true then c1 else c2) >>= k) =
        (bernoulliRatioProb w1 w2 >>= fun b => if b = true then c1 >>= k else c2 >>= k) := by
      rw [bind_assoc]
      exact bind_congr fun b => by cases b <;> rfl
    rw [hBind, evalDist_bernoulliRatioProb_scaled (Nat.pos_of_ne_zero hw1) (Nat.pos_of_ne_zero hw2)]

theorem evalDist_chooseArm2Prob_bind {α β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {w1 w2 : ℕ} (hw : 0 < w1 + w2) (m1 m2 : ProbComp α) (f1 f2 : ℕ → α) (g : α → ProbComp β) (z : β)
    (h1 : 0 < w1 → 𝒟[m1 >>= g] {z} = 𝒟[FgGapDh.sampleIndexRange w1 >>= fun i => g (f1 i)] {z})
    (h2 : 0 < w2 → 𝒟[m2 >>= g] {z} = 𝒟[FgGapDh.sampleIndexRange w2 >>= fun j => g (f2 j)] {z}) :
    𝒟[chooseArm2Prob w1 w2 m1 m2 >>= g] {z} =
      𝒟[FgGapDh.sampleIndexRange (w1 + w2) >>= fun k => g (if k < w1 then f1 k else f2 (k - w1))] {z} := by
  refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)) (ENNReal.natCast_ne_top _)).mp ?_
  rw [evalDist_chooseArm2Prob_bind_scaled, mul_evalDist_sampleIndexRange hw, Finset.sum_range_add]
  have hL : (w1 : ℝ≥0∞) * 𝒟[m1 >>= g] {z} = ∑ i ∈ Finset.range w1, 𝒟[g (if i < w1 then f1 i else f2 (i - w1))] {z} :=
    by
    by_cases hw1 : w1 = 0
    · simp [hw1]
    · rw [h1 (Nat.pos_of_ne_zero hw1), mul_evalDist_sampleIndexRange (Nat.pos_of_ne_zero hw1)]
      exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  have hR : (w2 : ℝ≥0∞) * 𝒟[m2 >>=
    g] {z} = ∑ j ∈ Finset.range w2, 𝒟[g (if w1 + j < w1 then f1 (w1 + j) else f2 (w1 + j - w1))] {z} := by
    by_cases hw2 : w2 = 0
    · simp [hw2]
    · rw [h2 (Nat.pos_of_ne_zero hw2), mul_evalDist_sampleIndexRange (Nat.pos_of_ne_zero hw2)]
      exact Finset.sum_congr rfl fun j _ => by simp [Nat.not_lt.mpr (Nat.le_add_right w1 j)]
  rw [hL, hR]

theorem evalDist_prod_bind {α β γ : Type} [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    {M N : ℕ} (hMN : 0 < M * N) (m1 : ProbComp α) (m2 : ProbComp β) (f1 : ℕ → α) (f2 : ℕ → β) (g : α → β →
      ProbComp γ) (z : γ)
    (h1 : 0 < M → ∀ h : α → ProbComp γ, 𝒟[m1 >>= h] {z} = 𝒟[FgGapDh.sampleIndexRange M >>= fun i => h (f1 i)] {z})
    (h2 : 0 < N → ∀ h : β → ProbComp γ, 𝒟[m2 >>= h] {z} = 𝒟[FgGapDh.sampleIndexRange N >>= fun j => h (f2 j)] {z}) :
    𝒟[m1 >>= fun a => m2 >>= fun b => g a b] {z} =
      𝒟[FgGapDh.sampleIndexRange (M * N) >>= fun k => g (f1 (k / N)) (f2 (k % N))] {z} := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right hMN
  have hN : 0 < N := Nat.pos_of_mul_pos_left hMN
  rw [h1 hM, evalDist_sampleIndexRange_bind hM, evalDist_sampleIndexRange_bind hMN,
    sum_range_mul_div_mod_ennreal M N (fun i j => 𝒟[g (f1 i) (f2 j)] {z} * ((M * N : ℕ) : ℝ≥0∞)⁻¹)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2 hN, evalDist_sampleIndexRange_bind hN, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))) (.inl (ENNReal.natCast_ne_top M)),
    mul_assoc, mul_comm (M : ℝ≥0∞)⁻¹]

end DistHelpers

section EvalHom
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Env.get Ext.wk
open DistHelpers

@[inline] private def omap {α β : Type} (f : α → β) : Option α → Option β | some a => some (f a) | none => none
@[inline] private def omap2 {α β γ : Type} (f : α → β → γ) :
    Option α → Option β → Option γ | some a, some b => some (f a b) | _, _ => none
@[inline] private def omap3 {α β γ δ : Type} (f : α → β → γ → δ) :
    Option α → Option β → Option γ → Option δ | some a, some b, some c => some (f a b c) | _, _, _ => none

private theorem omap_eq_some {α β : Type} {f : α → β} {oa : Option α} {y : β} (h : omap f oa = some y) :
    ∃ a, oa = some a ∧ f a = y := by
  cases oa with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩
private theorem omap2_eq_some {α β γ : Type} {f : α → β → γ} {oa : Option α} {ob : Option β} {y : γ}
    (h : omap2 f oa ob = some y) :
    ∃ a b, oa = some a ∧ ob = some b ∧ f a b = y := by
  cases oa with
  | none => cases h
  | some a => cases ob with
  | none => cases h
  | some b => exact ⟨a, b, rfl, rfl, Option.some.inj h⟩
private theorem omap3_eq_some {α β γ δ : Type} {f : α → β → γ → δ} {oa : Option α} {ob : Option β} {oc : Option γ}
    {y : δ} (h : omap3 f oa ob oc = some y) :
    ∃ a b c, oa = some a ∧ ob = some b ∧ oc = some c ∧ f a b c = y := by
  cases oa with
  | none => cases h
  | some a => cases ob with
  | none => cases h
  | some b => cases oc with
  | none => cases h
  | some c => exact ⟨a, b, c, rfl, rfl, rfl, Option.some.inj h⟩

private inductive TailSwap (T₂ T₁ : List PT) : List PT → List PT → Type where
  | base : TailSwap T₂ T₁ T₂ T₁
  | cons (t : PT) {Γ₂ Γ₁ : List PT} : TailSwap T₂ T₁ Γ₂ Γ₁ → TailSwap T₂ T₁ (t :: Γ₂) (t :: Γ₁)

private inductive EnvSwap {T₂ T₁ : List PT} (τ₂ : Env T₂) (τ₁ : Env T₁) :
    ∀ {Γ₂ Γ₁ : List PT}, TailSwap T₂ T₁ Γ₂ Γ₁ → Env Γ₂ → Env Γ₁ → Prop where
  | base : EnvSwap τ₂ τ₁ .base τ₂ τ₁
  | cons {t : PT} {Γ₂ Γ₁ : List PT} {w : TailSwap T₂ T₁ Γ₂ Γ₁} (x : t.denote) {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} :
      EnvSwap τ₂ τ₁ w ρ₂ ρ₁ → EnvSwap τ₂ τ₁ (w.cons t) (.cons x ρ₂) (.cons x ρ₁)

private def swapVar {T₂ T₁ : List PT} :
    ∀ {Γ₂ Γ₁ : List PT} (_ : TailSwap T₂ T₁ Γ₂ Γ₁) {u : PT}, Var Γ₂ u → Option (Var Γ₁ u)
  | _, _, .base, _, _ => none
  | _, _, .cons _ _, _, .zero => some .zero
  | _, _, .cons _ w, _, .succ v => omap Var.succ (swapVar w v)

private theorem swapVar_get {T₂ T₁ : List PT} {τ₂ : Env T₂} {τ₁ : Env T₁} :
    ∀ {Γ₂ Γ₁ : List PT} {w : TailSwap T₂ T₁ Γ₂ Γ₁} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁},
      EnvSwap τ₂ τ₁ w ρ₂ ρ₁ → ∀ {u : PT} (v₂ : Var Γ₂ u) {v₁ : Var Γ₁ u}, swapVar w v₂ = some v₁ → ρ₂.get v₂ =
        ρ₁.get v₁
  | _, _, .base, _, _, .base, _, _, _, h => by
    cases h
  | _, _, .cons _ _, _, _, .cons _ _, _, .zero, _, h => by
    cases Option.some.inj h
    simp only [Env.get_zero']
  | _, _, .cons _ _, _, _, .cons _ hEnv, _, .succ v₂, _, h => by
    obtain ⟨_, hv, rfl⟩ := omap_eq_some h
    simp only [Env.get_succ']
    exact swapVar_get hEnv v₂ hv

private def swapExpr {T₂ T₁ : List PT} :
    ∀ {Γ₂ Γ₁ : List PT} (_ : TailSwap T₂ T₁ Γ₂ Γ₁) {u : PT}, Expr pqxdhOps Γ₂ u → Option (Expr pqxdhOps Γ₁ u)
  | _, _, w, _, .var x => omap Expr.var (swapVar w x)
  | _, _, _, _, .unit => some .unit | _, _, _, _, .bool b => some (.bool b) | _, _, _, _, .nat n => some (.nat n)
  | _, _, w, _, .add a b => omap2 Expr.add (swapExpr w a) (swapExpr w b) | _, _, w, _, .sub a b =>
      omap2 Expr.sub (swapExpr w a) (swapExpr w b)
  | _, _, w, _, .mulK k a => omap (Expr.mulK k) (swapExpr w a) | _, _, w, _, .divK k a =>
      omap (Expr.divK k) (swapExpr w a) | _, _, w, _, .modK k a => omap (Expr.modK k) (swapExpr w a)
  | _, _, w, _, .lt a b => omap2 Expr.lt (swapExpr w a) (swapExpr w b) | _, _, w, _, .eqN a b =>
      omap2 Expr.eqN (swapExpr w a) (swapExpr w b)
  | _, _, w, _, .not a => omap Expr.not (swapExpr w a) | _, _, w, _, .and a b =>
      omap2 Expr.and (swapExpr w a) (swapExpr w b)
  | _, _, w, _, .ite c a b => omap3 Expr.ite (swapExpr w c) (swapExpr w a) (swapExpr w b)
  | _, _, w, _, .pair a b => omap2 Expr.pair (swapExpr w a) (swapExpr w b)
  | _, _, w, _, .fst a => omap Expr.fst (swapExpr w a) | _, _, w, _, .snd a => omap Expr.snd (swapExpr w a)
  | _, _, w, _, .inl a => omap Expr.inl (swapExpr w a) | _, _, w, _, .inr a => omap Expr.inr (swapExpr w a)
  | _, _, _, _, .none => some .none | _, _, w, _, .some a => omap Expr.some (swapExpr w a)
  | _, _, w, _, .caseOpt e n s => omap3 Expr.caseOpt (swapExpr w e) (swapExpr w n) (swapExpr (w.cons _) s)
  | _, _, w, _, .caseSum e l r => omap3 Expr.caseSum (swapExpr w e) (swapExpr (w.cons _) l) (swapExpr (w.cons _) r)
  | _, _, w, _, .letE e b => omap2 Expr.letE (swapExpr w e) (swapExpr (w.cons _) b)
  | _, _, w, _, .op o a => omap (Expr.op o) (swapExpr w a)
  | _, _, _, _, .nil => some .nil | _, _, w, _, .cons x l => omap2 Expr.cons (swapExpr w x) (swapExpr w l)
  | _, _, w, _, .len l => omap Expr.len (swapExpr w l) | _, _, w, _, .take n l =>
      omap2 Expr.take (swapExpr w n) (swapExpr w l)
  | _, _, w, _, .appendL K a b => omap2 (Expr.appendL K) (swapExpr w a) (swapExpr w b)
  | _, _, w, _, .findB K l p => omap2 (Expr.findB K) (swapExpr w l) (swapExpr (w.cons _) p)
  | _, _, w, _, .anyB K l p => omap2 (Expr.anyB K) (swapExpr w l) (swapExpr (w.cons _) p)
  | _, _, w, _, .mapB K l f => omap2 (Expr.mapB K) (swapExpr w l) (swapExpr (w.cons _) f)
  | _, _, w, _, .foldrB K l z f =>
      omap3 (Expr.foldrB K) (swapExpr w l) (swapExpr w z) (swapExpr ((w.cons _).cons _) f)
  | _, _, w, _, .tconst a => omap Expr.tconst (swapExpr w a) | _, _, w, _, .tget m i =>
      omap2 Expr.tget (swapExpr w m) (swapExpr w i)
  | _, _, w, _, .tset m i a => omap3 Expr.tset (swapExpr w m) (swapExpr w i) (swapExpr w a)

private theorem swapExpr_eval {T₂ T₁ : List PT} {τ₂ : Env T₂} {τ₁ : Env T₁} {Γ₂ Γ₁ : List PT} {u : PT}
    (e₂ : Expr pqxdhOps Γ₂ u) :
    ∀ {w : TailSwap T₂ T₁ Γ₂ Γ₁} {e₁ : Expr pqxdhOps Γ₁ u} (_ : swapExpr w e₂ = some e₁) {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
      (_ : EnvSwap τ₂ τ₁ w ρ₂ ρ₁), e₂.eval ρ₂ = e₁.eval ρ₁ := by
  induction e₂ generalizing Γ₁ with
  | var x =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, hx, rfl⟩ := omap_eq_some h
    exact swapVar_get hEnv x hx
  | unit | bool _ | nat _ | none | nil =>
    intro _ _ h _ _ _
    cases Option.some.inj h
    rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2
  | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, ha, hb, rfl⟩ := omap2_eq_some h
    simp only [Expr.eval, ih1 ha hEnv, ih2 hb hEnv]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | op _ _ ih | len _ ih | tconst _ ih =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, ha, rfl⟩ := omap_eq_some h
    simp only [Expr.eval, ih ha hEnv]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, _, hc, ha, hb, rfl⟩ := omap3_eq_some h
    simp only [Expr.eval, ihc hc hEnv, iha ha hEnv, ihb hb hEnv]
  | caseOpt _ _ _ ihe ihn ihs =>
    intro _ _ h _ _ hEnv
    obtain ⟨c₁, _, _, hc, hn, hs, rfl⟩ := omap3_eq_some h
    simp only [Expr.eval, ihe hc hEnv]
    cases c₁.eval _ with
    | none => exact ihn hn hEnv
    | some x => exact ihs hs (hEnv.cons x)
  | caseSum _ _ _ ihe ihl ihr =>
    intro _ _ h _ _ hEnv
    obtain ⟨c₁, _, _, hc, hl, hr, rfl⟩ := omap3_eq_some h
    simp only [Expr.eval, ihe hc hEnv]
    cases c₁.eval _ with
    | inl x => exact ihl hl (hEnv.cons x)
    | inr y => exact ihr hr (hEnv.cons y)
  | letE _ _ ihe ihb =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, ha, hb, rfl⟩ := omap2_eq_some h
    simp only [Expr.eval, ihe ha hEnv]
    exact ihb hb (hEnv.cons _)
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, hl, hp, rfl⟩ := omap2_eq_some h
    simp only [Expr.eval, ihl hl hEnv]
    congr 1
    funext x
    exact ihp hp (hEnv.cons x)
  | foldrB _ _ _ _ ihl ihz ihf =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, _, hl, hz, hf, rfl⟩ := omap3_eq_some h
    simp only [Expr.eval, ihl hl hEnv, ihz hz hEnv]
    congr 1
    funext x acc
    exact ihf hf ((hEnv.cons acc).cons x)

private def swapComp {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {T₂ T₁ : List PT} :
    ∀ {Γ₂ Γ₁ : List PT} (_ : TailSwap T₂ T₁ Γ₂ Γ₁) {u : PT}, Comp pqxdhOps I Γ₂ u → Option (Comp pqxdhOps I Γ₁ u)
  | _, _, w, _, .ret e => omap Comp.ret (swapExpr w e)
  | _, _, w, _, .bind c k => omap2 Comp.bind (swapComp w c) (swapComp (w.cons _) k)
  | _, _, w, _, .ite b c d => omap3 Comp.ite (swapExpr w b) (swapComp w c) (swapComp w d)
  | _, _, w, _, .caseOpt e n s => omap3 Comp.caseOpt (swapExpr w e) (swapComp w n) (swapComp (w.cons _) s)
  | _, _, w, _, .caseSum e l r => omap3 Comp.caseSum (swapExpr w e) (swapComp (w.cons _) l) (swapComp (w.cons _) r)
  | _, _, w, _, .sample s e => omap (Comp.sample s) (swapExpr w e)
  | _, _, w, _, .query g e => omap (Comp.query g) (swapExpr w e)
  | _, _, w, _, .iter n e body => omap2 (Comp.iter n) (swapExpr w e) (swapComp (w.cons _) body)
  | _, _, w, _, .findM K l p => omap2 (Comp.findM K) (swapExpr w l) (swapComp (w.cons _) p)
  | _, _, w, _, .anyM K l p => omap2 (Comp.anyM K) (swapExpr w l) (swapComp (w.cons _) p)
  | _, _, w, _, .mapM K l f => omap2 (Comp.mapM K) (swapExpr w l) (swapComp (w.cons _) f)
  | _, _, w, _, .consumeFirstM K l p mk =>
      omap3 (Comp.consumeFirstM K) (swapExpr w l) (swapComp (w.cons _) p) (swapExpr (w.cons _) mk)
  | _, _, w, _, .foldM K l z f => omap3 (Comp.foldM K) (swapExpr w l) (swapExpr w z) (swapComp ((w.cons _).cons _) f)

private theorem g2_iterM_congr {ι : Type} {TS : OracleSpec ι} {α : Type} {f g : α → OracleComp TS α}
    (h : ∀ a, f a = g a) :
    ∀ n a, iterM f n a = iterM g n a
  | 0, _ => rfl
  | n + 1, a => by
    simp only [iterM, h a]
    exact bind_congr fun b => g2_iterM_congr h n b
private theorem g2_findML_congr {ι : Type} {TS : OracleSpec ι} {α : Type} {p q : α → OracleComp TS Bool}
    (h : ∀ x, p x = q x) :
    ∀ xs, findML p xs = findML q xs
  | [] => rfl
  | x :: xs => by simp only [findML, h x, g2_findML_congr h xs]
private theorem g2_anyML_congr {ι : Type} {TS : OracleSpec ι} {α : Type} {p q : α → OracleComp TS Bool}
    (h : ∀ x, p x = q x) :
    ∀ xs, anyML p xs = anyML q xs
  | [] => rfl
  | x :: xs => by simp only [anyML, h x, g2_anyML_congr h xs]
private theorem g2_mapML_congr {ι : Type} {TS : OracleSpec ι} {α β : Type} {f g : α → OracleComp TS β}
    (h : ∀ x, f x = g x) :
    ∀ xs, mapML f xs = mapML g xs
  | [] => rfl
  | x :: xs => by simp only [mapML, h x, g2_mapML_congr h xs]
private theorem g2_consumeFirstML_congr {ι : Type} {TS : OracleSpec ι} {α : Type} {p q : α → OracleComp TS Bool}
    {mk₁ mk₂ : α → α}
    (hp : ∀ x, p x = q x) (hm : ∀ x, mk₁ x = mk₂ x) :
    ∀ xs, consumeFirstML p mk₁ xs = consumeFirstML q mk₂ xs
  | [] => rfl
  | x :: xs => by
    simp only [consumeFirstML, hp x, hm x, g2_consumeFirstML_congr hp hm xs]
private theorem g2_foldML_congr {ι : Type} {TS : OracleSpec ι} {α β : Type} {f g : α → β → OracleComp TS β}
    (h : ∀ x b, f x b = g x b) :
    ∀ b xs, foldML f b xs = foldML g b xs
  | _, [] => rfl
  | b, x :: xs => by
    simp only [foldML, h x b]
    exact bind_congr fun b' => g2_foldML_congr h b' xs

private theorem swapComp_eval {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS}
    {T₂ T₁ : List PT} {τ₂ : Env T₂} {τ₁ : Env T₁} {Γ₂ Γ₁ : List PT} {u : PT} (c₂ : Comp pqxdhOps I Γ₂ u) :
    ∀ {w : TailSwap T₂ T₁ Γ₂ Γ₁} {c₁ : Comp pqxdhOps I Γ₁ u} (_ : swapComp w c₂ = some c₁)
      {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (_ : EnvSwap τ₂ τ₁ w ρ₂ ρ₁), c₂.eval ρ₂ = c₁.eval ρ₁ := by
  induction c₂ generalizing Γ₁ with
  | ret e =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, he, rfl⟩ := omap_eq_some h
    simp only [Comp.eval, swapExpr_eval e he hEnv]
  | bind _ _ ihc ihk =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, ha, hk, rfl⟩ := omap2_eq_some h
    simp only [Comp.eval, ihc ha hEnv]
    exact bind_congr fun x => ihk hk (hEnv.cons x)
  | ite _ _ _ iht ihf =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, _, hb, ht, hf, rfl⟩ := omap3_eq_some h
    simp only [Comp.eval, swapExpr_eval _ hb hEnv]
    split_ifs <;> [exact iht ht hEnv; exact ihf hf hEnv]
  | caseOpt _ _ _ ihn ihs =>
    intro _ _ h _ _ hEnv
    obtain ⟨e₁, _, _, he, hn, hs, rfl⟩ := omap3_eq_some h
    simp only [Comp.eval, swapExpr_eval _ he hEnv]
    cases e₁.eval _ with | none => exact ihn hn hEnv | some x => exact ihs hs (hEnv.cons x)
  | caseSum _ _ _ ihl ihr =>
    intro _ _ h _ _ hEnv
    obtain ⟨e₁, _, _, he, hl, hr, rfl⟩ := omap3_eq_some h
    simp only [Comp.eval, swapExpr_eval _ he hEnv]
    cases e₁.eval _ with | inl x => exact ihl hl (hEnv.cons x) | inr y => exact ihr hr (hEnv.cons y)
  | sample _ e | query _ e =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, he, rfl⟩ := omap_eq_some h
    dsimp only [Comp.eval]
    rw [swapExpr_eval e he hEnv]
  | iter n e _ ihb =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, he, hb, rfl⟩ := omap2_eq_some h
    simp only [Comp.eval, swapExpr_eval e he hEnv]
    exact g2_iterM_congr (fun x => ihb hb (hEnv.cons x)) n _
  | findM _ l _ ihp =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, hl, hp, rfl⟩ := omap2_eq_some h
    simp only [Comp.eval, swapExpr_eval l hl hEnv]
    exact g2_findML_congr (fun x => ihp hp (hEnv.cons x)) _
  | anyM _ l _ ihp =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, hl, hp, rfl⟩ := omap2_eq_some h
    simp only [Comp.eval, swapExpr_eval l hl hEnv]
    exact g2_anyML_congr (fun x => ihp hp (hEnv.cons x)) _
  | mapM _ l _ ihf =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, hl, hf, rfl⟩ := omap2_eq_some h
    simp only [Comp.eval, swapExpr_eval l hl hEnv]
    exact g2_mapML_congr (fun x => ihf hf (hEnv.cons x)) _
  | consumeFirstM _ l _ mk ihp =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, _, hl, hp, hmk, rfl⟩ := omap3_eq_some h
    simp only [Comp.eval, swapExpr_eval l hl hEnv]
    exact g2_consumeFirstML_congr (fun x => ihp hp (hEnv.cons x)) (fun x => swapExpr_eval mk hmk (hEnv.cons x)) _
  | foldM _ l z _ ihf =>
    intro _ _ h _ _ hEnv
    obtain ⟨_, _, _, hl, hz, hf, rfl⟩ := omap3_eq_some h
    simp only [Comp.eval, swapExpr_eval l hl hEnv, swapExpr_eval z hz hEnv]
    exact g2_foldML_congr (fun x acc => ihf hf ((hEnv.cons acc).cons x)) _ _

private class AutoSwap {T₂ T₁ : outParam (List PT)} {τ₂ : outParam (Env T₂)} {τ₁ : outParam (Env T₁)}
    {Γ₂ Γ₁ : List PT} (ρ₂ : Env Γ₂) (ρ₁ : Env Γ₁) where
  w : TailSwap T₂ T₁ Γ₂ Γ₁
  env : EnvSwap τ₂ τ₁ w ρ₂ ρ₁

private instance (priority := 50) autoSwap_base {R₂ R₁ : List PT} (ρ₂ : Env (params2Ty :: R₂))
    (ρ₁ : Env (paramsTy :: R₁)) :
    @AutoSwap (params2Ty :: R₂) (paramsTy :: R₁) ρ₂ ρ₁ _ _ ρ₂ ρ₁ := ⟨.base, .base⟩
private instance (priority := 100) autoSwap_cons {T₂ T₁ : List PT} {τ₂ : Env T₂} {τ₁ : Env T₁}
    {t : PT} {Γ₂ Γ₁ : List PT} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (x : t.denote) [h : @AutoSwap T₂ T₁ τ₂ τ₁ Γ₂ Γ₁ ρ₂ ρ₁] :
    @AutoSwap T₂ T₁ τ₂ τ₁ (t :: Γ₂) (t :: Γ₁) (.cons x ρ₂) (.cons x ρ₁) := ⟨h.w.cons t, h.env.cons x⟩

private theorem eval_swap {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {T₂ T₁ Γ₂ Γ₁ : List PT} {τ₂ : Env T₂}
    {τ₁ : Env T₁} {u : PT}
    {c₂ : Comp pqxdhOps I Γ₂ u} {c₁ : Comp pqxdhOps I Γ₁ u} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    [h : @AutoSwap T₂ T₁ τ₂ τ₁ Γ₂ Γ₁ ρ₂ ρ₁] (hc : swapComp h.w c₂ = some c₁ := by rfl) : c₂.eval ρ₂ = c₁.eval ρ₁ :=
      swapComp_eval c₂ hc h.env
private theorem eval_swap_expr {T₂ T₁ Γ₂ Γ₁ : List PT} {τ₂ : Env T₂} {τ₁ : Env T₁} {u : PT}
    {e₂ : Expr pqxdhOps Γ₂ u} {e₁ : Expr pqxdhOps Γ₁ u} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    [h : @AutoSwap T₂ T₁ τ₂ τ₁ Γ₂ Γ₁ ρ₂ ρ₁] (he : swapExpr h.w e₂ = some e₁ := by rfl) : e₂.eval ρ₂ = e₁.eval ρ₁ :=
      swapExpr_eval e₂ he h.env

private theorem step_letV {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {Γ₂ Γ₁ : List PT} {a u : PT}
    {e₂ : Expr pqxdhOps Γ₂ a} {e₁ : Expr pqxdhOps Γ₁ a} {k₂ : Var (a :: Γ₂) a →
      Comp pqxdhOps I (a :: Γ₂) u} {k₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) u}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (he : e₂.eval ρ₂ = e₁.eval ρ₁) (hk : ∀ x : a.denote,
      (k₂ .zero).eval (.cons x ρ₂) = (k₁ .zero).eval (.cons x ρ₁)) :
    (letV e₂ k₂).eval ρ₂ = (letV e₁ k₁).eval ρ₁ := by
  simp only [letV_eval, he]
  exact hk _
private theorem step_bindV {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {Γ₂ Γ₁ : List PT} {a u : PT}
    {c₂ : Comp pqxdhOps I Γ₂ a} {c₁ : Comp pqxdhOps I Γ₁ a} {k₂ : Var (a :: Γ₂) a →
      Comp pqxdhOps I (a :: Γ₂) u} {k₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) u}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (hc : c₂.eval ρ₂ = c₁.eval ρ₁) (hk : ∀ x : a.denote,
      (k₂ .zero).eval (.cons x ρ₂) = (k₁ .zero).eval (.cons x ρ₁)) :
    (bindV c₂ k₂).eval ρ₂ = (bindV c₁ k₁).eval ρ₁ := by
  dsimp only [bindV, Comp.eval]
  rw [hc]
  exact bind_congr hk
private theorem step_ite {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {Γ₂ Γ₁ : List PT} {u : PT}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {b₁ : Expr pqxdhOps Γ₁ .bool} {t₂ f₂ : Comp pqxdhOps I Γ₂ u}
      {t₁ f₁ : Comp pqxdhOps I Γ₁ u}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (hb : b₂.eval ρ₂ = b₁.eval ρ₁) (ht : t₂.eval ρ₂ = t₁.eval ρ₁) (hf : f₂.eval ρ₂ =
      f₁.eval ρ₁) :
    (Comp.ite b₂ t₂ f₂).eval ρ₂ = (Comp.ite b₁ t₁ f₁).eval ρ₁ := by
  dsimp only [Comp.eval]
  rw [hb]
  split_ifs <;> assumption
private theorem step_caseOptV {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {Γ₂ Γ₁ : List PT} {a u : PT}
    {e₂ : Expr pqxdhOps Γ₂ (.opt a)} {e₁ : Expr pqxdhOps Γ₁ (.opt a)} {n₂ : Comp pqxdhOps I Γ₂ u}
      {n₁ : Comp pqxdhOps I Γ₁ u}
    {s₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) u} {s₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) u}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (he : e₂.eval ρ₂ = e₁.eval ρ₁) (hn : n₂.eval ρ₂ = n₁.eval ρ₁) (hs : ∀ x : a.denote,
      (s₂ .zero).eval (.cons x ρ₂) = (s₁ .zero).eval (.cons x ρ₁)) :
    (caseOptV e₂ n₂ s₂).eval ρ₂ = (caseOptV e₁ n₁ s₁).eval ρ₁ := by
  dsimp only [caseOptV, Comp.eval]
  rw [he]
  cases e₁.eval ρ₁ with
  | none => exact hn
  | some x => exact hs x
private theorem step_findMV {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {Γ₂ Γ₁ : List PT} {a : PT} {K : Nat}
    {l₂ : Expr pqxdhOps Γ₂ (.list a)} {l₁ : Expr pqxdhOps Γ₁ (.list a)} {p₂ : Var (a :: Γ₂) a →
      Comp pqxdhOps I (a :: Γ₂) .bool} {p₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) .bool}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (hl : l₂.eval ρ₂ = l₁.eval ρ₁) (hp : ∀ x : a.denote,
      (p₂ .zero).eval (.cons x ρ₂) = (p₁ .zero).eval (.cons x ρ₁)) :
    (findMV K l₂ p₂).eval ρ₂ = (findMV K l₁ p₁).eval ρ₁ := by
  dsimp only [findMV, Comp.eval]
  rw [hl]
  exact g2_findML_congr hp _
private theorem step_foldMV {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {Γ₂ Γ₁ : List PT} {a b : PT} {K : Nat}
    {l₂ : Expr pqxdhOps Γ₂ (.list a)} {l₁ : Expr pqxdhOps Γ₁ (.list a)} {z₂ : Expr pqxdhOps Γ₂ b}
      {z₁ : Expr pqxdhOps Γ₁ b}
    {f₂ : Var (a :: b :: Γ₂) a → Var (a :: b :: Γ₂) b → Comp pqxdhOps I (a :: b :: Γ₂) b}
    {f₁ : Var (a :: b :: Γ₁) a → Var (a :: b :: Γ₁) b → Comp pqxdhOps I (a :: b :: Γ₁) b}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (hl : l₂.eval ρ₂ = l₁.eval ρ₁) (hz : z₂.eval ρ₂ = z₁.eval ρ₁)
    (hf : ∀ (x : a.denote) (acc : b.denote),
      (f₂ .zero (.succ .zero)).eval (.cons x (.cons acc ρ₂)) =
      (f₁ .zero (.succ .zero)).eval (.cons x (.cons acc ρ₁))) :
    (foldMV K l₂ z₂ f₂).eval ρ₂ = (foldMV K l₁ z₁ f₁).eval ρ₁ := by
  dsimp only [foldMV, Comp.eval]
  rw [hl, hz]
  exact g2_foldML_congr hf _ _

local macro "step_swaps" : tactic =>
  `(tactic| repeat first
    | refine step_ite eval_swap_expr eval_swap ?_ | refine step_caseOptV eval_swap_expr eval_swap fun _ => ?_
    | refine step_letV eval_swap_expr fun _ => ?_ | refine step_bindV eval_swap fun _ => ?_)

/-- `gdhFinish2` agrees identically (`=`) in `OracleComp` with `gdhFinish` on `params2ToFlat S pa2`. -/
theorem gdhFinish2_eval_eq (S : Setup) (K : Nat) (pa2 : params2Ty.denote) (sm : simTy.denote) (a : Bool) :
    (gdhFinish2 S K).eval (.cons (pa2, sm) (.cons a .nil)) = (gdhFinish S K).eval
    (.cons (params2ToFlat S pa2, sm) (.cons a .nil)) := by
  rcases pa2 with ⟨U, V, Up, pt, df, et, st, om, ot, md⟩
  unfold gdhFinish2 gdhFinish
  simp only [letV_eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', v, Expr.eval]
  have hDdh : ∀ {Γ₂ Γ₁ Γp₂ Γp₁ : List PT} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} [Ext Γp₂ Γ₂] (p₂ : Var Γp₂ params2Ty)
    [Ext Γp₁ Γ₁] (p₁ : Var Γp₁ paramsTy) (z : (B 32).denote),
      ρ₂.get (Ext.wk p₂) = (U, (V, (Up, (pt, (df, (et, (st, (om, (ot, md))))))))) →
      ρ₁.get (Ext.wk p₁) = params2ToFlat S (U, (V, (Up, (pt, (df, (et, (st, (om, (ot, md))))))))) →
      (ddhQ (pa2U (v p₂)) (pa2V (v p₂)) (v (.zero : Var (B 32 :: Γ₂) (B 32)))).eval (.cons z ρ₂) =
        (ddhQ (paU (v p₁)) (paV (v p₁)) (v (.zero : Var (B 32 :: Γ₁) (B 32)))).eval (.cons z ρ₁) := by
    intro _ _ _ _ _ _ _ p₂ _ p₁ z h2 h1
    simp only [ddhQ, pa2U, pa2V, paU, paV, v, Expr.eval, Comp.eval, Env.get_zero', Env.get_succ', Ext.step_wk',
      Ext.refl_wk']
    rw [h2, h1]
    rfl
  refine step_ite (by simp only [natEq, pa2Mode, paMode, Expr.eval, params2ToFlat]; rfl) ?_ ?_
  · unfold extractMode0_2C extractMode0C
    refine step_bindV (step_findMV eval_swap_expr fun z => hDdh _ _ z rfl rfl) fun _ =>
      step_caseOptV eval_swap_expr ?_ fun _ => eval_swap
    step_swaps
    refine step_bindV (step_foldMV eval_swap_expr eval_swap_expr fun _ _ => ?_) fun _ =>
      step_caseOptV eval_swap_expr ?_ fun _ => eval_swap
    · unfold findMapStep2C findMapStepC
      refine step_caseOptV eval_swap_expr ?_ fun _ => eval_swap
      step_swaps
      exact step_bindV (hDdh _ _ _ rfl rfl) fun _ => eval_swap
    · step_swaps
      refine step_bindV (step_foldMV eval_swap_expr eval_swap_expr fun _ _ => ?_) fun _ => eval_swap
      unfold findMapStep2C findMapStepC
      refine step_caseOptV eval_swap_expr ?_ fun _ => eval_swap
      step_swaps
      exact step_bindV (hDdh _ _ _ rfl rfl) fun _ => eval_swap
  · refine step_ite (by simp only [natEq, pa2Mode, paMode, Expr.eval, params2ToFlat]; rfl) ?_
      (step_ite (by simp only [natEq, pa2Mode, paMode, Expr.eval, params2ToFlat]; rfl) ?_ ?_) <;>
      (unfold logFind2C logFindC; exact step_bindV (step_findMV eval_swap_expr fun z => hDdh _ _ z rfl rfl) fun _ =>
        eval_swap)

private def mapGdh2 (S : Setup) (r : keyIndRespTy.denote × gdhState2Ty.denote) :
    keyIndRespTy.denote × gdhStateTy.denote :=
  (r.1, (params2ToFlat S r.2.1, r.2.2))

private theorem wrapSim2_map_eq (S : Setup) {Γpa₂ Γ₂ Γpa₁ Γ₁ : List PT} [Ext Γpa₂ Γ₂] [Ext Γpa₁ Γ₁]
    (pa₂ : Var Γpa₂ params2Ty) (c₂ : Comp pqxdhOps pqGapDhIface Γ₂ (.prod keyIndRespTy simTy))
    (pa₁ : Var Γpa₁ paramsTy) (c₁ : Comp pqxdhOps pqGapDhIface Γ₁ (.prod keyIndRespTy simTy))
    (ρ₂ : Env Γ₂) (ρ₁ : Env Γ₁) (pa2 : params2Ty.denote) (hc : c₂.eval ρ₂ = c₁.eval ρ₁)
    (hpa₂ : ρ₂.get (Ext.wk pa₂) = pa2 := by simp only [Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk'])
    (hpa₁ : ρ₁.get (Ext.wk pa₁) = params2ToFlat S pa2 := by
      simp only [Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']) :
    mapGdh2 S <$> (wrapSim2 pa₂ c₂).eval ρ₂ = (wrapSim pa₁ c₁).eval ρ₁ ∧ ∀ r ∈ support
    ((wrapSim2 pa₂ c₂).eval ρ₂), r.2.1 = pa2 := by
  unfold wrapSim2 wrapSim mapGdh2
  simp only [bindV, Comp.eval, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hpa₂, hpa₁]
  refine ⟨by rw [hc, map_eq_bind_pure_comp]; simp only [bind_assoc, Function.comp_def, pure_bind], fun r hr => ?_⟩
  rw [mem_support_bind_iff] at hr
  obtain ⟨_, _, hx⟩ := hr
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  rfl

private theorem wrapBase2_map_eq (S : Setup) {Γpa₂ Γsm₂ Γ₂ Γpa₁ Γsm₁ Γ₁ : List PT}
    [Ext Γpa₂ Γ₂] [Ext Γsm₂ Γ₂] [Ext Γpa₁ Γ₁] [Ext Γsm₁ Γ₁]
    (pa₂ : Var Γpa₂ params2Ty) (sm₂ : Var Γsm₂ simTy)
      (c₂ : Comp pqxdhOps pqPrimIface Γ₂ (.prod keyIndRespTy keyIndStateTy))
    (pa₁ : Var Γpa₁ paramsTy) (sm₁ : Var Γsm₁ simTy)
      (c₁ : Comp pqxdhOps pqPrimIface Γ₁ (.prod keyIndRespTy keyIndStateTy))
    (ρ₂ : Env Γ₂) (ρ₁ : Env Γ₁) (pa2 : params2Ty.denote) (sm : simTy.denote) (hc : c₂.eval ρ₂ = c₁.eval ρ₁)
    (hpa₂ : ρ₂.get (Ext.wk pa₂) = pa2 := by simp only [Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk'])
    (hpa₁ : ρ₁.get (Ext.wk pa₁) = params2ToFlat S pa2 := by
      simp only [Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk'])
    (hsm₂ : ρ₂.get (Ext.wk sm₂) = sm := by simp only [Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk'])
    (hsm₁ : ρ₁.get (Ext.wk sm₁) = sm := by simp only [Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']) :
    mapGdh2 S <$> (wrapBase2 pa₂ sm₂ c₂).eval ρ₂ = (wrapBase pa₁ sm₁ c₁).eval ρ₁ ∧ ∀ r ∈ support
    ((wrapBase2 pa₂ sm₂ c₂).eval ρ₂), r.2.1 = pa2 := by
  unfold wrapBase2 wrapBase mapGdh2
  have hg : (gPrim c₂).eval ρ₂ = (gPrim c₁).eval ρ₁ := by simp only [gPrim_eval, hc]
  simp only [bindV, Comp.eval, v, Expr.eval, smUpd, smMk, smFgL, smRaw, smLog, smPows,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hpa₂, hpa₁, hsm₂, hsm₁]
  refine ⟨by rw [hg, map_eq_bind_pure_comp]; simp only [bind_assoc, Function.comp_def, pure_bind], fun r hr => ?_⟩
  rw [mem_support_bind_iff] at hr
  obtain ⟨_, _, hx⟩ := hr
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  rfl

private theorem opkTarget_match_eq (S : Setup) (pa2 : params2Ty.denote) (hB : InBoundsParams2 S pa2)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    (pa2.2.2.2.2.2.2.2.1 && match pa2.2.2.2.2.2.2.2.2.1 with
      | none => false
      | some op => decide (u.val = op.1) && (decide (j.val = op.2.1) && decide (o.val = op.2.2))) =
      ((params2ToFlat S pa2).2.2.2.2.2.2.2.2.1 &&
    decide (Nat.min S.N_opk S.N_opk_tot * (Nat.min S.N_recv S.N_spk_tot * u.val + j.val) + o.val =
    (params2ToFlat S pa2).2.2.2.2.2.2.2.2.2.1)) := by
  simp only [Nat.mul_comm (Nat.min S.N_opk S.N_opk_tot), Nat.mul_comm (Nat.min S.N_recv S.N_spk_tot) u.val]
  have hIdPos : 0 < S.N_id := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hSpkPos : 0 < S.N_spk_tot := Nat.mul_pos hIdPos (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hTotNe : fgTotalIndexCount S ≠ 0 := by
    unfold fgTotalIndexCount
    have := Nat.mul_pos hIdPos hSpkPos
    omega
  have hMinR : Nat.min S.N_recv S.N_spk_tot = S.N_recv := min_mul_left_pos hIdPos
  have hMinO : Nat.min S.N_opk S.N_opk_tot = S.N_opk := min_mul_left_pos hSpkPos
  rcases pa2 with ⟨_, _, _, _, _, _, _, om, ot, _⟩
  have hOt := (hB.resolve_left hTotNe).2.2.2
  cases om with
  | false => simp [params2ToFlat]
  | true =>
    have hslt : u.val * S.N_recv + j.val < S.N_spk_tot := mul_add_lt_mul u.isLt j.isLt
    cases ot with
    | none => simp [params2ToFlat, hMinR, hMinO,
        show (u.val * S.N_recv + j.val) * S.N_opk +
        o.val ≠ S.N_opk_tot from Nat.ne_of_lt (mul_add_lt_mul hslt o.isLt)]
    | some op =>
      rcases op with ⟨uT, jT, oT⟩
      obtain ⟨_, hjT, hoT⟩ := hOt uT jT oT rfl
      simp only [params2ToFlat, hMinR, hMinO]
      by_cases hEq : u.val = uT ∧ j.val = jT ∧ o.val = oT
      · rcases hEq with ⟨rfl, rfl, rfl⟩
        simp
      · have hNe : (u.val * S.N_recv + j.val) * S.N_opk + o.val ≠ (uT * S.N_recv + jT) * S.N_opk + oT := fun h => by
          obtain ⟨h1, rfl⟩ := (nat_mul_add_eq_iff o.isLt hoT).mp h
          obtain ⟨rfl, rfl⟩ := (nat_mul_add_eq_iff j.isLt hjT).mp h1
          exact hEq ⟨rfl, rfl, rfl⟩
        simp only [Bool.true_and, hNe, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        tauto

private theorem ephTarget_opk_match_eq (S : Setup) (pa2 : params2Ty.denote) (hB : InBoundsParams2 S pa2)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) :
    ((!pa2.2.2.2.2.1) && match pa2.2.2.2.2.2.1 with
      | none => false
      | some t => t.1 && (decide (u.val = t.2.1) && decide (i.val = t.2.2))) =
      ((!(params2ToFlat S pa2).2.2.2.2.2.1) && decide (Nat.min S.N_send_opk S.N_send_opk_tot * u.val + i.val =
    (params2ToFlat S pa2).2.2.2.2.2.2.1)) := by
  simp only [Nat.mul_comm (Nat.min S.N_send_opk S.N_send_opk_tot) u.val]
  have hIdPos : 0 < S.N_id := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hSendPos : 0 < S.N_send_tot :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hIdPos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) (Nat.le_add_right _ _)
  have hTotNe : fgTotalIndexCount S ≠ 0 := by
    unfold fgTotalIndexCount
    have := Nat.mul_pos hSendPos hIdPos
    omega
  have hMinSO : Nat.min S.N_send_opk S.N_send_opk_tot = S.N_send_opk := min_mul_left_pos hIdPos
  rcases pa2 with ⟨_, _, _, _, df, et, _, _, _, _⟩
  have hEt := (hB.resolve_left hTotNe).2.1
  cases df with
  | true => simp [params2ToFlat]
  | false =>
    have hslt : u.val * S.N_send_opk + i.val < S.N_send_opk_tot := mul_add_lt_mul u.isLt i.isLt
    cases et with
    | none =>
      simp [params2ToFlat, hMinSO,
        Nat.ne_of_lt (show u.val * S.N_send_opk + i.val < S.N_send_tot by unfold Setup.N_send_tot; omega)]
    | some t =>
      rcases t with ⟨bT, uT, iT⟩
      cases bT with
      | false => simp [params2ToFlat, hMinSO,
          show u.val * S.N_send_opk + i.val ≠ S.N_send_opk_tot +
          (uT * Nat.min S.N_send_no_opk S.N_send_no_opk_tot + iT) by omega]
      | true =>
        obtain ⟨_, hiT⟩ := hEt true uT iT rfl
        simp only [params2ToFlat, hMinSO, Bool.false_eq_true, ↓reduceIte]
        by_cases hEq : u.val = uT ∧ i.val = iT
        · rcases hEq with ⟨rfl, rfl⟩
          simp
        · have hNe : u.val * S.N_send_opk + i.val ≠ uT * S.N_send_opk + iT := fun h =>
            hEq ((nat_mul_add_eq_iff i.isLt hiT).mp h)
          simp only [Bool.not_false, Bool.true_and, hNe, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          tauto

private theorem ephTarget_noOpk_match_eq (S : Setup) (pa2 : params2Ty.denote) (hB : InBoundsParams2 S pa2)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) :
    ((!pa2.2.2.2.2.1) && match pa2.2.2.2.2.2.1 with
      | none => false
      | some t => (!t.1) && (decide (u.val = t.2.1) && decide (i.val = t.2.2))) =
      ((!(params2ToFlat S pa2).2.2.2.2.2.1) &&
    decide (S.N_send_opk_tot + (Nat.min S.N_send_no_opk S.N_send_no_opk_tot * u.val + i.val) =
    (params2ToFlat S pa2).2.2.2.2.2.2.1)) := by
  simp only [Nat.mul_comm (Nat.min S.N_send_no_opk S.N_send_no_opk_tot) u.val]
  have hIdPos : 0 < S.N_id := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hSendPos : 0 < S.N_send_tot :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hIdPos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) (Nat.le_add_left _ _)
  have hTotNe : fgTotalIndexCount S ≠ 0 := by
    unfold fgTotalIndexCount
    have := Nat.mul_pos hSendPos hIdPos
    omega
  have hMinSN : Nat.min S.N_send_no_opk S.N_send_no_opk_tot = S.N_send_no_opk := min_mul_left_pos hIdPos
  rcases pa2 with ⟨_, _, _, _, df, et, _, _, _, _⟩
  have hEt := (hB.resolve_left hTotNe).2.1
  cases df with
  | true => simp [params2ToFlat]
  | false =>
    have hslt : u.val * S.N_send_no_opk + i.val < S.N_send_no_opk_tot := mul_add_lt_mul u.isLt i.isLt
    cases et with
    | none =>
      simp [params2ToFlat, hMinSN,
        Nat.ne_of_lt (show S.N_send_opk_tot + (u.val * S.N_send_no_opk + i.val) <
        S.N_send_tot by unfold Setup.N_send_tot; omega)]
    | some t =>
      rcases t with ⟨bT, uT, iT⟩
      cases bT with
      | true =>
        obtain ⟨huT, hiT⟩ := hEt true uT iT rfl
        have hMinSO : Nat.min S.N_send_opk S.N_send_opk_tot = S.N_send_opk := min_mul_left_pos hIdPos
        have hne : S.N_send_opk_tot + (u.val * S.N_send_no_opk + i.val) ≠ uT * S.N_send_opk + iT :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le (mul_add_lt_mul huT (by simpa using hiT)) (Nat.le_add_right _ _))
        simp [params2ToFlat, hMinSN, hMinSO, hne]
      | false =>
        obtain ⟨_, hiT⟩ := hEt false uT iT rfl
        simp only [params2ToFlat, hMinSN, Bool.false_eq_true, ↓reduceIte]
        by_cases hEq : u.val = uT ∧ i.val = iT
        · rcases hEq with ⟨rfl, rfl⟩
          simp
        · have hNe : S.N_send_opk_tot + (u.val * S.N_send_no_opk + i.val) ≠ S.N_send_opk_tot +
            (uT * S.N_send_no_opk + iT) :=
            fun h => hEq ((nat_mul_add_eq_iff i.isLt hiT).mp (by omega))
          simp only [Bool.not_false, Bool.true_and, hNe, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          tauto

private theorem step_caseSumV {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {Γ₂ Γ₁ : List PT} {a b u : PT}
    {e₂ : Expr pqxdhOps Γ₂ (.sum a b)} {e₁ : Expr pqxdhOps Γ₁ (.sum a b)}
    {l₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) u} {l₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) u}
    {r₂ : Var (b :: Γ₂) b → Comp pqxdhOps I (b :: Γ₂) u} {r₁ : Var (b :: Γ₁) b → Comp pqxdhOps I (b :: Γ₁) u}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (he : e₂.eval ρ₂ = e₁.eval ρ₁)
    (hl : ∀ x : a.denote, (l₂ .zero).eval (.cons x ρ₂) = (l₁ .zero).eval (.cons x ρ₁))
    (hr : ∀ y : b.denote, (r₂ .zero).eval (.cons y ρ₂) = (r₁ .zero).eval (.cons y ρ₁)) :
    (caseSumV e₂ l₂ r₂).eval ρ₂ = (caseSumV e₁ l₁ r₁).eval ρ₁ := by
  dsimp only [caseSumV, Comp.eval]
  rw [he]
  cases e₁.eval ρ₁ with
  | inl x => exact hl x
  | inr y => exact hr y

private theorem v_cons_eval {Γ Δ : List PT} {a u : PT} [Ext Γ Δ] (x : Var Γ u) (v0 : a.denote) (ρ : Env Δ) :
    (v x (Δ := a :: Δ)).eval (.cons v0 ρ) = (v x (Δ := Δ)).eval ρ := rfl

private theorem v_zero_eval {Γ : List PT} {a : PT} (v0 : a.denote) (ρ : Env Γ) :
    (v (.zero : Var (a :: Γ) a) (Δ := a :: Γ)).eval (.cons v0 ρ) = v0 := rfl

private theorem step_gPrim {Γ₂ Γ₁ : List PT} {u : PT}
    {c₂ : Comp pqxdhOps pqPrimIface Γ₂ u} {c₁ : Comp pqxdhOps pqPrimIface Γ₁ u}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (hc : c₂.eval ρ₂ = c₁.eval ρ₁) :
    (gPrim c₂).eval ρ₂ = (gPrim c₁).eval ρ₁ := by
  simp only [gPrim_eval, hc]

private theorem step_query {ι : Type} {TS : OracleSpec ι} {I : Iface pqSig TS} {Γ₂ Γ₁ : List PT}
    (g : I.Tag) {e₂ : Expr pqxdhOps Γ₂ (I.dom g)} {e₁ : Expr pqxdhOps Γ₁ (I.dom g)}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (he : e₂.eval ρ₂ = e₁.eval ρ₁) :
    (Comp.query (O := pqxdhOps) (I := I) g e₂).eval ρ₂ =
      (Comp.query (O := pqxdhOps) (I := I) g e₁).eval ρ₁ := by
  dsimp only [Comp.eval]; rw [he]

private theorem step_op {Γ₂ Γ₁ : List PT} (o : pqxdhOps.Op)
    {e₂ : Expr pqxdhOps Γ₂ (pqxdhOps.dom o)} {e₁ : Expr pqxdhOps Γ₁ (pqxdhOps.dom o)}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (he : e₂.eval ρ₂ = e₁.eval ρ₁) :
    (Expr.op o e₂).eval ρ₂ = (Expr.op o e₁).eval ρ₁ := by
  dsimp only [Expr.eval]; rw [he]

private theorem step_lenB {n : ℕ+} {Γ₂ Γ₁ : List PT}
    {e₂ : Expr pqxdhOps Γ₂ (B n)} {e₁ : Expr pqxdhOps Γ₁ (B n)} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (he : e₂.eval ρ₂ = e₁.eval ρ₁) : (lenB e₂).eval ρ₂ = (lenB e₁).eval ρ₁ :=
  step_op _ he

private theorem step_qIsCanonical {Γ₂ Γ₁ : List PT}
    {e₂ : Expr pqxdhOps Γ₂ (B 32)} {e₁ : Expr pqxdhOps Γ₁ (B 32)} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (he : e₂.eval ρ₂ = e₁.eval ρ₁) : (qIsCanonical e₂).eval ρ₂ = (qIsCanonical e₁).eval ρ₁ :=
  step_query _ he

private theorem step_qPow8 {Γ₂ Γ₁ : List PT}
    {e₂ : Expr pqxdhOps Γ₂ (B 32)} {e₁ : Expr pqxdhOps Γ₁ (B 32)} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (he : e₂.eval ρ₂ = e₁.eval ρ₁) : (qPow8 e₂).eval ρ₂ = (qPow8 e₁).eval ρ₁ :=
  step_query _ he

private theorem step_qX25519 {Γ₂ Γ₁ : List PT}
    {e₂ : Expr pqxdhOps Γ₂ (.prod (B 32) (B 32))} {e₁ : Expr pqxdhOps Γ₁ (.prod (B 32) (B 32))}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁} (he : e₂.eval ρ₂ = e₁.eval ρ₁) :
    (qX25519 e₂).eval ρ₂ = (qX25519 e₁).eval ρ₁ :=
  step_query _ he

private theorem step_ddhQ {Γ₂ Γ₁ : List PT}
    {u₂ v₂ w₂ : Expr pqxdhOps Γ₂ (B 32)} {u₁ v₁ w₁ : Expr pqxdhOps Γ₁ (B 32)}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (hu : u₂.eval ρ₂ = u₁.eval ρ₁) (hv : v₂.eval ρ₂ = v₁.eval ρ₁) (hw : w₂.eval ρ₂ = w₁.eval ρ₁) :
    (ddhQ u₂ v₂ w₂).eval ρ₂ = (ddhQ u₁ v₁ w₁).eval ρ₁ :=
  step_query _ (by dsimp only [Expr.eval]; exact Prod.ext hu (Prod.ext hv hw))

private theorem mkSecretPosC_congr {Γ₂ Γ₁ : List PT} {z₂ : Expr pqxdhOps Γ₂ (B 32)}
    {z₁ : Expr pqxdhOps Γ₁ (B 32)} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (hz : z₂.eval ρ₂ = z₁.eval ρ₁) :
    (mkSecretPosC z₂).eval ρ₂ = (mkSecretPosC z₁).eval ρ₁ := by
  unfold mkSecretPosC
  refine step_letV hz fun _ => ?_
  refine step_bindV (step_gPrim (step_qIsCanonical (by simp only [v_zero_eval]))) fun _ => ?_
  simp only [Comp.eval, Expr.eval, v_cons_eval, v_zero_eval]

private theorem mkPairPosC_congr {Γ₂ Γ₁ : List PT}
    {pk1₂ pk2₂ : Expr pqxdhOps Γ₂ (B 32)} {pk1₁ pk2₁ : Expr pqxdhOps Γ₁ (B 32)}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (h1 : pk1₂.eval ρ₂ = pk1₁.eval ρ₁) (h2 : pk2₂.eval ρ₂ = pk2₁.eval ρ₁) :
    (mkPairPosC pk1₂ pk2₂).eval ρ₂ = (mkPairPosC pk1₁ pk2₁).eval ρ₁ := by
  unfold mkPairPosC
  refine step_letV (by simp only [Expr.eval, h1, h2]) fun _ => ?_
  refine step_bindV (step_gPrim (step_qPow8 (by simp only [Expr.eval, v_zero_eval]))) fun _ => ?_
  refine step_bindV (step_gPrim (step_qPow8 (by simp only [Expr.eval, v_cons_eval, v_zero_eval]))) fun _ => ?_
  simp only [Comp.eval, Expr.eval, v_cons_eval, v_zero_eval]

private theorem computePosC_congr {Γ₂ Γ₁ : List PT}
    {sk1₂ sk2₂ pk1₂ pk2₂ : Expr pqxdhOps Γ₂ (B 32)}
    {sk1₁ sk2₁ pk1₁ pk2₁ : Expr pqxdhOps Γ₁ (B 32)}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (hs1 : sk1₂.eval ρ₂ = sk1₁.eval ρ₁) (hs2 : sk2₂.eval ρ₂ = sk2₁.eval ρ₁)
    (hp1 : pk1₂.eval ρ₂ = pk1₁.eval ρ₁) (hp2 : pk2₂.eval ρ₂ = pk2₁.eval ρ₁) :
    (computePosC sk1₂ sk2₂ pk1₂ pk2₂).eval ρ₂ = (computePosC sk1₁ sk2₁ pk1₁ pk2₁).eval ρ₁ := by
  unfold computePosC
  refine step_ite (by
    dsimp only [natEq, Expr.eval]
    exact congrArg (fun n => !decide (n = 0)) (step_lenB hs1)) ?_ ?_
  · refine step_bindV (step_gPrim (step_qX25519 (by simp only [Expr.eval, hs1, hp2]))) fun _ =>
      mkSecretPosC_congr (by simp only [v_zero_eval])
  · refine step_ite (by
      dsimp only [natEq, Expr.eval]
      exact congrArg (fun n => !decide (n = 0)) (step_lenB hs2)) ?_ (mkPairPosC_congr hp1 hp2)
    refine step_bindV (step_gPrim (step_qX25519 (by simp only [Expr.eval, hs2, hp1]))) fun _ =>
      mkSecretPosC_congr (by simp only [v_zero_eval])

private theorem computeOptPosInitC_congr {Γ₂ Γ₁ : List PT}
    {sk1₂ pk1₂ : Expr pqxdhOps Γ₂ (B 32)} {opk₂ : Expr pqxdhOps Γ₂ (.opt (.prod U32 (B 32)))}
    {sk1₁ pk1₁ : Expr pqxdhOps Γ₁ (B 32)} {opk₁ : Expr pqxdhOps Γ₁ (.opt (.prod U32 (B 32)))}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (hs : sk1₂.eval ρ₂ = sk1₁.eval ρ₁) (hp : pk1₂.eval ρ₂ = pk1₁.eval ρ₁)
    (ho : opk₂.eval ρ₂ = opk₁.eval ρ₁) :
    (computeOptPosInitC sk1₂ pk1₂ opk₂).eval ρ₂ = (computeOptPosInitC sk1₁ pk1₁ opk₁).eval ρ₁ := by
  unfold computeOptPosInitC
  refine step_letV (by simp only [Expr.eval, hs, hp, ho]) fun _ => ?_
  refine step_caseOptV (by simp only [Expr.eval, v_zero_eval]) rfl fun _ => ?_
  refine step_bindV (computePosC_congr
    (by simp only [Expr.eval, v_cons_eval, v_zero_eval])
    rfl
    (by simp only [Expr.eval, v_cons_eval, v_zero_eval])
    (by simp only [Expr.eval, v_zero_eval])) fun _ => rfl

private theorem ddhEqC_congr {Γ₂ Γ₁ : List PT}
    {p1₂ p2₂ : Expr pqxdhOps Γ₂ fgPosTy} {p1₁ p2₁ : Expr pqxdhOps Γ₁ fgPosTy}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (h1 : p1₂.eval ρ₂ = p1₁.eval ρ₁) (h2 : p2₂.eval ρ₂ = p2₁.eval ρ₁) :
    (ddhEqC p1₂ p2₂).eval ρ₂ = (ddhEqC p1₁ p2₁).eval ρ₁ := by
  unfold ddhEqC
  refine step_letV (by simp only [Expr.eval, h1, h2]) fun _ => ?_
  refine step_caseSumV (by simp only [Expr.eval, v_zero_eval]) (fun _ => ?_) (fun _ => ?_)
  · refine step_caseSumV (by simp only [Expr.eval, v_cons_eval, v_zero_eval])
      (fun _ => by simp only [Comp.eval, eqB, Expr.eval, v_cons_eval, v_zero_eval]) (fun _ => ?_)
    refine step_ite (by simp only [Expr.eval, v_cons_eval, v_zero_eval]) ?_ rfl
    exact step_ddhQ (by simp only [Expr.eval, v_zero_eval])
      (by simp only [Expr.eval, v_zero_eval]) (by simp only [Expr.eval, v_cons_eval, v_zero_eval])
  · refine step_caseSumV (by simp only [Expr.eval, v_cons_eval, v_zero_eval])
      (fun _ => ?_) (fun _ => by simp only [Comp.eval, orE, eqB, Expr.eval, v_cons_eval, v_zero_eval]; rfl)
    refine step_ite (by simp only [Expr.eval, v_zero_eval]) ?_ rfl
    exact step_ddhQ (by simp only [Expr.eval, v_cons_eval, v_zero_eval])
      (by simp only [Expr.eval, v_cons_eval, v_zero_eval]) (by simp only [Expr.eval, v_zero_eval])

private theorem ddhEqOptC_congr {Γ₂ Γ₁ : List PT}
    {p1₂ p2₂ : Expr pqxdhOps Γ₂ (.opt fgPosTy)} {p1₁ p2₁ : Expr pqxdhOps Γ₁ (.opt fgPosTy)}
    {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (h1 : p1₂.eval ρ₂ = p1₁.eval ρ₁) (h2 : p2₂.eval ρ₂ = p2₁.eval ρ₁) :
    (ddhEqOptC p1₂ p2₂).eval ρ₂ = (ddhEqOptC p1₁ p2₁).eval ρ₁ := by
  unfold ddhEqOptC
  refine step_letV (by simp only [Expr.eval, h1, h2]) fun _ => ?_
  refine step_caseOptV (by simp only [Expr.eval, v_zero_eval])
    (step_caseOptV (by simp only [Expr.eval, v_zero_eval]) rfl fun _ => rfl) fun _ => ?_
  refine step_caseOptV (by simp only [Expr.eval, v_cons_eval, v_zero_eval])
    rfl fun _ => ddhEqC_congr
      (by simp only [v_cons_eval, v_zero_eval])
      (by simp only [v_zero_eval])

private theorem fgPatchC_congr (K : Nat)
    {Γ₁₂ Γ₂₂ Γ₃₂ Γ₄₂ Γ₅₂ Δ₂ Γ₁₁ Γ₂₁ Γ₃₁ Γ₄₁ Γ₅₁ Δ₁ : List PT}
    [Ext Γ₁₂ Δ₂] [Ext Γ₂₂ Δ₂] [Ext Γ₃₂ Δ₂] [Ext Γ₄₂ Δ₂] [Ext Γ₅₂ Δ₂]
    [Ext Γ₁₁ Δ₁] [Ext Γ₂₁ Δ₁] [Ext Γ₃₁ Δ₁] [Ext Γ₄₁ Δ₁] [Ext Γ₅₁ Δ₁]
    {p1₂ : Var Γ₁₂ fgPosTy} {p2₂ : Var Γ₂₂ fgPosTy} {p3₂ : Var Γ₃₂ fgPosTy}
    {p4₂ : Var Γ₄₂ (.opt fgPosTy)} {ss₂ : Var Γ₅₂ (B 32)} {fgL₂ : Expr pqxdhOps Δ₂ (.list fgPatchEntryTy)}
    {p1₁ : Var Γ₁₁ fgPosTy} {p2₁ : Var Γ₂₁ fgPosTy} {p3₁ : Var Γ₃₁ fgPosTy}
    {p4₁ : Var Γ₄₁ (.opt fgPosTy)} {ss₁ : Var Γ₅₁ (B 32)} {fgL₁ : Expr pqxdhOps Δ₁ (.list fgPatchEntryTy)}
    {ρ₂ : Env Δ₂} {ρ₁ : Env Δ₁}
    (hp1 : (v p1₂ (Δ := Δ₂)).eval ρ₂ = (v p1₁ (Δ := Δ₁)).eval ρ₁)
    (hp2 : (v p2₂ (Δ := Δ₂)).eval ρ₂ = (v p2₁ (Δ := Δ₁)).eval ρ₁)
    (hp3 : (v p3₂ (Δ := Δ₂)).eval ρ₂ = (v p3₁ (Δ := Δ₁)).eval ρ₁)
    (hp4 : (v p4₂ (Δ := Δ₂)).eval ρ₂ = (v p4₁ (Δ := Δ₁)).eval ρ₁)
    (hss : (v ss₂ (Δ := Δ₂)).eval ρ₂ = (v ss₁ (Δ := Δ₁)).eval ρ₁)
    (hfg : fgL₂.eval ρ₂ = fgL₁.eval ρ₁) :
    (fgPatchC K p1₂ p2₂ p3₂ p4₂ ss₂ fgL₂).eval ρ₂ = (fgPatchC K p1₁ p2₁ p3₁ p4₁ ss₁ fgL₁).eval ρ₁ := by
  unfold fgPatchC
  refine step_letV hfg fun _ => ?_
  refine step_bindV (step_findMV (by simp only [v_zero_eval]) fun _ => ?_) fun _ => ?_
  · unfold entryMatchesC
    refine step_ite (by simp only [eqB, feSs, Expr.eval, v_cons_eval, v_zero_eval, hss]) rfl ?_
    refine step_bindV (ddhEqC_congr
      (by simp only [v_cons_eval, hp1])
      (by simp only [fePos1, Expr.eval, v_zero_eval])) fun _ => ?_
    refine step_bindV (ddhEqC_congr
      (by simp only [v_cons_eval, hp2])
      (by simp only [fePos2, Expr.eval, v_cons_eval, v_zero_eval])) fun _ => ?_
    refine step_bindV (ddhEqC_congr
      (by simp only [v_cons_eval, hp3])
      (by simp only [fePos3, Expr.eval, v_cons_eval, v_zero_eval])) fun _ => ?_
    refine step_bindV (ddhEqOptC_congr
      (by simp only [v_cons_eval, hp4])
      (by simp only [fePos4, Expr.eval, v_cons_eval, v_zero_eval])) fun _ => ?_
    simp only [Comp.eval, Expr.eval, v_cons_eval, v_zero_eval]
  · refine step_caseOptV (by simp only [v_zero_eval]) ?_
      (fun _ => by simp only [Comp.eval, feDk, Expr.eval, v_cons_eval, v_zero_eval])
    refine step_bindV rfl fun _ => ?_
    simp only [Comp.eval, feMk, Expr.eval, v_cons_eval, v_zero_eval, hp1, hp2, hp3, hp4, hss]

private theorem findHonestC_congr (S : Setup) (K : Nat)
    {Γ₂ Δ₂ Γ₁ Δ₁ : List PT} [Ext Γ₂ Δ₂] [Ext Γ₁ Δ₁]
    {st₂ : Var Γ₂ keyIndStateTy} {ik₂ : Expr pqxdhOps Δ₂ (B 32)}
    {st₁ : Var Γ₁ keyIndStateTy} {ik₁ : Expr pqxdhOps Δ₁ (B 32)}
    {ρ₂ : Env Δ₂} {ρ₁ : Env Δ₁}
    (hst : (v st₂ (Δ := Δ₂)).eval ρ₂ = (v st₁ (Δ := Δ₁)).eval ρ₁)
    (hik : ik₂.eval ρ₂ = ik₁.eval ρ₁) :
    (findHonestC S K st₂ ik₂).eval ρ₂ = (findHonestC S K st₁ ik₁).eval ρ₁ := by
  unfold findHonestC
  refine step_letV hik fun _ => ?_
  refine step_findMV (by simp only [Expr.eval, v_cons_eval, hst]) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [v_cons_eval, v_zero_eval])) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [Expr.eval, v_cons_eval, v_zero_eval])) fun _ => ?_
  simp only [Comp.eval, eqB, Expr.eval, v_cons_eval, v_zero_eval]

private theorem partnerC_congr
    {Γ₁₂ Γ₂₂ Δ₂ Γ₁₁ Γ₂₁ Δ₁ : List PT} [Ext Γ₁₂ Δ₂] [Ext Γ₂₂ Δ₂] [Ext Γ₁₁ Δ₁] [Ext Γ₂₁ Δ₁]
    {s₂ : Var Γ₁₂ keyIndSessionEntryTy} {r₂ : Var Γ₂₂ keyIndRespEntryTy}
    {s₁ : Var Γ₁₁ keyIndSessionEntryTy} {r₁ : Var Γ₂₁ keyIndRespEntryTy}
    {ρ₂ : Env Δ₂} {ρ₁ : Env Δ₁}
    (hs : (v s₂ (Δ := Δ₂)).eval ρ₂ = (v s₁ (Δ := Δ₁)).eval ρ₁)
    (hr : (v r₂ (Δ := Δ₂)).eval ρ₂ = (v r₁ (Δ := Δ₁)).eval ρ₁) :
    (partnerC s₂ r₂ (Δ := Δ₂)).eval ρ₂ = (partnerC s₁ r₁ (Δ := Δ₁)).eval ρ₁ := by
  unfold partnerC
  refine step_bindV (step_qPow8 (by simp only [Expr.eval, hs])) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [Expr.eval, v_cons_eval, hr])) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [Expr.eval, v_cons_eval, hs])) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [Expr.eval, v_cons_eval, hr])) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [Expr.eval, v_cons_eval, hs])) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [Expr.eval, v_cons_eval, hr])) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [getDBytes, eCaseOpt, litB, Expr.eval, v_cons_eval, v_zero_eval, hs])) fun _ => ?_
  refine step_bindV (step_qPow8 (by simp only [getDBytes, eCaseOpt, litB, Expr.eval, v_cons_eval, v_zero_eval, hr])) fun _ => ?_
  dsimp only [Comp.eval]
  refine congrArg pure ?_
  simp only [eqB, optBytesEq, eLet2, eLet, eCaseOpt, Expr.eval, v_cons_eval, v_zero_eval, hs, hr]

private theorem chooseRespRandC_congr (S : Setup) (K : Nat)
    {Γ₂ Δ₂ Γ₁ Δ₁ : List PT} [Ext Γ₂ Δ₂] [Ext Γ₁ Δ₁]
    {st₂ : Var Γ₂ keyIndStateTy} {r₂ : Var Δ₂ keyIndRespEntryTy}
    {st₁ : Var Γ₁ keyIndStateTy} {r₁ : Var Δ₁ keyIndRespEntryTy}
    {ρ₂ : Env Δ₂} {ρ₁ : Env Δ₁}
    (hst : (v st₂ (Δ := Δ₂)).eval ρ₂ = (v st₁ (Δ := Δ₁)).eval ρ₁)
    (hr : (v r₂ (Δ := Δ₂)).eval ρ₂ = (v r₁ (Δ := Δ₁)).eval ρ₁) :
    (chooseRespRandC S K st₂ r₂).eval ρ₂ = (chooseRespRandC S K st₁ r₁).eval ρ₁ := by
  unfold chooseRespRandC
  refine step_bindV (step_gPrim (step_findMV (by simp only [Expr.eval, hst]) fun _ =>
    partnerC_congr (by simp only [v_zero_eval]) (by simp only [v_cons_eval, hr]))) fun _ => ?_
  refine step_caseOptV (by simp only [v_zero_eval]) rfl fun _ => ?_
  simp only [Comp.eval, Expr.eval, v_zero_eval]

private theorem chooseInitRandC_congr (S : Setup) (K : Nat)
    {Γ₂ Δ₂ Γ₁ Δ₁ : List PT} [Ext Γ₂ Δ₂] [Ext Γ₁ Δ₁]
    {st₂ : Var Γ₂ keyIndStateTy} {s₂ : Var Δ₂ keyIndSessionEntryTy}
    {st₁ : Var Γ₁ keyIndStateTy} {s₁ : Var Δ₁ keyIndSessionEntryTy}
    {ρ₂ : Env Δ₂} {ρ₁ : Env Δ₁}
    (hst : (v st₂ (Δ := Δ₂)).eval ρ₂ = (v st₁ (Δ := Δ₁)).eval ρ₁)
    (hs : (v s₂ (Δ := Δ₂)).eval ρ₂ = (v s₁ (Δ := Δ₁)).eval ρ₁) :
    (chooseInitRandC S K st₂ s₂).eval ρ₂ = (chooseInitRandC S K st₁ s₁).eval ρ₁ := by
  unfold chooseInitRandC
  refine step_bindV (step_gPrim (step_findMV (by simp only [Expr.eval, hst]) fun _ =>
    partnerC_congr (by simp only [v_cons_eval, hs]) (by simp only [v_zero_eval]))) fun _ => ?_
  refine step_caseOptV (by simp only [v_zero_eval]) rfl fun _ => ?_
  simp only [Comp.eval, Expr.eval, v_zero_eval]

private theorem finishAcceptGdhC_congr (S : Setup) (K : Nat) (hasOpk : Bool)
    {Γ₂₂ Γ₃₂ Γ₄₂ Γ₅₂ Γ₆₂ Γ₇₂ Δ₂ Γ₂₁ Γ₃₁ Γ₄₁ Γ₅₁ Γ₆₁ Γ₇₁ Δ₁ : List PT}
    [Ext Γ₂₂ Δ₂] [Ext Γ₃₂ Δ₂] [Ext Γ₄₂ Δ₂] [Ext Γ₅₂ Δ₂] [Ext Γ₆₂ Δ₂] [Ext Γ₇₂ Δ₂]
    [Ext Γ₂₁ Δ₁] [Ext Γ₃₁ Δ₁] [Ext Γ₄₁ Δ₁] [Ext Γ₅₁ Δ₁] [Ext Γ₆₁ Δ₁] [Ext Γ₇₁ Δ₁]
    {sm₂ : Var Γ₂₂ simTy} {bSt₂ : Var Γ₃₂ keyIndStateTy} {x₂ : Var Γ₄₂ accQTy}
    {ke₂ : Var Γ₅₂ (.prod .nat principalEntryTy)} {be₂ : Var Γ₆₂ (.prod (.prod .nat .nat) spkBundleEntryTy)}
    {opkPk₂ : Expr pqxdhOps Δ₂ (.opt (B 32))}
    {opks₂ : Expr pqxdhOps Δ₂ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))}
    {usedO₂ usedN₂ : Expr pqxdhOps Δ₂ (.list (.prod .nat (.prod .nat .nat)))}
    {kyb₂ : Expr pqxdhOps Δ₂ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {patchR₂ : Var Γ₇₂ (.prod drKeyTy (.list fgPatchEntryTy))}
    {sm₁ : Var Γ₂₁ simTy} {bSt₁ : Var Γ₃₁ keyIndStateTy} {x₁ : Var Γ₄₁ accQTy}
    {ke₁ : Var Γ₅₁ (.prod .nat principalEntryTy)} {be₁ : Var Γ₆₁ (.prod (.prod .nat .nat) spkBundleEntryTy)}
    {opkPk₁ : Expr pqxdhOps Δ₁ (.opt (B 32))}
    {opks₁ : Expr pqxdhOps Δ₁ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))}
    {usedO₁ usedN₁ : Expr pqxdhOps Δ₁ (.list (.prod .nat (.prod .nat .nat)))}
    {kyb₁ : Expr pqxdhOps Δ₁ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {patchR₁ : Var Γ₇₁ (.prod drKeyTy (.list fgPatchEntryTy))}
    {ρ₂ : Env Δ₂} {ρ₁ : Env Δ₁}
    (hsm : (v sm₂ (Δ := Δ₂)).eval ρ₂ = (v sm₁ (Δ := Δ₁)).eval ρ₁)
    (hbst : (v bSt₂ (Δ := Δ₂)).eval ρ₂ = (v bSt₁ (Δ := Δ₁)).eval ρ₁)
    (hx : (v x₂ (Δ := Δ₂)).eval ρ₂ = (v x₁ (Δ := Δ₁)).eval ρ₁)
    (hke : (v ke₂ (Δ := Δ₂)).eval ρ₂ = (v ke₁ (Δ := Δ₁)).eval ρ₁)
    (hbe : (v be₂ (Δ := Δ₂)).eval ρ₂ = (v be₁ (Δ := Δ₁)).eval ρ₁)
    (hopkPk : opkPk₂.eval ρ₂ = opkPk₁.eval ρ₁)
    (hopks : opks₂.eval ρ₂ = opks₁.eval ρ₁)
    (husedO : usedO₂.eval ρ₂ = usedO₁.eval ρ₁)
    (husedN : usedN₂.eval ρ₂ = usedN₁.eval ρ₁)
    (hkyb : kyb₂.eval ρ₂ = kyb₁.eval ρ₁)
    (hpatch : (v patchR₂ (Δ := Δ₂)).eval ρ₂ = (v patchR₁ (Δ := Δ₁)).eval ρ₁) :
    (finishAcceptGdhC S K sm₂ bSt₂ hasOpk x₂ ke₂ be₂ opkPk₂ opks₂ usedO₂ usedN₂ kyb₂ patchR₂).eval ρ₂ =
      (finishAcceptGdhC S K sm₁ bSt₁ hasOpk x₁ ke₁ be₁ opkPk₁ opks₁ usedO₁ usedN₁ kyb₁ patchR₁).eval ρ₁ := by
  unfold finishAcceptGdhC
  refine step_letV (by simp only [Expr.eval, hopkPk, hopks, husedO, husedN, hkyb]) fun _ => ?_
  refine step_letV (by simp only [Expr.eval, v_cons_eval, hpatch]) fun _ => ?_
  refine step_letV (by simp only [Expr.eval, v_cons_eval, hpatch]) fun _ => ?_
  refine step_bindV (step_gPrim (findHonestC_congr S K
    (by simp only [v_cons_eval, hbst])
    (by simp only [qHdr, Expr.eval, v_cons_eval, hx]))) fun _ => ?_
  refine step_letV (by
    cases hasOpk <;> simp only [qKJO, qK, qJ, qO, qHdr, isSomeE, ↓reduceIte, Bool.false_eq_true,
      Expr.eval, v_cons_eval, v_zero_eval, hx, hke, hbe]) fun _ => ?_
  refine step_bindV (chooseRespRandC_congr S K
    (by simp only [v_cons_eval, hbst])
    (by simp only [v_zero_eval])) fun _ => ?_
  refine step_letV (by
    simp only [smUpd, smMk, smRaw, smLog, smPows, Expr.eval, v_cons_eval, v_zero_eval, hsm, hbst]) fun _ => ?_
  simp only [Comp.eval, eCaseOpt, rDrKey, rAccFresh, Expr.eval, v_cons_eval, v_zero_eval]

private theorem roRawFallbackC_congr (K : Nat)
    {Γ₁₂ Γ₂₂ Δ₂ Γ₁₁ Γ₂₁ Δ₁ : List PT} [Ext Γ₁₂ Δ₂] [Ext Γ₂₂ Δ₂] [Ext Γ₁₁ Δ₁] [Ext Γ₂₁ Δ₁]
    {sm₂ : Var Γ₁₂ simTy} {sec₂ : Var Γ₂₂ (B 192)}
    {sm₁ : Var Γ₁₁ simTy} {sec₁ : Var Γ₂₁ (B 192)}
    {ρ₂ : Env Δ₂} {ρ₁ : Env Δ₁}
    (hsm : (v sm₂ (Δ := Δ₂)).eval ρ₂ = (v sm₁ (Δ := Δ₁)).eval ρ₁)
    (hsec : (v sec₂ (Δ := Δ₂)).eval ρ₂ = (v sec₁ (Δ := Δ₁)).eval ρ₁) :
    (roRawFallbackC K sm₂ sec₂).eval ρ₂ = (roRawFallbackC K sm₁ sec₁).eval ρ₁ := by
  unfold roRawFallbackC
  refine step_caseOptV (by
    simp only [eFind, smRaw, eqB, Expr.eval, v_cons_eval, v_zero_eval, hsm, hsec]) ?_ (fun _ => by
      simp only [Comp.eval, rDrKey, smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows,
        Expr.eval, v_cons_eval, v_zero_eval, hsm, hsec])
  refine step_bindV rfl fun _ => ?_
  simp only [Comp.eval, rDrKey, smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows,
    Expr.eval, v_cons_eval, v_zero_eval, hsm, hsec]

private theorem slice32_congr (off : Nat) {Γ₂ Γ₁ : List PT}
    {e₂ : Expr pqxdhOps Γ₂ (B 192)} {e₁ : Expr pqxdhOps Γ₁ (B 192)} {ρ₂ : Env Γ₂} {ρ₁ : Env Γ₁}
    (he : e₂.eval ρ₂ = e₁.eval ρ₁) :
    (slice32 off e₂).eval ρ₂ = (slice32 off e₁).eval ρ₁ :=
  step_op _ (step_op _ (by dsimp only [Expr.eval]; exact congrArg (off, ·) he))

private theorem roParsedC_congr (K : Nat)
    {Γ₁₂ Γ₂₂ Δ₂ Γ₁₁ Γ₂₁ Δ₁ : List PT} [Ext Γ₁₂ Δ₂] [Ext Γ₂₂ Δ₂] [Ext Γ₁₁ Δ₁] [Ext Γ₂₁ Δ₁]
    {sm₂ : Var Γ₁₂ simTy} {sec₂ : Var Γ₂₂ (B 192)}
    {sm₁ : Var Γ₁₁ simTy} {sec₁ : Var Γ₂₁ (B 192)}
    {ρ₂ : Env Δ₂} {ρ₁ : Env Δ₁}
    (hsm : (v sm₂ (Δ := Δ₂)).eval ρ₂ = (v sm₁ (Δ := Δ₁)).eval ρ₁)
    (hsec : (v sec₂ (Δ := Δ₂)).eval ρ₂ = (v sec₁ (Δ := Δ₁)).eval ρ₁) :
    (roParsedC K sm₂ sec₂).eval ρ₂ = (roParsedC K sm₁ sec₁).eval ρ₁ := by
  unfold roParsedC
  refine step_ite (by
    dsimp only [Expr.eval]
    exact congrArg (!·) (step_op _ (by dsimp only [Expr.eval]; exact congrArg (·, _) (step_op _ hsec))))
    (roRawFallbackC_congr K hsm hsec) ?_
  refine step_ite (by
    dsimp only [natEq, Expr.eval]
    exact congrArg (fun n => decide (n = 160)) (step_lenB hsec)) ?_ ?_
  · refine step_bindV (mkSecretPosC_congr (slice32_congr 32 hsec)) fun _ => ?_
    refine step_bindV (mkSecretPosC_congr (slice32_congr 64 (by simp only [v_cons_eval, hsec]))) fun _ => ?_
    refine step_bindV (mkSecretPosC_congr (slice32_congr 96 (by simp only [v_cons_eval, hsec]))) fun _ => ?_
    refine step_letV rfl fun _ => ?_
    refine step_letV (slice32_congr 128 (by simp only [v_cons_eval, hsec])) fun _ => ?_
    refine step_bindV (fgPatchC_congr K (by simp only [v_cons_eval, v_zero_eval])
      (by simp only [v_cons_eval, v_zero_eval]) (by simp only [v_cons_eval, v_zero_eval])
      (by simp only [v_cons_eval, v_zero_eval]) (by simp only [v_zero_eval])
      (by simp only [smFgL, Expr.eval, v_cons_eval, hsm])) fun _ => ?_
    simp only [Comp.eval, rDrKey, smUpd, smMk, smBase, smRaw, smLog, smPows,
      Expr.eval, v_cons_eval, v_zero_eval, hsm, hsec]
  · refine step_ite (by
      dsimp only [natEq, Expr.eval]
      exact congrArg (fun n => decide (n = 192)) (step_lenB hsec)) ?_
      (roRawFallbackC_congr K hsm hsec)
    refine step_bindV (mkSecretPosC_congr (slice32_congr 32 hsec)) fun _ => ?_
    refine step_bindV (mkSecretPosC_congr (slice32_congr 64 (by simp only [v_cons_eval, hsec]))) fun _ => ?_
    refine step_bindV (mkSecretPosC_congr (slice32_congr 96 (by simp only [v_cons_eval, hsec]))) fun _ => ?_
    refine step_bindV (mkSecretPosC_congr (slice32_congr 128 (by simp only [v_cons_eval, hsec]))) fun _ => ?_
    refine step_letV (by simp only [Expr.eval, v_zero_eval]) fun _ => ?_
    refine step_letV (slice32_congr 160 (by simp only [v_cons_eval, hsec])) fun _ => ?_
    refine step_bindV (fgPatchC_congr K (by simp only [v_cons_eval, v_zero_eval])
      (by simp only [v_cons_eval, v_zero_eval]) (by simp only [v_cons_eval, v_zero_eval])
      (by simp only [v_cons_eval, v_zero_eval]) (by simp only [v_zero_eval])
      (by simp only [smFgL, Expr.eval, v_cons_eval, hsm])) fun _ => ?_
    simp only [Comp.eval, rDrKey, smUpd, smMk, smBase, smRaw, smLog, smPows,
      Expr.eval, v_cons_eval, v_zero_eval, hsm, hsec]

set_option maxHeartbeats 600000 in
/-- `gdhHandle2` agrees identically (`=`) in `OracleComp` (modulo `params2ToFlat S`) with `gdhHandle`
    on every valid `KeyIndQuery S` whenever `InBoundsParams2 S pa2` holds. -/
theorem gdhHandle2_eval_map_eq (S : Setup) (K : Nat) (pa2 : params2Ty.denote) (hB : InBoundsParams2 S pa2)
    (sm : simTy.denote) (gq : KeyIndQuery S) :
    (fun r : keyIndRespTy.denote × gdhState2Ty.denote => (r.1, (params2ToFlat S r.2.1, r.2.2))) <$>
      (gdhHandle2 S K).eval (.cons (pa2, sm) (.cons ((keyIndCodec S).qenc gq) .nil)) =
      (gdhHandle S K).eval (.cons (params2ToFlat S pa2, sm) (.cons ((keyIndCodec S).qenc gq) .nil)) ∧
    ∀ r ∈ support ((gdhHandle2 S K).eval (.cons (pa2, sm) (.cons ((keyIndCodec S).qenc gq) .nil))), r.2.1 = pa2 := by
  cases gq <;>
    simp only [gdhHandle2, gdhHandle, keyIndCodec, keyIndQenc, letV_eval, caseSumV,
      Comp.eval, v, Expr.eval, smBase, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
  · refine wrapSim2_map_eq S _ _ _ _ _ _ pa2 ?_
    unfold initPrinGdh2B initPrinGdhB
    step_swaps
    refine step_letV ?_ fun _ => by
      step_swaps
      refine step_letV ?_ fun _ => eval_swap
      rcases pa2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
      simp only [pa2Up, paUp, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', params2ToFlat]
    rcases pa2 with ⟨_, _, _, pt, _, _, _, _, _, _⟩
    simp only [eCaseOpt, pa2PrinTarget, paPrinFlag, paPrinIdx, natEq, v, Expr.eval, Env.get_zero', Env.get_succ',
      Ext.step_wk', Ext.refl_wk', params2ToFlat]
    cases pt with
    | none => simp
    | some _ =>
      simp
      rfl
  · exact wrapBase2_map_eq S _ _ _ _ _ _ _ _ pa2 sm eval_swap
  · refine wrapSim2_map_eq S _ _ _ _ _ _ pa2 ?_
    unfold genSpkGdh2B genSpkGdhB
    step_swaps
    refine step_letV ?_ fun _ => by
      step_swaps
      refine step_letV ?_ fun _ => eval_swap
      rcases pa2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
      simp only [pa2V, paV, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', params2ToFlat]
    simp only [eCaseOpt, pa2SpkTarget, paSpkIdx, spkFlatIdxE, mulRight, nat2Eq, natEq, v, Expr.eval, Env.get_zero',
      Env.get_succ', Ext.step_wk', Ext.refl_wk']
    exact Eq.trans (by cases pa2.2.2.2.2.2.2.1 <;> rfl) (spkTarget_match_eq S pa2 hB _ _)
  · refine wrapSim2_map_eq S _ _ _ _ _ _ pa2 ?_
    unfold genOpkGdh2B genOpkGdhB
    step_swaps
    refine step_letV ?_ fun _ => by
      step_swaps
      refine step_letV ?_ fun _ => eval_swap
      rcases pa2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
      simp only [pa2V, paV, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', params2ToFlat]
    simp only [eCaseOpt, pa2OpkMode, pa2OpkTarget, paOpkMode, paOpkIdx, opkFlatIdxE, spkFlatIdxE, mulRight, nat3Eq,
      nat2Eq, natEq, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
    exact Eq.trans (by cases pa2.2.2.2.2.2.2.2.2.1 <;> rfl) (opkTarget_match_eq S pa2 hB _ _ _)
  · refine wrapSim2_map_eq S _ _ _ _ _ _ pa2 ?_
    unfold initiateGdh2B initiateGdhB
    dsimp only [↓reduceIte]
    refine step_letV eval_swap_expr fun _ => step_ite eval_swap_expr eval_swap ?_
    simp only [letV_eval, initSidE, ite_true, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
    step_swaps
    refine step_letV ?_ fun _ => by
      step_swaps
      refine step_letV ?_ fun _ => ?_
      · rcases pa2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
        simp only [pa2U, paU, Expr.eval, Env.get_zero', Env.get_succ', params2ToFlat]
      · refine step_bindV eval_swap fun _ => ?_
        refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_bindV (computeOptPosInitC_congr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_letV eval_swap_expr fun _ => ?_
        refine step_bindV (fgPatchC_congr K eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_letV eval_swap_expr fun _ => step_letV eval_swap_expr fun _ => step_letV eval_swap_expr fun _ => ?_
        refine step_bindV eval_swap fun _ => step_bindV eval_swap fun _ => step_letV eval_swap_expr fun _ => ?_
        refine step_bindV (chooseInitRandC_congr S K eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_letV eval_swap_expr fun _ => ?_
        refine step_bindV (step_gPrim (findHonestC_congr S K eval_swap_expr eval_swap_expr)) fun _ => eval_swap
    simp only [ephSidMatchesE, eCaseOpt, eCaseSum, pa2DhFlag, pa2EphTarget, paDhFlag, paEphIdx, initSlotIdxE,
      mulRight, nat2Eq, natEq, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
    exact Eq.trans (by cases h : pa2.2.2.2.2.2.1 with | none => rfl | some t =>
      cases t.1 <;> rfl) (ephTarget_opk_match_eq S pa2 hB _ _)
  · refine wrapSim2_map_eq S _ _ _ _ _ _ pa2 ?_
    unfold initiateGdh2B initiateGdhB
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    refine step_letV eval_swap_expr fun _ => step_ite eval_swap_expr eval_swap ?_
    simp only [letV_eval, initSidE, Bool.false_eq_true, ite_false, v, Expr.eval, Env.get_zero', Env.get_succ',
      Ext.step_wk', Ext.refl_wk']
    step_swaps
    refine step_letV ?_ fun _ => by
      step_swaps
      refine step_letV ?_ fun _ => ?_
      · rcases pa2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
        simp only [pa2U, paU, Expr.eval, Env.get_zero', Env.get_succ', params2ToFlat]
      · refine step_bindV eval_swap fun _ => ?_
        refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_bindV (computeOptPosInitC_congr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_letV eval_swap_expr fun _ => ?_
        refine step_bindV (fgPatchC_congr K eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_letV eval_swap_expr fun _ => step_letV eval_swap_expr fun _ => step_letV eval_swap_expr fun _ => ?_
        refine step_bindV eval_swap fun _ => step_bindV eval_swap fun _ => step_letV eval_swap_expr fun _ => ?_
        refine step_bindV (chooseInitRandC_congr S K eval_swap_expr eval_swap_expr) fun _ => ?_
        refine step_letV eval_swap_expr fun _ => ?_
        refine step_bindV (step_gPrim (findHonestC_congr S K eval_swap_expr eval_swap_expr)) fun _ => eval_swap
    simp only [ephSidMatchesE, eCaseOpt, eCaseSum, pa2DhFlag, pa2EphTarget, paDhFlag, paEphIdx, initSlotIdxE,
      mulRight, nat2Eq, natEq, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk']
    exact Eq.trans (by cases h : pa2.2.2.2.2.2.1 with | none => rfl | some t =>
      cases t.1 <;> rfl) (ephTarget_noOpk_match_eq S pa2 hB _ _)
  · refine wrapSim2_map_eq S _ _ _ _ _ _ pa2 ?_
    unfold acceptOpkGdh2B acceptOpkGdhB
    step_swaps
    refine step_ite ?_ ?_ ?_
    · rcases pa2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
      simp only [pa2OpkMode, paOpkMode, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk',
        params2ToFlat]
    · refine step_bindV eval_swap fun _ => step_ite eval_swap_expr eval_swap (step_caseOptV eval_swap_expr eval_swap fun _ => ?_)
      refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      refine step_letV eval_swap_expr fun _ => ?_
      refine step_bindV (fgPatchC_congr K eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      exact finishAcceptGdhC_congr S K true eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr
        eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr
    · refine step_bindV eval_swap fun _ => step_bindV eval_swap fun _ =>
        step_ite eval_swap_expr eval_swap (step_caseOptV eval_swap_expr eval_swap fun _ => ?_)
      refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      refine step_bindV (mkSecretPosC_congr eval_swap_expr) fun _ => ?_
      refine step_letV eval_swap_expr fun _ => ?_
      refine step_bindV (fgPatchC_congr K eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
      exact finishAcceptGdhC_congr S K true eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr
        eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr
  · refine wrapSim2_map_eq S _ _ _ _ _ _ pa2 ?_
    unfold acceptNoOpkGdhB
    refine step_ite eval_swap_expr eval_swap (step_ite eval_swap_expr eval_swap ?_)
    refine step_bindV eval_swap fun _ => step_ite eval_swap_expr eval_swap ?_
    refine step_caseOptV eval_swap_expr eval_swap fun _ => ?_
    refine step_caseOptV eval_swap_expr eval_swap fun _ => ?_
    refine step_letV eval_swap_expr fun _ => step_bindV eval_swap fun _ => step_bindV eval_swap fun _ =>
      step_bindV eval_swap fun _ => step_bindV eval_swap fun _ =>
      step_ite eval_swap_expr eval_swap (step_caseOptV eval_swap_expr eval_swap fun _ => ?_)
    refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
    refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
    refine step_bindV (computePosC_congr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
    refine step_letV eval_swap_expr fun _ => ?_
    refine step_bindV (fgPatchC_congr K eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr) fun _ => ?_
    exact finishAcceptGdhC_congr S K false eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr
      eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr eval_swap_expr
  · exact wrapBase2_map_eq S _ _ _ _ _ _ _ _ pa2 sm eval_swap
  · exact wrapSim2_map_eq S _ _ _ _ _ _ pa2 (roParsedC_congr K eval_swap_expr eval_swap_expr)
  · simp only [rNone, map_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨rfl, fun _ hr => by subst hr; rfl⟩
  · exact wrapBase2_map_eq S _ _ _ _ _ _ _ _ pa2 sm eval_swap
  · exact wrapSim2_map_eq S _ _ _ _ _ _ pa2 eval_swap
  · exact wrapBase2_map_eq S _ _ _ _ _ _ _ _ pa2 sm eval_swap

end EvalHom

/-! ### Tuple-Keyed Parameter Distribution, Query-Bound Transfer, and `GapDH` Equivalence -/

section TupleKeyedEvalDist
set_option linter.style.haveILetI false
open DistHelpers

private def paramsFlatVal2 (S : Setup) (U V : Bytes) (idx : Nat) : paramsTy.denote :=
  let nA := S.N_id * S.N_spk_tot; let nC := S.N_send_tot * S.N_spk_tot; let nB := S.N_send_tot * S.N_id
  if idx < nA then paramsDhVal S true (idx / S.N_spk_tot) (idx % S.N_spk_tot) U V
  else if idx < nA + nC then let r := idx - nA; paramsDhVal S false (r / S.N_spk_tot) (r % S.N_spk_tot) U V
  else if idx < nA + nC + nB then let r := idx - (nA + nC); paramsIkVal S (r / S.N_id) (r % S.N_id) U V
  else let r := idx - (nA + nC + nB); paramsOpkVal S (r / S.N_opk_tot) (r % S.N_opk_tot) U V

private def runFromFlat (S : Setup) (K : Nat) (mx : OracleComp (unifSpec + keyIndSpec S) Bool)
    (x0 : gdhStateTy.denote) :
    OracleComp GdhSimSpec Bytes :=
  do
  let (b, s') ← (simulateQ (handlerImpl (C := keyIndCodec S) (gdhHandle S K)) mx).run x0; (gdhFinish S K).eval
    (.cons s' (.cons b .nil))

private def runFromTuple (S : Setup) (K : Nat) (mx : OracleComp (unifSpec + keyIndSpec S) Bool)
    (x0 : gdhState2Ty.denote) :
    OracleComp GdhSimSpec Bytes :=
  do
  let (b, s') ← (simulateQ (handlerImpl (C := keyIndCodec S) (gdhHandle2 S K)) mx).run x0; (gdhFinish2 S K).eval
    (.cons s' (.cons b .nil))

private theorem runFromTuple_eq_runFromFlat (S : Setup) (K : Nat) (mx : OracleComp (unifSpec + keyIndSpec S) Bool)
    (pa2 : params2Ty.denote) (hB : InBoundsParams2 S pa2) (sm : simTy.denote) :
    runFromTuple S K mx (pa2, sm) = runFromFlat S K mx (params2ToFlat S pa2, sm) := by
  induction mx using OracleComp.inductionOn generalizing sm with
  | pure a =>
    simp only [runFromTuple, runFromFlat, simulateQ_pure, StateT.run_pure, pure_bind]
    exact gdhFinish2_eval_eq S K pa2 sm a
  | query_bind q k ih =>
    rcases q with uq | gq
    · unfold runFromTuple runFromFlat
      rw [simulateQ_query_bind, StateT.run_bind, simulateQ_query_bind, StateT.run_bind]
      change (((pqGapDhIface.fwdU uq >>= fun u => pure (u,
        (pa2, sm))) >>= fun x =>
        (simulateQ (handlerImpl (C := keyIndCodec S) (gdhHandle2 S K)) (k x.1)).run x.2) >>= fun bs =>
        (gdhFinish2 S K).eval (.cons bs.2 (.cons bs.1 .nil))) =
        (((pqGapDhIface.fwdU uq >>= fun u => pure (u,
          (params2ToFlat S pa2, sm))) >>= fun x =>
          (simulateQ (handlerImpl (C := keyIndCodec S) (gdhHandle S K)) (k x.1)).run x.2) >>= fun bs =>
          (gdhFinish S K).eval (.cons bs.2 (.cons bs.1 .nil)))
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun u => ih u sm
    · obtain ⟨hEq, hSup⟩ := gdhHandle2_eval_map_eq S K pa2 hB sm gq
      unfold runFromTuple runFromFlat
      rw [simulateQ_query_bind, StateT.run_bind, simulateQ_query_bind, StateT.run_bind]
      change (((do let p ← (gdhHandle2 S K).eval (.cons (pa2,
        sm) (.cons ((keyIndCodec S).qenc gq) .nil)); pure ((keyIndCodec S).rdec gq p.1, p.2)) >>= fun x =>
        (simulateQ (handlerImpl (C := keyIndCodec S) (gdhHandle2 S K)) (k x.1)).run x.2) >>= fun bs =>
        (gdhFinish2 S K).eval (.cons bs.2 (.cons bs.1 .nil))) =
        (((do let p ← (gdhHandle S K).eval (.cons (params2ToFlat S pa2,
          sm) (.cons ((keyIndCodec S).qenc gq) .nil)); pure ((keyIndCodec S).rdec gq p.1, p.2)) >>= fun x =>
          (simulateQ (handlerImpl (C := keyIndCodec S) (gdhHandle S K)) (k x.1)).run x.2) >>= fun bs =>
          (gdhFinish S K).eval (.cons bs.2 (.cons bs.1 .nil)))
      rw [← hEq]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      refine bind_congr_of_forall_mem_support _ fun r hr => ?_
      rw [(Prod.ext (hSup r hr) rfl : r.2 = (pa2, r.2.2))]
      exact ih ((keyIndCodec S).rdec gq r.1) r.2.2

private theorem simulateQ_unifGdh {α : Type} (P : Primitives) (ddhImpl : QueryImpl gapDhOracleSpec ProbComp)
    (mx : ProbComp α) :
    simulateQ (primBaseImpl P + ddhImpl) (unifGdh mx) = mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q _ ih =>
    rw [unifGdh_query_bind, simulateQ_bind,
      show simulateQ (primBaseImpl P + ddhImpl) (liftM (OracleSpec.query (spec := GdhSimSpec) (.inl (.inl q)))) =
      liftM (OracleSpec.query q) by rw [simulateQ_query]; simp [primBaseImpl]]
    exact bind_congr ih

private theorem mem_support_unifGdh {α : Type} (mx : ProbComp α) (x : α) :
    x ∈ support (unifGdh mx) ↔ x ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [unifGdh_pure]
  | query_bind _ _ ih =>
    rw [unifGdh_query_bind, mem_support_bind_iff, mem_support_bind_iff]
    simp only [support_query, Set.mem_univ, true_and]
    exact exists_congr ih

private theorem isQueryBoundP_of_bind_mem_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {m : OracleComp spec α} {f : α → OracleComp spec β} {p : ι →
      Prop} [DecidablePred p] {B : Nat} (h : IsQueryBoundP (m >>= f) p B) :
    ∀ x ∈ support m, IsQueryBoundP (f x) p B := by
  induction m using OracleComp.inductionOn generalizing B with
  | pure _ =>
    intro x hx
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simpa using h
  | query_bind q _ ih =>
    intro x hx
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨u, _, hxu⟩
    by_cases hp : p q <;> (simp only [hp, ↓reduceIte] at h; first
      | exact (ih u (h.2 u) x hxu).mono (Nat.sub_le B 1)
      | exact ih u (h.2 u) x hxu)

private theorem isQueryBoundP_unifGdh_bind {α β : Type} (mx : ProbComp α) (f : α → OracleComp GdhSimSpec β) (B : Nat)
    (hf : ∀ x ∈ support mx, IsQueryBoundP (f x) (fun q => q.isRight = true) B) :
    IsQueryBoundP (unifGdh mx >>= f) (fun q => q.isRight = true) B := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    rw [unifGdh_pure, pure_bind]
    exact hf a (by simp)
  | query_bind _ _ ih =>
    rw [unifGdh_query_bind, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp), fun u => ?_⟩
    simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
    exact ih u fun x hx => hf x (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩)

private def initParams2Prob (S : Setup) (U V : Bytes) : ProbComp params2Ty.denote :=
  if fgTotalIndexCount S = 0 then pure (U, V, U, none, false, some (true, 0, 0), none, true, some (0, 0, 0), 3)
  else
    let nA := S.N_id * S.N_spk_tot; let nC := S.N_send_tot * S.N_spk_tot
    let nB := S.N_send_tot * S.N_id; let nD := S.N_send_opk_tot * S.N_opk_tot
    chooseArm2Prob (nA + nC) (nB + nD)
      (chooseArm2Prob nA nC
        (do let pt ← samplePrin2Prob S; let st ← sampleSpkPair2Prob S; pure (U, V, U, pt, true, none, st, false, none,
          0))
        (do let et ← sampleSendTarget2Prob S; let st ← sampleSpkPair2Prob S; pure (U, V, U, none, false, et, st,
          false, none, 1)))
      (chooseArm2Prob nB nD
        (do let et ← sampleSendTarget2Prob S; let pt ← samplePrin2Prob S; pure (U, V, V, pt, false, et, none, false,
          none, 2))
        (do let et ← sampleSendOpkTarget2Prob S; let ot ← sampleOpkTriple2Prob S; pure (U, V, U, none, false, et,
          none, true, ot, 3)))

section EvalInitBridge
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Env.get Ext.wk

private theorem emptySimE_eval2 {S : Setup} {Γ : List PT} (secb : Expr pqxdhOps Γ .bool) (env : Env Γ) :
    (emptySimE secb).eval env = simStateToVal
    (_root_.SignalPqxdh.Security.FgGapDh.FgKeyIndSimState.empty S (secb.eval env)) := by
  simp [emptySimE, emptyStE, smMk, stMk, Expr.eval, simStateToVal,
    _root_.SignalPqxdh.Security.FgGapDh.FgKeyIndSimState.empty, keyIndStateToVal, KeyIndState.empty]

private theorem fgKeyIndGapDhProg_eval_runFromFlat (S : Setup) (K : Nat)
    (mx : OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    (fgKeyIndGapDhProg S K).eval (fun _ => mx) (U, V) =
      (do let idx ← unifGdh (FgGapDh.sampleIndexRange (fgTotalIndexCount S)); let secb ← unifGdh ($ᵗ Bool)
          runFromFlat S K mx (paramsFlatVal2 S U V idx, simStateToVal (FgGapDh.FgKeyIndSimState.empty S secb))) := by
  have hFlat : ∀ {Γ} (Ue Ve : Expr pqxdhOps Γ (B 32)) (idx : Expr pqxdhOps Γ .nat) (env : Env Γ),
      (initParamsFlat S Ue Ve idx).eval env = paramsFlatVal2 S (Ue.eval env) (Ve.eval env) (idx.eval env) :=
        fun _ _ _ _ => by
    simp only [initParamsFlat, paramsFlatVal2, initParamsDh_eval, initParamsIk_eval, initParamsOpk_eval, Expr.eval]
    split_ifs <;> simp_all
  simp only [CostedReduction.eval, CostedReduction.impl, fgKeyIndGapDhProg, initAdv4, bindV, letV_eval, Comp.eval,
    gPrim_eval, sIndex_eval, sBool_eval, hFlat, emptySimE_eval2 (S := S), v, Expr.eval, Env.get_zero', Env.get_succ',
    Ext.step_wk', Ext.refl_wk', unifGdh, FgGapDh_embedPrim_eq, FgGapDh_embedUnif_eq, bind_assoc, pure_bind]; rfl

private theorem fgKeyIndGapDh2Prog_eval_runFromTuple (S : Setup) (K : Nat)
    (mx : OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    (fgKeyIndGapDh2Prog S K).eval (fun _ => mx) (U, V) =
      (do let pa2 ← unifGdh (initParams2Prob S U V); let secb ← unifGdh ($ᵗ Bool)
          runFromTuple S K mx (pa2, simStateToVal (FgGapDh.FgKeyIndSimState.empty S secb))) := by
  have hInit : (initParams2C S (Γ₁ := [.prod (B 32) (B 32), .prod (B 32) (B 32)]) (Δ := [.prod (B 32) (B 32),
    .prod (B 32) (B 32)]) .zero).eval
      (.cons (U, V) (.cons (U, V) .nil)) = unifGdh (initParams2Prob S U V) := by
    unfold initParams2C initParams2Prob
    split_ifs
    · simp [pa2Mk, v, Comp.eval, Expr.eval, unifGdh_pure]
    · refine chooseArm2C_eval (Γ₁ := [.prod (B 32) (B 32), .prod (B 32) (B 32)]) _ _ _ _ _ _ _
        (fun e1 h1 => chooseArm2C_eval (Γ₁ := _) _ _ _ _ _ _ e1
          (fun e2 h2 => by
            have hv := (h2 .zero).trans (h1 .zero)
            simp only [bindV, pa2Mk, v, Comp.eval, Expr.eval, samplePrin2C_eval, sampleSpkPair2C_eval, Env.get_zero',
              Env.get_succ', Ext.step_wk', Ext.refl_wk', hv, unifGdh_bind, unifGdh_pure])
          (fun e2 h2 => by
            have hv := (h2 .zero).trans (h1 .zero)
            simp only [bindV, pa2Mk, v, Comp.eval, Expr.eval, sampleSendTarget2C_eval, sampleSpkPair2C_eval,
              Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hv, unifGdh_bind, unifGdh_pure]))
        (fun e1 h1 => chooseArm2C_eval (Γ₁ := _) _ _ _ _ _ _ e1
          (fun e2 h2 => by
            have hv := (h2 .zero).trans (h1 .zero)
            simp only [bindV, pa2Mk, v, Comp.eval, Expr.eval, sampleSendTarget2C_eval, samplePrin2C_eval,
              Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hv, unifGdh_bind, unifGdh_pure])
          (fun e2 h2 => by
            have hv := (h2 .zero).trans (h1 .zero)
            simp only [bindV, pa2Mk, v, Comp.eval, Expr.eval, sampleSendOpkTarget2C_eval, sampleOpkTriple2C_eval,
              Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hv, unifGdh_bind, unifGdh_pure]))
  simp only [CostedReduction.eval, CostedReduction.impl, fgKeyIndGapDh2Prog, initAdv4_2, bindV, letV_eval, Comp.eval,
    gPrim_eval, sBool_eval, emptySimE_eval2 (S := S), v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk',
    Ext.refl_wk', hInit, unifGdh, FgGapDh_embedPrim_eq, FgGapDh_embedUnif_eq, bind_assoc, pure_bind]; rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Env.get Ext.wk
end EvalInitBridge

/-! ### Explicit Flat-to-Tuple Bijection `params2OfFlat` -/

private def spk2OfFlat (S : Setup) (s : Nat) : Option (Nat × Nat) := some (s / S.N_recv, s % S.N_recv)
private def opk2OfFlat (S : Setup) (oIdx : Nat) : Option (Nat × (Nat × Nat)) :=
  some ((oIdx / S.N_opk) / S.N_recv, ((oIdx / S.N_opk) % S.N_recv, oIdx % S.N_opk))
private def sendOpk2OfFlat (S : Setup) (t : Nat) : Option (Bool × (Nat × Nat)) :=
  some (true, (t / S.N_send_opk, t % S.N_send_opk))
private def sendNoOpk2OfFlat (S : Setup) (r : Nat) : Option (Bool × (Nat × Nat)) :=
  some (false, (r / S.N_send_no_opk, r % S.N_send_no_opk))
private def send2OfFlat (S : Setup) (t : Nat) : Option (Bool × (Nat × Nat)) :=
  if t < S.N_send_opk_tot then sendOpk2OfFlat S t else sendNoOpk2OfFlat S (t - S.N_send_opk_tot)

private def params2ArmA (S : Setup) (U V : Bytes) (k : Nat) : params2Ty.denote :=
  (U, (V, (U, (some (k / S.N_spk_tot), (true, (none, (spk2OfFlat S (k % S.N_spk_tot), (false, (none, 0)))))))))
private def params2ArmC (S : Setup) (U V : Bytes) (r : Nat) : params2Ty.denote :=
  (U, (V, (U, (none,
    (false, (send2OfFlat S (r / S.N_spk_tot), (spk2OfFlat S (r % S.N_spk_tot), (false, (none, 1)))))))))
private def params2ArmB (S : Setup) (U V : Bytes) (r : Nat) : params2Ty.denote :=
  (U, (V, (V, (some (r % S.N_id), (false, (send2OfFlat S (r / S.N_id), (none, (false, (none, 2)))))))))
private def params2ArmD (S : Setup) (U V : Bytes) (r : Nat) : params2Ty.denote :=
  (U, (V, (U, (none,
    (false, (sendOpk2OfFlat S (r / S.N_opk_tot), (none, (true, (opk2OfFlat S (r % S.N_opk_tot), 3)))))))))

private def params2OfFlat (S : Setup) (U V : Bytes) (idx : Nat) : params2Ty.denote :=
  if fgTotalIndexCount S = 0 then (U,
    (V, (U, (none, (false, (some (true, (0, 0)), (none, (true, (some (0, (0, 0)), 3)))))))))
  else
    let nA := S.N_id * S.N_spk_tot; let nC := S.N_send_tot * S.N_spk_tot; let nB := S.N_send_tot * S.N_id
    if idx < nA then params2ArmA S U V idx else if idx < nA + nC then params2ArmC S U V (idx - nA)
    else if idx < nA + nC + nB then params2ArmB S U V (idx - (nA + nC)) else params2ArmD S U V (idx - (nA + nC + nB))

private theorem params2OfFlat_split (S : Setup) (U V : Bytes) (h0 : fgTotalIndexCount S ≠ 0) (idx : Nat) :
    (if idx < S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot then
        if idx < S.N_id * S.N_spk_tot then params2ArmA S U V idx else params2ArmC S U V (idx - S.N_id * S.N_spk_tot)
      else let r := idx - (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot)
        if r < S.N_send_tot * S.N_id then params2ArmB S U V r else params2ArmD S U V (r - S.N_send_tot * S.N_id)) =
          params2OfFlat S U V idx := by
  unfold params2OfFlat; dsimp only; simp only [h0, ↓reduceIte]; split_ifs <;> first | rfl | omega | (congr 1; omega)

private theorem div_lt_of_lt_mul {a m n : ℕ} (h : a < m * n) : a / n < m :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h))).mpr h
private theorem mod_lt_of_lt_mul {a m n : ℕ} (h : a < m * n) : a % n < n :=
  Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h))
private theorem div_mul_add_mod_eq (a n : ℕ) : (a / n) * n + a % n = a := by
  rw [Nat.mul_comm, Nat.div_add_mod]
private theorem min_right_of_mul_pos {a b : ℕ} (h : 0 < a * b) : b.min (a * b) = b :=
  Nat.min_eq_left (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h))

private theorem spk2OfFlat_inBounds {S : Setup} {s u j : ℕ} (hs : s < S.N_spk_tot)
    (hEq : spk2OfFlat S s = some (u, j)) :
    u < S.N_id ∧ j < S.N_recv := by
  simp only [spk2OfFlat, Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact ⟨div_lt_of_lt_mul hs, mod_lt_of_lt_mul hs⟩

private theorem send2OfFlat_inBounds {S : Setup} {t : ℕ} {b : Bool} {u i : ℕ}
    (ht : t < S.N_send_tot) (hEq : send2OfFlat S t = some (b, (u, i))) :
    u < S.N_id ∧ (if b then i < S.N_send_opk else i < S.N_send_no_opk) := by
  unfold send2OfFlat at hEq
  by_cases hlt : t < S.N_send_opk_tot
  · simp only [hlt, ↓reduceIte, sendOpk2OfFlat, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨div_lt_of_lt_mul hlt, by simp [mod_lt_of_lt_mul hlt]⟩
  · simp only [hlt, ↓reduceIte, sendNoOpk2OfFlat, Option.some.injEq, Prod.mk.injEq] at hEq
    have hr : t - S.N_send_opk_tot < S.N_send_no_opk_tot := by
      unfold Setup.N_send_tot at ht
      omega
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨div_lt_of_lt_mul hr, by simp [mod_lt_of_lt_mul hr]⟩

private theorem params2OfFlat_inBounds (S : Setup) (U V : Bytes) (idx : Nat)
    (hIdx : idx ∈ support (FgGapDh.sampleIndexRange (fgTotalIndexCount S))) :
    InBoundsParams2 S (params2OfFlat S U V idx) := by
  by_cases h0 : fgTotalIndexCount S = 0
  · exact Or.inl h0
  right
  have hLt : idx < fgTotalIndexCount S := mem_support_sampleIndexRange_lt (Nat.pos_of_ne_zero h0) hIdx
  unfold params2OfFlat params2ArmA params2ArmC params2ArmB params2ArmD
  dsimp only
  simp only [h0, ↓reduceIte]
  split_ifs with h1 h2 h3
  · exact ⟨(fun _ hu => by cases hu; exact div_lt_of_lt_mul h1), (fun _ _ _ h => nomatch h),
      (fun _ _ h => spk2OfFlat_inBounds (mod_lt_of_lt_mul h1) h), (fun _ _ _ h => nomatch h)⟩
  · have hr : idx - S.N_id * S.N_spk_tot < S.N_send_tot * S.N_spk_tot := by omega
    exact ⟨(fun _ h => nomatch h), (fun _ _ _ h => send2OfFlat_inBounds (div_lt_of_lt_mul hr) h),
      (fun _ _ h => spk2OfFlat_inBounds (mod_lt_of_lt_mul hr) h), (fun _ _ _ h => nomatch h)⟩
  · have hr : idx - (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot) < S.N_send_tot * S.N_id := by omega
    exact ⟨(fun _ hu => by cases hu; exact mod_lt_of_lt_mul hr),
      (fun _ _ _ h => send2OfFlat_inBounds (div_lt_of_lt_mul hr) h), (fun _ _ h => nomatch h), (fun _ _ _ h =>
      nomatch h)⟩
  · have hr : idx - (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + S.N_send_tot * S.N_id) <
      S.N_send_opk_tot * S.N_opk_tot := by
      unfold fgTotalIndexCount at hLt
      omega
    refine ⟨(fun _ h => nomatch h), fun _ _ _ h => ?_, (fun _ _ h => nomatch h), fun _ _ _ h => ?_⟩
    · simp only [sendOpk2OfFlat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨div_lt_of_lt_mul (div_lt_of_lt_mul hr), by simp [mod_lt_of_lt_mul (div_lt_of_lt_mul hr)]⟩
    · simp only [opk2OfFlat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hs := div_lt_of_lt_mul (mod_lt_of_lt_mul hr)
      exact ⟨div_lt_of_lt_mul hs, mod_lt_of_lt_mul hs, mod_lt_of_lt_mul (mod_lt_of_lt_mul hr)⟩

private theorem spk2OfFlat_val {S : Setup} {s : ℕ} (hs : s < S.N_spk_tot) :
    s / S.N_recv * S.N_recv.min S.N_spk_tot + s % S.N_recv = s := by
  unfold Setup.N_spk_tot at hs ⊢
  rw [min_right_of_mul_pos (Nat.zero_lt_of_lt hs), div_mul_add_mod_eq]

private theorem params2ToFlat_params2OfFlat (S : Setup) (U V : Bytes) (idx : Nat)
    (hIdx : idx ∈ support (FgGapDh.sampleIndexRange (fgTotalIndexCount S))) :
    params2ToFlat S (params2OfFlat S U V idx) = paramsFlatVal2 S U V idx := by
  by_cases h0 : fgTotalIndexCount S = 0
  · simp only [FgGapDh.sampleIndexRange, h0, lt_self_iff_false, ↓reduceDIte, support_pure,
      Set.mem_singleton_iff] at hIdx
    subst hIdx
    have hZ : S.N_id * S.N_spk_tot = 0 ∧ S.N_send_tot * S.N_spk_tot = 0 ∧ S.N_send_tot * S.N_id = 0 := by
      unfold fgTotalIndexCount at h0
      omega
    simp [params2OfFlat, params2ToFlat, paramsFlatVal2, paramsOpkVal, h0, hZ.1, hZ.2.1, hZ.2.2]
  · have hLt : idx < fgTotalIndexCount S := mem_support_sampleIndexRange_lt (Nat.pos_of_ne_zero h0) hIdx
    have hSendVal : ∀ t < S.N_send_tot,
        (match send2OfFlat S t with
         | none => S.N_send_tot
         | some (true, u, i) => u * S.N_send_opk.min S.N_send_opk_tot + i
         | some (false, u, i) =>
             S.N_send_opk_tot + (u * S.N_send_no_opk.min S.N_send_no_opk_tot + i)) = t := fun t ht => by
      unfold send2OfFlat
      by_cases hlt : t < S.N_send_opk_tot
      · simp only [hlt, ↓reduceIte, sendOpk2OfFlat]
        simp only [Setup.N_send_opk_tot, min_right_of_mul_pos (Nat.zero_lt_of_lt hlt : 0 < S.N_id * S.N_send_opk),
          div_mul_add_mod_eq]
      · have hno : t - S.N_send_opk_tot < S.N_send_no_opk_tot := by
          unfold Setup.N_send_tot at ht
          omega
        simp only [hlt, ↓reduceIte, sendNoOpk2OfFlat]
        simp only [Setup.N_send_no_opk_tot,
          min_right_of_mul_pos (Nat.zero_lt_of_lt hno : 0 < S.N_id * S.N_send_no_opk), div_mul_add_mod_eq,
          Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
    unfold params2OfFlat paramsFlatVal2 params2ArmA params2ArmC params2ArmB params2ArmD
    dsimp only
    simp only [h0, ↓reduceIte]
    split_ifs with h1 h2 h3
    · simp [params2ToFlat, paramsDhVal, spk2OfFlat, spk2OfFlat_val (mod_lt_of_lt_mul h1)]
    · have hr : idx - S.N_id * S.N_spk_tot < S.N_send_tot * S.N_spk_tot := by omega
      simp [params2ToFlat, paramsDhVal, spk2OfFlat, spk2OfFlat_val (mod_lt_of_lt_mul hr)]
      exact hSendVal _ (div_lt_of_lt_mul hr)
    · have hr : idx - (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot) < S.N_send_tot * S.N_id := by omega
      simp [params2ToFlat, paramsIkVal]
      exact hSendVal _ (div_lt_of_lt_mul hr)
    · have hr : idx - (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + S.N_send_tot * S.N_id) <
        S.N_send_opk_tot * S.N_opk_tot := by
        unfold fgTotalIndexCount at hLt
        omega
      have htOpk := div_lt_of_lt_mul hr
      have ho := mod_lt_of_lt_mul hr
      have hs := div_lt_of_lt_mul ho
      have hMinO : S.N_opk.min S.N_opk_tot = S.N_opk :=
        min_right_of_mul_pos (Nat.zero_lt_of_lt ho : 0 < S.N_spk_tot * S.N_opk)
      have hMinR : S.N_recv.min S.N_spk_tot = S.N_recv :=
        min_right_of_mul_pos (Nat.zero_lt_of_lt hs : 0 < S.N_id * S.N_recv)
      have hMinSO : S.N_send_opk.min S.N_send_opk_tot = S.N_send_opk :=
        min_right_of_mul_pos (Nat.zero_lt_of_lt htOpk : 0 < S.N_id * S.N_send_opk)
      simp [params2ToFlat, paramsOpkVal, sendOpk2OfFlat, opk2OfFlat, hMinO, hMinR, hMinSO, div_mul_add_mod_eq]

private theorem chooseArm2Prob_mem_support {α : Type} {w1 w2 : ℕ} {m1 m2 : ProbComp α} {x : α}
    (hw : 0 < w1 + w2) (hx : x ∈ support (chooseArm2Prob w1 w2 m1 m2)) {f1 f2 : ℕ → α}
    (h1 : 0 < w1 → ∀ y ∈ support m1, ∃ i < w1, y = f1 i) (h2 : 0 < w2 → ∀ y ∈ support m2, ∃ j < w2, y = f2 j) :
    ∃ k < w1 + w2, x = if k < w1 then f1 k else f2 (k - w1) := by
  unfold chooseArm2Prob at hx
  split_ifs at hx with hw1 hw2
  · obtain ⟨j, hj, rfl⟩ := h2 (by omega) x hx
    exact ⟨j, by omega, by simp [hw1]⟩
  · obtain ⟨i, hi, rfl⟩ := h1 (by omega) x hx
    exact ⟨i, by omega, by simp [hi]⟩
  · rw [mem_support_bind_iff] at hx
    rcases hx with ⟨b, _, hxb⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxb
      obtain ⟨j, hj, rfl⟩ := h2 (by omega) x hxb
      exact ⟨w1 + j, by omega, by simp [Nat.not_lt.mpr (Nat.le_add_right w1 j)]⟩
    · simp only [↓reduceIte] at hxb
      obtain ⟨i, hi, rfl⟩ := h1 (by omega) x hxb
      exact ⟨i, by omega, by simp [hi]⟩

private theorem prod_mem_support {α β γ : Type} {M N : ℕ} {m1 : ProbComp α} {m2 : ProbComp β}
    (mk : α → β → γ) {x : γ} (hMN : 0 < M * N) (hx : x ∈ support (m1 >>= fun a => m2 >>= fun b => pure (mk a b)))
    {f1 : ℕ → α} {f2 : ℕ → β} (h1 : 0 < M → ∀ a ∈ support m1, ∃ i < M, a = f1 i) (h2 : 0 < N → ∀ b ∈ support m2,
      ∃ j < N, b = f2 j) :
    ∃ k < M * N, x = mk (f1 (k / N)) (f2 (k % N)) := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right hMN
  have hN : 0 < N := Nat.pos_of_mul_pos_left hMN
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  obtain ⟨i, hi, rfl⟩ := h1 hM a ha
  obtain ⟨j, hj, rfl⟩ := h2 hN b hb
  refine ⟨i * N + j, by nlinarith, ?_⟩
  rw [Nat.add_comm (i * N) j, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem initParams2Prob_mem_support (S : Setup) (U V : Bytes) {pa2 : params2Ty.denote}
    (hpa : pa2 ∈ support (initParams2Prob S U V)) :
    ∃ idx ∈ support (FgGapDh.sampleIndexRange (fgTotalIndexCount S)), pa2 = params2OfFlat S U V idx := by
  have hIdx : ∀ {N} (h : 0 < N) u, u ∈ support (FgGapDh.sampleIndexRange N) → ∃ i < N, u = i := fun h u hu =>
    ⟨u, mem_support_sampleIndexRange_lt h hu, rfl⟩
  have hIdS : ∀ (h : 0 < S.N_id) x, x ∈ support (samplePrin2Prob S) → ∃ u < S.N_id, x = some u := fun h x hx => by
    simp only [samplePrin2Prob, Nat.ne_of_gt h, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hx
    rcases hx with ⟨u, hu, rfl⟩
    exact ⟨u, mem_support_sampleIndexRange_lt h hu, rfl⟩
  have hSpkS : ∀ (h : 0 < S.N_spk_tot) x, x ∈ support (sampleSpkPair2Prob S) → ∃ s < S.N_spk_tot, x =
    spk2OfFlat S s := fun h x hx => by
    unfold sampleSpkPair2Prob at hx
    simp only [Nat.ne_of_gt h, ↓reduceIte] at hx
    exact prod_mem_support (fun u j => some (u, j)) h hx hIdx hIdx
  have hOpkS : ∀ (h : 0 < S.N_opk_tot) x, x ∈ support (sampleOpkTriple2Prob S) → ∃ o < S.N_opk_tot, x =
    opk2OfFlat S o := fun h x hx => by
    unfold sampleOpkTriple2Prob at hx
    simp only [Nat.ne_of_gt h, ↓reduceIte] at hx
    rw [show (FgGapDh.sampleIndexRange S.N_id >>= fun u => FgGapDh.sampleIndexRange S.N_recv >>=
      fun j => FgGapDh.sampleIndexRange S.N_opk >>= fun o => pure (some (u, (j, o)))) =
        ((FgGapDh.sampleIndexRange S.N_id >>= fun u => FgGapDh.sampleIndexRange S.N_recv >>= fun j => pure (u, j)) >>=
          fun uj => FgGapDh.sampleIndexRange S.N_opk >>= fun o => pure (some (uj.1, (uj.2, o)))) by
          simp only [bind_assoc, pure_bind]] at hx
    exact prod_mem_support (fun uj o => some (uj.1, (uj.2, o))) h hx (fun hSpk _ huj =>
      prod_mem_support Prod.mk hSpk huj hIdx hIdx) hIdx
  have hSOS : ∀ (h : 0 < S.N_send_opk_tot) x, x ∈ support (sampleSendOpkTarget2Prob S) → ∃ t < S.N_send_opk_tot, x =
    sendOpk2OfFlat S t := fun h x hx => by
    unfold sampleSendOpkTarget2Prob at hx
    simp only [Nat.ne_of_gt h, ↓reduceIte] at hx
    exact prod_mem_support (fun u i => some (true, (u, i))) h hx hIdx hIdx
  have hSNS : ∀ (h : 0 < S.N_send_no_opk_tot) x, x ∈ support (sampleSendNoOpkTarget2Prob S) → ∃ r <
    S.N_send_no_opk_tot, x = sendNoOpk2OfFlat S r := fun h x hx => by
    unfold sampleSendNoOpkTarget2Prob at hx
    simp only [Nat.ne_of_gt h, ↓reduceIte] at hx
    exact prod_mem_support (fun u i => some (false, (u, i))) h hx hIdx hIdx
  have hSendS : ∀ (h : 0 < S.N_send_tot) x, x ∈ support (sampleSendTarget2Prob S) → ∃ t < S.N_send_tot, x =
    send2OfFlat S t := fun h x hx => by
    unfold sampleSendTarget2Prob at hx
    simp only [Nat.ne_of_gt h, ↓reduceIte] at hx
    exact chooseArm2Prob_mem_support h hx hSOS hSNS
  unfold initParams2Prob at hpa
  by_cases h0 : fgTotalIndexCount S = 0
  · simp only [h0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hpa
    exact ⟨0, by simp [FgGapDh.sampleIndexRange, h0], by simp [params2OfFlat, h0, hpa]⟩
  · simp only [h0, ↓reduceIte] at hpa
    have hTotPos : 0 <
      (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot) +
      (S.N_send_tot * S.N_id + S.N_send_opk_tot * S.N_opk_tot) := by
      unfold fgTotalIndexCount at h0
      omega
    obtain ⟨idx, hIdxLt, rfl⟩ := chooseArm2Prob_mem_support hTotPos hpa
      (f1 := fun k =>
        if k < S.N_id * S.N_spk_tot then params2ArmA S U V k else params2ArmC S U V (k - S.N_id * S.N_spk_tot))
      (f2 := fun k =>
        if k < S.N_send_tot * S.N_id then params2ArmB S U V k else params2ArmD S U V (k - S.N_send_tot * S.N_id))
      (fun hAC _ hy => chooseArm2Prob_mem_support hAC hy
        (fun hA _ hz =>
          prod_mem_support (fun pt st =>
          (U, (V, (U, (pt, (true, (none, (st, (false, (none, 0)))))))))) hA hz hIdS hSpkS)
        (fun hC _ hz =>
          prod_mem_support (fun et st =>
          (U, (V, (U, (none, (false, (et, (st, (false, (none, 1)))))))))) hC hz hSendS hSpkS))
      (fun hBD _ hy => chooseArm2Prob_mem_support hBD hy
        (fun hB _ hz =>
          prod_mem_support (fun et pt =>
          (U, (V, (V, (pt, (false, (et, (none, (false, (none, 2)))))))))) hB hz hSendS hIdS)
        (fun hD _ hz =>
          prod_mem_support (fun et ot =>
          (U, (V, (U, (none, (false, (et, (none, (true, (ot, 3)))))))))) hD hz hSOS hOpkS))
    exact ⟨idx, mem_support_sampleIndexRange_of_lt (by unfold fgTotalIndexCount; omega),
      params2OfFlat_split S U V h0 idx⟩

private theorem evalDist_initParams2Prob_bind (S : Setup) (U V : Bytes) (g : params2Ty.denote → ProbComp Bool)
    (z : Bool) :
    𝒟[initParams2Prob S U V >>= g]
    {z} = 𝒟[FgGapDh.sampleIndexRange (fgTotalIndexCount S) >>= fun idx => g (params2OfFlat S U V idx)] {z} := by
  have hIdE : ∀ (h : 0 < S.N_id) (f : Option Nat → ProbComp Bool), 𝒟[samplePrin2Prob S >>=
    f] {z} = 𝒟[FgGapDh.sampleIndexRange S.N_id >>= fun u => f (some u)] {z} :=
    fun h _ => by simp [samplePrin2Prob, Nat.ne_of_gt h]
  have hSpkE : ∀ (h : 0 < S.N_spk_tot) (f : Option (Nat × Nat) → ProbComp Bool), 𝒟[sampleSpkPair2Prob S >>=
    f] {z} = 𝒟[FgGapDh.sampleIndexRange S.N_spk_tot >>= fun s => f (spk2OfFlat S s)] {z} :=
    fun h f => by
      unfold sampleSpkPair2Prob
      simp only [Nat.ne_of_gt h, ↓reduceIte, bind_assoc, pure_bind]
      exact evalDist_prod_bind h _ _ id id (fun u j => f (some (u, j))) z (fun _ _ => rfl) (fun _ _ => rfl)
  have hOpkE : ∀ (h : 0 < S.N_opk_tot) (f : Option (Nat × (Nat × Nat)) → ProbComp Bool), 𝒟[sampleOpkTriple2Prob S >>=
    f] {z} = 𝒟[FgGapDh.sampleIndexRange S.N_opk_tot >>= fun o => f (opk2OfFlat S o)] {z} := fun h f => by
    unfold sampleOpkTriple2Prob
    simp only [Nat.ne_of_gt h, ↓reduceIte, bind_assoc, pure_bind]
    rw [show (FgGapDh.sampleIndexRange S.N_id >>= fun u => FgGapDh.sampleIndexRange S.N_recv >>=
      fun j => FgGapDh.sampleIndexRange S.N_opk >>= fun o => f (some (u, (j, o)))) =
        ((FgGapDh.sampleIndexRange S.N_id >>= fun u => FgGapDh.sampleIndexRange S.N_recv >>= fun j => pure (u, j)) >>=
          fun uj => FgGapDh.sampleIndexRange S.N_opk >>= fun o => f (some (uj.1, (uj.2, o)))) by
          simp only [bind_assoc, pure_bind]]
    exact evalDist_prod_bind h _ _ (fun s => (s / S.N_recv, s % S.N_recv)) id (fun uj o =>
      f (some (uj.1, (uj.2, o)))) z
      (fun hSpk h1 => by
        simp only [bind_assoc, pure_bind]
        exact evalDist_prod_bind hSpk _ _ id id (fun u j => h1 (u, j)) z (fun _ _ => rfl) (fun _ _ =>
          rfl)) (fun _ _ => rfl)
  have hSOE : ∀ (h : 0 < S.N_send_opk_tot) (f : Option (Bool × (Nat × Nat)) → ProbComp Bool),
    𝒟[sampleSendOpkTarget2Prob S >>= f] {z} = 𝒟[FgGapDh.sampleIndexRange S.N_send_opk_tot >>= fun t =>
    f (sendOpk2OfFlat S t)] {z} :=
    fun h f => by
      unfold sampleSendOpkTarget2Prob
      simp only [Nat.ne_of_gt h, ↓reduceIte, bind_assoc, pure_bind]
      exact evalDist_prod_bind h _ _ id id (fun u i => f (some (true, (u, i)))) z (fun _ _ => rfl) (fun _ _ => rfl)
  have hSNE : ∀ (h : 0 < S.N_send_no_opk_tot) (f : Option (Bool × (Nat × Nat)) → ProbComp Bool),
    𝒟[sampleSendNoOpkTarget2Prob S >>= f] {z} = 𝒟[FgGapDh.sampleIndexRange S.N_send_no_opk_tot >>= fun r =>
    f (sendNoOpk2OfFlat S r)] {z} :=
    fun h f => by
      unfold sampleSendNoOpkTarget2Prob
      simp only [Nat.ne_of_gt h, ↓reduceIte, bind_assoc, pure_bind]
      exact evalDist_prod_bind h _ _ id id (fun u i => f (some (false, (u, i)))) z (fun _ _ => rfl) (fun _ _ => rfl)
  have hSendE : ∀ (h : 0 < S.N_send_tot) (f : Option (Bool × (Nat × Nat)) → ProbComp Bool),
    𝒟[sampleSendTarget2Prob S >>= f] {z} = 𝒟[FgGapDh.sampleIndexRange S.N_send_tot >>= fun t =>
    f (send2OfFlat S t)] {z} :=
    fun h f => by
      unfold sampleSendTarget2Prob
      simp only [Nat.ne_of_gt h, ↓reduceIte]
      exact evalDist_chooseArm2Prob_bind h _ _ (sendOpk2OfFlat S) (sendNoOpk2OfFlat S) f z (fun h1 =>
        hSOE h1 f) (fun h2 => hSNE h2 f)
  unfold initParams2Prob
  by_cases h0 : fgTotalIndexCount S = 0
  · simp [h0, FgGapDh.sampleIndexRange, params2OfFlat]
  · simp only [h0, ↓reduceIte]
    have hTotEq : (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot) +
      (S.N_send_tot * S.N_id + S.N_send_opk_tot * S.N_opk_tot) = fgTotalIndexCount S := by
      unfold fgTotalIndexCount
      omega
    rw [evalDist_chooseArm2Prob_bind (by omega) _ _
      (fun k => if k < S.N_id *
        S.N_spk_tot then params2ArmA S U V k else params2ArmC S U V (k - S.N_id * S.N_spk_tot))
      (fun k => if k < S.N_send_tot *
        S.N_id then params2ArmB S U V k else params2ArmD S U V (k - S.N_send_tot * S.N_id)) g z
      (fun hAC => evalDist_chooseArm2Prob_bind hAC _ _ (params2ArmA S U V) (params2ArmC S U V) g z
        (fun hA => by
          simp only [bind_assoc, pure_bind]
          exact evalDist_prod_bind hA _ _ some (spk2OfFlat S) (fun pt st =>
            g (U, (V, (U, (pt, (true, (none, (st, (false, (none, 0)))))))))) z hIdE hSpkE)
        (fun hC => by
          simp only [bind_assoc, pure_bind]
          exact evalDist_prod_bind hC _ _ (send2OfFlat S) (spk2OfFlat S) (fun et st =>
            g (U, (V, (U, (none, (false, (et, (st, (false, (none, 1)))))))))) z hSendE hSpkE))
      (fun hBD => evalDist_chooseArm2Prob_bind hBD _ _ (params2ArmB S U V) (params2ArmD S U V) g z
        (fun hB => by
          simp only [bind_assoc, pure_bind]
          exact evalDist_prod_bind hB _ _ (send2OfFlat S) some (fun et pt =>
            g (U, (V, (V, (pt, (false, (et, (none, (false, (none, 2)))))))))) z hSendE hIdE)
        (fun hD => by
          simp only [bind_assoc, pure_bind]
          exact evalDist_prod_bind hD _ _ (sendOpk2OfFlat S) (opk2OfFlat S) (fun et ot =>
            g (U, (V, (U, (none, (false, (et, (none, (true, (ot, 3)))))))))) z hSOE hOpkE)),
      hTotEq, evalDist_sampleIndexRange_bind (Nat.pos_of_ne_zero h0),
        evalDist_sampleIndexRange_bind (Nat.pos_of_ne_zero h0)]
    exact Finset.sum_congr rfl fun idx _ => congrArg (· * _) (by rw [params2OfFlat_split S U V h0 idx])

/-! ### Top-Level Theorems -/

/-- Semantic bilinear `gdhQueryBudget` bound for `fgKeyIndGapDh2Prog`. -/
theorem fgKeyIndGapDh2Prog_chalBounded_gdhQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (U V : Bytes) :
    ((fgKeyIndGapDh2Prog S b.q_total).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP
      (fun q => q.isRight = true) (gdhQueryBudget S b) := by
  have hFlat := fgKeyIndGapDhProg_chalBounded_gdhQueryBudget S b A U V
  rw [fgKeyIndGapDhProg_eval_runFromFlat] at hFlat
  have hPerIdx := isQueryBoundP_of_bind_mem_support hFlat
  rw [fgKeyIndGapDh2Prog_eval_runFromTuple]
  refine isQueryBoundP_unifGdh_bind (initParams2Prob S U V) _ (gdhQueryBudget S b) fun pa2 hpa => ?_
  obtain ⟨idx, hIdx, rfl⟩ := initParams2Prob_mem_support S U V hpa
  have hEq : (do let secb ← unifGdh ($ᵗ Bool); runFromTuple S b.q_total A.1.run (params2OfFlat S U V idx,
    simStateToVal (FgGapDh.FgKeyIndSimState.empty S secb))) =
      (do let secb ← unifGdh ($ᵗ Bool); runFromFlat S b.q_total A.1.run (paramsFlatVal2 S U V idx,
        simStateToVal (FgGapDh.FgKeyIndSimState.empty S secb))) :=
    bind_congr fun _ => by
      rw [runFromTuple_eq_runFromFlat S b.q_total _ _ (params2OfFlat_inBounds S U V idx hIdx),
        params2ToFlat_params2OfFlat S U V idx hIdx]
  rw [hEq]
  exact hPerIdx idx ((mem_support_unifGdh _ idx).mpr hIdx)

/-- `evalDist` equality between `fgKeyIndGapDh2Prog` and `fgKeyIndGapDhProg` under `gapDhExp`. -/
theorem fgKeyIndGapDh2Prog_evalDist_gapDhExp_eq (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[gapDhExp P isValidDhTriple pow8
        { run := fun U V => (fgKeyIndGapDh2Prog S b.q_total).eval (fun _ => A.1.run) (U, V)
          q_ddh := gdhQueryBudget S b, q_prim := primQueryBudget S b }] =
      𝒟[gapDhExp P isValidDhTriple pow8
        { run := fun U V => (fgKeyIndGapDhProg S b.q_total).eval (fun _ => A.1.run) (U, V)
          q_ddh := gdhQueryBudget S b, q_prim := primQueryBudget S b }] := by
  have hCongrBind : ∀ (m : ProbComp Bytes) (f1 f2 : Bytes → ProbComp Bool), (∀ x, 𝒟[f1 x] = 𝒟[f2 x]) → 𝒟[m >>=
    f1] = 𝒟[m >>= f2] := fun m f1 f2 hf => by
    letI : MeasurableSpace Bytes := ⊤; rw [evalDist_bind_of_discrete,
      evalDist_bind_of_discrete]; congr 1; exact funext hf
  rw [gapDhExp, gapDhExp]
  refine hCongrBind sampleScalar32 _ _ fun u => hCongrBind sampleScalar32 _ _ fun v =>
    MeasureTheory.Measure.ext_of_singleton fun z => ?_
  let U := P.x25519Base u; let V := P.x25519Base v
  let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let impl := primBaseImpl P + ddhImpl
  let contFlat (pa : paramsTy.denote) : ProbComp Bool :=
    ($ᵗ Bool) >>= fun secb =>
      simulateQ impl (runFromFlat S b.q_total A.1.run (pa, simStateToVal (FgGapDh.FgKeyIndSimState.empty S secb))) >>=
      fun Z => pure (pow8 Z == pow8 (P.x25519 u V))
  have hL : (simulateQ impl ((fgKeyIndGapDh2Prog S b.q_total).eval (fun _ => A.1.run) (U, V)) >>= fun Z =>
    pure (pow8 Z == pow8 (P.x25519 u V))) =
      (initParams2Prob S U V >>= fun pa2 => contFlat (params2ToFlat S pa2)) := by
    rw [fgKeyIndGapDh2Prog_eval_runFromTuple, simulateQ_bind, simulateQ_unifGdh, bind_assoc]
    refine bind_congr_of_forall_mem_support _ fun pa2 hpa =>
      ?_; obtain ⟨idx, hIdx, rfl⟩ := initParams2Prob_mem_support S U V hpa
    rw [simulateQ_bind, simulateQ_unifGdh, bind_assoc]
    exact bind_congr fun _ => by
      rw [runFromTuple_eq_runFromFlat S b.q_total _ _ (params2OfFlat_inBounds S U V idx hIdx)]
  have hR : (simulateQ impl ((fgKeyIndGapDhProg S b.q_total).eval (fun _ => A.1.run) (U, V)) >>= fun Z =>
    pure (pow8 Z == pow8 (P.x25519 u V))) =
      (FgGapDh.sampleIndexRange (fgTotalIndexCount S) >>= fun idx => contFlat (paramsFlatVal2 S U V idx)) := by
    rw [fgKeyIndGapDhProg_eval_runFromFlat, simulateQ_bind, simulateQ_unifGdh, bind_assoc]
    exact bind_congr fun _ => by rw [simulateQ_bind, simulateQ_unifGdh, bind_assoc]
  change 𝒟[simulateQ impl ((fgKeyIndGapDh2Prog S b.q_total).eval (fun _ => A.1.run) (U, V)) >>= fun Z =>
    pure (pow8 Z == pow8 (P.x25519 u V))] {z} =
    𝒟[simulateQ impl ((fgKeyIndGapDhProg S b.q_total).eval (fun _ => A.1.run) (U, V)) >>= fun Z =>
      pure (pow8 Z == pow8 (P.x25519 u V))] {z}
  rw [hL, hR, evalDist_initParams2Prob_bind S U V (fun pa2 => contFlat (params2ToFlat S pa2)) z]
  by_cases h0 : fgTotalIndexCount S = 0
  · simp only [FgGapDh.sampleIndexRange, h0, lt_self_iff_false, ↓reduceDIte, pure_bind]
    rw [params2ToFlat_params2OfFlat S U V 0 (by simp [FgGapDh.sampleIndexRange, h0])]
  · have hPos : 0 < fgTotalIndexCount S := Nat.pos_of_ne_zero h0
    rw [evalDist_sampleIndexRange_bind hPos, evalDist_sampleIndexRange_bind hPos]
    exact Finset.sum_congr rfl fun idx hMem => congrArg (· * _) (by
      rw [params2ToFlat_params2OfFlat S U V idx (mem_support_sampleIndexRange_of_lt (Finset.mem_range.mp hMem))])

end TupleKeyedEvalDist

theorem fgKeyIndGapDh2Prog_gapDh_eq (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    GapDH P isValidDhTriple pow8
        { run := fun U V => (fgKeyIndGapDh2Prog S b.q_total).eval (fun _ => A.1.run) (U, V)
          q_ddh := gdhQueryBudget S b, q_prim := primQueryBudget S b } =
      GapDH P isValidDhTriple pow8
        { run := fun U V => (fgKeyIndGapDhProg S b.q_total).eval (fun _ => A.1.run) (U, V)
          q_ddh := gdhQueryBudget S b, q_prim := primQueryBudget S b } := by
  simp only [GapDH, fgKeyIndGapDh2Prog_evalDist_gapDhExp_eq]

end TupleKeyedProg

end SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
