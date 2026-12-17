/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSampR  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import

/-!
# Macro-free PQXDH compiler package (`PqMFSampR`: `pqEMF` + `pqECTgR` on `RAMMacros.none`)

Untrusted, proof-side only. Op + tag-relativized simulation, static `ExprOps`/`CompOps` →
`ExprCalls`/`SitesOK` bridge, and `ExtLC` bound for `pqECTgR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFSampR

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction pqAtomicSig pqAtomicOps)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (foldrAll ExprCalls)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC CompXB compileComp compLen compReq
  genC_bind)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_ite genC_caseOpt genC_caseSum genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_findM genC_anyM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK QueryCode CompMapCfmCode
  CompMapCfmOK asmExtCodeC)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode)

section Generic

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

structure RedOps2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (P : O.Op → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : CompOps P R.init
  handlePre : CompOps P R.handlePre
  chDone : CompOps P R.chDone
  resume : CompOps P R.resume
  handlePost : CompOps P R.handlePost
  finish : CompOps P R.finish

@[expose] def redOps2B {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (p : O.Op → Bool)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Bool :=
  compOpsB p R.init && (compOpsB p R.handlePre && (compOpsB p R.chDone &&
    (compOpsB p R.resume && (compOpsB p R.handlePost && compOpsB p R.finish))))

theorem redOps2_of_redOps2B {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (p : O.Op → Bool)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (h : redOps2B p R = true) : RedOps2 (fun o => p o = true) R := by
  simp only [redOps2B, Bool.and_eq_true] at h
  exact ⟨compOps_of_compOpsB p _ h.1, compOps_of_compOpsB p _ h.2.1,
    compOps_of_compOpsB p _ h.2.2.1, compOps_of_compOpsB p _ h.2.2.2.1,
    compOps_of_compOpsB p _ h.2.2.2.2.1, compOps_of_compOpsB p _ h.2.2.2.2.2⟩

section Sim

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem asmCompileComp_ok_ops_on {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) (hE : ExtOKOn P w M enc B E)
    (hsc : SampCodeOK (O := O) w M enc A B sc) (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesIn U cm) (hO : CompOps P cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' t'} (e : Expr O Γ' t') (he : ExprOps P e) =>
    compileExpr_okOn (M := M) (enc := enc) E hE hB hw e he
  revert hU hO
  induction hX with
  | ret e X h =>
    intro _ hO; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    exact ⟨hl, time, fun ρ => by
      have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega,
      fun p offs dst room o hr hblk => CompOKG_ret e (ok p offs dst room o hr hblk)⟩
  | bind c k _ _ _ _ _ h ihc ihk => intro hU hO; exact genC_bind c k (ihc hU.1 hO.1) (ihk hU.2 hO.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd => intro hU hO; exact (genC_ite b c d (hExpr b hO.1) (ihc hU.1 hO.2.1) (ihd hU.2 hO.2.2) (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs => intro hU hO; exact (genC_caseOpt e n s (hExpr e hO.1) (ihn hU.1 hO.2.1) (ihs hU.2 hO.2.2) (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr => intro hU hO; exact (genC_caseSum e l r (hExpr e hO.1) (ihl hU.1 hO.2.1) (ihr hU.2 hO.2.2) (by omega)).mono_X h
  | sample s e _ h => intro _ hO; exact (genC_sample s e hsc (hExpr e hO)).mono_X h
  | query g e _ h => intro hU hO; exact (genC_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb => intro hU hO; exact (genC_iter n e body Y (hExpr e hO.1) (ihb hU hO.2) hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp => intro hU hO; exact (genC_findM K l p (hExpr l hO.1) (ihp hU hO.2) (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp => intro hU hO; exact (genC_anyM K l p (hExpr l hO.1) (ihp hU hO.2) (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf => intro hU hO; exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hU hO.2)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hU hO; exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hU hO.2.1) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hU hO; exact (genC_foldM K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hU hO.2.2) hY (by omega)).mono_X h

theorem gen_of_asmOpsOn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hU : RedQueriesIn U R) (hO : RedOps P R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1 B w M enc A E (asmExtCodeC sc qc mc) R :=
  let go := @asmCompileComp_ok_ops_on S O ι T I _ _ w B M enc A P E sc qc mc U hE hsc hqc hmc hB hw
  ⟨fun hX => go hX hU.init hO.1, fun hX => go hX hU.handle hO.2.1, fun hX => go hX hU.finish hO.2.2⟩

theorem gen2_of_asmOpsOn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hU : RedQueriesIn2 U R) (hO : RedOps2 P R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK B w M enc A E (asmExtCodeC sc qc mc) R :=
  let go := @asmCompileComp_ok_ops_on S O ι T I _ _ w B M enc A P E sc qc mc U hE hsc hqc hmc hB hw
  ⟨fun hX => go hX hU.init hO.init, fun hX => go hX hU.handlePre hO.handlePre,
   fun hX => go hX hU.chDone hO.chDone, fun hX => go hX hU.resume hO.resume,
   fun hX => go hX hU.handlePost hO.handlePost, fun hX => go hX hU.finish hO.finish⟩

end Sim

theorem foldrAll_of_forall {α β : Type} (f : α → β → β) {Q : α → β → Prop}
    (hQ : ∀ x acc, Q x acc) : ∀ (xs : List α) (z : β), foldrAll f Q xs z
  | [], _ => trivial
  | _ :: xs, z => ⟨hQ _ _, foldrAll_of_forall f hQ xs z⟩

theorem exprCalls_of_exprOps {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e →
      ∀ ρ : Env Γ, ExprCalls (fun o _ => P o) e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .op _ a, h, ρ => ⟨exprCalls_of_exprOps a h.2 ρ, h.1⟩
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ
  | _, _, .inr a, h, ρ | _, _, .some a, h, ρ | _, _, .len a, h, ρ
  | _, _, .tconst a, h, ρ => exprCalls_of_exprOps a h ρ
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ
  | _, _, .take a b, h, ρ | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ =>
      ⟨exprCalls_of_exprOps a h.1 ρ, exprCalls_of_exprOps b h.2 ρ⟩
  | _, _, .letE a b, h, ρ =>
      ⟨exprCalls_of_exprOps a h.1 ρ, exprCalls_of_exprOps b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, h, ρ | _, _, .tset c a b, h, ρ =>
      ⟨exprCalls_of_exprOps c h.1 ρ, exprCalls_of_exprOps a h.2.1 ρ, exprCalls_of_exprOps b h.2.2 ρ⟩
  | _, _, .caseOpt e n s, h, ρ => ⟨exprCalls_of_exprOps e h.1 ρ, by
      cases e.eval ρ with
      | none => exact exprCalls_of_exprOps n h.2.1 ρ
      | some v => exact exprCalls_of_exprOps s h.2.2 (.cons v ρ)⟩
  | _, _, .caseSum e l r, h, ρ => ⟨exprCalls_of_exprOps e h.1 ρ, by
      cases e.eval ρ with
      | inl a => exact exprCalls_of_exprOps l h.2.1 (.cons a ρ)
      | inr b => exact exprCalls_of_exprOps r h.2.2 (.cons b ρ)⟩
  | _, _, .findB _ l q, h, ρ | _, _, .anyB _ l q, h, ρ | _, _, .mapB _ l q, h, ρ =>
      ⟨exprCalls_of_exprOps l h.1 ρ, fun x _ => exprCalls_of_exprOps q h.2 (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, h, ρ =>
      ⟨exprCalls_of_exprOps l h.1 ρ, exprCalls_of_exprOps z h.2.1 ρ,
        foldrAll_of_forall _ (fun x acc => exprCalls_of_exprOps f h.2.2 (.cons x (.cons acc ρ))) _ _⟩

theorem sitesOK_of_compOps (A : AnsPred I) {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), CompOps P cm →
      ∀ ρ : Env Γ, SitesOK A (fun e _ => ExprOps P e) cm ρ
  | _, _, .ret _, h, _ | _, _, .sample _ _, h, _ | _, _, .query _ _, h, _ => h
  | _, _, .bind c k, h, ρ => ⟨sitesOK_of_compOps A c h.1 ρ, fun _ _ => sitesOK_of_compOps A k h.2 _⟩
  | _, _, .ite _ c d, h, ρ =>
      ⟨h.1, fun _ => sitesOK_of_compOps A c h.2.1 ρ, fun _ => sitesOK_of_compOps A d h.2.2 ρ⟩
  | _, _, .caseOpt e n s, h, ρ => ⟨h.1, by
      cases e.eval ρ with
      | none => exact sitesOK_of_compOps A n h.2.1 ρ
      | some v => exact sitesOK_of_compOps A s h.2.2 (.cons v ρ)⟩
  | _, _, .caseSum e l r, h, ρ => ⟨h.1, by
      cases e.eval ρ with
      | inl a => exact sitesOK_of_compOps A l h.2.1 (.cons a ρ)
      | inr b => exact sitesOK_of_compOps A r h.2.2 (.cons b ρ)⟩
  | _, _, .iter _ _ body, h, _ => ⟨h.1, fun _ _ _ _ => sitesOK_of_compOps A body h.2 _⟩
  | _, _, .findM _ _ p, h, _ | _, _, .anyM _ _ p, h, _ | _, _, .mapM _ _ p, h, _ =>
      ⟨h.1, fun _ _ => sitesOK_of_compOps A p h.2 _⟩
  | _, _, .consumeFirstM _ _ p _, h, _ => ⟨h.1, fun _ _ => ⟨sitesOK_of_compOps A p h.2.1 _, h.2.2⟩⟩
  | _, _, .foldM _ _ _ f, h, _ => ⟨h.1, h.2.1, fun _ _ _ _ _ _ => sitesOK_of_compOps A f h.2.2 _⟩

end Generic

end Computational.Proofs.WordRAM.Compile.PqMFSampR
