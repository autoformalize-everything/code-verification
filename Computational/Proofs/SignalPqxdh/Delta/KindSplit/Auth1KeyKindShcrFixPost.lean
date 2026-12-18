/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.LegFixOkBase

/-!
# `allOpsE pqFixOkE` for `shcrKindHandlePostC` of the one-key per-query-kind `Auth` `shcr` reduction

**Checked by Lean.** Split out of `Auth1KeyKindShcrFix` (which uses it) to keep each module under
the 10G build cap: the `handlePost` `kernel_rfl` check is memory-heavy, and Lean checks the theorems of
one file in parallel. The handler is split per `dispatchAuthQ` arm (`allOpsE_caseSum_of`), each arm
closed by its own `kernel_rfl` aux lemma (the kernel evaluates the side condition; the elaborator's
`whnf` times out on this program, which is open in `S`, `F`). Mirrors `Auth1KeyKindCpaFixPost`.
-/
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (shcrKindHandlePostC)
open SignalPqxdh (Setup)

public section

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPost

open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of allOpsE_caseSum_of)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE mapComp_allOpsE queryFixOk_tlAuthPrim)
open Computational.Proofs.SignalPqxdh.PqFixRename (compRename_allOpsE_pqFixOkE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (liftAuthPrim1
  shcrBaseArmC syncShcrShadowRespC)
open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open _root_.ReductionDsl (Comp Expr Iface Ops Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)

set_option autoImplicit false

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)

private noncomputable def exprAllOpsRec {S' : Sig} {O : Ops S'} (pe : OpArgPred O)
    {Γ : List (Ty S')} {t : Ty S'} (e : Expr O Γ t) : Bool :=
  @Expr.rec S' O (fun _ _ _ => Bool)
    (fun _ => true) (true) (fun _ => true) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ a b c => a && (b && c))
    (fun _ _ a b => a && b) (fun _ a => a) (fun _ a => a)
    (fun _ a => a) (fun _ a => a) (true) (fun _ a => a)
    (fun _ _ _ a b c => a && (b && c)) (fun _ _ _ a b c => a && (b && c))
    (fun _ _ a b => a && b)
    (fun o a r => pe o a && r)
    (true) (fun _ _ a b => a && b) (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ _ a b c => a && (b && c))
    (fun _ a => a) (fun _ _ a b => a && b) (fun _ _ _ a b c => a && (b && c))
    Γ t e

private theorem exprAllOpsRec_eq {S' : Sig} {O : Ops S'} (pe : OpArgPred O)
    {Γ : List (Ty S')} {t : Ty S'} (e : Expr O Γ t) :
    e.allOpsE pe = exprAllOpsRec pe e := by
  induction e <;> simp only [_root_.ReductionDsl.Expr.allOpsE, exprAllOpsRec, *]

private noncomputable def compAllOpsRec {S' : Sig} {O : Ops S'} {ι : Type} {T : OracleSpec ι}
    {I : Iface S' T} (pe : OpArgPred O) {Γ : List (Ty S')} {t : Ty S'} (c : Comp O I Γ t) : Bool :=
  @Comp.rec S' ι T O I (fun _ _ _ => Bool)
    (fun e => exprAllOpsRec pe e)
    (fun _ _ a b => a && b)
    (fun e _ _ b c => exprAllOpsRec pe e && (b && c))
    (fun e _ _ b c => exprAllOpsRec pe e && (b && c))
    (fun e _ _ b c => exprAllOpsRec pe e && (b && c))
    (fun _ e => exprAllOpsRec pe e)
    (fun _ e => exprAllOpsRec pe e)
    (fun _ e _ b => exprAllOpsRec pe e && b)
    (fun _ e _ b => exprAllOpsRec pe e && b)
    (fun _ e _ b => exprAllOpsRec pe e && b)
    (fun _ e _ b => exprAllOpsRec pe e && b)
    (fun _ l _ mk p => exprAllOpsRec pe l && (p && exprAllOpsRec pe mk))
    (fun _ l z _ f => exprAllOpsRec pe l && (exprAllOpsRec pe z && f))
    Γ t c

private theorem compAllOpsRec_eq {S' : Sig} {O : Ops S'} {ι : Type} {T : OracleSpec ι}
    {I : Iface S' T} (pe : OpArgPred O) {Γ : List (Ty S')} {t : Ty S'} (c : Comp O I Γ t) :
    c.allOpsE pe = compAllOpsRec pe c := by
  induction c <;> simp only [_root_.ReductionDsl.Comp.allOpsE, compAllOpsRec, exprAllOpsRec_eq, *]

private theorem allOpsE_of_rec {S' : Sig} {O : Ops S'} {ι : Type} {T : OracleSpec ι}
    {I : Iface S' T} {pe : OpArgPred O} {Γ : List (Ty S')} {t : Ty S'} {c : Comp O I Γ t}
    (h : compAllOpsRec pe c = true) : c.allOpsE pe = true :=
  (compAllOpsRec_eq pe c).trans h

private theorem allOpsE_liftAuthPrim1 {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a)}
    (he : e.allOpsE pqFixOkE = true) (hc : compAllOpsRec legFixOkE c = true) :
    (liftAuthPrim1 c e).allOpsE pqFixOkE = true := by
  unfold liftAuthPrim1
  refine allOpsE_bind_of he ?_
  exact (compRename_allOpsE_pqFixOkE _ _).trans (mapComp_allOpsE queryFixOk_tlAuthPrim c (allOpsE_of_rec hc))

private theorem allOpsE_shcrBaseArmC (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ],
      _root_.ReductionDsl.Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy →
      _root_.ReductionDsl.Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.RS}
    {Γ : List (Ty pqAtomicSig)}
    (h : compAllOpsRec legFixOkE
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
        (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.authStateTy arg])
        (.fst (.var .zero)) fun st =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       step st x) = true) :
    (shcrBaseArmC (S := S) (Γ := Γ) step).allOpsE pqFixOkE = true :=
  allOpsE_bind_of (allOpsE_liftAuthPrim1 rfl h) rfl

private theorem allOpsE_syncShcrShadowRespC (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy)
    (h1 : scsE.allOpsE pqFixOkE = true) (h2 : roBothE.allOpsE pqFixOkE = true) :
    (syncShcrShadowRespC cap scsE roBothE).allOpsE pqFixOkE = true := by
  unfold syncShcrShadowRespC
  refine allOpsE_bind_of (by simp only [_root_.ReductionDsl.Comp.allOpsE,
    _root_.ReductionDsl.Expr.allOpsE, h1, h2, Bool.and_self]) ?_
  refine allOpsE_bind_of (allOpsE_of_rec (by as_aux_lemma => kernel_rfl)) rfl

variable (S : Setup) (F : AuthKindFuels)

theorem shcr_handlePost : (shcrKindHandlePostC S F).allOpsE pqFixOkE = true := by
  simp only [shcrKindHandlePostC, dispatchAuthQ]
  repeat' with_reducible refine allOpsE_caseSum_of ?_ ?_ ?_
  · rfl
  · exact allOpsE_shcrBaseArmC S (by as_aux_lemma => kernel_rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]; exact allOpsE_shcrBaseArmC S (by as_aux_lemma => kernel_rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]
    exact allOpsE_bind_of (allOpsE_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl)) rfl
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]; exact allOpsE_shcrBaseArmC S (by as_aux_lemma => kernel_rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]
    exact allOpsE_bind_of (allOpsE_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (allOpsE_syncShcrShadowRespC F.K_cap _ _ rfl rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]
    exact allOpsE_bind_of (allOpsE_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (allOpsE_syncShcrShadowRespC F.K_cap _ _ rfl rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]
    exact allOpsE_bind_of (allOpsE_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (allOpsE_syncShcrShadowRespC F.K_cap _ _ rfl rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]
    exact allOpsE_bind_of (allOpsE_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (allOpsE_syncShcrShadowRespC F.K_cap _ _ rfl rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]; exact allOpsE_of_rec (by as_aux_lemma => kernel_rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]; exact allOpsE_of_rec (by as_aux_lemma => kernel_rfl)
  · rfl
  · rw [compRename_allOpsE_pqFixOkE]; rfl
  · rw [compRename_allOpsE_pqFixOkE]; exact allOpsE_shcrBaseArmC S (by as_aux_lemma => kernel_rfl)

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPost
