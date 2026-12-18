/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.SignalPqxdh.LegFixOkBase

/-!
# `allOpsE pqFixOkE` for the kind-split one-key `Auth` gap-DH (`a1g2KindProg`) program

**Checked by Lean.** Strips `a1gWrapCoreArm`, `compRename`, `liftGdh1`, `liftCs1`, `liftExpr1/2`,
and `liftGdhComp` structurally via `PqFixRename` + `PqFixLift` before closing the small unlifted
legacy `pqxdhOps` blocks with `kernel_rfl`, avoiding kernel reduction through `mapComp`/`compRename`.
-/
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  a1g2KindFinish a1g2KindHandle a1g2KindInit a1g2KindProg
  a1g2ShadowStTy fgCoreOutTy fgAuthShadowAuxTy a1gHaltGuard2E
  a1gWrapCoreArm a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
  a1gArm_send a1gArm_recv a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey
  fgCoreArm_initPrin fgCoreArm_corrupt fgCoreArm_genSPK fgCoreArm_genOPK
  fgCoreArm_send fgCoreArm_recv fgCoreArm_roQuery fgCoreArm_roRootQuery
  fgCoreArm_revealDh fgCoreArm_registerKey
  a1gInitPrin2LegC fgCorruptLegC a1gGenSpk2LegC fgGenOpkLegC
  fgSend2ShadowC fgRecvShadowB fgRegisterLegC fgExtract2K
  roParsedPrePosC fgSessScanC rootSessScanC sampleRootPair64LegC
  simPrependLogE simPrependRawAndLogE simPrependFgAndLogE simPrependRootE
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE
  fgAuxMkE auxSessSliceE auxPutSessSliceE
  liftCs0 liftCs1 liftGdh0 liftGdh1)
open ReductionDsl (Comp Expr Iface Ops Sig Ty pqAtomicSig pqAtomicOps PB)
open SignalPqxdh (QueryBudget Setup)
open SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2InitDsl bernoulliRatioC bindV fgInit2Dsl sampleRole2C sampleSpkPair2C)

public section

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of allOpsE_cite_of)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE mapExpr_allOpsE mapComp_allOpsE)
open Computational.Proofs.SignalPqxdh.PqFixRename (
  exprRename_allOpsE_pqFixOkE compRename_allOpsE_pqFixOkE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels dispatchAuthQ liftExpr1 liftExpr2 aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthSigDdh embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlTy avlPathItemTy avlSearchB192C avlSearchPair32C avlInsertAtPathC)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2InitDsl fgInit2Dsl sampleRole2C
  sampleSpkPair2C bernoulliRatioC bindV)

set_option autoImplicit false

private theorem queryFixOk_tlAuthSigDdh : PqFixLift.QueryFixOk tlAuthSigDdh := by
  intro Γ g e he
  rcases g with t | (m | u) <;> (try cases t) <;> exact he

private theorem liftGdhComp_allOpsE {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) (h : c.allOpsE legFixOkE = true) :
    (liftGdhComp c).allOpsE legFixOkE = true := by
  induction c with
  | ret e | sample s e => exact h
  | query g e => rcases g with t | ⟨⟩ <;> exact h
  | bind c k ihc ihk =>
    simp only [liftGdhComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨ihc h.1, ihk h.2⟩
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [liftGdhComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ihc h.2.1, ihd h.2.2⟩
  | iter n e body ih | findM n e body ih | anyM n e body ih | mapM n e body ih =>
    simp only [liftGdhComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | consumeFirstM n l p mk ih =>
    simp only [liftGdhComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2.1, h.2.2⟩
  | foldM n l z f ih =>
    simp only [liftGdhComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2⟩

private theorem liftExpr2_allOpsE_eq {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (a0 : Expr pqAtomicOps Γ (embedTy a)) (a1 : Expr pqAtomicOps Γ (embedTy b))
    (he : e.allOpsE legFixOkE = true) :
    (liftExpr2 e a0 a1).allOpsE pqFixOkE = (a1.allOpsE pqFixOkE && a0.allOpsE pqFixOkE) := by
  simp only [liftExpr2, Expr.allOpsE, exprRename_allOpsE_pqFixOkE, mapExpr_allOpsE, he,
    Bool.and_true]

private theorem liftCs0_allOpsE {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [] out)
    (hc : c.allOpsE legFixOkE = true) :
    (liftCs0 (Γ := Γ) c).allOpsE pqFixOkE = true :=
  (compRename_allOpsE_pqFixOkE _ _).trans (mapComp_allOpsE queryFixOk_tlAuthSigDdh c hc)

private theorem liftCs1_allOpsE {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a))
    (hArg : argE.allOpsE pqFixOkE = true)
    (hc : c.allOpsE legFixOkE = true) :
    (liftCs1 c argE).allOpsE pqFixOkE = true := by
  simp only [liftCs1, Comp.allOpsE, Bool.and_eq_true]
  exact ⟨hArg, (compRename_allOpsE_pqFixOkE _ _).trans (mapComp_allOpsE queryFixOk_tlAuthSigDdh c hc)⟩

private theorem liftGdh0_allOpsE {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [] out)
    (hc : c.allOpsE legFixOkE = true) :
    (liftGdh0 (Γ := Γ) c).allOpsE pqFixOkE = true :=
  liftCs0_allOpsE (liftGdhComp c) (liftGdhComp_allOpsE c hc)

private theorem liftGdh1_allOpsE {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a))
    (hArg : argE.allOpsE pqFixOkE = true)
    (hc : c.allOpsE legFixOkE = true) :
    (liftGdh1 c argE).allOpsE pqFixOkE = true :=
  liftCs1_allOpsE (liftGdhComp c) argE hArg (liftGdhComp_allOpsE c hc)

private theorem allOpsE_caseOpt_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)}
    {n : Comp pqAtomicOps I Γ t} {s : Comp pqAtomicOps I (a :: Γ) t}
    (he : e.allOpsE pqFixOkE = true) (hn : n.allOpsE pqFixOkE = true) (hs : s.allOpsE pqFixOkE = true) :
    (Comp.caseOpt e n s).allOpsE pqFixOkE = true := by
  simp only [Comp.allOpsE, Bool.and_eq_true]; exact ⟨he, hn, hs⟩

private theorem a1gHaltGuard2E_allOpsE (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (hpa : paE.allOpsE pqFixOkE = true) (hsim : simE.allOpsE pqFixOkE = true) :
    (a1gHaltGuard2E K_on paE simE).allOpsE pqFixOkE = true := by
  unfold a1gHaltGuard2E
  rw [liftExpr2_allOpsE_eq _ paE simE (by as_aux_lemma => kernel_rfl), hsim, hpa]
  rfl

private theorem a1gWrapCoreArm_allOpsE (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (hst : stE.allOpsE pqFixOkE = true)
    (hcore : core.allOpsE pqFixOkE = true) :
    (a1gWrapCoreArm F stE core).allOpsE pqFixOkE = true := by
  unfold a1gWrapCoreArm
  refine allOpsE_cite_of (a1gHaltGuard2E_allOpsE _ _ _ hst hst)
    (by simp only [Comp.allOpsE, Expr.allOpsE, hst, Bool.and_true]; rfl) ?_
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, hst, Bool.and_true]) ?_
  refine allOpsE_bind_of ((compRename_allOpsE_pqFixOkE _ _).trans hcore) rfl

private theorem avlSearchB192C_allOpsE (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192))
    (ht : tblE.allOpsE pqFixOkE = true) (hk : keyE.allOpsE pqFixOkE = true) :
    (avlSearchB192C (I := pqAuthSigAndDdhIface) cap tblE keyE).allOpsE pqFixOkE = true := by
  unfold avlSearchB192C
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, ht, hk, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

private theorem avlSearchPair32C_allOpsE (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))
    (ht : tblE.allOpsE pqFixOkE = true) (hk : keyE.allOpsE pqFixOkE = true) :
    (avlSearchPair32C (I := pqAuthSigAndDdhIface) cap tblE keyE).allOpsE pqFixOkE = true := by
  unfold avlSearchPair32C
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, ht, hk, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

private theorem avlInsertAtPathC_allOpsE (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V)
    (ht : tblE.allOpsE pqFixOkE = true) (hp : pathE.allOpsE pqFixOkE = true)
    (hk : keyE.allOpsE pqFixOkE = true) (hv : valE.allOpsE pqFixOkE = true) :
    (avlInsertAtPathC (I := pqAuthSigAndDdhIface) cap tblE pathE keyE valE).allOpsE pqFixOkE = true := by
  unfold avlInsertAtPathC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, ht, hp, hk, hv, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

private theorem liftExpr1_allOpsE_eq {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a))
    (he : e.allOpsE legFixOkE = true) :
    (liftExpr1 e argE).allOpsE pqFixOkE = argE.allOpsE pqFixOkE := by
  simp only [liftExpr1, Expr.allOpsE, exprRename_allOpsE_pqFixOkE, mapExpr_allOpsE, he,
    Bool.and_true]

private theorem aDrKeyAtomicE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty))) :
    (aDrKeyAtomicE e).allOpsE pqFixOkE = e.allOpsE pqFixOkE := by
  unfold aDrKeyAtomicE
  exact liftExpr1_allOpsE_eq (a := .prod (_root_.SignalPqxdh.LegacyCosted.B 32)
    (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) _ e rfl

private theorem aRootKdfAtomicE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (aRootKdfAtomicE e).allOpsE pqFixOkE = e.allOpsE pqFixOkE := by
  unfold aRootKdfAtomicE
  exact liftExpr1_allOpsE_eq (a := .prod (_root_.SignalPqxdh.LegacyCosted.B 32)
    (_root_.SignalPqxdh.LegacyCosted.B 32)) _ e rfl

private theorem simPrependLogE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (simPrependLogE simE secE).allOpsE pqFixOkE = (secE.allOpsE pqFixOkE && simE.allOpsE pqFixOkE) := by
  unfold simPrependLogE
  exact liftExpr2_allOpsE_eq (b := _root_.SignalPqxdh.LegacyCosted.B 192) _ simE secE rfl

private theorem simPrependRawAndLogE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (e2 : Expr pqAtomicOps Γ (.prod (PB 192) (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)))) :
    (simPrependRawAndLogE simE e2).allOpsE pqFixOkE = (e2.allOpsE pqFixOkE && simE.allOpsE pqFixOkE) := by
  unfold simPrependRawAndLogE
  exact liftExpr2_allOpsE_eq (b := .prod (_root_.SignalPqxdh.LegacyCosted.B 192)
    (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)))) _ simE e2 rfl

private theorem simPrependFgAndLogE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (e2 : Expr pqAtomicOps Γ
      (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchKeyTy)
        (.prod (PB 192) (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty))))) :
    (simPrependFgAndLogE simE e2).allOpsE pqFixOkE = (e2.allOpsE pqFixOkE && simE.allOpsE pqFixOkE) := by
  unfold simPrependFgAndLogE
  exact liftExpr2_allOpsE_eq (b := .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchKeyTy
    (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
      (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))))) _ simE e2 rfl

private theorem simPrependRootE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (e2 : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootEntryTy)) :
    (simPrependRootE simE e2).allOpsE pqFixOkE = (e2.allOpsE pqFixOkE && simE.allOpsE pqFixOkE) := by
  unfold simPrependRootE
  exact liftExpr2_allOpsE_eq _ simE e2 rfl

private theorem fgCoreArm_roQuery_allOpsE (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (secE : Expr pqAtomicOps Γ (PB 192))
    (hsim : simE.allOpsE pqFixOkE = true) (hsig : sigBE.allOpsE pqFixOkE = true)
    (haux : auxE.allOpsE pqFixOkE = true) (hsec : secE.allOpsE pqFixOkE = true) :
    (fgCoreArm_roQuery F simE sigBE auxE secE).allOpsE pqFixOkE = true := by
  unfold fgCoreArm_roQuery
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, hsim, hsig, haux, hsec, Bool.and_true]; rfl) ?_
  refine allOpsE_bind_of (liftGdh1_allOpsE roParsedPrePosC _ rfl (by as_aux_lemma => kernel_rfl)) ?_
  refine allOpsE_caseOpt_of rfl ?_ ?_
  · refine allOpsE_bind_of (avlSearchB192C_allOpsE _ _ _ rfl rfl) ?_
    refine allOpsE_caseOpt_of rfl ?_ ?_
    · refine allOpsE_bind_of (liftGdh0_allOpsE _ rfl) ?_
      refine allOpsE_bind_of (avlInsertAtPathC_allOpsE _ _ _ _ _ rfl rfl rfl rfl) ?_
      simp only [Comp.allOpsE, Expr.allOpsE, simPrependRawAndLogE_allOpsE, aDrKeyAtomicE_allOpsE, fgAuxMkE,
        auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
        Expr.v0, Expr.v1, Expr.v4, Bool.and_self]
    · simp only [Comp.allOpsE, Expr.allOpsE, simPrependLogE_allOpsE, aDrKeyAtomicE_allOpsE,
        Expr.v0, Expr.v3, Bool.and_self]
  · refine allOpsE_bind_of (avlSearchB192C_allOpsE _ _ _ rfl rfl) ?_
    refine allOpsE_bind_of (liftGdh1_allOpsE (fgSessScanC F.K_on) _ rfl (by as_aux_lemma => kernel_rfl)) ?_
    refine allOpsE_caseOpt_of rfl ?_ ?_
    · refine allOpsE_caseOpt_of rfl ?_ ?_
      · refine allOpsE_bind_of (liftGdh0_allOpsE _ rfl) ?_
        refine allOpsE_bind_of (avlInsertAtPathC_allOpsE _ _ _ _ _ rfl rfl rfl rfl) ?_
        simp only [Comp.allOpsE, Expr.allOpsE, simPrependFgAndLogE_allOpsE, aDrKeyAtomicE_allOpsE, fgAuxMkE,
          auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE,
          Expr.v0, Expr.v1, Expr.v4, Bool.and_self]
      · simp only [Comp.allOpsE, Expr.allOpsE, simPrependLogE_allOpsE, aDrKeyAtomicE_allOpsE,
          Expr.v0, Expr.v5, Bool.and_self]
    · simp only [Comp.allOpsE, Expr.allOpsE, simPrependLogE_allOpsE, aDrKeyAtomicE_allOpsE,
        Expr.v0, Expr.v5, Bool.and_self]

private theorem fgCoreArm_roRootQuery_allOpsE (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (hsim : simE.allOpsE pqFixOkE = true) (hsig : sigBE.allOpsE pqFixOkE = true)
    (haux : auxE.allOpsE pqFixOkE = true) (hinp : inpE.allOpsE pqFixOkE = true) :
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).allOpsE pqFixOkE = true := by
  unfold fgCoreArm_roRootQuery
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, hsim, hsig, haux, hinp]; rfl) ?_
  refine allOpsE_bind_of (liftGdh1_allOpsE _ _ rfl (by as_aux_lemma => kernel_rfl)) ?_
  refine allOpsE_bind_of (avlSearchPair32C_allOpsE _ _ _ rfl rfl) ?_
  refine allOpsE_bind_of (liftGdh1_allOpsE (rootSessScanC F.K_on) _ rfl (by as_aux_lemma => kernel_rfl)) ?_
  refine allOpsE_caseOpt_of rfl ?_ ?_
  · refine allOpsE_caseOpt_of rfl ?_ ?_
    · refine allOpsE_bind_of (liftGdh0_allOpsE sampleRootPair64LegC rfl) ?_
      refine allOpsE_bind_of (avlInsertAtPathC_allOpsE _ _ _ _ _ rfl rfl rfl rfl) ?_
      simp only [Comp.allOpsE, Expr.allOpsE, simPrependRootE_allOpsE, aRootKdfAtomicE_allOpsE, fgAuxMkE,
        auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxRawAvlE,
        Expr.v0, Expr.v1, Expr.v4, Expr.v5, Bool.and_self]
    · simp only [Comp.allOpsE, Expr.allOpsE, aRootKdfAtomicE_allOpsE, Expr.v0, Expr.v4, Bool.and_self]
  · simp only [Comp.allOpsE, Expr.allOpsE, aRootKdfAtomicE_allOpsE, Expr.v0, Expr.v4, Bool.and_self]

private theorem fgSend2ShadowC_legFix (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (fgSend2ShadowC S F opk).allOpsE legFixOkE = true := by
  cases opk <;> (as_aux_lemma => kernel_rfl)

private theorem fgRecvShadowB_legFix (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (fgRecvShadowB S F opk).allOpsE legFixOkE = true := by
  cases opk <;> (as_aux_lemma => kernel_rfl)

private theorem dispatchAuthQ_allOpsE {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy)
    (a1 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 : Comp pqAtomicOps I (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy :: Γ) out)
    (a6 : Comp pqAtomicOps I (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy :: Γ) out)
    (a7 : Comp pqAtomicOps I (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps I (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out)
    (hq : qE.allOpsE pqFixOkE = true)
    (h1 : a1.allOpsE pqFixOkE = true) (h2 : a2.allOpsE pqFixOkE = true)
    (h3 : a3.allOpsE pqFixOkE = true) (h4 : a4.allOpsE pqFixOkE = true)
    (h5 : a5.allOpsE pqFixOkE = true) (h6 : a6.allOpsE pqFixOkE = true)
    (h7 : a7.allOpsE pqFixOkE = true) (h8 : a8.allOpsE pqFixOkE = true)
    (h9 : a9.allOpsE pqFixOkE = true) (h10 : a10.allOpsE pqFixOkE = true)
    (h11 : a11.allOpsE pqFixOkE = true) (h12 : a12.allOpsE pqFixOkE = true) :
    (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).allOpsE pqFixOkE = true := by
  simp only [dispatchAuthQ, Comp.allOpsE, Expr.allOpsE, Expr.v0, compRename_allOpsE_pqFixOkE,
    hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.and_self]

private theorem auxSessSliceE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) :
    (auxSessSliceE auxE).allOpsE pqFixOkE = auxE.allOpsE pqFixOkE := by
  simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
    Expr.allOpsE, Expr.v0, Bool.and_self, Bool.and_true]

private theorem auxPutSessSliceE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (sauxE : Expr pqAtomicOps Γ (embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sessAuxLegTy)) :
    (auxPutSessSliceE auxE sauxE).allOpsE pqFixOkE = (auxE.allOpsE pqFixOkE && sauxE.allOpsE pqFixOkE) := by
  simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
    Expr.allOpsE, Expr.v0, Bool.and_self, Bool.and_true]

private theorem fgCoreArm_send_allOpsE (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_send S F opk).allOpsE pqFixOkE = true := by
  unfold a1gArm_send fgCoreArm_send
  refine a1gWrapCoreArm_allOpsE F _ _ rfl (allOpsE_bind_of rfl (allOpsE_bind_of
    (liftGdh1_allOpsE (fgSend2ShadowC S F opk) _ ?_ (fgSend2ShadowC_legFix S F opk)) ?_))
  · simp only [Expr.allOpsE, exprRename_allOpsE_pqFixOkE, auxSessSliceE_allOpsE, Expr.v0, Expr.v1, Bool.and_self]
  · simp only [Comp.allOpsE, Expr.allOpsE, auxPutSessSliceE_allOpsE, Expr.v0, Expr.v1, Bool.and_self]

private theorem fgCoreArm_recv_allOpsE (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_recv S F opk).allOpsE pqFixOkE = true := by
  unfold a1gArm_recv fgCoreArm_recv
  refine a1gWrapCoreArm_allOpsE F _ _ rfl (allOpsE_bind_of rfl (allOpsE_bind_of
    (liftGdh1_allOpsE (fgRecvShadowB S F opk) _ ?_ (fgRecvShadowB_legFix S F opk)) ?_))
  · simp only [Expr.allOpsE, exprRename_allOpsE_pqFixOkE, auxSessSliceE_allOpsE, Expr.v0, Expr.v1, Bool.and_self]
  · simp only [Comp.allOpsE, Expr.allOpsE, auxPutSessSliceE_allOpsE, Expr.v0, Expr.v1, Bool.and_self]

variable (S : Setup) (b : QueryBudget)

private theorem a1g_init : (a1g2KindInit S b).allOpsE pqFixOkE = true := by
  refine allOpsE_bind_of (PqFixLift.mapComp_allOpsE queryFixOk_tlAuthSigDdh _ ?_) rfl
  simp only [a1g2InitDsl, fgInit2Dsl, sampleRole2C, sampleSpkPair2C, bernoulliRatioC, bindV]
  repeat' split
  all_goals rfl

private theorem a1g_handle : (a1g2KindHandle S b).allOpsE pqFixOkE = true := by
  unfold a1g2KindHandle
  dsimp only []
  generalize AuthKindFuels.ofBudget S b = F
  refine dispatchAuthQ_allOpsE _ _ _ _ _ _ _ _ _ _ _ _ _ rfl ?_ ?_ ?_ ?_
    (fgCoreArm_send_allOpsE S F true) (fgCoreArm_send_allOpsE S F false)
    (fgCoreArm_recv_allOpsE S F true) (fgCoreArm_recv_allOpsE S F false)
    ?_ ?_ ?_ ?_
  · unfold a1gArm_initPrin fgCoreArm_initPrin
    exact a1gWrapCoreArm_allOpsE F _ _ rfl (allOpsE_bind_of rfl
      (allOpsE_bind_of (liftGdh1_allOpsE (a1gInitPrin2LegC F) _
        (by simp only [Expr.allOpsE, exprRename_allOpsE_pqFixOkE, Expr.v0, Expr.v1, Bool.and_self])
        (by as_aux_lemma => kernel_rfl)) rfl))
  · unfold a1gArm_corrupt fgCoreArm_corrupt
    exact a1gWrapCoreArm_allOpsE F _ _ rfl (allOpsE_bind_of rfl
      (allOpsE_bind_of (liftGdh1_allOpsE (fgCorruptLegC F) _
        (by simp only [Expr.allOpsE, exprRename_allOpsE_pqFixOkE, Expr.v0, Expr.v1, Bool.and_self])
        (by as_aux_lemma => kernel_rfl)) rfl))
  · unfold a1gArm_genSPK fgCoreArm_genSPK
    exact a1gWrapCoreArm_allOpsE F _ _ rfl (allOpsE_bind_of rfl
      (allOpsE_bind_of (liftCs1_allOpsE (a1gGenSpk2LegC F) _
        (by simp only [Expr.allOpsE, exprRename_allOpsE_pqFixOkE, Expr.v0, Expr.v1, Bool.and_self])
        (by as_aux_lemma => kernel_rfl)) rfl))
  · unfold a1gArm_genOPK fgCoreArm_genOPK
    exact a1gWrapCoreArm_allOpsE F _ _ rfl (allOpsE_bind_of rfl
      (allOpsE_bind_of (liftGdh1_allOpsE (fgGenOpkLegC F) _
        (by simp only [Expr.allOpsE, exprRename_allOpsE_pqFixOkE, Expr.v0, Expr.v1, Bool.and_self])
        (by as_aux_lemma => kernel_rfl)) rfl))
  · unfold a1gArm_roQuery
    exact a1gWrapCoreArm_allOpsE F _ _ rfl (fgCoreArm_roQuery_allOpsE F _ _ _ _ rfl rfl rfl rfl)
  · unfold a1gArm_roRootQuery
    exact a1gWrapCoreArm_allOpsE F _ _ rfl (fgCoreArm_roRootQuery_allOpsE F _ _ _ _ rfl rfl rfl rfl)
  · unfold a1gArm_revealDh fgCoreArm_revealDh
    exact a1gWrapCoreArm_allOpsE F _ _ rfl rfl
  · unfold a1gArm_registerKey fgCoreArm_registerKey
    exact a1gWrapCoreArm_allOpsE F _ _ rfl (allOpsE_bind_of rfl
      (allOpsE_bind_of (liftGdh1_allOpsE fgRegisterLegC _
        (by simp only [Expr.allOpsE, exprRename_allOpsE_pqFixOkE, Expr.v0, Expr.v1, Bool.and_self])
        (by as_aux_lemma => kernel_rfl)) rfl))

private theorem a1g_finish : (a1g2KindFinish S b).allOpsE pqFixOkE = true := by
  unfold a1g2KindFinish
  exact liftGdh1_allOpsE (fgExtract2K S _) _ rfl (by as_aux_lemma => kernel_rfl)

theorem a1g2KindProg_fix : (a1g2KindProg S b).allOpsE pqFixOkE = true := by
  simp only [_root_.ReductionDsl.CostedReduction.allOpsE, Bool.and_eq_true]
  exact ⟨a1g_init S b, a1g_handle S b, a1g_finish S b⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG
