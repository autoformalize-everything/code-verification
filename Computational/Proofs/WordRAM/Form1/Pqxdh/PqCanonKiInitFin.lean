/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFSampR  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBCongrA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NativeAnsFinite  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import

/-! # Query-Free Static `exactX` & Literal-Op Weights (`PqCanonKiInitFin`) -/

public section

set_option autoImplicit false

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (exprWork_le_opCharge opCharge)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.CompXBExactV (exactX_le_compSumR)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_opTableOKSize pqLitK
  pqMFOpB pqMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty pqAtomicOps pqAtomicSig)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin

open OracleSpec

/-! ## 1. Query-Free Computations & `reSampC` Transport -/

section Generic

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def noQB : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    noQB c && noQB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQB b

theorem queriesIn_false_of_noQB :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), noQB cm = true →
      QueriesIn (I := I) (fun _ => False) cm := by
  intro _ _ cm
  induction cm <;> simp_all [noQB, QueriesIn]

theorem exactX_eq_of_noQ (A : AnsPred I) (E : ExtCode O) (EC EC' : ExtCodeC O I)
    (hs : ∀ s x, EC'.sampX s x = EC.sampX s x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesIn (I := I) (fun _ => False) cm →
      ∀ ρ, exactX A E EC cm ρ = exactX A E EC' cm ρ := by
  intro _ _ cm
  induction cm <;> intro h ρ <;> simp_all [exactX, QueriesIn]

theorem exactX_le_compSum_noQ (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) (w : SiteW O I)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      exprExtra E e ρ ≤ w.e e)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ w.s s)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (hq : QueriesIn (I := I) (fun _ => False) cm)
    (ρ : Env Γ) (hS : SitesOK A R cm ρ) : exactX A E EC cm ρ ≤ compSum w cm := by
  rw [exactX_eq_of_noQ A E EC { EC with queryX := fun g _ => w.q g } (fun _ _ => rfl) cm hq ρ]
  exact exactX_le_compSumR A E { EC with queryX := fun g _ => w.q g } w R hec hsc
    (fun _ _ _ _ _ => le_rfl) cm ρ hS

@[simp] theorem noQB_reSampC (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), noQB (reSampC f cm) = noQB cm := by
  intro _ _ cm
  induction cm <;> simp [reSampC, noQB, *]

@[simp] theorem compOpsB_reSampC (f : SampFn I) (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compOpsB p (reSampC f cm) = compOpsB p cm := by
  intro _ _ cm
  induction cm <;> simp [reSampC, compOpsB, *] <;> rfl

theorem compSum_reSampC_eq (f : SampFn I) (w₁ : SiteW O I) (w₂ : SiteW O (reSampI I f))
    (he : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), w₂.e e = w₁.e e)
    (hs : ∀ s, w₂.s s = w₁.s s) (hq : ∀ g, w₂.q g = w₁.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), compSum w₂ (reSampC f cm) = compSum w₁ cm := by
  intro _ _ cm
  induction cm with
  | sample _ _ => exact congrArg₂ (· + ·) (he _) (hs _)
  | query _ _ => exact congrArg₂ (· + ·) (he _) (hq _)
  | bind _ _ ih1 ih2 => simp [reSampC, compSum, ih1, ih2]
  | _ => simp [reSampC, compSum, *]

end Generic

theorem mapQueryComp_eq_self_of_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn (I := I) (fun _ => False) c → mapQueryComp @fQ c = c := by
  intro _ _ c
  induction c <;> simp_all [mapQueryComp, QueriesIn]

theorem mapQueryComp_eq_self_of_noQB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    (hq : noQB c = true) : mapQueryComp @fQ c = c :=
  mapQueryComp_eq_self_of_noQ fQ c (queriesIn_false_of_noQB c hq)

/-! ## 2. Literal-Op Static Weights for `pqEMF` -/

@[expose] def kiLitOpB : AtomicPureOp → Bool
  | .pbytesLit _ v | .bytesLit _ v => decide (v.length ≤ pqLitK)
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => true
  | _ => false

@[expose] def kiLitSz : AtomicPureOp → Nat
  | .pbytesLit n v => pqAtomicOps.ioW (.pbytesLit n v) ()
  | .bytesLit n v => pqAtomicOps.ioW (.bytesLit n v) ()
  | .pu32Lit k => pqAtomicOps.ioW (.pu32Lit k) ()
  | .u8Lit k => pqAtomicOps.ioW (.u8Lit k) ()
  | .u32Lit k => pqAtomicOps.ioW (.u32Lit k) ()
  | .u64Lit k => pqAtomicOps.ioW (.u64Lit k) ()
  | .bv128Lit k => pqAtomicOps.ioW (.bv128Lit k) ()
  | .bv256Lit k => pqAtomicOps.ioW (.bv256Lit k) ()
  | .bv512Lit k => pqAtomicOps.ioW (.bv512Lit k) ()
  | _ => 0

theorem kiLitOpB_pqMFOpB (o : AtomicPureOp) (h : kiLitOpB o = true) : pqMFOpB o = true := by
  cases o <;> simp_all [kiLitOpB, pqMFOpB]

theorem pqSz_le_kiLitSz (w : Nat) (o : AtomicPureOp) (h : kiLitOpB o = true)
    (x : (pqAtomicOps.dom o).denote) : pqSz w o x ≤ kiLitSz o := by
  cases o <;> simp [kiLitOpB] at h <;> exact le_rfl

@[expose] def kiCw (o : AtomicPureOp) : Nat := 1377 * pqAtomicOps.cost o + 1377 * kiLitSz o

@[expose] def kiWAuth : SiteW pqAtomicOps pqAuthSigAndDdhIface :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

@[expose] def kiW (w : Nat) (hw : 0 < w) :
    SiteW pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

theorem kiW_hec (w : Nat) (hw : 64 ≤ w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) (he : ExprOps (fun o => kiLitOpB o = true) e) :
    exprExtra (pqEMF w) e ρ ≤ (kiW w (by omega)).e e := by
  rw [exprExtra_eq_exprWork]
  refine exprWork_le_opCharge e ρ ?_
  refine Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun o x ho => ?_) e ρ
    (exprCalls_of_exprOps e he ρ)
  have h1 := pqEMF_opTableOKSize w hw o (pqMFOpB_covers w hw o (kiLitOpB_pqMFOpB o ho)) x
  have h2 := pqSz_le_kiLitSz w o ho x
  simp only [kiCw]
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
