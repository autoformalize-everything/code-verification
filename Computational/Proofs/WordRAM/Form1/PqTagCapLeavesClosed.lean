/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (re-exported for downstream Auth/KeyInd modules)
public import Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps
-- proof-setup: allow-public-import (`a1s2KindProgH`, `a1g2KindProgH` in statements)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
-- proof-setup: allow-public-import (`sigKeyInd1KeyKindAtomicProgH`, `shcrKeyInd1KeyKindAtomicProgH` in statements)
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Syntactic `compNoDhB` proofs for single-stage Auth/KeyInd and `shcrKH` (`PqTagCapLeavesClosed`)

Untrusted, proof-side only. Extends `AuthNoDhSecrets.compNoDhB` across `ckH`, `mkH`, `hmH`,
`a1s2H`, `a1g2H`, and `shcrKH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed

open _root_.ReductionDsl (Ty Var Expr Comp Iface pqAtomicSig pqAtomicOps PB pqKeyIndCodec)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (authCodec pqPrfMkIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp mapKeyIndPrimTag
  tlPrfMk tlPrfHmac tlPrimKeyInd)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (isDhSecretsTy exprNoDhB compNoDhB
  exprNoDhB_rename compNoDhB_rename legacyExprNoDhB legacyCompNoDhB compNoDhB_mapComp
  compNoDhB_bind compNoDhB_caseOpt compNoDhB_caseSum compNoDhB_liftAuthPrim1
  compNoDhB_shadowArmC compNoDhB_shadowBindC compNoDhB_shadowBind2C compNoDhB_dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (syncRoBothC fixedRoCacheE fixedRootRoCacheE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfCk1KeyKindProgH prfCkKindHandleC ckBaseArmC
   prfMsgKeys1KeyKindProgH prfMkKindHandleC mkBaseArmC mkPostRunC
   prfHmac1KeyKindProgH prfHmacKindHandleC hmBaseArmC
   liftPrfMk1 liftPrfHmac1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH a1s2KindHandleH a1g2KindHandleH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (dispatchKeyIndQ runAt2 runAt3 runAt4 runAt5 runAt6 shcrLiftLegArmK shcrRoArmK roShadowQueryC
   shcrRoListAtomicE wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindHandlePreCH shcrKindHandlePostCH
   shcrKindResumeCH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcr1KeyKindHandlePostCH)

/-! ## 1. TagLift & structural helpers -/

private theorem compNoDhB_mapComp_tlPrimKeyInd
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (hc : legacyCompNoDhB c = true) :
    compNoDhB (mapComp tlPrimKeyInd c) = true :=
  compNoDhB_mapComp tlPrimKeyInd (fun s _ => by cases s <;> rfl)
    (fun g _ he => by
      cases g <;> first
        | exact he
        | simp [tlPrimKeyInd, mapKeyIndPrimTag, compNoDhB, exprNoDhB, isDhSecretsTy])
    c hc

private theorem legacyCompNoDhB_liftPrimComp
    {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    legacyCompNoDhB (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (C := C) c) =
      legacyCompNoDhB c := by
  induction c with
  | query _ _ => rfl
  | _ => simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, legacyCompNoDhB, *]

private theorem compNoDhB_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    (hq : exprNoDhB qE = true)
    (h1 : compNoDhB a1 = true) (h2 : compNoDhB a2 = true) (h3 : compNoDhB a3 = true)
    (h4 : compNoDhB a4 = true) (h5 : compNoDhB a5 = true) (h6 : compNoDhB a6 = true)
    (h7 : compNoDhB a7 = true) (h8 : compNoDhB a8 = true) (h9 : compNoDhB a9 = true)
    (h10 : compNoDhB a10 = true) (h11 : compNoDhB a11 = true) (h12 : compNoDhB a12 = true)
    (h13 : compNoDhB a13 = true) (h14 : compNoDhB a14 = true) :
    compNoDhB (I := I) (t := R)
      (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp [dispatchKeyIndQ, compNoDhB, compNoDhB_rename, Expr.v0, exprNoDhB, *]

private theorem compNoDhB_liftPrfMk1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftPrfMk1 c e) = true :=
  compNoDhB_bind he ((compNoDhB_rename (mapComp tlPrfMk c) _).trans
    (compNoDhB_mapComp tlPrfMk (fun s _ => by cases s <;> rfl)
      (fun g _ h => by
        rcases g with t | _
        · cases t <;> exact h
        · exact h) c hc))

private theorem compNoDhB_liftPrfHmac1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftPrfHmac1 c e) = true :=
  compNoDhB_bind he ((compNoDhB_rename (mapComp tlPrfHmac c) _).trans
    (compNoDhB_mapComp tlPrfHmac (fun s _ => by cases s <;> rfl)
      (fun g _ h => by
        rcases g with t | _
        · cases t <;> exact h
        · exact h) c hc))

/-! ## 2. `compNoDhB = true` for `ckH`, `mkH`, `hmH`, `a1s2H`, `a1g2H` -/

theorem ckH_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (prfCk1KeyKindProgH S b).handle = true := by
  simp only [prfCk1KeyKindProgH, prfCkKindHandleC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (with_reducible refine compNoDhB_shadowBind2C rfl rfl ?_ ?_ ?_)
      · exact compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl)
      · as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
    | (with_reducible refine compNoDhB_shadowArmC rfl rfl ?_)
      first
      | (unfold ckBaseArmC; exact compNoDhB_bind
          (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
          (by as_aux_lemma => kernel_rfl))
      | rfl

private theorem mkPostRunC_noDh (S : Setup) (K_on : ℕ)
    {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (bud : Var Δ .nat)
    (core : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy)
    (pre : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreTy)
    (sh : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    legacyCompNoDhB (mkPostRunC S K_on bud core pre sh) = true := by
  unfold mkPostRunC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC
  simp only [legacyCompNoDhB, Bool.and_eq_true]
  refine ⟨⟨rfl, rfl⟩, ⟨⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩,
    rfl, rfl, by as_aux_lemma => kernel_rfl, ?_, rfl⟩⟩
  rw [legacyCompNoDhB_liftPrimComp]
  as_aux_lemma => kernel_rfl

private theorem mkSyncPost_noDh (S : Setup) (cap : ℕ)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} :
    compNoDhB
      ((.bind (syncRoBothC cap
          (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
        Comp pqAtomicOps pqPrfMkIface
          [embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
              _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy),
           embedTy arg,
           .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy)
             Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy,
           (authCodec S).Q]
          (.prod (authCodec S).R
            (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy)
              Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy))) =
      true := by
  as_aux_lemma => kernel_rfl

private theorem legacyCompNoDhB_bind {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ a}
    {k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I (a :: Γ) b}
    (hc : legacyCompNoDhB c = true) (hk : legacyCompNoDhB k = true) :
    legacyCompNoDhB (.bind c k) = true := by
  simp [legacyCompNoDhB, hc, hk]

private theorem legacyCompNoDhB_letC {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a}
    {k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I (a :: Γ) b}
    (he : legacyExprNoDhB e = true) (hk : legacyCompNoDhB k = true) :
    legacyCompNoDhB (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) = true :=
  legacyCompNoDhB_bind he hk

theorem mkH_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (prfMsgKeys1KeyKindProgH S b).handle = true := by
  simp only [prfMsgKeys1KeyKindProgH, prfMkKindHandleC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine compNoDhB_shadowArmC rfl rfl ?_; unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_; unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_; unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_; unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowBindC rfl rfl (compNoDhB_liftPrfMk1 rfl ?_) (mkSyncPost_noDh S _)
    refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl ?_))))
    refine legacyCompNoDhB_bind ?_
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (mkPostRunC_noDh S _ _ _ _ _)))
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowBindC rfl rfl (compNoDhB_liftPrfMk1 rfl ?_) (mkSyncPost_noDh S _)
    refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl ?_))))
    refine legacyCompNoDhB_bind ?_
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (mkPostRunC_noDh S _ _ _ _ _)))
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowBindC rfl rfl (compNoDhB_liftPrfMk1 rfl ?_) (mkSyncPost_noDh S _)
    refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl ?_))))
    refine legacyCompNoDhB_bind ?_
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (mkPostRunC_noDh S _ _ _ _ _)))
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowBindC rfl rfl (compNoDhB_liftPrfMk1 rfl ?_) (mkSyncPost_noDh S _)
    refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl ?_))))
    refine legacyCompNoDhB_bind ?_
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (mkPostRunC_noDh S _ _ _ _ _)))
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · exact compNoDhB_shadowArmC rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_; unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl

theorem hmH_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (prfHmac1KeyKindProgH S b).handle = true := by
  simp only [prfHmac1KeyKindProgH, prfHmacKindHandleC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (with_reducible refine compNoDhB_shadowBindC rfl rfl ?_ ?_)
      · exact compNoDhB_liftPrfHmac1 rfl (by as_aux_lemma => kernel_rfl)
      · as_aux_lemma => kernel_rfl
    | (with_reducible refine compNoDhB_shadowArmC rfl rfl ?_)
      first
      | (unfold hmBaseArmC
         refine compNoDhB_bind (compNoDhB_liftPrfHmac1 rfl ?_) (by as_aux_lemma => kernel_rfl)
         rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl)
      | rfl

theorem a1s2H_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (a1s2KindProgH S b).handle = true := by
  show compNoDhB (a1s2KindHandleH S b) = true
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2H_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (a1g2KindProgH S b).handle = true := by
  show compNoDhB (a1g2KindHandleH S b) = true
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

/-! ## 3. `compNoDhB = true` for `shcrKH` -/

private theorem exprNoDhB_shcrRoListAtomicE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy))
    (hs : exprNoDhB sE = true) :
    exprNoDhB (shcrRoListAtomicE sE) = true := by
  simp only [shcrRoListAtomicE, exprNoDhB, exprNoDhB_rename, hs, Bool.true_and]; rfl

private theorem compNoDhB_roShadowQueryC_prim (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    {roListE : Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.roListAtomicTy}
    {tblE : Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.roAvlTy}
    {secE : Expr pqAtomicOps Γ (PB 192)}
    (h1 : exprNoDhB roListE = true) (h2 : exprNoDhB tblE = true) (h3 : exprNoDhB secE = true) :
    compNoDhB (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) = true :=
  compNoDhB_bind (by simp [compNoDhB, exprNoDhB, isDhSecretsTy, AuthNoDhSecrets.isPB32ListTy, h1, h2, h3])
    (by as_aux_lemma => kernel_rfl)

local macro "runAt_noDh" : tactic => `(tactic|
  simp only [runAt2, runAt3, runAt4, runAt5, runAt6, compNoDhB, exprNoDhB_rename, compNoDhB_rename,
    Bool.and_eq_true])

private theorem compNoDhB_shcrLiftLegArmK (S : Setup) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {payE : Expr pqAtomicOps
      [A, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrKindStTy,
        (pqKeyIndCodec S).Q] (embedTy P)}
    {leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS}
    (hp : exprNoDhB payE = true) (hl : legacyCompNoDhB leg = true) :
    compNoDhB (shcrLiftLegArmK S payE leg) = true := by
  unfold shcrLiftLegArmK; runAt_noDh
  exact ⟨⟨hp, rfl, compNoDhB_mapComp_tlPrimKeyInd leg hl⟩, rfl⟩

private theorem compNoDhB_shcrRoArmK (S : Setup) (capRo : ℕ) :
    compNoDhB (shcrRoArmK S capRo) = true := by
  unfold shcrRoArmK
  refine compNoDhB_bind
    (compNoDhB_roShadowQueryC_prim _ (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
  refine compNoDhB_bind ?_ rfl
  runAt_noDh
  exact ⟨rfl, rfl, rfl, compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl)⟩

private theorem compNoDhB_shcrInitArmPostKH (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    compNoDhB (shcrInitArmPostKH S K_on capRo N_s opk) = true := by
  unfold shcrInitArmPostKH
  refine compNoDhB_bind (by
    runAt_noDh
    exact ⟨rfl, by as_aux_lemma => kernel_rfl,
      compNoDhB_mapComp_tlPrimKeyInd _ (by cases opk <;> as_aux_lemma => kernel_rfl)⟩) ?_
  refine compNoDhB_caseSum rfl rfl ?_
  refine compNoDhB_bind
    (compNoDhB_roShadowQueryC_prim capRo (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
  refine compNoDhB_bind ?_ rfl
  runAt_noDh
  exact ⟨rfl, rfl, rfl, rfl, compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl)⟩

private theorem compNoDhB_shcrInitArmPreKH (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    compNoDhB (shcrInitArmPreKH S K_on capRo N_s opk) = true := by
  unfold shcrInitArmPreKH
  refine compNoDhB_bind (by
    runAt_noDh
    exact ⟨rfl, by as_aux_lemma => kernel_rfl,
      compNoDhB_mapComp_tlPrimKeyInd _ (by cases opk <;> as_aux_lemma => kernel_rfl)⟩) ?_
  refine compNoDhB_caseOpt rfl ?_ rfl
  exact compNoDhB_bind
    ((compNoDhB_rename _ wkTop3).trans (compNoDhB_shcrInitArmPostKH S K_on capRo N_s opk)) rfl

private theorem compNoDhB_shcrAccArmPostKH (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    compNoDhB (shcrAccArmPostKH S K_on capRo N_o opk) = true := by
  unfold shcrAccArmPostKH
  refine compNoDhB_bind (by
    runAt_noDh
    exact ⟨rfl, by as_aux_lemma => kernel_rfl,
      compNoDhB_mapComp_tlPrimKeyInd _ (by cases opk <;> as_aux_lemma => kernel_rfl)⟩) ?_
  refine compNoDhB_caseOpt rfl rfl ?_
  refine compNoDhB_bind
    (compNoDhB_roShadowQueryC_prim capRo (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
  refine compNoDhB_bind ?_ rfl
  runAt_noDh
  exact ⟨rfl, rfl, rfl, rfl, by as_aux_lemma => kernel_rfl,
    compNoDhB_mapComp_tlPrimKeyInd _ (by cases opk <;> as_aux_lemma => kernel_rfl)⟩

theorem shcrKH_noDh_resume (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrKeyInd1KeyKindAtomicProgH S b).resume = true := by
  show compNoDhB (shcr1KeyKindResumeCH S b) = true
  unfold shcr1KeyKindResumeCH shcrKindResumeCH; dsimp only
  refine compNoDhB_bind (by
    runAt_noDh
    exact ⟨rfl, rfl, rfl, compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl)⟩) ?_
  refine compNoDhB_bind
    (compNoDhB_roShadowQueryC_prim _ (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
  refine compNoDhB_bind ?_ rfl
  runAt_noDh
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl)⟩

theorem shcrKH_noDh_handlePost (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true := by
  show compNoDhB (shcr1KeyKindHandlePostCH S b) = true
  unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH; dsimp only [↓reduceIte]
  refine compNoDhB_dispatchKeyIndQ S rfl ?_ ?_ ?_ ?_
    (compNoDhB_shcrInitArmPostKH S _ _ _ true) (compNoDhB_shcrInitArmPostKH S _ _ _ false)
    (compNoDhB_shcrAccArmPostKH S _ _ _ true) (compNoDhB_shcrAccArmPostKH S _ _ _ false)
    ?_ (compNoDhB_shcrRoArmK S _) ?_ ?_ ?_ ?_
  all_goals
    exact compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)

theorem shcrKH_noDh_handlePre (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true := by
  show compNoDhB (shcr1KeyKindHandlePreCH S b) = true
  unfold shcr1KeyKindHandlePreCH shcrKindHandlePreCH; dsimp only [↓reduceIte]
  refine compNoDhB_dispatchKeyIndQ S rfl ?_ ?_ ?_ ?_
    (compNoDhB_shcrInitArmPreKH S _ _ _ true) (compNoDhB_shcrInitArmPreKH S _ _ _ false)
    (compNoDhB_bind (compNoDhB_shcrAccArmPostKH S _ _ _ true) rfl)
    (compNoDhB_bind (compNoDhB_shcrAccArmPostKH S _ _ _ false) rfl)
    ?_ (compNoDhB_bind (compNoDhB_shcrRoArmK S _) rfl) ?_ ?_ ?_ ?_
  all_goals
    exact compNoDhB_bind
      (compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl)) rfl

end Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
