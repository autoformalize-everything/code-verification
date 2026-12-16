/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer

/-! # Single-Pass `kiOkC` Checker & Soundness (`KiV2ShcrOkDef`) -/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndCoreFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShp BShpOK EnvBShp
  LoopCapTag compLoopCaps exprLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigQArgInv EnvLN EnvLev
  EnvLevShp NatLN TyLev ValLev auSigBaseOk baseLevConst compDelta compLNOk
  compLN_fitsW_sound envLevCapOk evalCompLev evalCompLev_capOk evalCompLev_sound evalExprLev
  exprDelta exprLNOk isNatLit? sumCapsComp sumCapsExpr tyLevCapOk valLev_natLN_valFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim LeafOK
  gsupp_foldML_mono gsupp_iterM_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (KiAns0 KiC KiCtx KiE
  KiShcrSt KiTy L_ki isKiCapTag kiAuthF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (eraseLoopsC eraseLoopsE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  kiShcrNBase kiShcrNTop)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auPTagCapG
  nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge)
open MainSecurity (Fits)
open ReductionDsl (Comp Env Expr PTag Ty pqAtomicOps pqAtomicSig pqPrimIface)
open SignalPqxdh (QueryBudget Setup)
open SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface)
open SignalPqxdh.Security.ReductionDsl.KeyInd (SCS)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr PTag Ty pqAtomicOps pqAtomicSig pqPrimIface)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (SCS)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndCoreFuels)
open SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)

abbrev LNLe := AuthSigValLev.NatLN
theorem lnLe_mono {N N' : ℕ} (h : N ≤ N') (t : KiTy) {x : t.denote} (hx : LNLe N t x) :
    LNLe N' t x := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono h t hx

abbrev KiAns {w : ℕ} (hw0 : 0 < w) : AnsPred (kiPrJ w hw0) :=
  pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap

abbrev KiLeg (P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig) :=
  Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [KiShcrSt, P] SCS

abbrev CRes (w N : ℕ) {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) (ρ : Env Γ) : Prop :=
  compQFit KiAns0 (AuthPTagArgLen (1000000 + 2 * L_ki)) (pqPrimToAuthC c) ρ ∧
  compFitsW w sEnc KiAns0 (pqPrimToAuthC c) ρ ∧
  ∀ v ∈ gsupp pqAuthPrimIface KiAns0 (wireEval (pqPrimToAuthC c) ρ), NatLN N t v ∧ ValFitsW w sEnc t v

abbrev SigC := Comp pqAtomicOps pqAuthSigAndDdhIface

@[expose] def pqPrimToSigDdhC : ∀ {Γ : KiCtx} {t : KiTy}, KiC Γ t → SigC Γ t
  | _, _, .ret e => .ret e
  | _, _, .sample s e => ReductionDsl.Comp.sample (I := pqAuthSigAndDdhIface) s e
  | _, _, .query pt e => ReductionDsl.Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inl pt)) e
  | _, _, .bind c k => .bind (pqPrimToSigDdhC c) (pqPrimToSigDdhC k)
  | _, _, .ite b c d => .ite b (pqPrimToSigDdhC c) (pqPrimToSigDdhC d)
  | _, _, .caseOpt e n s => .caseOpt e (pqPrimToSigDdhC n) (pqPrimToSigDdhC s)
  | _, _, .caseSum e l r => .caseSum e (pqPrimToSigDdhC l) (pqPrimToSigDdhC r)
  | _, _, .iter K e b => .iter K e (pqPrimToSigDdhC b)
  | _, _, .findM K l p => .findM K l (pqPrimToSigDdhC p)
  | _, _, .anyM K l p => .anyM K l (pqPrimToSigDdhC p)
  | _, _, .mapM K l f => .mapM K l (pqPrimToSigDdhC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (pqPrimToSigDdhC p) mk
  | _, _, .foldM K l z f => .foldM K l z (pqPrimToSigDdhC f)

private def kiCapG : pqAuthSigAndDdhIface.Tag → ℕ
  | .inl (.inl .isCanonical) | .inl (.inl (.sigVerify _)) => 8
  | .inl (.inl _) => keyIndAnsCap
  | _ => 0

private abbrev AnsSig : AnsPred pqAuthSigAndDdhIface := nativeAnsAG pqAuthSigDdhAnsBridge kiCapG

private theorem ansSig_iff_ans0 (pt : PTag) (x : (pqPrimIface.dom pt).denote)
    (y : (pqPrimIface.cod pt).denote) : AnsSig (.inl (.inl pt)) x y ↔ KiAns0 (.inl pt) x y := by
  cases pt with
  | isCanonical | sigVerify _ =>
      change (layEnc sEnc (.bool : Lay (S := pqAtomicSig) .bool) y).length ≤ 8 ↔
        (layEnc sEnc (.bool : Lay (S := pqAtomicSig) .bool) y).length ≤ keyIndAnsCap
      simp [layEnc, keyIndAnsCap]
  | _ => exact Iff.rfl

private theorem kiCapG_le_auth (g : pqAuthSigAndDdhIface.Tag) :
    kiCapG g ≤ auAuthSigDdhCapG authAnsCap g := by
  rcases g with (pt | _) | (_ | ⟨⟩)
  · cases pt <;> (
      dsimp only [kiCapG, auAuthSigDdhCapG, auPTagCapG, keyIndAnsCap, authAnsCap]
      decide)
  all_goals exact Nat.zero_le _

private theorem compSim_pqPrimToSigDdhC
    {L : ∀ {Γ t}, SigC Γ t → Comp pqAtomicOps pqAuthPrimIface Γ t → Prop}
    (hs : ∀ {Γ} s (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.smp.sDom s)),
      L (ReductionDsl.Comp.sample (I := pqAuthSigAndDdhIface) s e) (ReductionDsl.Comp.sample (I := pqAuthPrimIface) s e))
    (hq : ∀ {Γ} pt (e : Expr pqAtomicOps Γ (pqPrimIface.dom pt)),
      L (ReductionDsl.Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inl pt)) e)
        (ReductionDsl.Comp.query (I := pqAuthPrimIface) (.inl pt) e)) :
    ∀ {Γ : KiCtx} {t : KiTy} (c : KiC Γ t), CompSim L (pqPrimToSigDdhC c) (pqPrimToAuthC c)
  | _, _, .ret e => .ret e
  | _, _, .sample s e => .leaf (hs s e)
  | _, _, .query pt e => .leaf (hq pt e)
  | _, _, .bind c k => .bind (compSim_pqPrimToSigDdhC hs hq c) (compSim_pqPrimToSigDdhC hs hq k)
  | _, _, .ite b c d => .ite b (compSim_pqPrimToSigDdhC hs hq c) (compSim_pqPrimToSigDdhC hs hq d)
  | _, _, .caseOpt e n s => .caseOpt e (compSim_pqPrimToSigDdhC hs hq n) (compSim_pqPrimToSigDdhC hs hq s)
  | _, _, .caseSum e l r => .caseSum e (compSim_pqPrimToSigDdhC hs hq l) (compSim_pqPrimToSigDdhC hs hq r)
  | _, _, .iter K e b => .iter K e (compSim_pqPrimToSigDdhC hs hq b)
  | _, _, .findM K l p => .findM K l (compSim_pqPrimToSigDdhC hs hq p)
  | _, _, .anyM K l p => .anyM K l (compSim_pqPrimToSigDdhC hs hq p)
  | _, _, .mapM K l f => .mapM K l (compSim_pqPrimToSigDdhC hs hq f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l mk (compSim_pqPrimToSigDdhC hs hq p)
  | _, _, .foldM K l z f => .foldM K l z (compSim_pqPrimToSigDdhC hs hq f)

private theorem pqPrimToSigDdhC_leafOK (w : ℕ) {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) :
    LeafOK w sEnc AnsSig KiAns0 (pqPrimToSigDdhC c) (pqPrimToAuthC c) :=
  (compSim_pqPrimToSigDdhC
    (fun _ _ => ⟨fun _ _ hy => by simpa only [wireEval, RoBothAvlReach.gsupp_coins_eq] using hy, fun _ => id⟩)
    (fun pt e => ⟨fun ρ y hy => Compile.QueryG.mem_gsupp_query AnsSig (.inl (.inl pt)) (e.eval ρ) y
        ((ansSig_iff_ans0 pt (e.eval ρ) y).mpr (gsupp_query_inr_subset KiAns0 (.inl pt) _ hy)),
      by rintro ρ ⟨h1, h2⟩; exact ⟨h1, fun y hy => h2 y ((ansSig_iff_ans0 pt (e.eval ρ) y).mpr hy)⟩⟩) c).leafOK

private theorem pqPrimToSigDdhC_qfit {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) (ρ : Env Γ) :
    compQFit AnsSig (AuSigQArgInv L_ki false) (pqPrimToSigDdhC c) ρ →
    compQFit KiAns0 (AuthPTagArgLen (1000000 + 2 * L_ki)) (pqPrimToAuthC c) ρ := by
  have hSub {Γ' t'} (cm : KiC Γ' t') (ρ' : Env Γ') := (pqPrimToSigDdhC_leafOK 0 cm).1 ρ'
  induction c with
  | ret _ | sample _ _ => exact fun _ => trivial
  | query _ _ => exact fun hq => hq.1
  | bind c₁ _ i1 i2 => exact fun ⟨h1, h2⟩ => ⟨i1 ρ h1, fun x hx => i2 (.cons x ρ) (h2 x (hSub c₁ ρ hx))⟩
  | ite _ _ _ i1 i2 =>
    intro hq; dsimp only [pqPrimToSigDdhC, pqPrimToAuthC, compQFit] at hq ⊢
    split_ifs at hq ⊢ <;> [exact i1 ρ hq; exact i2 ρ hq]
  | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    intro hq; dsimp only [pqPrimToSigDdhC, pqPrimToAuthC, compQFit] at hq ⊢
    cases he : e.eval ρ <;> simp only [he] at hq ⊢ <;> [exact i1 _ hq; exact i2 _ hq]
  | iter _ e body ih =>
    exact fun hq j hj a ha => ih (.cons a ρ)
      (hq j hj a (gsupp_iterM_mono AnsSig KiAns0 (fun x => hSub body (.cons x ρ)) j (e.eval ρ) ha))
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    exact fun hq x hx => ih (.cons x ρ) (hq x hx)
  | foldM _ l z f ih =>
    exact fun hq j hj x hx a ha => ih (.cons x (.cons a ρ))
      (hq j hj x hx a (gsupp_foldML_mono AnsSig KiAns0
        (fun y acc => hSub f (.cons y (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j) ha))

@[expose] def bShpToLev : ∀ (t : KiTy), BShp t → TyLev t
  | .base s, b => baseLevConst ⟨b.c, 0, 0, 0, b.kq⟩ s
  | .unit, _ | .bool, _ => ()
  | .nat, _ => false
  | .opt t, sh | .list t, sh | .tbl t, sh => bShpToLev t sh
  | .prod t u, sh | .sum t u, sh => (bShpToLev t sh.1, bShpToLev u sh.2)

@[expose] def envShpToLev : ∀ {Γ : KiCtx}, EnvBShp Γ → EnvLevShp Γ
  | [], .nil => .nil
  | t :: _, .cons s sh => .cons (bShpToLev t s) (envShpToLev sh)

@[expose] def noFinTy : KiTy → Bool
  | .base s => auSigBaseOk s
  | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => noFinTy t
  | .prod t u | .sum t u => noFinTy t && noFinTy u

theorem valLev_of_bShp :
    ∀ (t : KiTy) (sh : BShp t) (v : t.denote),
      noFinTy t = true → BShpOK L_ki t sh v → ValLev 0 0 0 L_ki t (bShpToLev t sh) v
  | .base s, _, _, hf, hb => by
      cases s with
      | pbytes _ | bytes _ =>
        dsimp only [BShpOK, AuthMkSimDynXEval.baseOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval, ValLev, bShpToLev, baseLevConst, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.BLen.eval] at hb ⊢
        omega
      | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 => trivial
      | _ => cases hf
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .nat, _, _, _, _ => fun h => Bool.noConfusion h
  | .opt t, sh, some x, hf, hb => valLev_of_bShp t sh x hf (hb x rfl)
  | .prod t u, sh, (a, b), hf, hb =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hf
      ⟨valLev_of_bShp t sh.1 a h1 hb.1, valLev_of_bShp u sh.2 b h2 hb.2⟩
  | .sum t _, sh, .inl a, hf, hb => valLev_of_bShp t sh.1 a (Bool.and_eq_true_iff.1 hf).1 (hb.1 a rfl)
  | .sum _ u, sh, .inr b, hf, hb => valLev_of_bShp u sh.2 b (Bool.and_eq_true_iff.1 hf).2 (hb.2 b rfl)
  | .list t, sh, _, hf, hb => fun x hx => valLev_of_bShp t sh x hf (hb x hx)
  | .tbl t, sh, f, hf, hb => fun i => valLev_of_bShp t sh (f i) hf (hb i)

private theorem evalExprLev_erase {Γ : KiCtx} {t : KiTy} (sh : EnvLevShp Γ) (e : KiE Γ t) :
    evalExprLev sh (eraseLoopsE e) = evalExprLev sh e := by
  induction e <;> simp [eraseLoopsE, evalExprLev, *]

private theorem evalCompLev_erase (spqrSendCap : ℕ) (tight : Bool) {Γ : KiCtx} {t : KiTy}
    (sh : EnvLevShp Γ) (c : SigC Γ t) :
    evalCompLev spqrSendCap tight sh (eraseLoopsC c) = evalCompLev spqrSendCap tight sh c := by
  induction c <;> simp [eraseLoopsC, evalCompLev, evalExprLev_erase, *]

private theorem isNatLit?_erase {Γ : KiCtx} {t : KiTy} (e : KiE Γ t) :
    isNatLit? (eraseLoopsE e) = isNatLit? e := by cases e <;> rfl

private theorem exprLNOk_erase {Γ : KiCtx} {t : KiTy} (e : KiE Γ t) :
    exprLNOk (eraseLoopsE e) = exprLNOk e := by
  induction e <;> simp [eraseLoopsE, exprLNOk, isNatLit?_erase, *]

private theorem compLNOk_erase {Γ : KiCtx} {t : KiTy} (c : SigC Γ t) :
    compLNOk (eraseLoopsC c) = compLNOk c := by
  induction c <;> simp [eraseLoopsC, compLNOk, exprLNOk_erase, *]

private theorem exprLoopCaps_len_erase {Γ : KiCtx} {t : KiTy} (e : KiE Γ t) :
    (exprLoopCaps (eraseLoopsE e)).length = (exprLoopCaps e).length := by
  induction e <;> simp [eraseLoopsE, exprLoopCaps, *]

@[expose] def exprOkE : ∀ {Γ : KiCtx} {t : KiTy}, KiE Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .appendL _ _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .len a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .op _ a | _, _, .tconst a => exprOkE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => exprOkE a && exprOkE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprOkE a && exprOkE b && exprOkE c
  | _, _, .foldrB _ l z f => exprOkE l && exprOkE z && exprOkE f && (exprDelta f == 0)

@[expose] def chkE {Γ : KiCtx} {t : KiTy} (cs : List LoopCapTag) (e : KiE Γ t) : Option (ℕ × List LoopCapTag) :=
  let n := (exprLoopCaps e).length
  if exprOkE e && decide (n ≤ cs.length) then some (exprDelta e, cs.drop n) else none

@[expose] def compMetaOk : ∀ {Γ : KiCtx} {t : KiTy}, List LoopCapTag → KiC Γ t → Option (ℕ × List LoopCapTag)
  | _, _, cs, .ret e | _, _, cs, .sample _ e | _, _, cs, .query _ e => chkE cs e
  | _, _, cs, .bind c k => (compMetaOk cs c).bind fun a => (compMetaOk a.2 k).map fun b => (a.1 + b.1, b.2)
  | _, _, cs, .ite e c d | _, _, cs, .caseOpt e c d | _, _, cs, .caseSum e c d =>
      (chkE cs e).bind fun a => (compMetaOk a.2 c).bind fun b => (compMetaOk b.2 d).map fun r => (a.1 + b.1 + r.1, r.2)
  | _, _, cs, .iter _ e b => match cs with
      | .hCap :: cs' => (chkE cs' e).bind fun a => (compMetaOk a.2 b).map fun r => (a.1 + 330 * r.1, r.2)
      | _ => none
  | _, _, cs, .findM _ l p | _, _, cs, .anyM _ l p | _, _, cs, .mapM _ l p => match cs with
      | _ :: cs' => (chkE cs' l).bind fun a => (compMetaOk a.2 p).map fun r => (a.1 + r.1, r.2)
      | [] => none
  | _, _, cs, .consumeFirstM _ l p mk => match cs with
      | _ :: cs' => (chkE cs' l).bind fun a => (compMetaOk a.2 p).bind fun b => (chkE b.2 mk).map fun r => (a.1 + b.1 + r.1, r.2)
      | [] => none
  | _, _, cs, .foldM _ l z f => match cs with
      | .hCap :: cs' => (chkE cs' l).bind fun a => (chkE a.2 z).bind fun b => (compMetaOk b.2 f).map fun r => (a.1 + b.1 + 330 * r.1, r.2)
      | _ => none

private theorem exprOkE_sound {Γ : KiCtx} {t : KiTy} (e : KiE Γ t) (h : exprOkE (eraseLoopsE e) = true) :
    exprDelta e = exprDelta (eraseLoopsE e) ∧ sumCapsExpr e = sumCapsExpr (eraseLoopsE e) + (exprLoopCaps e).sum := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl⟩
  | appendL _ _ _ => cases h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | len _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | tconst _ ih =>
    obtain ⟨h1, h2⟩ := ih h
    simp only [eraseLoopsE, exprDelta, sumCapsExpr, exprLoopCaps]
    exact ⟨h1, by omega⟩
  | add a b iha ihb =>
    simp only [eraseLoopsE, exprOkE, Bool.and_eq_true] at h
    have := iha h.1; have := ihb h.2
    simp only [eraseLoopsE, exprDelta, sumCapsExpr, exprLoopCaps, isNatLit?_erase, List.sum_append]
    exact ⟨by cases isNatLit? b <;> cases isNatLit? a <;> dsimp only <;> omega, by omega⟩
  | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | cons _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2
  | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 =>
    simp only [eraseLoopsE, exprOkE, Bool.and_eq_true] at h
    have := i1 h.1; have := i2 h.2
    simp only [eraseLoopsE, exprDelta, sumCapsExpr, exprLoopCaps, List.sum_cons, List.sum_append]
    omega
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
    simp only [eraseLoopsE, exprOkE, Bool.and_eq_true] at h
    have := i1 h.1.1; have := i2 h.1.2; have := i3 h.2
    simp only [eraseLoopsE, exprDelta, sumCapsExpr, exprLoopCaps, List.sum_append]
    omega
  | foldrB _ _ _ _ i1 i2 i3 =>
    simp only [eraseLoopsE, exprOkE, Bool.and_eq_true, beq_iff_eq] at h
    have := i1 h.1.1.1; have := i2 h.1.1.2; obtain ⟨c1, _⟩ := i3 h.1.2
    simp only [eraseLoopsE, exprDelta, sumCapsExpr, exprLoopCaps, List.sum_cons, List.sum_append, c1, h.2, Nat.mul_zero]
    omega

private theorem capsOK_drop {F : AuthKindFuels} {M : ℕ} :
    ∀ {xs ks : List ℕ} {cs : List LoopCapTag},
      CapsOK F M (xs ++ ks) cs → xs.length ≤ cs.length ∧ CapsOK F M ks (cs.drop xs.length)
  | [], _, _, h => ⟨Nat.zero_le _, h⟩
  | _ :: _, _, [], h => nomatch h
  | _ :: _, _, _ :: _, h => let ⟨h1, h2⟩ := capsOK_drop h.2; ⟨Nat.succ_le_succ h1, h2⟩

private theorem capsOK_sum_le {S : Setup} {b : QueryBudget} {w n : ℕ} (h : KiShcrWidthHyps S b w n) :
    ∀ {xs : List ℕ} {cs : List LoopCapTag},
      cs.all isKiCapTag = true → CapsOK (kiAuthF S b) 0 xs cs → xs.sum ≤ cs.length * (b.q_total + 330)
  | [], _, _, _ => Nat.zero_le _
  | _ :: _, [], _, hok => nomatch hok
  | x :: xs, t :: cs, hall, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hx : x ≤ b.q_total + 330 := by
      cases t with
      | kOn => exact hok.1.trans ((Nat.min_le_right _ _).trans (Nat.le_add_right _ _))
      | hCap => have h0 : x ≤ avlHeightCap (keyIndCoreFuels S b).roCap := hok.1
                unfold avlHeightCap at h0; have := h.bits_roCap_le_165; omega
      | _ => cases hall.1
    have htl := capsOK_sum_le h hall.2 hok.2
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]; omega

private theorem chkE_sound {F : AuthKindFuels} {M : ℕ} {Γ : KiCtx} {t : KiTy} (e : KiE Γ t)
    {cs rest : List LoopCapTag} {d : ℕ} {ks : List ℕ}
    (hm : chkE cs (eraseLoopsE e) = some (d, rest)) (hok : CapsOK F M (exprLoopCaps e ++ ks) cs) :
    CapsOK F M ks rest ∧ exprDelta e = d ∧ sumCapsExpr e = sumCapsExpr (eraseLoopsE e) + (exprLoopCaps e).sum := by
  dsimp only [chkE] at hm; split at hm
  · rename_i he; cases hm; simp only [Bool.and_eq_true] at he
    obtain ⟨d1, s1⟩ := exprOkE_sound e he.1; rw [exprLoopCaps_len_erase]; exact ⟨(capsOK_drop hok).2, d1, s1⟩
  · cases hm

local macro "unpMeta" hm:ident hok:ident : tactic =>
  `(tactic| (
    simp only [eraseLoopsC, compMetaOk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at $hm:ident
    simp only [compLoopCaps, List.cons_append, List.append_assoc] at $hok:ident))

local macro "closeMeta" r:term : tactic =>
  `(tactic| (
    simp only [pqPrimToSigDdhC, eraseLoopsC, compDelta, sumCapsComp, compLoopCaps, List.sum_cons, List.sum_append]
    exact ⟨$r, by omega, by omega⟩))

private theorem compMetaOk_sound {S : Setup} {b : QueryBudget} {w n : ℕ} (h : KiShcrWidthHyps S b w n)
    {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) {cs rest : List LoopCapTag} {d : ℕ} {ks : List ℕ}
    (hm : compMetaOk cs (eraseLoopsC c) = some (d, rest)) (hok : CapsOK (kiAuthF S b) 0 (compLoopCaps c ++ ks) cs) :
    CapsOK (kiAuthF S b) 0 ks rest ∧ compDelta (pqPrimToSigDdhC c) ≤ d ∧
      sumCapsComp (pqPrimToSigDdhC c) = sumCapsComp (pqPrimToSigDdhC (eraseLoopsC c)) + (compLoopCaps c).sum := by
  have hCap330 : ∀ {K : ℕ} {xs : List ℕ} {cs' : List LoopCapTag},
      CapsOK (kiAuthF S b) 0 (K :: xs) (.hCap :: cs') → K ≤ 330 := fun hok => by
    have h0 : _ ≤ avlHeightCap (keyIndCoreFuels S b).roCap := hok.1
    unfold avlHeightCap at h0; have := h.bits_roCap_le_165; omega
  induction c generalizing cs rest d ks with
  | ret e | sample _ e | query _ e =>
    obtain ⟨c1, d1, s1⟩ := chkE_sound e hm hok; closeMeta c1
  | bind _ _ i1 i2 =>
    unpMeta hm hok; obtain ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, rfl, rfl⟩ := hm
    obtain ⟨a1, _, _⟩ := i1 h1 hok; obtain ⟨b1, _, _⟩ := i2 h2 a1; closeMeta b1
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    unpMeta hm hok; obtain ⟨⟨_, _⟩, he, ⟨_, _⟩, h1, ⟨_, _⟩, h2, rfl, rfl⟩ := hm
    obtain ⟨d1, _, _⟩ := chkE_sound _ he hok; obtain ⟨a1, _, _⟩ := i1 h1 d1; obtain ⟨b1, _, _⟩ := i2 h2 a1; closeMeta b1
  | iter _ _ _ ih =>
    rcases cs with _ | ⟨c0, cs'⟩
    · cases hm
    cases c0 <;> try cases hm
    unpMeta hm hok; obtain ⟨⟨_, _⟩, he, ⟨_, _⟩, hb, rfl, rfl⟩ := hm
    obtain ⟨d1, _, _⟩ := chkE_sound _ he hok.2; obtain ⟨b1, b2, _⟩ := ih hb d1
    have := Nat.mul_le_mul (hCap330 hok) b2; closeMeta b1
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    rcases cs with _ | ⟨_, cs'⟩; · cases hm
    unpMeta hm hok; obtain ⟨⟨_, _⟩, he, ⟨_, _⟩, hb, rfl, rfl⟩ := hm
    obtain ⟨d1, _, _⟩ := chkE_sound _ he hok.2; obtain ⟨b1, _, _⟩ := ih hb d1; closeMeta b1
  | consumeFirstM _ _ _ _ ih =>
    rcases cs with _ | ⟨_, cs'⟩; · cases hm
    unpMeta hm hok; obtain ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, rfl, rfl⟩ := hm
    obtain ⟨d1, _, _⟩ := chkE_sound _ h1 hok.2; obtain ⟨p1, _, _⟩ := ih h2 d1; obtain ⟨c1, _, _⟩ := chkE_sound _ h3 p1
    closeMeta c1
  | foldM _ _ _ _ ih =>
    rcases cs with _ | ⟨c0, cs'⟩
    · cases hm
    cases c0 <;> try cases hm
    unpMeta hm hok; obtain ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, ⟨_, _⟩, h3, rfl, rfl⟩ := hm
    obtain ⟨d1, _, _⟩ := chkE_sound _ h1 hok.2; obtain ⟨d2, _, _⟩ := chkE_sound _ h2 d1; obtain ⟨c1, f2, _⟩ := ih h3 d2
    have := Nat.mul_le_mul (hCap330 hok) f2; closeMeta c1

@[expose] def kiOkLev {Γ : KiCtx} {t : KiTy} (sh : EnvBShp Γ) (c : KiC Γ t) : Bool :=
  (evalCompLev 0 false (envShpToLev sh) (pqPrimToSigDdhC (eraseLoopsC c))).isSome &&
    envLevCapOk (envShpToLev sh)

@[expose] def kiOkMeta {Γ : KiCtx} {t : KiTy} (cs : List LoopCapTag) (c : KiC Γ t) : Bool :=
  let c0 := eraseLoopsC c
  let s0 := pqPrimToSigDdhC c0
  cs.all isKiCapTag && decide (cs.length ≤ 27) && compLNOk s0 &&
    decide (sumCapsComp s0 ≤ 1000000) &&
    match compMetaOk cs c0 with | some (d, []) => decide (d ≤ 40000) | _ => false

@[expose] def kiOkC {Γ : KiCtx} {t : KiTy} (cs : List LoopCapTag) (sh : EnvBShp Γ) (c : KiC Γ t) : Bool :=
  kiOkLev sh c && kiOkMeta cs c

private theorem pqPrimToSigDdhC_erase {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) :
    pqPrimToSigDdhC (eraseLoopsC c) = eraseLoopsC (pqPrimToSigDdhC c) := by
  induction c <;> simp [pqPrimToSigDdhC, eraseLoopsC, *]

theorem vf_of_lev {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hN : N ≤ kiShcrNTop S b) {t : KiTy} {sh : TyLev t} {x : t.denote}
    (hcap : tyLevCapOk t sh = true) (hL : ValLev 0 0 0 L_ki t sh x) (hLN : NatLN N t x) :
    ValFitsW w sEnc t x :=
  valLev_natLN_valFitsW (L := L_ki) h.fits_valLev_consts.1
    (lt_of_le_of_lt (by omega) h.fits_kiShcrNTop) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    le_rfl hcap hL hLN

theorem fits_of_kiOkC {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) {Γ : KiCtx} {t : KiTy} (sh : EnvBShp Γ)
    (cs : List LoopCapTag) (c c₀ : KiC Γ t) (ρ : Env Γ)
    (he : eraseLoopsC c = eraseLoopsC c₀) (hok : kiOkC cs sh c₀ = true)
    (hCaps : CapsOK (kiAuthF S b) 0 (compLoopCaps c) cs)
    (hLev : EnvLev 0 0 0 L_ki (envShpToLev sh) ρ)
    (hLN : EnvLN N ρ) (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b) :
    CRes w (N + 40000) c ρ := by
  simp only [kiOkC, kiOkLev, kiOkMeta, ← he, Bool.and_eq_true, Option.isSome_iff_exists,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨_, hEv⟩, hcap⟩, ⟨⟨⟨hAll, hLen⟩, hLN0⟩, hSum0⟩, hM⟩ := hok
  rw [pqPrimToSigDdhC_erase, evalCompLev_erase] at hEv
  rw [pqPrimToSigDdhC_erase, compLNOk_erase] at hLN0
  cases hm : compMetaOk cs (eraseLoopsC c) with
  | none => simp [hm] at hM
  | some r =>
    rcases r with ⟨d, _ | _⟩
    · simp only [hm, decide_eq_true_eq] at hM
      obtain ⟨_, hD, hSum⟩ := compMetaOk_sound h c hm (ks := []) (by simpa using hCaps)
      have hCap27 : (compLoopCaps c).sum ≤ 27 * (b.q_total + 330) :=
        (capsOK_sum_le h hAll hCaps).trans (Nat.mul_le_mul_right _ hLen)
      have hBase : 9000000000 + 10 * L_ki + (1000000 + 27 * (b.q_total + 330)) ≤ kiShcrNBase S b :=
        ((by clear * -; unfold L_ki; omega : _ ≤ 30 * b.q_total + 17179869184).trans
          (Nat.add_le_add_left (by decide : 17179869184 ≤ 2 ^ 34) _)).trans (le_max_right _ _)
      have hB : 9000000000 + 10 * L_ki + sumCapsComp (pqPrimToSigDdhC c) ≤ N :=
        (Nat.add_le_add_left (hSum.le.trans (Nat.add_le_add hSum0 hCap27)) _).trans (hBase.trans hN0)
      have hD40 : N + compDelta (pqPrimToSigDdhC c) ≤ N + 40000 := Nat.add_le_add_left (hD.trans hM) N
      have hNF : Fits w (N + compDelta (pqPrimToSigDdhC c) + 1) :=
        lt_of_le_of_lt (Nat.succ_le_succ (hD40.trans hNT)) h.fits_kiShcrNTop
      let s := pqPrimToSigDdhC c
      have hE := evalCompLev_sound (L1 := 0) (L2 := 0) (L3 := 0) (L4 := L_ki) (spqrSendCap := 0)
        (by decide) (Nat.zero_le _) false (fun _ _ => le_rfl) kiCapG_le_auth s (envShpToLev sh) ρ hEv hLev
      have hF := compLN_fitsW_sound (w := w) (L1 := 0) (L2 := 0) (L3 := 0) (L4 := L_ki) (L := L_ki)
        (spqrSendCap := 0) (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl
        (Nat.zero_le _) h.fits_valLev_consts.1 h.fits_valLev_consts.2 false (fun _ _ => le_rfl)
        kiCapG_le_auth s (envShpToLev sh) ρ N hB hNF hcap hLev hLN hEv hLN0
      have hCapSc := evalCompLev_capOk (spqrSendCap := 0) (by decide) false s (envShpToLev sh) hcap hEv
      have hBr := pqPrimToSigDdhC_leafOK w c
      refine ⟨pqPrimToSigDdhC_qfit c ρ hE.2, hBr.2 ρ hF.2, fun v hv =>
        let hln := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono hD40 t (hF.1 v (hBr.1 ρ hv))
        ⟨hln, vf_of_lev h hNT hCapSc (hE.1 v (hBr.1 ρ hv)) hln⟩⟩
    · simp [hm] at hM

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef
