/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Split Kernel `kiOkC` Certificates — Resume, Finalize, & Legs (`KiV2ShcrOkCertsB`)

Untrusted proof module (`std3` axioms only). Isolates `ok_resume`, `ok_ro`, `ok_fin`, `ok_cd`,
`ok_empAvl`, and `ok_leg1`..`ok_leg4`, `ok_leg9`, `ok_leg11`..`ok_leg14` (plus `capOk`/`noFin`
checks; `ok_tp` is in `KiV2ShcrOkCertsD`) so every module stays `<= 60s` and `< 4.5 GB`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsB

open _root_.ReductionDsl (Comp Expr Ops Sig Ty Var pqAtomicOps pqAtomicSig pqPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (initQTy)
open SignalPqxdh.AtomicLift (compRename embedCtx embedTy embedVar exprRename mapComp mapExpr
  mapKeyIndPrimTag tlPrimKeyInd)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (emptyRoAvlE runAt2 runAt3 runAt6 shcrActiveGenSpkLeg shcrCorruptLeg shcrGenOpkLeg
    shcrInitPrin1KeyLeg shcrKindChDoneC shcrKindFinishC shcrRegKeyLeg shcrRevDhLeg shcrRevSessLeg
    shcrRevSpkLeg shcrTestLeg)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (shcrKindResumeCH)
open AuthMkSimDynXEval (BLin LoopCapTag exprLoopCaps)
open AuthSigValLev (BLen EnvLevShp TyLev baseLevCapOk baseLevConst baseLevJoin baseLevLeB
  baseLevNormL4 compLNOk envLevCapOk evalCompLev evalExprLev evalOpLev exprDelta exprLNOk isNatLit?
  qArgLevChk queryOutLev sampIdxCap sumCapsComp sumCapsExpr tyLevCapOk tyLevConst tyLevJoin
  tyLevLeB tyLevNormL4)
open PqCanonKiShcrArms (KiSt isKiCapTag)
open PqCanonKiShcrCerts (bytesBot csResume eraseLoopsC eraseLoopsE kiPauseShp kiS0 resume2G roArm2G
  stShpRaw)
open KiV2ShcrOkDef (bShpToLev chkE compMetaOk envShpToLev exprOkE kiOkC kiOkLev kiOkMeta noFinTy
  pqPrimToSigDdhC)

section FastOkRec

/-! ### Part 1: Fast `@Ty.rec` / `@Var.rec` / `@Expr.rec` / `@Comp.rec` for `kiOkLev` -/

private noncomputable def tConst (b : BLen) (t : Ty pqAtomicSig) : TyLev t :=
  @Ty.rec pqAtomicSig TyLev (fun s => baseLevConst b s) () () false
    (fun _ r => r) (fun _ _ r1 r2 => (r1, r2)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ r => r) (fun _ r => r) t

private noncomputable def tJoin (t : Ty pqAtomicSig) : TyLev t → TyLev t → TyLev t :=
  @Ty.rec pqAtomicSig (fun t => TyLev t → TyLev t → TyLev t)
    (fun s => baseLevJoin s) (fun _ _ => ()) (fun _ _ => ()) (fun a b => a && b)
    (fun _ r => r) (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2)) (fun _ r => r) (fun _ r => r) t

private noncomputable def tNormL4 (t : Ty pqAtomicSig) : TyLev t → TyLev t :=
  @Ty.rec pqAtomicSig (fun t => TyLev t → TyLev t)
    (fun s => baseLevNormL4 s) id id id
    (fun _ r => r) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (r1 a.1, r2 a.2)) (fun _ r => r) (fun _ r => r) t

private noncomputable def tLeB (t : Ty pqAtomicSig) : TyLev t → TyLev t → Bool :=
  @Ty.rec pqAtomicSig (fun t => TyLev t → TyLev t → Bool)
    (fun s => baseLevLeB s) (fun _ _ => true) (fun _ _ => true) (fun a b => !b || a)
    (fun _ r => r) (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2) (fun _ r => r) (fun _ r => r) t

private noncomputable def tCapOk (t : Ty pqAtomicSig) : TyLev t → Bool :=
  @Ty.rec pqAtomicSig (fun t => TyLev t → Bool)
    (fun s => baseLevCapOk s) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ r => r) (fun _ _ r1 r2 a => r1 a.1 && r2 a.2)
    (fun _ _ r1 r2 a => r1 a.1 && r2 a.2) (fun _ r => r) (fun _ r => r) t

private noncomputable def ltConst (b : BLen) (t : Ty pqSig) : TyLev (embedTy t) :=
  @Ty.rec pqSig (fun t => TyLev (embedTy t))
    (fun s => match s with | .bytes _ => b | .u32 => ()) () () false
    (fun _ r => r) (fun _ _ r1 r2 => (r1, r2)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ r => r) (fun _ r => r) t

private noncomputable def ltJoin (t : Ty pqSig) : TyLev (embedTy t) → TyLev (embedTy t) → TyLev (embedTy t) :=
  @Ty.rec pqSig (fun t => TyLev (embedTy t) → TyLev (embedTy t) → TyLev (embedTy t))
    (fun s => match s with | .bytes _ => BLen.join | .u32 => fun _ _ => ())
    (fun _ _ => ()) (fun _ _ => ()) (fun a b => a && b)
    (fun _ r => r) (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2)) (fun _ r => r) (fun _ r => r) t

private noncomputable def ltNormL4 (t : Ty pqSig) : TyLev (embedTy t) → TyLev (embedTy t) :=
  @Ty.rec pqSig (fun t => TyLev (embedTy t) → TyLev (embedTy t))
    (fun s => match s with | .bytes _ => BLen.normL4 | .u32 => id) id id id
    (fun _ r => r) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (r1 a.1, r2 a.2)) (fun _ r => r) (fun _ r => r) t

private noncomputable def ltLeB (t : Ty pqSig) : TyLev (embedTy t) → TyLev (embedTy t) → Bool :=
  @Ty.rec pqSig (fun t => TyLev (embedTy t) → TyLev (embedTy t) → Bool)
    (fun s => match s with | .bytes _ => BLen.leB | .u32 => fun _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun a b => !b || a)
    (fun _ r => r) (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2) (fun _ r => r) (fun _ r => r) t

private noncomputable def ltCapOk (t : Ty pqSig) : TyLev (embedTy t) → Bool :=
  @Ty.rec pqSig (fun t => TyLev (embedTy t) → Bool)
    (fun s => match s with | .bytes _ => BLen.okCap | .u32 => fun _ => true)
    (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ r => r) (fun _ _ r1 r2 a => r1 a.1 && r2 a.2)
    (fun _ _ r1 r2 a => r1 a.1 && r2 a.2) (fun _ r => r) (fun _ r => r) t

private noncomputable def envGet {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvLevShp Γ) (v : Var Γ t) : TyLev t :=
  @Var.rec pqAtomicSig (fun Γ t _ => EnvLevShp Γ → TyLev t)
    (fun {_ _} sh => match sh with | .cons s _ => s)
    (fun {_ _ _} _ ih sh => match sh with | .cons _ sh' => ih sh') Γ t v sh

private noncomputable def lEnvGet {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (sh : EnvLevShp (embedCtx Γ)) (v : Var Γ t) : TyLev (embedTy t) :=
  @Var.rec pqSig (fun Γ t _ => EnvLevShp (embedCtx Γ) → TyLev (embedTy t))
    (fun {_ _} sh => match sh with | .cons s _ => s)
    (fun {_ _ _} _ ih sh => match sh with | .cons _ sh' => ih sh') Γ t v sh

private theorem tConst_eq (b : BLen) (t : Ty pqAtomicSig) : tyLevConst b t = tConst b t := by
  induction t <;> simp only [tyLevConst, tConst, *]
private theorem tJoin_eq (t : Ty pqAtomicSig) (a b : TyLev t) : tyLevJoin t a b = tJoin t a b := by
  induction t <;> simp only [tyLevJoin, tJoin, *]
private theorem tNormL4_eq (t : Ty pqAtomicSig) (a : TyLev t) : tyLevNormL4 t a = tNormL4 t a := by
  induction t <;> simp only [tyLevNormL4, tNormL4, id_eq, *]
private theorem tLeB_eq (t : Ty pqAtomicSig) (a b : TyLev t) : tyLevLeB t a b = tLeB t a b := by
  induction t <;> simp only [tyLevLeB, tLeB, *]
private theorem tCapOk_eq (t : Ty pqAtomicSig) (a : TyLev t) : tyLevCapOk t a = tCapOk t a := by
  induction t <;> simp only [tyLevCapOk, tCapOk, *]

private theorem ltConst_eq (b : BLen) (t : Ty pqSig) : tConst b (embedTy t) = ltConst b t := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | _ => dsimp only [embedTy, tConst, ltConst] at *; simp only [*]
private theorem ltJoin_eq (t : Ty pqSig) (a b : TyLev (embedTy t)) :
    tJoin (embedTy t) a b = ltJoin t a b := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | _ => dsimp only [embedTy, tJoin, ltJoin] at *; simp only [*]
private theorem ltNormL4_eq (t : Ty pqSig) (a : TyLev (embedTy t)) :
    tNormL4 (embedTy t) a = ltNormL4 t a := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | _ => dsimp only [embedTy, tNormL4, ltNormL4] at *; simp only [*]
private theorem ltLeB_eq (t : Ty pqSig) (a b : TyLev (embedTy t)) :
    tLeB (embedTy t) a b = ltLeB t a b := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | _ => dsimp only [embedTy, tLeB, ltLeB] at *; simp only [*]
private theorem ltCapOk_eq (t : Ty pqSig) (a : TyLev (embedTy t)) :
    tCapOk (embedTy t) a = ltCapOk t a := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | _ => dsimp only [embedTy, tCapOk, ltCapOk] at *; simp only [*]

private theorem envGet_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvLevShp Γ) (v : Var Γ t) : sh.get v = envGet sh v := by
  induction v with
  | zero => cases sh; rfl
  | succ _ ih => cases sh; exact ih _

private theorem lEnvGet_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (sh : EnvLevShp (embedCtx Γ)) (v : Var Γ t) : envGet sh (embedVar v) = lEnvGet sh v := by
  induction v with
  | zero => cases sh; rfl
  | succ _ ih => cases sh; exact ih _

private def evalLegOpLev : (o : pqxdhOps.Op) → TyLev (embedTy (pqxdhOps.dom o)) →
    Option (TyLev (embedTy (pqxdhOps.cod o)))
  | .inl (.lit _ v), _ => if (BLen.const v.length).okCap then some (.const v.length) else none
  | .inl (.cat _ _), s => let r := s.1.add s.2; if r.okCap then some r else none
  | .inl (.cons _ _), a => let r := a.inc 1; if r.okCap then some r else none
  | .inl (.widen _ _), a => if a.okCap then some a else none
  | .inl (.takeK _ k), _ => if (BLen.const k).okCap then some (.const k) else none
  | .inl (.take _), s => if s.2.okCap then some s.2 else none
  | .inl (.drop _), s => if s.2.okCap then some s.2 else none
  | .inl (.len _), a => if a.okCap then some true else none
  | .inl (.eq _ _), _ => some ()
  | .inl .varint, b => match (b : Bool) with | true => some (.const 201) | false => none
  | .inr (.lit _), _ | .inr .ofNat, _ | .inr .eq, _ => some ()
  | .inr .toNat, _ => some true

private def obind {α β : Type} (x : Option α) (f : α → Option β) : Option β :=
  match x with | some a => f a | none => none

private def omap {α β : Type} (x : Option α) (f : α → β) : Option β :=
  match x with | some a => some (f a) | none => none

private theorem obind_congr {α β : Type} {x y : Option α} {f g : α → Option β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) : obind x f = obind y g := by
  rw [hxy]; cases y with | none => rfl | some a => exact hfg a

private theorem omap_congr {α β : Type} {x y : Option α} {f : α → β} (hxy : x = y) :
    omap x f = omap y f := congrArg (fun z => omap z f) hxy

private noncomputable def elRecA {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : EnvLevShp Γ → Option (TyLev t) :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun Γ t _ => EnvLevShp Γ → Option (TyLev t))
    (fun v sh => some (envGet sh v))
    (fun _ => some ())
    (fun _ _ => some ())
    (fun _ _ => some false)
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => false)
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => false)
    (fun _ _ fa sh => omap (fa sh) fun _ => false)
    (fun _ _ fa sh => omap (fa sh) fun _ => false)
    (fun _ _ fa sh => omap (fa sh) fun _ => false)
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => ())
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => ())
    (fun _ fa sh => omap (fa sh) fun _ => ())
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => ())
    (fun {_ t} _ _ _ fc fa fb sh =>
      obind (fc sh) fun _ => obind (fa sh) fun sa => omap (fb sh) fun sb => tJoin t sa sb)
    (fun _ _ fa fb sh => obind (fa sh) fun sa => omap (fb sh) fun sb => (sa, sb))
    (fun _ fa sh => omap (fa sh) fun s => s.1)
    (fun _ fa sh => omap (fa sh) fun s => s.2)
    (fun {_ _ u} _ fa sh => omap (fa sh) fun sa => (sa, tConst (.const 0) u))
    (fun {_ t _} _ fb sh => omap (fb sh) fun sb => (tConst (.const 0) t, sb))
    (fun {_ t} _ => some (tConst (.const 0) t))
    (fun _ fa sh => fa sh)
    (fun {_ t0 u} _ _ _ fe fn fs sh =>
      obind (fe sh) fun se => obind (fn sh) fun sn => omap (fs (EnvLevShp.cons (t := t0) se sh)) fun ss => tJoin u sn ss)
    (fun {_ _ _ v} _ _ _ fe fl fr sh =>
      obind (fe sh) fun se => obind (fl (.cons se.1 sh)) fun sl => omap (fr (.cons se.2 sh)) fun sr => tJoin v sl sr)
    (fun _ _ fe fb sh => obind (fe sh) fun se => fb (.cons se sh))
    (fun o _ fa sh => obind (fa sh) fun sa => evalOpLev o sa)
    (fun {_ t} _ => some (tConst (.const 0) t))
    (fun {_ t} _ _ fx fl sh =>
      obind (fx sh) fun sx => obind (fl sh) fun sl =>
        let sx' := tNormL4 t sx
        if tCapOk t sx' then some (tJoin t sx' sl) else none)
    (fun _ fl sh => omap (fl sh) fun _ => false)
    (fun _ _ fn fl sh => obind (fn sh) fun _ => fl sh)
    (fun {_ t} _ _ _ fa fb sh => obind (fa sh) fun sa => omap (fb sh) fun sb => tJoin t sa sb)
    (fun {_ t0} _ _ _ fl fp sh =>
      obind (fl sh) fun sl => omap (fp (EnvLevShp.cons (t := t0) sl sh)) fun _ => (sl : TyLev (.opt t0)))
    (fun {_ t0} _ _ _ fl fp sh =>
      obind (fl sh) fun sl => omap (fp (EnvLevShp.cons (t := t0) sl sh)) fun _ => ())
    (fun {_ t0 u0} _ _ _ fl ff sh =>
      obind (fl sh) fun sl => omap (ff (EnvLevShp.cons (t := t0) sl sh)) fun sf => (sf : TyLev (.list u0)))
    (fun {_ t0 u0} _ _ _ _ fl fz ff sh =>
      obind (fl sh) fun sl => obind (fz sh) fun sz =>
        obind (ff (EnvLevShp.cons (t := t0) sl (.cons sz sh))) fun s1 =>
          let inv := tJoin u0 sz s1
          obind (ff (EnvLevShp.cons (t := t0) sl (.cons inv sh))) fun s2 =>
            if tLeB u0 s2 inv then some inv else none)
    (fun _ fa sh => fa sh)
    (fun _ _ fm fi sh => obind (fm sh) fun sm => omap (fi sh) fun _ => sm)
    (fun {_ t} _ _ _ fm fi fa sh =>
      obind (fm sh) fun sm => obind (fi sh) fun _ => omap (fa sh) fun sa => tJoin t sm sa)
    Γ t e

private noncomputable def elRecL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) : EnvLevShp (embedCtx Γ) → Option (TyLev (embedTy t)) :=
  @Expr.rec pqSig pqxdhOps (fun Γ t _ => EnvLevShp (embedCtx Γ) → Option (TyLev (embedTy t)))
    (fun v sh => some (lEnvGet sh v))
    (fun _ => some ())
    (fun _ _ => some ())
    (fun _ _ => some false)
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => false)
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => false)
    (fun _ _ fa sh => omap (fa sh) fun _ => false)
    (fun _ _ fa sh => omap (fa sh) fun _ => false)
    (fun _ _ fa sh => omap (fa sh) fun _ => false)
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => ())
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => ())
    (fun _ fa sh => omap (fa sh) fun _ => ())
    (fun _ _ fa fb sh => obind (fa sh) fun _ => omap (fb sh) fun _ => ())
    (fun {_ t} _ _ _ fc fa fb sh =>
      obind (fc sh) fun _ => obind (fa sh) fun sa => omap (fb sh) fun sb => ltJoin t sa sb)
    (fun _ _ fa fb sh => obind (fa sh) fun sa => omap (fb sh) fun sb => (sa, sb))
    (fun _ fa sh => omap (fa sh) fun s => s.1)
    (fun _ fa sh => omap (fa sh) fun s => s.2)
    (fun {_ _ u} _ fa sh => omap (fa sh) fun sa => (sa, ltConst (.const 0) u))
    (fun {_ t _} _ fb sh => omap (fb sh) fun sb => (ltConst (.const 0) t, sb))
    (fun {_ t} _ => some (ltConst (.const 0) t))
    (fun _ fa sh => fa sh)
    (fun {_ t0 u} _ _ _ fe fn fs sh =>
      obind (fe sh) fun se => obind (fn sh) fun sn => omap (fs (EnvLevShp.cons (t := embedTy t0) se sh)) fun ss => ltJoin u sn ss)
    (fun {_ _ _ v} _ _ _ fe fl fr sh =>
      obind (fe sh) fun se => obind (fl (.cons se.1 sh)) fun sl => omap (fr (.cons se.2 sh)) fun sr => ltJoin v sl sr)
    (fun _ _ fe fb sh => obind (fe sh) fun se => fb (.cons se sh))
    (fun o _ fa sh => obind (fa sh) fun sa => evalLegOpLev o sa)
    (fun {_ t} _ => some (ltConst (.const 0) t))
    (fun {_ t} _ _ fx fl sh =>
      obind (fx sh) fun sx => obind (fl sh) fun sl =>
        let sx' := ltNormL4 t sx
        if ltCapOk t sx' then some (ltJoin t sx' sl) else none)
    (fun _ fl sh => omap (fl sh) fun _ => false)
    (fun _ _ fn fl sh => obind (fn sh) fun _ => fl sh)
    (fun {_ t} _ _ _ fa fb sh => obind (fa sh) fun sa => omap (fb sh) fun sb => ltJoin t sa sb)
    (fun {_ t0} _ _ _ fl fp sh =>
      obind (fl sh) fun sl => omap (fp (EnvLevShp.cons (t := embedTy t0) sl sh)) fun _ => (sl : TyLev (embedTy (.opt t0))))
    (fun {_ t0} _ _ _ fl fp sh =>
      obind (fl sh) fun sl => omap (fp (EnvLevShp.cons (t := embedTy t0) sl sh)) fun _ => ())
    (fun {_ t0 u0} _ _ _ fl ff sh =>
      obind (fl sh) fun sl => omap (ff (EnvLevShp.cons (t := embedTy t0) sl sh)) fun sf => (sf : TyLev (embedTy (.list u0))))
    (fun {_ t0 u0} _ _ _ _ fl fz ff sh =>
      obind (fl sh) fun sl => obind (fz sh) fun sz =>
        obind (ff (EnvLevShp.cons (t := embedTy t0) sl (.cons sz sh))) fun s1 =>
          let inv := ltJoin u0 sz s1
          obind (ff (EnvLevShp.cons (t := embedTy t0) sl (.cons inv sh))) fun s2 =>
            if ltLeB u0 s2 inv then some inv else none)
    (fun _ fa sh => fa sh)
    (fun _ _ fm fi sh => obind (fm sh) fun sm => omap (fi sh) fun _ => sm)
    (fun {_ t} _ _ _ fm fi fa sh =>
      obind (fm sh) fun sm => obind (fi sh) fun _ => omap (fa sh) fun sa => ltJoin t sm sa)
    Γ t e

private theorem elRecA_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (sh : EnvLevShp Γ) :
    evalExprLev sh (eraseLoopsE e) = elRecA e sh := by
  induction e with
  | var v => exact congrArg some (envGet_eq sh v)
  | unit | bool _ | nat _ => rfl
  | none | nil => exact congrArg some (tConst_eq _ _)
  | add a b i1 i2 | sub a b i1 i2 =>
    show (match evalExprLev sh (eraseLoopsE a), evalExprLev sh (eraseLoopsE b) with | some _, some _ => some false | _, _ => none) =
      obind (elRecA a sh) fun _ => omap (elRecA b sh) fun _ => false
    rw [i1 sh, i2 sh]; cases elRecA a sh <;> cases elRecA b sh <;> rfl
  | lt a b i1 i2 | eqN a b i1 i2 | and a b i1 i2 =>
    show (match evalExprLev sh (eraseLoopsE a), evalExprLev sh (eraseLoopsE b) with | some _, some _ => some () | _, _ => none) =
      obind (elRecA a sh) fun _ => omap (elRecA b sh) fun _ => ()
    rw [i1 sh, i2 sh]; cases elRecA a sh <;> cases elRecA b sh <;> rfl
  | pair a b i1 i2 =>
    show (match evalExprLev sh (eraseLoopsE a), evalExprLev sh (eraseLoopsE b) with | some sa, some sb => some (sa, sb) | _, _ => none) =
      obind (elRecA a sh) fun sa => omap (elRecA b sh) fun sb => (sa, sb)
    rw [i1 sh, i2 sh]; cases elRecA a sh <;> cases elRecA b sh <;> rfl
  | tget m i i1 i2 =>
    show (match evalExprLev sh (eraseLoopsE m), evalExprLev sh (eraseLoopsE i) with | some sm, some _ => some sm | _, _ => none) =
      obind (elRecA m sh) fun sm => omap (elRecA i sh) fun _ => sm
    rw [i1 sh, i2 sh]; cases elRecA m sh <;> cases elRecA i sh <;> rfl
  | take n l i1 i2 =>
    show (match evalExprLev sh (eraseLoopsE n), evalExprLev sh (eraseLoopsE l) with | some _, some sl => some sl | _, _ => none) =
      obind (elRecA n sh) fun _ => elRecA l sh
    rw [i1 sh, i2 sh]; cases elRecA n sh <;> cases elRecA l sh <;> rfl
  | mulK _ a i1 | divK _ a i1 | modK _ a i1 | len a i1 =>
    show (match evalExprLev sh (eraseLoopsE a) with | some _ => some false | none => none) = omap (elRecA a sh) fun _ => false
    rw [i1 sh]; cases elRecA a sh <;> rfl
  | not a i1 =>
    show (match evalExprLev sh (eraseLoopsE a) with | some _ => some () | none => none) = omap (elRecA a sh) fun _ => ()
    rw [i1 sh]; cases elRecA a sh <;> rfl
  | fst a i1 =>
    show (match evalExprLev sh (eraseLoopsE a) with | some s => some s.1 | none => none) = omap (elRecA a sh) fun s => s.1
    rw [i1 sh]; cases elRecA a sh <;> rfl
  | snd a i1 =>
    have hR : elRecA a.snd sh = omap (elRecA a sh) fun s => s.2 := rfl
    dsimp only [eraseLoopsE, evalExprLev]; rw [hR, i1 sh]; cases elRecA a sh <;> rfl
  | some a i1 | tconst a i1 =>
    show (match evalExprLev sh (eraseLoopsE a) with | some sa => some sa | none => none) = elRecA a sh
    rw [i1 sh]; cases elRecA a sh <;> rfl
  | op o a i1 =>
    show (match evalExprLev sh (eraseLoopsE a) with | some sa => evalOpLev o sa | none => none) = obind (elRecA a sh) fun sa => evalOpLev o sa
    rw [i1 sh]; cases elRecA a sh <;> rfl
  | inl a i1 =>
    show (match evalExprLev sh (eraseLoopsE a) with | some sa => some (sa, tyLevConst (.const 0) _) | none => none) =
      omap (elRecA a sh) fun sa => (sa, tConst (.const 0) _)
    rw [i1 sh, tConst_eq]; cases elRecA a sh <;> rfl
  | inr b i1 =>
    show (match evalExprLev sh (eraseLoopsE b) with | some sb => some (tyLevConst (.const 0) _, sb) | none => none) =
      omap (elRecA b sh) fun sb => (tConst (.const 0) _, sb)
    rw [i1 sh, tConst_eq]; cases elRecA b sh <;> rfl
  | ite c a b ic ia ib =>
    show (match evalExprLev sh (eraseLoopsE c), evalExprLev sh (eraseLoopsE a), evalExprLev sh (eraseLoopsE b) with
        | some _, some sa, some sb => some (tyLevJoin _ sa sb) | _, _, _ => none) =
      obind (elRecA c sh) fun _ => obind (elRecA a sh) fun sa => omap (elRecA b sh) fun sb => tJoin _ sa sb
    rw [ic sh, ia sh, ib sh]; cases elRecA c sh <;> cases elRecA a sh <;> cases elRecA b sh <;> simp only [obind, omap, tJoin_eq]
  | tset m i a im ii ia =>
    show (match evalExprLev sh (eraseLoopsE m), evalExprLev sh (eraseLoopsE i), evalExprLev sh (eraseLoopsE a) with
        | some sm, some _, some sa => some (tyLevJoin _ sm sa) | _, _, _ => none) =
      obind (elRecA m sh) fun sm => obind (elRecA i sh) fun _ => omap (elRecA a sh) fun sa => tJoin _ sm sa
    rw [im sh, ii sh, ia sh]; cases elRecA m sh <;> cases elRecA i sh <;> cases elRecA a sh <;> simp only [obind, omap, tJoin_eq]
  | @caseOpt _ t0 _ e n s ie in0 is0 =>
    show (match evalExprLev sh (eraseLoopsE e) with
        | some se => match evalExprLev sh (eraseLoopsE n), evalExprLev (EnvLevShp.cons (t := t0) se sh) (eraseLoopsE s) with
          | some sn, some ss => some (tyLevJoin _ sn ss) | _, _ => none
        | none => none) =
      obind (elRecA e sh) fun se => obind (elRecA n sh) fun sn => omap (elRecA s (EnvLevShp.cons (t := t0) se sh)) fun ss => tJoin _ sn ss
    rw [ie sh]; cases elRecA e sh with
    | none => rfl
    | some se =>
      dsimp only [obind]; rw [in0 sh, is0 (EnvLevShp.cons (t := t0) se sh)]
      cases elRecA n sh <;> cases elRecA s (EnvLevShp.cons (t := t0) se sh) <;> simp only [omap, tJoin_eq]
  | caseSum e l r ie il ir =>
    show (match evalExprLev sh (eraseLoopsE e) with
        | some se => match evalExprLev (.cons se.1 sh) (eraseLoopsE l), evalExprLev (.cons se.2 sh) (eraseLoopsE r) with
          | some sl, some sr => some (tyLevJoin _ sl sr) | _, _ => none
        | none => none) =
      obind (elRecA e sh) fun se => obind (elRecA l (.cons se.1 sh)) fun sl => omap (elRecA r (.cons se.2 sh)) fun sr => tJoin _ sl sr
    rw [ie sh]; cases elRecA e sh with
    | none => rfl
    | some se =>
      dsimp only [obind]; rw [il (.cons se.1 sh), ir (.cons se.2 sh)]
      cases elRecA l (.cons se.1 sh) <;> cases elRecA r (.cons se.2 sh) <;> simp only [omap, tJoin_eq]
  | letE e b ie ib =>
    show (match evalExprLev sh (eraseLoopsE e) with | some se => evalExprLev (.cons se sh) (eraseLoopsE b) | none => none) =
      obind (elRecA e sh) fun se => elRecA b (.cons se sh)
    rw [ie sh]; cases elRecA e sh with | none => rfl | some se => exact ib (.cons se sh)
  | cons x l ix il =>
    show (match evalExprLev sh (eraseLoopsE x), evalExprLev sh (eraseLoopsE l) with
        | some sx, some sl => let sx' := tyLevNormL4 _ sx; if tyLevCapOk _ sx' then some (tyLevJoin _ sx' sl) else none
        | _, _ => none) =
      obind (elRecA x sh) fun sx => obind (elRecA l sh) fun sl =>
        let sx' := tNormL4 _ sx; if tCapOk _ sx' then some (tJoin _ sx' sl) else none
    rw [ix sh, il sh]; cases elRecA x sh <;> cases elRecA l sh <;> simp only [obind, tNormL4_eq, tCapOk_eq, tJoin_eq]
  | appendL _ a b ia ib =>
    show (match evalExprLev sh (eraseLoopsE a), evalExprLev sh (eraseLoopsE b) with
        | some sa, some sb => some (tyLevJoin _ sa sb) | _, _ => none) =
      obind (elRecA a sh) fun sa => omap (elRecA b sh) fun sb => tJoin _ sa sb
    rw [ia sh, ib sh]; cases elRecA a sh <;> cases elRecA b sh <;> simp only [obind, omap, tJoin_eq]
  | @findB _ t0 _ l p il ip =>
    show (match evalExprLev sh (eraseLoopsE l) with
        | some sl => match evalExprLev (EnvLevShp.cons (t := t0) sl sh) (eraseLoopsE p) with | some _ => some sl | none => none
        | none => none) =
      obind (elRecA l sh) fun sl => omap (elRecA p (EnvLevShp.cons (t := t0) sl sh)) fun _ => sl
    rw [il sh]; cases elRecA l sh with
    | none => rfl
    | some sl => dsimp only [obind]; rw [ip (EnvLevShp.cons (t := t0) sl sh)]; cases elRecA p (EnvLevShp.cons (t := t0) sl sh) <;> rfl
  | @anyB _ t0 _ l p il ip =>
    show (match evalExprLev sh (eraseLoopsE l) with
        | some sl => match evalExprLev (EnvLevShp.cons (t := t0) sl sh) (eraseLoopsE p) with | some _ => some () | none => none
        | none => none) =
      obind (elRecA l sh) fun sl => omap (elRecA p (EnvLevShp.cons (t := t0) sl sh)) fun _ => ()
    rw [il sh]; cases elRecA l sh with
    | none => rfl
    | some sl => dsimp only [obind]; rw [ip (EnvLevShp.cons (t := t0) sl sh)]; cases elRecA p (EnvLevShp.cons (t := t0) sl sh) <;> rfl
  | @mapB _ t0 _ _ l f il if0 =>
    show (match evalExprLev sh (eraseLoopsE l) with
        | some sl => match evalExprLev (EnvLevShp.cons (t := t0) sl sh) (eraseLoopsE f) with | some sf => some sf | none => none
        | none => none) =
      obind (elRecA l sh) fun sl => omap (elRecA f (EnvLevShp.cons (t := t0) sl sh)) fun sf => sf
    rw [il sh]; cases elRecA l sh with
    | none => rfl
    | some sl => dsimp only [obind]; rw [if0 (EnvLevShp.cons (t := t0) sl sh)]; cases elRecA f (EnvLevShp.cons (t := t0) sl sh) <;> rfl
  | @foldrB _ t0 u0 K l z f il iz if0 =>
    have hR : elRecA (.foldrB K l z f) sh =
      obind (elRecA l sh) fun sl => obind (elRecA z sh) fun sz =>
        obind (elRecA f (EnvLevShp.cons (t := t0) sl (.cons sz sh))) fun s1 =>
          let inv := tJoin u0 sz s1
          obind (elRecA f (EnvLevShp.cons (t := t0) sl (.cons inv sh))) fun s2 =>
            if tLeB u0 s2 inv then some inv else none := rfl
    dsimp only [eraseLoopsE, evalExprLev]; rw [hR, il sh, iz sh]; cases elRecA l sh with
    | none => rfl
    | some sl => cases elRecA z sh with
      | none => rfl
      | some sz =>
        dsimp only [obind]; rw [if0 (EnvLevShp.cons (t := t0) sl (.cons sz sh))]
        cases elRecA f (EnvLevShp.cons (t := t0) sl (.cons sz sh)) with
        | none => rfl
        | some s1 =>
          dsimp only [obind]; rw [tJoin_eq, if0 (EnvLevShp.cons (t := t0) sl (.cons (tJoin u0 sz s1) sh))]
          cases elRecA f (EnvLevShp.cons (t := t0) sl (.cons (tJoin u0 sz s1) sh)) <;> simp only [tLeB_eq]

private noncomputable def pullLev : {Γ Δ : List (Ty pqAtomicSig)} →
    (∀ {a}, Var Γ a → Var Δ a) → EnvLevShp Δ → EnvLevShp Γ
  | [], _, _, _ => .nil
  | _ :: _, _, r, sh => .cons (envGet sh (r .zero)) (pullLev (fun v => r (.succ v)) sh)

private theorem envGet_pullLev {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (sh : EnvLevShp Δ) (v : Var Γ t) :
    envGet (pullLev r sh) v = envGet sh (r v) := by
  induction v with
  | zero => rfl
  | succ _ ih => exact ih _

private theorem pullLev_ext {Γ Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (r1 : ∀ {a}, Var Γ a → Var Δ₁ a) (r2 : ∀ {a}, Var Γ a → Var Δ₂ a)
    (sh1 : EnvLevShp Δ₁) (sh2 : EnvLevShp Δ₂)
    (h : ∀ {a} (v : Var Γ a), envGet sh1 (r1 v) = envGet sh2 (r2 v)) :
    pullLev r1 sh1 = pullLev r2 sh2 := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg₂ EnvLevShp.cons (h .zero) (ih _ _ (fun v => h (.succ v)))

private theorem pullLev_id {Γ : List (Ty pqAtomicSig)} (sh : EnvLevShp Γ) :
    pullLev (fun v => v) sh = sh := by
  induction sh with
  | nil => rfl
  | cons s sh ih =>
    exact congrArg (EnvLevShp.cons s)
      ((pullLev_ext (fun v => Var.succ v) (fun v => v) (.cons s sh) sh fun _ => rfl).trans ih)

private theorem pullLev_succ {Γ : List (Ty pqAtomicSig)} {a0 : Ty pqAtomicSig}
    (s : TyLev a0) (sh : EnvLevShp Γ) :
    pullLev (fun v => Var.succ v) (.cons s sh) = sh :=
  (pullLev_ext (fun v => Var.succ v) (fun v => v) (.cons s sh) sh fun _ => rfl).trans (pullLev_id sh)

private theorem pullLev_liftRen {Γ Δ : List (Ty pqAtomicSig)} {a0 : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (s : TyLev a0) (sh : EnvLevShp Δ) :
    pullLev (fun {a} => SignalPqxdh.AtomicLift.liftRen (u := a0) (t := a) r) (.cons s sh) = .cons s (pullLev r sh) :=
  congrArg (EnvLevShp.cons s) (pullLev_ext (fun v => Var.succ (r v)) r (.cons s sh) sh fun _ => rfl)

private theorem elRecA_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) (sh : EnvLevShp Δ) :
    elRecA (exprRename r e) sh = elRecA e (pullLev r sh) := by
  induction e generalizing Δ with
  | var v => exact congrArg some (envGet_pullLev r sh v).symm
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | appendL _ _ _ i1 i2 | tget _ _ i1 i2 =>
    exact obind_congr (i1 r sh) fun _ => omap_congr (i2 r sh)
  | take _ _ i1 i2 => exact obind_congr (i1 r sh) fun _ => i2 r sh
  | cons _ _ i1 i2 => exact obind_congr (i1 r sh) fun _ => obind_congr (i2 r sh) fun _ => rfl
  | mulK _ _ i1 | divK _ _ i1 | modK _ _ i1 | not _ i1 | fst _ i1 | snd _ i1 | inl _ i1 | inr _ i1
  | len _ i1 => exact omap_congr (i1 r sh)
  | some _ i1 | tconst _ i1 => exact i1 r sh
  | op _ _ i1 => exact obind_congr (i1 r sh) fun _ => rfl
  | ite _ _ _ ic ia ib | tset _ _ _ ic ia ib =>
    exact obind_congr (ic r sh) fun _ => obind_congr (ia r sh) fun _ => omap_congr (ib r sh)
  | caseOpt _ _ _ ie in0 is0 =>
    exact obind_congr (ie r sh) fun se => obind_congr (in0 r sh) fun _ =>
      omap_congr ((is0 (SignalPqxdh.AtomicLift.liftRen r) (.cons se sh)).trans (by rw [pullLev_liftRen]; rfl))
  | caseSum _ _ _ ie il ir =>
    exact obind_congr (ie r sh) fun se =>
      obind_congr ((il (SignalPqxdh.AtomicLift.liftRen r) (.cons se.1 sh)).trans (by rw [pullLev_liftRen]; rfl)) fun _ =>
      omap_congr ((ir (SignalPqxdh.AtomicLift.liftRen r) (.cons se.2 sh)).trans (by rw [pullLev_liftRen]; rfl))
  | letE _ _ ie ib =>
    exact obind_congr (ie r sh) fun se =>
      (ib (SignalPqxdh.AtomicLift.liftRen r) (.cons se sh)).trans (by rw [pullLev_liftRen]; rfl)
  | findB _ _ _ il ip | anyB _ _ _ il ip | mapB _ _ _ il ip =>
    exact obind_congr (il r sh) fun sl =>
      omap_congr ((ip (SignalPqxdh.AtomicLift.liftRen r) (.cons sl sh)).trans (by rw [pullLev_liftRen]; rfl))
  | foldrB _ _ _ _ il iz if0 =>
    refine obind_congr (il r sh) fun sl => obind_congr (iz r sh) fun sz => ?_
    refine obind_congr ((if0 (SignalPqxdh.AtomicLift.liftRen (SignalPqxdh.AtomicLift.liftRen r))
      (.cons sl (.cons sz sh))).trans (by rw [pullLev_liftRen, pullLev_liftRen]; rfl)) fun s1 => ?_
    exact obind_congr ((if0 (SignalPqxdh.AtomicLift.liftRen (SignalPqxdh.AtomicLift.liftRen r))
      (.cons sl (.cons (tJoin _ sz s1) sh))).trans (by rw [pullLev_liftRen, pullLev_liftRen]; rfl)) fun _ => rfl

private theorem elRecA_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (sh : EnvLevShp (embedCtx Γ)) :
    elRecA (mapExpr e) sh = elRecL e sh := by
  induction e with
  | var v => exact congrArg some (lEnvGet_eq sh v)
  | unit | bool _ | nat _ => rfl
  | none | nil => exact congrArg some (ltConst_eq _ _)
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | tget _ _ i1 i2 =>
    exact obind_congr (i1 sh) fun _ => omap_congr (i2 sh)
  | take _ _ i1 i2 => exact obind_congr (i1 sh) fun _ => i2 sh
  | mulK _ _ i1 | divK _ _ i1 | modK _ _ i1 | not _ i1 | fst _ i1 | snd _ i1 | len _ i1 =>
    exact omap_congr (i1 sh)
  | some _ i1 | tconst _ i1 => exact i1 sh
  | inl _ i1 => exact obind_congr (i1 sh) fun sa => congrArg (fun x => some (sa, x)) (ltConst_eq _ _)
  | inr _ i1 => exact obind_congr (i1 sh) fun sb => congrArg (fun x => some (x, sb)) (ltConst_eq _ _)
  | ite _ _ _ ic ia ib =>
    exact obind_congr (ic sh) fun _ => obind_congr (ia sh) fun sa =>
      obind_congr (ib sh) fun sb => congrArg some (ltJoin_eq _ sa sb)
  | tset _ _ _ im ii ia =>
    exact obind_congr (im sh) fun sm => obind_congr (ii sh) fun _ =>
      obind_congr (ia sh) fun sa => congrArg some (ltJoin_eq _ sm sa)
  | caseOpt _ _ _ ie in0 is0 =>
    exact obind_congr (ie sh) fun se => obind_congr (in0 sh) fun sn =>
      obind_congr (is0 (.cons se sh)) fun ss => congrArg some (ltJoin_eq _ sn ss)
  | caseSum _ _ _ ie il ir =>
    exact obind_congr (ie sh) fun se => obind_congr (il (.cons se.1 sh)) fun sl =>
      obind_congr (ir (.cons se.2 sh)) fun sr => congrArg some (ltJoin_eq _ sl sr)
  | letE _ _ ie ib => exact obind_congr (ie sh) fun se => ib (.cons se sh)
  | op o _ ia =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _)
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun x => by
        cases h : (x : BLen).okCap <;>
          simp only [evalOpLev, AuthSigValLev.evalOpLevRaw, evalLegOpLev, h, Bool.false_eq_true, ↓reduceIte, tyLevCapOk] <;>
          rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun x => by cases (x : Bool) <;> rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
    · exact obind_congr (ia sh) fun _ => rfl
  | cons _ _ ix il =>
    exact obind_congr (ix sh) fun sx => obind_congr (il sh) fun sl => by
      simp only [ltNormL4_eq, ltCapOk_eq, ltJoin_eq]
  | appendL _ _ _ ia ib =>
    exact obind_congr (ia sh) fun sa => obind_congr (ib sh) fun sb => congrArg some (ltJoin_eq _ sa sb)
  | findB _ _ _ il ip | anyB _ _ _ il ip | mapB _ _ _ il ip =>
    exact obind_congr (il sh) fun sl => omap_congr (ip (.cons sl sh))
  | foldrB _ _ _ _ il iz if0 =>
    refine obind_congr (il sh) fun sl => obind_congr (iz sh) fun sz => ?_
    refine obind_congr (if0 (.cons sl (.cons sz sh))) fun s1 => ?_
    rw [ltJoin_eq]
    exact obind_congr (if0 (.cons sl (.cons (ltJoin _ sz s1) sh))) fun s2 => by rw [ltLeB_eq]

private noncomputable def legSampLev : (s : _root_.SignalPqxdh.LegacyCosted.PSamp) → TyLev (embedTy s.ty)
  | .bool => ()
  | .index _ => false
  | .bytes32 => .const 32
  | .random64 => (BLen.const 32).add (.const 32)
  | .drKey96 => (.const 32, .const 32, .const 32)
  | .msgKeys80 => (.const 32, .const 32, .const 16)

private noncomputable def legPrimLev {Γ : List (Ty pqSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.PTag) (e : Expr pqxdhOps Γ g.dom)
    (sh : EnvLevShp (embedCtx Γ)) : Option (TyLev (embedTy g.cod)) :=
  match g with
  | .x25519 => obind (elRecL e sh) fun _ => some (.const 14564)
  | .x25519Base => obind (elRecL e sh) fun _ => some (.const 14564)
  | .isCanonical => obind (elRecL e sh) fun _ => some ()
  | .pow8 => obind (elRecL e sh) fun _ => some (.const 14564)
  | .sigPkGen => obind (elRecL e sh) fun _ => some (.const 14564)
  | .sigSign _ => obind (elRecL e sh) fun se =>
      if se.2.1.normL4.leB ⟨1000000, 0, 0, 0, 2⟩ then some (.const 14564) else none
  | .sigVerify _ => obind (elRecL e sh) fun se =>
      if se.2.1.normL4.leB ⟨1000000, 0, 0, 0, 2⟩ then some () else none
  | .kemKeyGen => obind (elRecL e sh) fun _ => some (.const 29128, .const 29128)
  | .kemEncaps => obind (elRecL e sh) fun _ => some (.const 29128, .const 29128)
  | .kemDecaps => obind (elRecL e sh) fun _ => some (.const 14564)
  | .hkdfDerive96 _ => obind (elRecL e sh) fun se =>
      if se.normL4.leB ⟨1000000, 0, 0, 0, 2⟩ then some (.const 14564, .const 14564, .const 14564) else none
  | .rootCreateChain => some (.const 0, .const 0)
  | .chainKdfSeed => some (.const 0)
  | .chainKdfNext => some (.const 0)
  | .spqrInitSend p c => some (ltConst (.const 0) (_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend p c).cod)
  | .spqrInitRecv p c => some (ltConst (.const 0) (_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitRecv p c).cod)
  | .deriveMsgKeys _ => some (.const 0, .const 0, .const 0)
  | .aeadEnc _ _ _ => some (.const 0)
  | .aeadDec a c m => some (ltConst (.const 0) (_root_.SignalPqxdh.LegacyCosted.PTag.aeadDec a c m).cod)

private noncomputable def clRecA {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) : EnvLevShp Γ → Option (TyLev t) :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps pqPrimIface (fun Γ t _ => EnvLevShp Γ → Option (TyLev t))
    (fun e sh => elRecA e sh)
    (fun _ _ fc fk sh => obind (fc sh) fun sc => fk (.cons sc sh))
    (fun {_ t} b _ _ fc fd sh =>
      obind (elRecA b sh) fun _ => obind (fc sh) fun sc => omap (fd sh) fun sd => tJoin t sc sd)
    (fun {_ t0 u} e _ _ fn fs sh =>
      obind (elRecA e sh) fun se => obind (fn sh) fun sn => omap (fs (EnvLevShp.cons (t := t0) se sh)) fun ss => tJoin u sn ss)
    (fun {_ _ _ v} e _ _ fl fr sh =>
      obind (elRecA e sh) fun se => obind (fl (.cons se.1 sh)) fun sl => omap (fr (.cons se.2 sh)) fun sr => tJoin v sl sr)
    (fun s e sh => omap (elRecA e sh) fun _ => tConst (.const 0) (pqPrimIface.smp.sTy s))
    (fun pt e sh => obind (elRecA e sh) fun se =>
      if qArgLevChk false (.inl (.inl pt)) se then some (tConst (.const (AuthSigValLev.queryOutLevCap 0 (.inl (.inl pt)))) (pqPrimIface.cod pt)) else none)
    (fun {_ t} _ e _ fb sh =>
      obind (elRecA e sh) fun se => obind (fb (.cons se sh)) fun s1 =>
        let inv := tJoin t se s1
        obind (fb (.cons inv sh)) fun s2 => if tLeB t s2 inv then some inv else none)
    (fun {_ t0} _ l _ fp sh =>
      obind (elRecA l sh) fun sl => omap (fp (EnvLevShp.cons (t := t0) sl sh)) fun _ => (sl : TyLev (.opt t0)))
    (fun {_ t0} _ l _ fp sh =>
      obind (elRecA l sh) fun sl => omap (fp (EnvLevShp.cons (t := t0) sl sh)) fun _ => ())
    (fun {_ t0 u0} _ l _ ff sh =>
      obind (elRecA l sh) fun sl => omap (ff (EnvLevShp.cons (t := t0) sl sh)) fun sf => (sf : TyLev (.list u0)))
    (fun {_ t0} _ l _ mk fp sh =>
      obind (elRecA l sh) fun sl => obind (fp (EnvLevShp.cons (t := t0) sl sh)) fun _ =>
        omap (elRecA mk (EnvLevShp.cons (t := t0) sl sh)) fun sm => ((), tJoin t0 sl sm))
    (fun {_ t0 u0} _ l z _ ff sh =>
      obind (elRecA l sh) fun sl => obind (elRecA z sh) fun sz =>
        obind (ff (EnvLevShp.cons (t := t0) sl (.cons sz sh))) fun s1 =>
          let inv := tJoin u0 sz s1
          obind (ff (EnvLevShp.cons (t := t0) sl (.cons inv sh))) fun s2 =>
            if tLeB u0 s2 inv then some inv else none)
    Γ t c

private noncomputable def clRecL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    EnvLevShp (embedCtx Γ) → Option (TyLev (embedTy t)) :=
  @Comp.rec pqSig _ _ pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
    (fun Γ t _ => EnvLevShp (embedCtx Γ) → Option (TyLev (embedTy t)))
    (fun e sh => elRecL e sh)
    (fun _ _ fc fk sh => obind (fc sh) fun sc => fk (.cons sc sh))
    (fun {_ t} b _ _ fc fd sh =>
      obind (elRecL b sh) fun _ => obind (fc sh) fun sc => omap (fd sh) fun sd => ltJoin t sc sd)
    (fun {_ t0 u} e _ _ fn fs sh =>
      obind (elRecL e sh) fun se => obind (fn sh) fun sn => omap (fs (EnvLevShp.cons (t := embedTy t0) se sh)) fun ss => ltJoin u sn ss)
    (fun {_ _ _ v} e _ _ fl fr sh =>
      obind (elRecL e sh) fun se => obind (fl (.cons se.1 sh)) fun sl => omap (fr (.cons se.2 sh)) fun sr => ltJoin v sl sr)
    (fun s _ _ => some (legSampLev s))
    (fun g e sh => legPrimLev g e sh)
    (fun {_ t} _ e _ fb sh =>
      obind (elRecL e sh) fun se => obind (fb (.cons se sh)) fun s1 =>
        let inv := ltJoin t se s1
        obind (fb (.cons inv sh)) fun s2 => if ltLeB t s2 inv then some inv else none)
    (fun {_ t0} _ l _ fp sh =>
      obind (elRecL l sh) fun sl => omap (fp (EnvLevShp.cons (t := embedTy t0) sl sh)) fun _ => (sl : TyLev (embedTy (.opt t0))))
    (fun {_ t0} _ l _ fp sh =>
      obind (elRecL l sh) fun sl => omap (fp (EnvLevShp.cons (t := embedTy t0) sl sh)) fun _ => ())
    (fun {_ t0 u0} _ l _ ff sh =>
      obind (elRecL l sh) fun sl => omap (ff (EnvLevShp.cons (t := embedTy t0) sl sh)) fun sf => (sf : TyLev (embedTy (.list u0))))
    (fun {_ t0} _ l _ mk fp sh =>
      obind (elRecL l sh) fun sl => obind (fp (EnvLevShp.cons (t := embedTy t0) sl sh)) fun _ =>
        omap (elRecL mk (EnvLevShp.cons (t := embedTy t0) sl sh)) fun sm => ((), ltJoin t0 sl sm))
    (fun {_ t0 u0} _ l z _ ff sh =>
      obind (elRecL l sh) fun sl => obind (elRecL z sh) fun sz =>
        obind (ff (EnvLevShp.cons (t := embedTy t0) sl (.cons sz sh))) fun s1 =>
          let inv := ltJoin u0 sz s1
          obind (ff (EnvLevShp.cons (t := embedTy t0) sl (.cons inv sh))) fun s2 =>
            if ltLeB u0 s2 inv then some inv else none)
    Γ t c

private theorem clRecA_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (sh : EnvLevShp Γ) :
    evalCompLev 0 false sh (pqPrimToSigDdhC (eraseLoopsC c)) = clRecA c sh := by
  induction c with
  | ret e => exact elRecA_eq e sh
  | bind c1 k ihc ihk =>
    show (match evalCompLev 0 false sh (pqPrimToSigDdhC (eraseLoopsC c1)) with
        | some sc => evalCompLev 0 false (.cons sc sh) (pqPrimToSigDdhC (eraseLoopsC k)) | none => none) =
      obind (clRecA c1 sh) fun sc => clRecA k (.cons sc sh)
    rw [ihc sh]; cases clRecA c1 sh with | none => rfl | some sc => exact ihk (.cons sc sh)
  | ite b c1 d1 ihc ihd =>
    show (match evalExprLev sh (eraseLoopsE b), evalCompLev 0 false sh (pqPrimToSigDdhC (eraseLoopsC c1)),
          evalCompLev 0 false sh (pqPrimToSigDdhC (eraseLoopsC d1)) with
        | some _, some sc, some sd => some (tyLevJoin _ sc sd) | _, _, _ => none) =
      obind (elRecA b sh) fun _ => obind (clRecA c1 sh) fun sc => omap (clRecA d1 sh) fun sd => tJoin _ sc sd
    rw [elRecA_eq b sh, ihc sh, ihd sh]
    cases elRecA b sh <;> cases clRecA c1 sh <;> cases clRecA d1 sh <;> simp only [obind, omap, tJoin_eq]
  | @caseOpt _ t0 _ e n s ihn ihs =>
    show (match evalExprLev sh (eraseLoopsE e) with
        | some se => match evalCompLev 0 false sh (pqPrimToSigDdhC (eraseLoopsC n)),
            evalCompLev 0 false (EnvLevShp.cons (t := t0) se sh) (pqPrimToSigDdhC (eraseLoopsC s)) with
          | some sn, some ss => some (tyLevJoin _ sn ss) | _, _ => none
        | none => none) =
      obind (elRecA e sh) fun se => obind (clRecA n sh) fun sn => omap (clRecA s (EnvLevShp.cons (t := t0) se sh)) fun ss => tJoin _ sn ss
    rw [elRecA_eq e sh]; cases elRecA e sh with
    | none => rfl
    | some se =>
      dsimp only [obind]; rw [ihn sh, ihs (EnvLevShp.cons (t := t0) se sh)]
      cases clRecA n sh <;> cases clRecA s (EnvLevShp.cons (t := t0) se sh) <;> simp only [omap, tJoin_eq]
  | caseSum e l r ihl ihr =>
    show (match evalExprLev sh (eraseLoopsE e) with
        | some se => match evalCompLev 0 false (.cons se.1 sh) (pqPrimToSigDdhC (eraseLoopsC l)),
            evalCompLev 0 false (.cons se.2 sh) (pqPrimToSigDdhC (eraseLoopsC r)) with
          | some sl, some sr => some (tyLevJoin _ sl sr) | _, _ => none
        | none => none) =
      obind (elRecA e sh) fun se => obind (clRecA l (.cons se.1 sh)) fun sl => omap (clRecA r (.cons se.2 sh)) fun sr => tJoin _ sl sr
    rw [elRecA_eq e sh]; cases elRecA e sh with
    | none => rfl
    | some se =>
      dsimp only [obind]; rw [ihl (.cons se.1 sh), ihr (.cons se.2 sh)]
      cases clRecA l (.cons se.1 sh) <;> cases clRecA r (.cons se.2 sh) <;> simp only [omap, tJoin_eq]
  | sample s e =>
    show (match evalExprLev sh (eraseLoopsE e) with | some _ => some (tyLevConst (.const 0) (pqPrimIface.smp.sTy s)) | none => none) =
      omap (elRecA e sh) fun _ => tConst (.const 0) (pqPrimIface.smp.sTy s)
    rw [elRecA_eq e sh, tConst_eq]; cases elRecA e sh <;> rfl
  | query pt e =>
    have hR : clRecA (.query pt e) sh = obind (elRecA e sh) fun se =>
      if qArgLevChk false (.inl (.inl pt)) se then some (tConst (.const (AuthSigValLev.queryOutLevCap 0 (.inl (.inl pt)))) (pqPrimIface.cod pt)) else none := rfl
    dsimp only [eraseLoopsC, pqPrimToSigDdhC, evalCompLev]; rw [hR, elRecA_eq e sh]
    cases elRecA e sh with
    | none => rfl
    | some se => simp only [obind, queryOutLev, tConst_eq]
  | iter _ e body ihb =>
    show (match evalExprLev sh (eraseLoopsE e) with
        | some se =>
          match evalCompLev 0 false (.cons se sh) (pqPrimToSigDdhC (eraseLoopsC body)) with
          | some s1 =>
            let inv := tyLevJoin _ se s1
            match evalCompLev 0 false (.cons inv sh) (pqPrimToSigDdhC (eraseLoopsC body)) with
            | some s2 => if tyLevLeB _ s2 inv then some inv else none
            | none => none
          | none => none
        | none => none) =
      obind (elRecA e sh) fun se => obind (clRecA body (.cons se sh)) fun s1 =>
        let inv := tJoin _ se s1
        obind (clRecA body (.cons inv sh)) fun s2 => if tLeB _ s2 inv then some inv else none
    rw [elRecA_eq e sh]; cases elRecA e sh with
    | none => rfl
    | some se =>
      dsimp only [obind]; rw [ihb (.cons se sh)]
      cases clRecA body (.cons se sh) with
      | none => rfl
      | some s1 =>
        dsimp only [obind]; rw [tJoin_eq, ihb (.cons (tJoin _ se s1) sh)]
        cases clRecA body (.cons (tJoin _ se s1) sh) <;> simp only [tLeB_eq]
  | @findM _ t0 _ l p ihp =>
    show (match evalExprLev sh (eraseLoopsE l) with
        | some sl => match evalCompLev 0 false (EnvLevShp.cons (t := t0) sl sh) (pqPrimToSigDdhC (eraseLoopsC p)) with | some _ => some sl | none => none
        | none => none) =
      obind (elRecA l sh) fun sl => omap (clRecA p (EnvLevShp.cons (t := t0) sl sh)) fun _ => sl
    rw [elRecA_eq l sh]; cases elRecA l sh with
    | none => rfl
    | some sl => dsimp only [obind]; rw [ihp (EnvLevShp.cons (t := t0) sl sh)]; cases clRecA p (EnvLevShp.cons (t := t0) sl sh) <;> rfl
  | @anyM _ t0 _ l p ihp =>
    show (match evalExprLev sh (eraseLoopsE l) with
        | some sl => match evalCompLev 0 false (EnvLevShp.cons (t := t0) sl sh) (pqPrimToSigDdhC (eraseLoopsC p)) with | some _ => some () | none => none
        | none => none) =
      obind (elRecA l sh) fun sl => omap (clRecA p (EnvLevShp.cons (t := t0) sl sh)) fun _ => ()
    rw [elRecA_eq l sh]; cases elRecA l sh with
    | none => rfl
    | some sl => dsimp only [obind]; rw [ihp (EnvLevShp.cons (t := t0) sl sh)]; cases clRecA p (EnvLevShp.cons (t := t0) sl sh) <;> rfl
  | @mapM _ t0 _ _ l f ihf =>
    show (match evalExprLev sh (eraseLoopsE l) with
        | some sl => match evalCompLev 0 false (EnvLevShp.cons (t := t0) sl sh) (pqPrimToSigDdhC (eraseLoopsC f)) with | some sf => some sf | none => none
        | none => none) =
      obind (elRecA l sh) fun sl => omap (clRecA f (EnvLevShp.cons (t := t0) sl sh)) fun sf => sf
    rw [elRecA_eq l sh]; cases elRecA l sh with
    | none => rfl
    | some sl => dsimp only [obind]; rw [ihf (EnvLevShp.cons (t := t0) sl sh)]; cases clRecA f (EnvLevShp.cons (t := t0) sl sh) <;> rfl
  | @consumeFirstM _ t0 _ l p mk ihp =>
    show (match evalExprLev sh (eraseLoopsE l) with
        | some sl => match evalCompLev 0 false (EnvLevShp.cons (t := t0) sl sh) (pqPrimToSigDdhC (eraseLoopsC p)),
            evalExprLev (EnvLevShp.cons (t := t0) sl sh) (eraseLoopsE mk) with
          | some _, some sm => some ((), tyLevJoin _ sl sm) | _, _ => none
        | none => none) =
      obind (elRecA l sh) fun sl => obind (clRecA p (EnvLevShp.cons (t := t0) sl sh)) fun _ => omap (elRecA mk (EnvLevShp.cons (t := t0) sl sh)) fun sm => ((), tJoin _ sl sm)
    rw [elRecA_eq l sh]; cases elRecA l sh with
    | none => rfl
    | some sl =>
      dsimp only [obind]; rw [ihp (EnvLevShp.cons (t := t0) sl sh), elRecA_eq mk (EnvLevShp.cons (t := t0) sl sh)]
      cases clRecA p (EnvLevShp.cons (t := t0) sl sh) <;> cases elRecA mk (EnvLevShp.cons (t := t0) sl sh) <;> simp only [omap, tJoin_eq]
  | @foldM _ t0 u0 K l z f ihf =>
    have hR : clRecA (.foldM K l z f) sh =
      obind (elRecA l sh) fun sl => obind (elRecA z sh) fun sz =>
        obind (clRecA f (EnvLevShp.cons (t := t0) sl (.cons sz sh))) fun s1 =>
          let inv := tJoin u0 sz s1
          obind (clRecA f (EnvLevShp.cons (t := t0) sl (.cons inv sh))) fun s2 => if tLeB u0 s2 inv then some inv else none := rfl
    dsimp only [eraseLoopsC, pqPrimToSigDdhC, evalCompLev]; rw [hR, elRecA_eq l sh, elRecA_eq z sh]
    cases elRecA l sh with
    | none => rfl
    | some sl => cases elRecA z sh with
      | none => rfl
      | some sz =>
        dsimp only [obind]; rw [ihf (EnvLevShp.cons (t := t0) sl (.cons sz sh))]
        cases clRecA f (EnvLevShp.cons (t := t0) sl (.cons sz sh)) with
        | none => rfl
        | some s1 =>
          dsimp only [obind]; rw [tJoin_eq, ihf (EnvLevShp.cons (t := t0) sl (.cons (tJoin u0 sz s1) sh))]
          cases clRecA f (EnvLevShp.cons (t := t0) sl (.cons (tJoin u0 sz s1) sh)) <;> simp only [tLeB_eq]

private theorem clRecA_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t) (sh : EnvLevShp Δ) :
    clRecA (compRename r c) sh = clRecA c (pullLev r sh) := by
  induction c generalizing Δ with
  | ret e => exact elRecA_rename r e sh
  | sample _ e => exact omap_congr (elRecA_rename r e sh)
  | query _ e => exact obind_congr (elRecA_rename r e sh) fun _ => rfl
  | bind _ _ ihc ihk =>
    exact obind_congr (ihc r sh) fun sc =>
      (ihk (SignalPqxdh.AtomicLift.liftRen r) (.cons sc sh)).trans (by rw [pullLev_liftRen]; rfl)
  | ite b _ _ ihc ihd =>
    exact obind_congr (elRecA_rename r b sh) fun _ => obind_congr (ihc r sh) fun _ => omap_congr (ihd r sh)
  | caseOpt e _ _ ihn ihs =>
    exact obind_congr (elRecA_rename r e sh) fun se => obind_congr (ihn r sh) fun _ =>
      omap_congr ((ihs (SignalPqxdh.AtomicLift.liftRen r) (.cons se sh)).trans (by rw [pullLev_liftRen]; rfl))
  | caseSum e _ _ ihl ihr =>
    exact obind_congr (elRecA_rename r e sh) fun se =>
      obind_congr ((ihl (SignalPqxdh.AtomicLift.liftRen r) (.cons se.1 sh)).trans (by rw [pullLev_liftRen]; rfl)) fun _ =>
      omap_congr ((ihr (SignalPqxdh.AtomicLift.liftRen r) (.cons se.2 sh)).trans (by rw [pullLev_liftRen]; rfl))
  | iter _ e _ ihb =>
    refine obind_congr (elRecA_rename r e sh) fun se => ?_
    refine obind_congr ((ihb (SignalPqxdh.AtomicLift.liftRen r) (.cons se sh)).trans (by rw [pullLev_liftRen]; rfl)) fun s1 => ?_
    exact obind_congr ((ihb (SignalPqxdh.AtomicLift.liftRen r) (.cons (tJoin _ se s1) sh)).trans (by rw [pullLev_liftRen]; rfl)) fun _ => rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    exact obind_congr (elRecA_rename r l sh) fun sl =>
      omap_congr ((ihp (SignalPqxdh.AtomicLift.liftRen r) (.cons sl sh)).trans (by rw [pullLev_liftRen]; rfl))
  | consumeFirstM _ l _ mk ihp =>
    exact obind_congr (elRecA_rename r l sh) fun sl =>
      obind_congr ((ihp (SignalPqxdh.AtomicLift.liftRen r) (.cons sl sh)).trans (by rw [pullLev_liftRen]; rfl)) fun _ =>
      omap_congr ((elRecA_rename (SignalPqxdh.AtomicLift.liftRen r) mk (.cons sl sh)).trans (by rw [pullLev_liftRen]))
  | foldM _ l z _ ihf =>
    refine obind_congr (elRecA_rename r l sh) fun sl => obind_congr (elRecA_rename r z sh) fun sz => ?_
    refine obind_congr ((ihf (SignalPqxdh.AtomicLift.liftRen (SignalPqxdh.AtomicLift.liftRen r))
      (.cons sl (.cons sz sh))).trans (by rw [pullLev_liftRen, pullLev_liftRen]; rfl)) fun s1 => ?_
    exact obind_congr ((ihf (SignalPqxdh.AtomicLift.liftRen (SignalPqxdh.AtomicLift.liftRen r))
      (.cons sl (.cons (tJoin _ sz s1) sh))).trans (by rw [pullLev_liftRen, pullLev_liftRen]; rfl)) fun _ => rfl

private theorem clRecA_mapComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (sh : EnvLevShp (embedCtx Γ)) :
    clRecA (mapComp tlPrimKeyInd c) sh = clRecL c sh := by
  induction c with
  | ret e => exact elRecA_mapExpr e sh
  | sample s _ => cases s <;> rfl
  | query g e =>
    cases g <;> first
      | exact obind_congr (elRecA_mapExpr e sh) fun _ => rfl
      | rfl
  | bind _ _ ihc ihk => exact obind_congr (ihc sh) fun sc => ihk (.cons sc sh)
  | ite b _ _ ihc ihd =>
    exact obind_congr (elRecA_mapExpr b sh) fun _ => obind_congr (ihc sh) fun sc =>
      obind_congr (ihd sh) fun sd => congrArg some (ltJoin_eq _ sc sd)
  | caseOpt e _ _ ihn ihs =>
    exact obind_congr (elRecA_mapExpr e sh) fun se => obind_congr (ihn sh) fun sn =>
      obind_congr (ihs (.cons se sh)) fun ss => congrArg some (ltJoin_eq _ sn ss)
  | caseSum e _ _ ihl ihr =>
    exact obind_congr (elRecA_mapExpr e sh) fun se => obind_congr (ihl (.cons se.1 sh)) fun sl =>
      obind_congr (ihr (.cons se.2 sh)) fun sr => congrArg some (ltJoin_eq _ sl sr)
  | iter _ e _ ihb =>
    refine obind_congr (elRecA_mapExpr e sh) fun se => obind_congr (ihb (.cons se sh)) fun s1 => ?_
    rw [ltJoin_eq]
    exact obind_congr (ihb (.cons (ltJoin _ se s1) sh)) fun s2 => by rw [ltLeB_eq]
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    exact obind_congr (elRecA_mapExpr l sh) fun sl => omap_congr (ihp (.cons sl sh))
  | consumeFirstM _ l _ mk ihp =>
    exact obind_congr (elRecA_mapExpr l sh) fun sl => obind_congr (ihp (.cons sl sh)) fun _ =>
      obind_congr (elRecA_mapExpr mk (.cons sl sh)) fun sm => congrArg (fun x => some ((), x)) (ltJoin_eq _ sl sm)
  | foldM _ l z _ ihf =>
    refine obind_congr (elRecA_mapExpr l sh) fun sl => obind_congr (elRecA_mapExpr z sh) fun sz => ?_
    refine obind_congr (ihf (.cons sl (.cons sz sh))) fun s1 => ?_
    rw [ltJoin_eq]
    exact obind_congr (ihf (.cons sl (.cons (ltJoin _ sz s1) sh))) fun s2 => by rw [ltLeB_eq]

private theorem clRecA_bind_fn {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (k : Comp pqAtomicOps pqPrimIface (t :: Γ) u) :
    clRecA (.bind c k) = fun sh => obind (clRecA c sh) fun sc => clRecA k (.cons sc sh) := rfl

private theorem clRecA_mapComp_fn {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    clRecA (mapComp tlPrimKeyInd c) = clRecL c := funext (clRecA_mapComp c)

private theorem clRecA_runAt2_fn {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b)
    (c : Comp pqAtomicOps pqPrimIface [a, b] t) :
    clRecA (runAt2 e1 e2 c) =
      fun sh => obind (elRecA e2 sh) fun s2 => obind (elRecA e1 sh) fun s1 => clRecA c (.cons s1 (.cons s2 .nil)) :=
  funext fun sh => by
    unfold runAt2
    exact obind_congr rfl fun s2 =>
      obind_congr ((elRecA_rename _ e1 (.cons s2 sh)).trans (by rw [pullLev_succ])) fun s1 =>
      clRecA_rename _ c (.cons s1 (.cons s2 sh))

private theorem clRecA_runAt3_fn {Γ : List (Ty pqAtomicSig)} {a b c0 t : Ty pqAtomicSig}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b) (e3 : Expr pqAtomicOps Γ c0)
    (body : Comp pqAtomicOps pqPrimIface [a, b, c0] t) :
    clRecA (runAt3 e1 e2 e3 body) =
      fun sh => obind (elRecA e3 sh) fun s3 => obind (elRecA e2 sh) fun s2 =>
        obind (elRecA e1 sh) fun s1 => clRecA body (.cons s1 (.cons s2 (.cons s3 .nil))) :=
  funext fun sh => by
    unfold runAt3
    have h2 : ∀ (s2 : TyLev b) (s3 : TyLev c0), pullLev (fun v => Var.succ (.succ v)) (.cons s2 (.cons s3 sh)) = sh := fun s2 s3 =>
      (pullLev_ext (fun v => Var.succ (.succ v)) (fun v => v) (.cons s2 (.cons s3 sh)) sh fun _ => rfl).trans (pullLev_id sh)
    exact obind_congr rfl fun s3 =>
      obind_congr ((elRecA_rename _ e2 (.cons s3 sh)).trans (by rw [pullLev_succ])) fun s2 =>
      obind_congr ((elRecA_rename _ e1 (.cons s2 (.cons s3 sh))).trans (by rw [h2])) fun s1 =>
      clRecA_rename _ body (.cons s1 (.cons s2 (.cons s3 sh)))

private theorem clRecA_runAt6_fn {Γ : List (Ty pqAtomicSig)} {a b c0 d e f t : Ty pqAtomicSig}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b) (e3 : Expr pqAtomicOps Γ c0)
    (e4 : Expr pqAtomicOps Γ d) (e5 : Expr pqAtomicOps Γ e) (e6 : Expr pqAtomicOps Γ f)
    (body : Comp pqAtomicOps pqPrimIface [a, b, c0, d, e, f] t) :
    clRecA (runAt6 e1 e2 e3 e4 e5 e6 body) =
      fun sh => obind (elRecA e6 sh) fun s6 => obind (elRecA e5 sh) fun s5 =>
        obind (elRecA e4 sh) fun s4 => obind (elRecA e3 sh) fun s3 =>
        obind (elRecA e2 sh) fun s2 => obind (elRecA e1 sh) fun s1 =>
        clRecA body (.cons s1 (.cons s2 (.cons s3 (.cons s4 (.cons s5 (.cons s6 .nil)))))) :=
  funext fun sh => by
    unfold runAt6
    have hp : ∀ {Δ'} (r : ∀ {u}, Var Γ u → Var Δ' u) (sh' : EnvLevShp Δ'),
        (∀ {u} (v : Var Γ u), envGet sh' (r v) = envGet sh v) → pullLev r sh' = sh :=
      fun r sh' h => (pullLev_ext r (fun v => v) sh' sh h).trans (pullLev_id sh)
    exact obind_congr rfl fun s6 =>
      obind_congr ((elRecA_rename _ e5 _).trans (congrArg (elRecA e5) (hp _ _ fun _ => rfl))) fun s5 =>
      obind_congr ((elRecA_rename _ e4 _).trans (congrArg (elRecA e4) (hp _ _ fun _ => rfl))) fun s4 =>
      obind_congr ((elRecA_rename _ e3 _).trans (congrArg (elRecA e3) (hp _ _ fun _ => rfl))) fun s3 =>
      obind_congr ((elRecA_rename _ e2 _).trans (congrArg (elRecA e2) (hp _ _ fun _ => rfl))) fun s2 =>
      obind_congr ((elRecA_rename _ e1 _).trans (congrArg (elRecA e1) (hp _ _ fun _ => rfl))) fun s1 =>
      clRecA_rename _ body _

private noncomputable def envLevCapOkRec : {Γ : List (Ty pqAtomicSig)} → EnvLevShp Γ → Bool
  | [], .nil => true
  | t :: _, .cons s sh => tCapOk t s && envLevCapOkRec sh

private theorem envLevCapOkRec_eq {Γ : List (Ty pqAtomicSig)} (sh : EnvLevShp Γ) :
    envLevCapOk sh = envLevCapOkRec sh := by
  induction sh with
  | nil => rfl
  | cons _ _ ih => simp only [envLevCapOk, envLevCapOkRec, tCapOk_eq, ih]

private theorem kiOkLev_of_fast {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : AuthMkSimDynXEval.EnvBShp Γ) (c : Comp pqAtomicOps pqPrimIface Γ t)
    (h1 : (clRecA c (envShpToLev sh)).isSome = true)
    (h2 : envLevCapOkRec (envShpToLev sh) = true) : kiOkLev sh c = true := by
  simp only [kiOkLev, clRecA_eq, envLevCapOkRec_eq, h1, h2, Bool.and_self]

/-! ### Part 2: Fast `@Expr.rec` / `@Comp.rec` for `kiOkMeta` -/

private structure EMeta where
  lnOk : Bool
  delta : ℕ
  sumCaps : ℕ
  okE : Bool
  nCaps : ℕ

private def isNatLitG? {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} : Expr O Γ t → Option ℕ
  | .nat k => some k
  | _ => none

private def emAdd (na nb : Option ℕ) (fa fb : EMeta) : EMeta :=
  let (ln, d) := match nb with
    | some k => (fa.lnOk, fa.delta + k)
    | none => match na with
      | some k => (fb.lnOk, k + fb.delta)
      | none => (false, fa.delta + fb.delta)
  ⟨ln, d, fa.sumCaps + fb.sumCaps, fa.okE && fb.okE, fa.nCaps + fb.nCaps⟩

private def emComb2 (a b : EMeta) : EMeta :=
  ⟨a.lnOk && b.lnOk, a.delta + b.delta, a.sumCaps + b.sumCaps, a.okE && b.okE, a.nCaps + b.nCaps⟩

private def emComb3 (a b c : EMeta) : EMeta :=
  ⟨a.lnOk && b.lnOk && c.lnOk, a.delta + b.delta + c.delta, a.sumCaps + b.sumCaps + c.sumCaps,
    a.okE && b.okE && c.okE, a.nCaps + b.nCaps + c.nCaps⟩

private noncomputable def emRec {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : EMeta :=
  @Expr.rec S O (fun _ _ _ => EMeta)
    (fun _ => ⟨true, 0, 0, true, 0⟩)
    ⟨true, 0, 0, true, 0⟩
    (fun _ => ⟨true, 0, 0, true, 0⟩)
    (fun n => ⟨true, 0, n, true, 0⟩)
    (fun a b fa fb => emAdd (isNatLitG? a) (isNatLitG? b) fa fb)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun k _ fa => ⟨false, fa.delta, k + fa.sumCaps, fa.okE, fa.nCaps⟩)
    (fun k _ fa => ⟨fa.lnOk, fa.delta, k + fa.sumCaps, fa.okE, fa.nCaps⟩)
    (fun k _ fa => ⟨fa.lnOk, fa.delta, k + fa.sumCaps, fa.okE, fa.nCaps⟩)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ fa => fa)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ _ _ fc fa fb => emComb3 fc fa fb)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ fa => fa)
    (fun _ fa => fa)
    (fun _ fa => fa)
    (fun _ fa => fa)
    ⟨true, 0, 0, true, 0⟩
    (fun _ fa => fa)
    (fun _ _ _ fe fn fs => emComb3 fe fn fs)
    (fun _ _ _ fe fl fr => emComb3 fe fl fr)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ _ fa => fa)
    ⟨true, 0, 0, true, 0⟩
    (fun _ _ fx fl => ⟨fx.lnOk && fl.lnOk, fx.delta + fl.delta + 1, fx.sumCaps + fl.sumCaps,
      fx.okE && fl.okE, fx.nCaps + fl.nCaps⟩)
    (fun _ fl => fl)
    (fun _ _ fn fl => emComb2 fn fl)
    (fun _ _ _ fa fb => ⟨fa.lnOk && fb.lnOk, fa.delta + fb.delta, fa.sumCaps + fb.sumCaps,
      false, fa.nCaps + fb.nCaps⟩)
    (fun _ _ _ fl fp => ⟨fl.lnOk && fp.lnOk, fl.delta + fp.delta, fl.sumCaps + fp.sumCaps,
      fl.okE && fp.okE, (fl.nCaps + fp.nCaps) + 1⟩)
    (fun _ _ _ fl fp => ⟨fl.lnOk && fp.lnOk, fl.delta + fp.delta, fl.sumCaps + fp.sumCaps,
      fl.okE && fp.okE, (fl.nCaps + fp.nCaps) + 1⟩)
    (fun _ _ _ fl ff => ⟨fl.lnOk && ff.lnOk, fl.delta + ff.delta, fl.sumCaps + ff.sumCaps,
      fl.okE && ff.okE, (fl.nCaps + ff.nCaps) + 1⟩)
    (fun _ _ _ _ fl fz ff => ⟨fl.lnOk && fz.lnOk && ff.lnOk, fl.delta + fz.delta,
      fl.sumCaps + fz.sumCaps + ff.sumCaps, fl.okE && fz.okE && ff.okE && (ff.delta == 0),
      (fl.nCaps + fz.nCaps + ff.nCaps) + 1⟩)
    (fun _ fa => fa)
    (fun _ _ fm fi => emComb2 fm fi)
    (fun _ _ _ fm fi fa => emComb3 fm fi fa)
    Γ t e

private theorem isNatLitG?_erase {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : isNatLit? (eraseLoopsE e) = isNatLitG? e := by cases e <;> rfl
private theorem isNatLitG?_rename {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (r : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) :
    isNatLitG? (exprRename r e) = isNatLitG? e := by cases e <;> rfl
private theorem isNatLitG?_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    isNatLitG? (mapExpr e) = isNatLitG? e := by
  cases e with
  | op o _ =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> rfl
  | _ => rfl

private theorem emRec_atom_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    emRec e =
      ⟨exprLNOk (eraseLoopsE e), exprDelta (eraseLoopsE e), sumCapsExpr (eraseLoopsE e),
        exprOkE (eraseLoopsE e), (exprLoopCaps (eraseLoopsE e)).length⟩ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb =>
    change emAdd (isNatLitG? a) (isNatLitG? b) (emRec a) (emRec b) = _
    rw [iha, ihb]
    simp only [emAdd, eraseLoopsE, exprLNOk, exprDelta, sumCapsExpr, exprOkE, exprLoopCaps,
      List.length_append, isNatLitG?_erase]
    cases isNatLitG? b <;> cases isNatLitG? a <;> rfl
  | _ =>
    dsimp only [emRec] at *
    simp only [*, eraseLoopsE, exprLNOk, exprDelta, sumCapsExpr, exprOkE,
      exprLoopCaps, Nat.zero_mul, Nat.add_zero, Nat.zero_add, List.length_cons, List.length_append]
    first | done | rfl

private theorem emRec_rename {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (r : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) :
    emRec (exprRename r e) = emRec e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb =>
    change emAdd (isNatLitG? (exprRename r a)) (isNatLitG? (exprRename r b))
      (emRec (exprRename r a)) (emRec (exprRename r b)) =
      emAdd (isNatLitG? a) (isNatLitG? b) (emRec a) (emRec b)
    rw [isNatLitG?_rename, isNatLitG?_rename, iha, ihb]
  | _ => dsimp only [exprRename, emRec] at *; simp only [*]

private theorem emRec_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    emRec (mapExpr e) = emRec e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb =>
    change emAdd (isNatLitG? (mapExpr a)) (isNatLitG? (mapExpr b))
      (emRec (mapExpr a)) (emRec (mapExpr b)) =
      emAdd (isNatLitG? a) (isNatLitG? b) (emRec a) (emRec b)
    rw [isNatLitG?_mapExpr, isNatLitG?_mapExpr, iha, ihb]
  | op o _ ih =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> exact ih
  | _ => dsimp only [mapExpr, emRec] at *; simp only [*]

private def chkEM (cs : List LoopCapTag) (m : EMeta) : Option (ℕ × ℕ × List LoopCapTag) :=
  if m.lnOk && m.okE && decide (m.nCaps ≤ cs.length) then
    some (m.sumCaps, m.delta, cs.drop m.nCaps)
  else none

private def cmBind (a : Option (ℕ × ℕ × List LoopCapTag))
    (k : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)) : Option (ℕ × ℕ × List LoopCapTag) :=
  match a with
  | some (sa, da, cs1) =>
    match k cs1 with
    | some (sb, db, cs2) => some (sa + sb, da + db, cs2)
    | none => none
  | none => none

private def cmBind3 (a : Option (ℕ × ℕ × List LoopCapTag))
    (k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)) : Option (ℕ × ℕ × List LoopCapTag) :=
  match a with
  | some (sa, da, cs1) =>
    match k1 cs1 with
    | some (sb, db, cs2) =>
      match k2 cs2 with
      | some (sc, dc, cs3) => some (sa + sb + sc, da + db + dc, cs3)
      | none => none
    | none => none
  | none => none

private def cmBindMul (a : Option (ℕ × ℕ × List LoopCapTag))
    (k : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)) : Option (ℕ × ℕ × List LoopCapTag) :=
  match a with
  | some (sa, da, cs1) =>
    match k cs1 with
    | some (sb, db, cs2) => some (sa + sb, da + 330 * db, cs2)
    | none => none
  | none => none

private def cmBind3Mul (a : Option (ℕ × ℕ × List LoopCapTag))
    (k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)) : Option (ℕ × ℕ × List LoopCapTag) :=
  match a with
  | some (sa, da, cs1) =>
    match k1 cs1 with
    | some (sb, db, cs2) =>
      match k2 cs2 with
      | some (sc, dc, cs3) => some (sa + sb + sc, da + db + 330 * dc, cs3)
      | none => none
    | none => none
  | none => none

private def legSampCap : _root_.SignalPqxdh.LegacyCosted.PSamp → ℕ
  | .index N => N
  | _ => 0

private noncomputable def legPrimMeta {Γ : List (Ty pqSig)} (g : _root_.SignalPqxdh.LegacyCosted.PTag)
    (e : Expr pqxdhOps Γ g.dom) (cs : List LoopCapTag) : Option (ℕ × ℕ × List LoopCapTag) :=
  match g with
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .sigSign _ | .sigVerify _ | .kemKeyGen | .kemEncaps | .kemDecaps | .hkdfDerive96 _ =>
    chkEM cs (emRec e)
  | _ => some (0, 0, cs)

private noncomputable def cmRecA {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag) :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps pqPrimIface
    (fun _ _ _ => List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag))
    (fun e cs => chkEM cs (emRec e))
    (fun _ _ fc fk cs => cmBind (fc cs) fk)
    (fun b _ _ fc fd cs => cmBind3 (chkEM cs (emRec b)) fc fd)
    (fun e _ _ fn fs cs => cmBind3 (chkEM cs (emRec e)) fn fs)
    (fun e _ _ fl fr cs => cmBind3 (chkEM cs (emRec e)) fl fr)
    (fun s e cs => match chkEM cs (emRec e) with
      | some (sc, d, r) => some (sampIdxCap s + sc, d, r)
      | none => none)
    (fun _ e cs => chkEM cs (emRec e))
    (fun _ e _ fb cs => match cs with
      | .hCap :: cs' => cmBindMul (chkEM cs' (emRec e)) fb
      | _ => none)
    (fun _ l _ fp cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) fp
      | [] => none)
    (fun _ l _ fp cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) fp
      | [] => none)
    (fun _ l _ ff cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) ff
      | [] => none)
    (fun _ l _ mk fp cs => match cs with
      | _ :: cs' => cmBind3 (chkEM cs' (emRec l)) fp (fun cs2 => chkEM cs2 (emRec mk))
      | [] => none)
    (fun _ l z _ ff cs => match cs with
      | .hCap :: cs' => cmBind3Mul (chkEM cs' (emRec l)) (fun cs1 => chkEM cs1 (emRec z)) ff
      | _ => none)
    Γ t c

private noncomputable def cmRecL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag) :=
  @Comp.rec pqSig _ _ pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
    (fun _ _ _ => List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag))
    (fun e cs => chkEM cs (emRec e))
    (fun _ _ fc fk cs => cmBind (fc cs) fk)
    (fun b _ _ fc fd cs => cmBind3 (chkEM cs (emRec b)) fc fd)
    (fun e _ _ fn fs cs => cmBind3 (chkEM cs (emRec e)) fn fs)
    (fun e _ _ fl fr cs => cmBind3 (chkEM cs (emRec e)) fl fr)
    (fun s _ cs => some (legSampCap s, 0, cs))
    (fun g e cs => legPrimMeta g e cs)
    (fun _ e _ fb cs => match cs with
      | .hCap :: cs' => cmBindMul (chkEM cs' (emRec e)) fb
      | _ => none)
    (fun _ l _ fp cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) fp
      | [] => none)
    (fun _ l _ fp cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) fp
      | [] => none)
    (fun _ l _ ff cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) ff
      | [] => none)
    (fun _ l _ mk fp cs => match cs with
      | _ :: cs' => cmBind3 (chkEM cs' (emRec l)) fp (fun cs2 => chkEM cs2 (emRec mk))
      | [] => none)
    (fun _ l z _ ff cs => match cs with
      | .hCap :: cs' => cmBind3Mul (chkEM cs' (emRec l)) (fun cs1 => chkEM cs1 (emRec z)) ff
      | _ => none)
    Γ t c

private theorem chkEM_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) {cs rest : List LoopCapTag} {sc d : ℕ}
    (h : chkEM cs (emRec e) = some (sc, d, rest)) :
    exprLNOk (eraseLoopsE e) = true ∧ sumCapsExpr (eraseLoopsE e) = sc ∧
      chkE cs (eraseLoopsE e) = some (d, rest) := by
  rw [emRec_atom_eq] at h
  dsimp only [chkEM, chkE] at h ⊢
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true] at hc
    simp only [hc.1.2, hc.2, Bool.and_self, ↓reduceIte]
    exact ⟨hc.1.1, trivial, trivial⟩
  · cases h

private theorem cmBind_eq_some {a : Option (ℕ × ℕ × List LoopCapTag)}
    {k : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)} {sc d : ℕ} {rest : List LoopCapTag}
    (h : cmBind a k = some (sc, d, rest)) :
    ∃ sa da cs1 sb db, a = some (sa, da, cs1) ∧ k cs1 = some (sb, db, rest) ∧ sc = sa + sb ∧ d = da + db := by
  dsimp only [cmBind] at h
  rcases a with _ | ⟨sa, da, cs1⟩; · cases h
  dsimp only at h
  rcases hk : k cs1 with _ | ⟨sb, db, cs2⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact ⟨sa, da, cs1, sb, db, rfl, hk, rfl, rfl⟩

private theorem cmBind3_eq_some {a : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)} {sc d : ℕ} {rest : List LoopCapTag}
    (h : cmBind3 a k1 k2 = some (sc, d, rest)) :
    ∃ sa da cs1 sb db cs2 sc0 dc,
      a = some (sa, da, cs1) ∧ k1 cs1 = some (sb, db, cs2) ∧ k2 cs2 = some (sc0, dc, rest) ∧
      sc = sa + sb + sc0 ∧ d = da + db + dc := by
  dsimp only [cmBind3] at h
  rcases a with _ | ⟨sa, da, cs1⟩; · cases h
  dsimp only at h
  rcases h1 : k1 cs1 with _ | ⟨sb, db, cs2⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; dsimp only at h
    rcases h2 : k2 cs2 with _ | ⟨sc0, dc, cs3⟩
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h; exact ⟨sa, da, cs1, sb, db, cs2, sc0, dc, rfl, h1, h2, rfl, rfl⟩

private theorem cmBindMul_eq_some {a : Option (ℕ × ℕ × List LoopCapTag)}
    {k : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)} {sc d : ℕ} {rest : List LoopCapTag}
    (h : cmBindMul a k = some (sc, d, rest)) :
    ∃ sa da cs1 sb db, a = some (sa, da, cs1) ∧ k cs1 = some (sb, db, rest) ∧ sc = sa + sb ∧ d = da + 330 * db := by
  dsimp only [cmBindMul] at h
  rcases a with _ | ⟨sa, da, cs1⟩; · cases h
  dsimp only at h
  rcases hk : k cs1 with _ | ⟨sb, db, cs2⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact ⟨sa, da, cs1, sb, db, rfl, hk, rfl, rfl⟩

private theorem cmBind3Mul_eq_some {a : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)} {sc d : ℕ} {rest : List LoopCapTag}
    (h : cmBind3Mul a k1 k2 = some (sc, d, rest)) :
    ∃ sa da cs1 sb db cs2 sc0 dc,
      a = some (sa, da, cs1) ∧ k1 cs1 = some (sb, db, cs2) ∧ k2 cs2 = some (sc0, dc, rest) ∧
      sc = sa + sb + sc0 ∧ d = da + db + 330 * dc := by
  dsimp only [cmBind3Mul] at h
  rcases a with _ | ⟨sa, da, cs1⟩; · cases h
  dsimp only at h
  rcases h1 : k1 cs1 with _ | ⟨sb, db, cs2⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; dsimp only at h
    rcases h2 : k2 cs2 with _ | ⟨sc0, dc, cs3⟩
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h; exact ⟨sa, da, cs1, sb, db, cs2, sc0, dc, rfl, h1, h2, rfl, rfl⟩

private theorem cmBind_congr {a1 a2 : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)}
    (ha : a1 = a2) (hk : ∀ cs, k1 cs = k2 cs) : cmBind a1 k1 = cmBind a2 k2 := by
  rw [ha]; rcases a2 with _ | ⟨_, _, cs1⟩; · rfl
  simp only [cmBind, hk cs1]

private theorem cmBind3_congr {a1 a2 : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k1' k2 k2' : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)}
    (ha : a1 = a2) (h1 : ∀ cs, k1 cs = k1' cs) (h2 : ∀ cs, k2 cs = k2' cs) :
    cmBind3 a1 k1 k2 = cmBind3 a2 k1' k2' := by
  rw [ha]; rcases a2 with _ | ⟨_, _, cs1⟩; · rfl
  dsimp only [cmBind3]; rw [h1 cs1]
  rcases k1' cs1 with _ | ⟨_, _, cs2⟩; · rfl
  dsimp only; rw [h2 cs2]

private theorem cmBindMul_congr {a1 a2 : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)}
    (ha : a1 = a2) (hk : ∀ cs, k1 cs = k2 cs) : cmBindMul a1 k1 = cmBindMul a2 k2 := by
  rw [ha]; rcases a2 with _ | ⟨_, _, cs1⟩; · rfl
  simp only [cmBindMul, hk cs1]

private theorem cmBind3Mul_congr {a1 a2 : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k1' k2 k2' : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)}
    (ha : a1 = a2) (h1 : ∀ cs, k1 cs = k1' cs) (h2 : ∀ cs, k2 cs = k2' cs) :
    cmBind3Mul a1 k1 k2 = cmBind3Mul a2 k1' k2' := by
  rw [ha]; rcases a2 with _ | ⟨_, _, cs1⟩; · rfl
  dsimp only [cmBind3Mul]; rw [h1 cs1]
  rcases k1' cs1 with _ | ⟨_, _, cs2⟩; · rfl
  dsimp only; rw [h2 cs2]

private theorem cmRecA_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) {cs rest : List LoopCapTag} {sc d : ℕ}
    (h : cmRecA c cs = some (sc, d, rest)) :
    compLNOk (pqPrimToSigDdhC (eraseLoopsC c)) = true ∧
    sumCapsComp (pqPrimToSigDdhC (eraseLoopsC c)) = sc ∧
    compMetaOk cs (eraseLoopsC c) = some (d, rest) := by
  induction c generalizing cs rest sc d with
  | ret e | query _ e =>
    obtain ⟨h1, h2, h3⟩ := chkEM_sound e h; exact ⟨h1, h2, h3⟩
  | sample s e =>
    change (match chkEM cs (emRec e) with | some (sc, d, r) => some (sampIdxCap s + sc, d, r) | none => none) = _ at h
    rcases he : chkEM cs (emRec e) with _ | ⟨sc0, d0, r0⟩
    · rw [he] at h; cases h
    · rw [he] at h; cases h
      obtain ⟨h1, h2, h3⟩ := chkEM_sound e he
      exact ⟨h1, by simp only [eraseLoopsC, pqPrimToSigDdhC, sumCapsComp, h2], h3⟩
  | bind c k ihc ihk =>
    change cmBind (cmRecA c cs) (cmRecA k) = _ at h
    obtain ⟨sa, da, cs1, sb, db, hc, hk, rfl, rfl⟩ := cmBind_eq_some h
    obtain ⟨l1, s1, m1⟩ := ihc hc; obtain ⟨l2, s2, m2⟩ := ihk hk
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l1, l2, s1, s2, m1,
      Option.bind_some, m2, Option.map_some, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | ite b c d0 ihc ihd | caseOpt b c d0 ihc ihd | caseSum b c d0 ihc ihd =>
    change cmBind3 (chkEM cs (emRec b)) (cmRecA c) (cmRecA d0) = _ at h
    obtain ⟨sa, da, cs1, sb, db, cs2, sc0, dc, hb, hc, hd, rfl, rfl⟩ := cmBind3_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound b hb
    obtain ⟨l1, s1, m1⟩ := ihc hc; obtain ⟨l2, s2, m2⟩ := ihd hd
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, l2, s0, s1, s2,
      m0, Option.bind_some, m1, m2, Option.map_some, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | iter _ e b ihb =>
    rcases cs with _ | ⟨t0, cs'⟩; · cases h
    cases t0 <;> try cases h
    change cmBindMul (chkEM cs' (emRec e)) (cmRecA b) = _ at h
    obtain ⟨sa, da, cs1, sb, db, he, hb, rfl, rfl⟩ := cmBindMul_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound e he; obtain ⟨l1, s1, m1⟩ := ihb hb
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, s0, s1,
      m0, Option.bind_some, m1, Option.map_some, Nat.zero_add, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | findM _ l p ihp | anyM _ l p ihp | mapM _ l p ihp =>
    rcases cs with _ | ⟨t0, cs'⟩; · cases h
    change cmBind (chkEM cs' (emRec l)) (cmRecA p) = _ at h
    obtain ⟨sa, da, cs1, sb, db, hl, hp, rfl, rfl⟩ := cmBind_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound l hl; obtain ⟨l1, s1, m1⟩ := ihp hp
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, s0, s1,
      m0, Option.bind_some, m1, Option.map_some, Nat.zero_add, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | consumeFirstM _ l p mk ihp =>
    rcases cs with _ | ⟨t0, cs'⟩; · cases h
    change cmBind3 (chkEM cs' (emRec l)) (cmRecA p) (fun cs2 => chkEM cs2 (emRec mk)) = _ at h
    obtain ⟨sa, da, cs1, sb, db, cs2, sc0, dc, hl, hp, hm, rfl, rfl⟩ := cmBind3_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound l hl
    obtain ⟨l1, s1, m1⟩ := ihp hp
    obtain ⟨l2, s2, m2⟩ := chkEM_sound mk hm
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, l2, s0, s1, s2,
      m0, Option.bind_some, m1, m2, Option.map_some, Nat.zero_add, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | foldM _ l z f ihf =>
    rcases cs with _ | ⟨t0, cs'⟩; · cases h
    cases t0 <;> try cases h
    change cmBind3Mul (chkEM cs' (emRec l)) (fun cs1 => chkEM cs1 (emRec z)) (cmRecA f) = _ at h
    obtain ⟨sa, da, cs1, sb, db, cs2, sc0, dc, hl, hz, hf, rfl, rfl⟩ := cmBind3Mul_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound l hl
    obtain ⟨l1, s1, m1⟩ := chkEM_sound z hz
    obtain ⟨l2, s2, m2⟩ := ihf hf
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, l2, s0, s1, s2,
      m0, Option.bind_some, m1, m2, Option.map_some, Nat.zero_add, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩

private theorem cmRecA_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t) (cs : List LoopCapTag) :
    cmRecA (compRename r c) cs = cmRecA c cs := by
  induction c generalizing Δ cs with
  | ret e | query _ e => exact congrArg (chkEM cs) (emRec_rename r e)
  | sample s e =>
    change (match chkEM cs (emRec (exprRename r e)) with | some (sc, d, r0) => some (sampIdxCap s + sc, d, r0) | none => none) = _
    rw [emRec_rename]; rfl
  | bind _ _ ihc ihk => exact cmBind_congr (ihc _ cs) (fun cs1 => ihk _ cs1)
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    exact cmBind3_congr (congrArg (chkEM cs) (emRec_rename r b)) (fun cs1 => ihc _ cs1) (fun cs2 => ihd _ cs2)
  | iter _ e _ ihb =>
    rcases cs with _ | ⟨t0, cs'⟩; · rfl
    cases t0 <;> try rfl
    exact cmBindMul_congr (congrArg (chkEM cs') (emRec_rename r e)) (fun cs1 => ihb _ cs1)
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    rcases cs with _ | ⟨_, cs'⟩; · rfl
    exact cmBind_congr (congrArg (chkEM cs') (emRec_rename r l)) (fun cs1 => ihp _ cs1)
  | consumeFirstM _ l _ mk ihp =>
    rcases cs with _ | ⟨_, cs'⟩; · rfl
    exact cmBind3_congr (congrArg (chkEM cs') (emRec_rename r l)) (fun cs1 => ihp _ cs1)
      (fun cs2 => congrArg (chkEM cs2) (emRec_rename _ mk))
  | foldM _ l z _ ihf =>
    rcases cs with _ | ⟨t0, cs'⟩; · rfl
    cases t0 <;> try rfl
    exact cmBind3Mul_congr (congrArg (chkEM cs') (emRec_rename r l))
      (fun cs1 => congrArg (chkEM cs1) (emRec_rename r z)) (fun cs2 => ihf _ cs2)

private theorem cmRecA_mapComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (cs : List LoopCapTag) :
    cmRecA (mapComp tlPrimKeyInd c) cs = cmRecL c cs := by
  induction c generalizing cs with
  | ret e => exact congrArg (chkEM cs) (emRec_mapExpr e)
  | sample s _ => cases s <;> rfl
  | query g e =>
    cases g <;> first
      | exact congrArg (chkEM cs) (emRec_mapExpr e)
      | rfl
  | bind _ _ ihc ihk => exact cmBind_congr (ihc cs) ihk
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    exact cmBind3_congr (congrArg (chkEM cs) (emRec_mapExpr b)) ihc ihd
  | iter _ e _ ihb =>
    rcases cs with _ | ⟨t0, cs'⟩; · rfl
    cases t0 <;> try rfl
    exact cmBindMul_congr (congrArg (chkEM cs') (emRec_mapExpr e)) ihb
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    rcases cs with _ | ⟨_, cs'⟩; · rfl
    exact cmBind_congr (congrArg (chkEM cs') (emRec_mapExpr l)) ihp
  | consumeFirstM _ l _ mk ihp =>
    rcases cs with _ | ⟨_, cs'⟩; · rfl
    exact cmBind3_congr (congrArg (chkEM cs') (emRec_mapExpr l)) ihp
      (fun cs2 => congrArg (chkEM cs2) (emRec_mapExpr mk))
  | foldM _ l z _ ihf =>
    rcases cs with _ | ⟨t0, cs'⟩; · rfl
    cases t0 <;> try rfl
    exact cmBind3Mul_congr (congrArg (chkEM cs') (emRec_mapExpr l))
      (fun cs1 => congrArg (chkEM cs1) (emRec_mapExpr z)) ihf

private theorem cmRecA_bind_fn {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (k : Comp pqAtomicOps pqPrimIface (t :: Γ) u) :
    cmRecA (.bind c k) = fun cs => cmBind (cmRecA c cs) (cmRecA k) := rfl

private theorem cmRecA_mapComp_fn {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    cmRecA (mapComp tlPrimKeyInd c) = cmRecL c := funext (cmRecA_mapComp c)

private theorem cmRecA_runAt2_fn {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b)
    (c : Comp pqAtomicOps pqPrimIface [a, b] t) :
    cmRecA (runAt2 e1 e2 c) =
      fun cs => cmBind (chkEM cs (emRec e2)) fun cs1 =>
        cmBind (chkEM cs1 (emRec e1)) fun cs2 => cmRecA c cs2 :=
  funext fun cs => by
    unfold runAt2
    exact cmBind_congr rfl fun cs1 =>
      cmBind_congr (congrArg (chkEM cs1) (emRec_rename _ e1)) fun cs2 => cmRecA_rename _ c cs2

private theorem cmRecA_runAt3_fn {Γ : List (Ty pqAtomicSig)} {a b c0 t : Ty pqAtomicSig}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b) (e3 : Expr pqAtomicOps Γ c0)
    (body : Comp pqAtomicOps pqPrimIface [a, b, c0] t) :
    cmRecA (runAt3 e1 e2 e3 body) =
      fun cs => cmBind (chkEM cs (emRec e3)) fun cs1 =>
        cmBind (chkEM cs1 (emRec e2)) fun cs2 =>
        cmBind (chkEM cs2 (emRec e1)) fun cs3 => cmRecA body cs3 :=
  funext fun cs => by
    unfold runAt3
    exact cmBind_congr rfl fun cs1 =>
      cmBind_congr (congrArg (chkEM cs1) (emRec_rename _ e2)) fun cs2 =>
      cmBind_congr (congrArg (chkEM cs2) (emRec_rename _ e1)) fun cs3 =>
      cmRecA_rename _ body cs3

private theorem cmRecA_runAt6_fn {Γ : List (Ty pqAtomicSig)} {a b c0 d e f t : Ty pqAtomicSig}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b) (e3 : Expr pqAtomicOps Γ c0)
    (e4 : Expr pqAtomicOps Γ d) (e5 : Expr pqAtomicOps Γ e) (e6 : Expr pqAtomicOps Γ f)
    (body : Comp pqAtomicOps pqPrimIface [a, b, c0, d, e, f] t) :
    cmRecA (runAt6 e1 e2 e3 e4 e5 e6 body) =
      fun cs => cmBind (chkEM cs (emRec e6)) fun cs1 =>
        cmBind (chkEM cs1 (emRec e5)) fun cs2 =>
        cmBind (chkEM cs2 (emRec e4)) fun cs3 =>
        cmBind (chkEM cs3 (emRec e3)) fun cs4 =>
        cmBind (chkEM cs4 (emRec e2)) fun cs5 =>
        cmBind (chkEM cs5 (emRec e1)) fun cs6 => cmRecA body cs6 :=
  funext fun cs => by
    unfold runAt6
    exact cmBind_congr rfl fun cs1 =>
      cmBind_congr (congrArg (chkEM cs1) (emRec_rename _ e5)) fun cs2 =>
      cmBind_congr (congrArg (chkEM cs2) (emRec_rename _ e4)) fun cs3 =>
      cmBind_congr (congrArg (chkEM cs3) (emRec_rename _ e3)) fun cs4 =>
      cmBind_congr (congrArg (chkEM cs4) (emRec_rename _ e2)) fun cs5 =>
      cmBind_congr (congrArg (chkEM cs5) (emRec_rename _ e1)) fun cs6 =>
      cmRecA_rename _ body cs6

private def kiOkMetaFast (cs : List LoopCapTag) (r : Option (ℕ × ℕ × List LoopCapTag)) : Bool :=
  cs.all isKiCapTag && decide (cs.length ≤ 27) &&
    match r with
    | some (sc, d, []) => decide (sc ≤ 1000000) && decide (d ≤ 40000)
    | _ => false

private theorem kiOkMeta_of_fast {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (c : Comp pqAtomicOps pqPrimIface Γ t)
    (h : kiOkMetaFast cs (cmRecA c cs) = true) : kiOkMeta cs c = true := by
  dsimp only [kiOkMetaFast] at h
  cases hr : cmRecA c cs with
  | none => rw [hr] at h; simp at h
  | some r =>
    rcases r with ⟨sc, d, rest⟩
    cases rest with
    | cons _ _ => rw [hr] at h; simp at h
    | nil =>
      rw [hr] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨l1, s1, m1⟩ := cmRecA_sound c hr
      simp only [kiOkMeta, l1, s1, m1, h.1.1, h.1.2, h.2.1, h.2.2, Bool.and_true]

private theorem kiOkC_of_fast {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (sh : AuthMkSimDynXEval.EnvBShp Γ)
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (h1 : (clRecA c (envShpToLev sh)).isSome = true)
    (h2 : envLevCapOkRec (envShpToLev sh) = true)
    (h3 : kiOkMetaFast cs (cmRecA c cs) = true) : kiOkC cs sh c = true := by
  simp only [kiOkC, kiOkLev_of_fast sh c h1 h2, kiOkMeta_of_fast cs c h3, Bool.and_self]

private theorem kiOkC_mapComp_of_fast {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (cs : List LoopCapTag) (sh : AuthMkSimDynXEval.EnvBShp (embedCtx Γ))
    (h1 : (clRecL c (envShpToLev sh)).isSome = true)
    (h2 : envLevCapOkRec (envShpToLev sh) = true)
    (h3 : kiOkMetaFast cs (cmRecL c cs) = true) : kiOkC cs sh (mapComp tlPrimKeyInd c) = true :=
  kiOkC_of_fast cs sh (mapComp tlPrimKeyInd c)
    (by rw [clRecA_mapComp]; exact h1) h2 (by rw [cmRecA_mapComp]; exact h3)

end FastOkRec

theorem ok_ro : kiOkC [.hCap, .hCap] (.cons (⟨0, 1⟩ : BLin) (.cons stShpRaw .nil)) (roArm2G 0) = true := by
  refine kiOkC_of_fast _ _ _ ?_ (by as_aux_lemma => kernel_rfl) ?_
  · unfold roArm2G
    simp only [clRecA_bind_fn, clRecA_runAt3_fn, clRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl
  · unfold roArm2G
    simp only [cmRecA_bind_fn, cmRecA_runAt3_fn, cmRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl

theorem ok_resume :
    kiOkC csResume (.cons stShpRaw (.cons (kiPauseShp 14563) (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (resume2G kiS0 0 0) = true := by
  refine kiOkC_of_fast _ _ _ ?_ (by as_aux_lemma => kernel_rfl) ?_
  · unfold resume2G shcrKindResumeCH
    simp only [clRecA_bind_fn, clRecA_runAt3_fn, clRecA_runAt6_fn, clRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl
  · unfold resume2G shcrKindResumeCH
    simp only [cmRecA_bind_fn, cmRecA_runAt3_fn, cmRecA_runAt6_fn, cmRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl

theorem ok_fin :
    kiOkC [.kOn] (.cons stShpRaw (.cons () (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (shcrKindFinishC 0) = true := by
  refine kiOkC_of_fast _ _ _ ?_ (by as_aux_lemma => kernel_rfl) ?_
  · unfold shcrKindFinishC
    simp only [clRecA_runAt3_fn, clRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl
  · unfold shcrKindFinishC
    simp only [cmRecA_runAt3_fn, cmRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl

theorem ok_cd : kiOkC [] (.cons stShpRaw (.cons () .nil)) shcrKindChDoneC = true := by
  refine kiOkC_of_fast _ _ _ ?_ (by as_aux_lemma => kernel_rfl) ?_
  · unfold shcrKindChDoneC
    simp only [clRecA_runAt2_fn, clRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl
  · unfold shcrKindChDoneC
    simp only [cmRecA_runAt2_fn, cmRecA_mapComp_fn]
    as_aux_lemma => kernel_rfl

theorem ok_empAvl : kiOkC [] .nil (.ret (emptyRoAvlE (Γ := []))) = true := by
  refine kiOkC_of_fast _ _ _ (by as_aux_lemma => kernel_rfl) rfl (by as_aux_lemma => kernel_rfl)

local macro "mkOkLeg" nm:ident k:term:max leg:term:max : command =>
  `(theorem $nm :
      kiOkC (List.replicate $k .kOn) (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ _) .nil))
        (mapComp tlPrimKeyInd $leg) = true :=
    kiOkC_mapComp_of_fast ($leg) (List.replicate $k .kOn) (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ _) .nil))
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl))

mkOkLeg ok_leg1 1 (shcrInitPrin1KeyLeg 0)
mkOkLeg ok_leg2 2 (shcrCorruptLeg 0)
mkOkLeg ok_leg3 6 (shcrActiveGenSpkLeg kiS0 0)
mkOkLeg ok_leg4 1 (shcrGenOpkLeg 0)
mkOkLeg ok_leg9 6 (shcrTestLeg 0)
mkOkLeg ok_leg11 0 (shcrRevDhLeg 0)
mkOkLeg ok_leg12 4 (shcrRevSessLeg 0)
mkOkLeg ok_leg13 0 shcrRegKeyLeg
mkOkLeg ok_leg14 2 (shcrRevSpkLeg 0)

theorem capOk_stRaw : tyLevCapOk KiSt (bShpToLev KiSt stShpRaw) = true := by
  rw [tCapOk_eq]; as_aux_lemma => kernel_rfl
theorem noFin_st : noFinTy KiSt = true := by decide +kernel
theorem noFin_initQ : noFinTy (embedTy initQTy) = true := by decide +kernel
theorem capOk_initQ :
    tyLevCapOk (embedTy initQTy) (bShpToLev (embedTy initQTy) (bytesBot ⟨0, 1⟩ (embedTy initQTy))) = true := by
  rw [tCapOk_eq]; as_aux_lemma => kernel_rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsB
