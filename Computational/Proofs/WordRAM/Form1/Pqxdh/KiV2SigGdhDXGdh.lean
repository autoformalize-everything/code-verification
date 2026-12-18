/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh

/-! # Whole-Arm `Gdh` `decide +kernel` DX Certificates (`KiV2SigGdhDXGdh`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXGdh

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (corruptB liftGdhToSigDdh registerGdhB revealB
  revealSpkB testB wrapBase2 wrapSim2)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdhKindGenOpkLeg
  gdhKindInitPrinLeg gdhWrapDelegNoFgLeg)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (gdhKindAcceptNoOpkSessLegH
  gdhKindAcceptOpkSessLegH gdhKindGenSpkLegH gdhKindInitiateSessLegH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  gdhLift1Key liftGdhAtomic)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (gdhFinishKH)
open AuthMkSimDynXEval (BLin BShp DXRes EnvBShp FuelPoly LoopCapTag evalCompDXG evalExprDXG
  guardB natAdd natMulK popCap)
open KiV2SigGdhCerts (kiAF kiOpH)
open KiV2SigGdhDXBase
  (KiArmCert accQRawShp compInRangeB compLoopCapsP compLoopCaps_mapG compLoopCaps_mapL declShp
    declShpExact eraseLoopsC eraseLoopsE evalGuardedDXG fgShp gdh1Shp initQRawShp kiArmCert_mk
    kiCertOK kiCertOK_mapG kiCertOK_mapL kiF0 kiS0 kiTruncCH kiTruncQOut
    liftGdhComp_eq_liftGdhToSigDdh mapG mapL mapPathShp mapVarShp noUnsupB noUnsupB_of_erase
    paShp polyFin polyLe polyOn refineEnvAux refineEqN refineNotOpt refineTrueAux respShp simShp)
open KiV2SigGdhEraseGdh
  (caps_gdhAccNoOpk caps_gdhAccOpk caps_gdhIni erase_gdhAccNoOpk erase_gdhAccOpk erase_gdhIni)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiSigDdh aop embedCtx embedTy embedVar mapComp
  mapExpr mapSamp tlSigDdhKeyInd)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (compNoDhB exprNoDhB isDhSecretsTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (exprLoopCapsP)
open WireIso (pqSigDdhToAuthC)
open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqSig pqxdhOps)

local notation "LegS" => _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface

/-! ## Fused `@Ty.rec`/`@Var.rec`/`@Expr.rec`/`@Comp.rec` DX + Guard + Hygiene Evaluators -/

private noncomputable def ltBot (t : Ty pqSig) : BShp (embedTy t) :=
  @Ty.rec pqSig (fun t => BShp (embedTy t))
    (fun b => match b with | .bytes _ => (⟨0, 0⟩ : BLin) | .u32 => (⟨0, 0⟩ : BLin))
    () () (some ⟨0, 0⟩)
    (fun _ ih => ih)
    (fun _ _ i1 i2 => (i1, i2))
    (fun _ _ i1 i2 => (i1, i2))
    (fun _ ih => ih)
    (fun _ ih => ih)
    t

private noncomputable def ltJoin (t : Ty pqSig) :
    BShp (embedTy t) → BShp (embedTy t) → BShp (embedTy t) :=
  @Ty.rec pqSig (fun t => BShp (embedTy t) → BShp (embedTy t) → BShp (embedTy t))
    (fun b => match b with | .bytes _ => BLin.max | .u32 => BLin.max)
    (fun _ _ => ()) (fun _ _ => ())
    (fun a b => match a, b with | some x, some y => some (x.max y) | _, _ => none)
    (fun _ ih => ih)
    (fun _ _ i1 i2 a b => (i1 a.1 b.1, i2 a.2 b.2))
    (fun _ _ i1 i2 a b => (i1 a.1 b.1, i2 a.2 b.2))
    (fun _ ih => ih)
    (fun _ ih => ih)
    t

private noncomputable def ltLe (t : Ty pqSig) : BShp (embedTy t) → BShp (embedTy t) → Bool :=
  @Ty.rec pqSig (fun t => BShp (embedTy t) → BShp (embedTy t) → Bool)
    (fun b => match b with | .bytes _ => BLin.le | .u32 => BLin.le)
    (fun _ _ => true) (fun _ _ => true)
    (fun a b => match a, b with | _, none => true | some x, some y => x.le y | none, some _ => false)
    (fun _ ih => ih)
    (fun _ _ i1 i2 a b => i1 a.1 b.1 && i2 a.2 b.2)
    (fun _ _ i1 i2 a b => i1 a.1 b.1 && i2 a.2 b.2)
    (fun _ ih => ih)
    (fun _ ih => ih)
    t

private theorem ltBot_eq (t : Ty pqSig) : BShp.bot (embedTy t) = ltBot t := by
  induction t with
  | base b => cases b <;> rfl
  | unit | bool | nat => rfl
  | prod _ _ i1 i2 | sum _ _ i1 i2 => exact Prod.ext i1 i2
  | opt _ i1 | list _ i1 | tbl _ i1 => exact i1

private theorem ltJoin_eq (t : Ty pqSig) (x y : BShp (embedTy t)) :
    BShp.join (embedTy t) x y = ltJoin t x y := by
  induction t with
  | base b => cases b <;> rfl
  | unit | bool | nat => rfl
  | prod _ _ i1 i2 | sum _ _ i1 i2 => exact Prod.ext (i1 x.1 y.1) (i2 x.2 y.2)
  | opt _ i1 | list _ i1 | tbl _ i1 => exact i1 x y

private theorem ltLe_eq (t : Ty pqSig) (x y : BShp (embedTy t)) :
    BShp.le (embedTy t) x y = ltLe t x y := by
  induction t with
  | base b => cases b <;> rfl
  | unit | bool | nat => rfl
  | prod _ _ i1 i2 | sum _ _ i1 i2 => exact congrArg₂ (· && ·) (i1 x.1 y.1) (i2 x.2 y.2)
  | opt _ i1 | list _ i1 | tbl _ i1 => exact i1 x y

private noncomputable def lEnvGet {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (sh : EnvBShp (embedCtx Γ)) (v : Var Γ t) : BShp (embedTy t) :=
  @Var.rec pqSig (fun Γ t _ => EnvBShp (embedCtx Γ) → BShp (embedTy t))
    (fun sh => match sh with | .cons s _ => s)
    (fun _ ih sh => match sh with | .cons _ sh' => ih sh')
    Γ t v sh

private theorem lEnvGet_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (sh : EnvBShp (embedCtx Γ)) (v : Var Γ t) : sh.get (embedVar v) = lEnvGet sh v := by
  induction v with
  | zero => cases sh; rfl
  | succ _ ih => cases sh; exact ih _

private def obind {α β : Type} (x : Option α) (f : α → Option β) : Option β :=
  match x with | some a => f a | none => none

private theorem obind_congr {α β : Type} {x y : Option α} {f g : α → Option β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) : obind x f = obind y g := by
  rw [hxy]; cases y with | none => rfl | some a => exact hfg a

private theorem option_bind_eq_obind {α β : Type} (x : Option α) (f : α → Option β) :
    x.bind f = obind x f := by
  cases x <;> rfl

private theorem option_map_eq_obind {α β : Type} (x : Option α) (f : α → β) :
    x.map f = obind x (fun a => some (f a)) := by
  cases x <;> rfl

private def evalLegOpKi : (o : pqxdhOps.Op) → BShp (embedTy (pqxdhOps.dom o)) →
    Option (FuelPoly × BShp (embedTy (pqxdhOps.cod o)))
  | .inl (.lit w v), s => kiOpH (.pbytesLit w v) s
  | .inl (.cat m n), s => kiOpH (.pbytesCat m n) s
  | .inl (.cons b w), s => kiOpH (.pbytesCons b w) s
  | .inl (.widen w d), s => kiOpH (.pbytesWiden w d) s
  | .inl (.takeK w k), s => kiOpH (.pbytesTakeK w k) s
  | .inl (.take w), s => kiOpH (.pbytesTake w) s
  | .inl (.drop w), s => kiOpH (.pbytesDrop w) s
  | .inl (.len w), s => kiOpH (.pbytesLen w) s
  | .inl (.eq m n), s => kiOpH (.pbytesEq m n) s
  | .inl .varint, s => kiOpH .pbVarint s
  | .inr (.lit k), s => kiOpH (.pu32Lit k) s
  | .inr .ofNat, s => kiOpH .pu32OfNat s
  | .inr .toNat, s => kiOpH .pu32ToNat s
  | .inr .eq, s => kiOpH .pu32Eq s

private noncomputable def edRecL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) : List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)) :=
  @Expr.rec pqSig pqxdhOps
    (fun Γ t _ => List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)))
    (fun v cs sh => some (FuelPoly.zero, lEnvGet sh v, cs))
    (fun cs _ => some (FuelPoly.zero, (), cs))
    (fun _ cs _ => some (FuelPoly.zero, (), cs))
    (fun n cs _ => some (FuelPoly.zero, some ⟨n, 0⟩, cs))
    (fun _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
      some (ra.1.add rb.1, natAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
      some (ra.1.add rb.1, ra.2.1, rb.2.2))
    (fun k _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, natMulK k ra.2.1, ra.2.2))
    (fun _ _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
      some (ra.1.add rb.1, (), rb.2.2))
    (fun _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
      some (ra.1.add rb.1, (), rb.2.2))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, (), ra.2.2))
    (fun _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
      some (ra.1.add rb.1, (), rb.2.2))
    (fun {_ t} _ _ _ fc fa fb cs sh =>
      obind (fc cs sh) fun rc => obind (fa rc.2.2 sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
        some (rc.1.add (ra.1.max rb.1), ltJoin t ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
      some (ra.1.add rb.1, (ra.2.1, rb.2.1), rb.2.2))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1.1, ra.2.2))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1.2, ra.2.2))
    (fun {_ _ u} _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, (ra.2.1, ltBot u), ra.2.2))
    (fun {_ t _} _ fb cs sh => obind (fb cs sh) fun rb => some (rb.1, (ltBot t, rb.2.1), rb.2.2))
    (fun {_ t} cs _ => some (FuelPoly.zero, ltBot t, cs))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun {_ a u} _ _ _ fe fn fs cs sh =>
      obind (fe cs sh) fun re => obind (fn re.2.2 sh) fun rn =>
        obind (fs rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun rs =>
          some (re.1.add (rn.1.max rs.1), ltJoin u rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr cs sh =>
      obind (fe cs sh) fun re => obind (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
        obind (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
          some (re.1.add (rl.1.max rr.1), ltJoin v rl.2.1 rr.2.1, rr.2.2))
    (fun _ _ fx fb cs sh =>
      obind (fx cs sh) fun rx => obind (fb rx.2.2 (.cons rx.2.1 sh)) fun rb =>
        some (rx.1.add rb.1, rb.2.1, rb.2.2))
    (fun o _ fa cs sh =>
      obind (fa cs sh) fun ra => obind (evalLegOpKi o ra.2.1) fun ro =>
        some (ra.1.add ro.1, ro.2, ra.2.2))
    (fun {_ t} cs _ => some (FuelPoly.zero, ltBot t, cs))
    (fun {_ t} _ _ fx fl cs sh =>
      obind (fx cs sh) fun rx => obind (fl rx.2.2 sh) fun rl =>
        some (rx.1.add rl.1, ltJoin t rx.2.1 rl.2.1, rl.2.2))
    (fun _ fl cs sh => obind (fl cs sh) fun rl => some (rl.1, none, rl.2.2))
    (fun _ _ fn fl cs sh =>
      obind (fn cs sh) fun rn => obind (fl rn.2.2 sh) fun rl =>
        some (rn.1.add rl.1, rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb cs sh =>
      obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
        some (ra.1.add rb.1, ltJoin t ra.2.1 rb.2.1, rb.2.2))
    (fun {_ a} _ _ _ fl fp cs sh =>
      obind (popCap cs) fun pc => obind (fl pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, rl.2.1, rp.2.2))
    (fun {_ a} _ _ _ fl fp cs sh =>
      obind (popCap cs) fun pc => obind (fl pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, (), rp.2.2))
    (fun {_ a _} _ _ _ fl ff cs sh =>
      obind (popCap cs) fun pc => obind (fl pc.2 sh) fun rl =>
        obind (ff rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rf =>
          obind (rf.1.mulTag pc.1) fun m => some (rl.1.add m, rf.2.1, rf.2.2))
    (fun {_ a u} _ _ _ _ fl fz ff cs sh =>
      obind (popCap cs) fun pc => obind (fl pc.2 sh) fun rl => obind (fz rl.2.2 sh) fun rz =>
        obind (ff rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
          let inv := ltJoin u rz.2.1 rf0.2.1
          obind (ff rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons inv sh))) fun rf =>
            obind (guardB (ltLe u rf.2.1 inv)) fun _ =>
              obind (rf.1.mulTag pc.1) fun m => some ((rl.1.add rz.1).add m, inv, rf.2.2))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fm fi cs sh =>
      obind (fm cs sh) fun rm => obind (fi rm.2.2 sh) fun ri =>
        some (rm.1.add ri.1, rm.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fa cs sh =>
      obind (fm cs sh) fun rm => obind (fi rm.2.2 sh) fun ri => obind (fa ri.2.2 sh) fun ra =>
        some ((rm.1.add ri.1).add ra.1, ltJoin t rm.2.1 ra.2.1, ra.2.2))
    Γ t e

private theorem evalOp_eq_ki (o : pqxdhOps.Op) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (pqxdhOps.dom o)) (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ))
    (ha : evalExprDXG kiOpH cs sh (mapExpr a) = edRecL a cs sh) :
    evalExprDXG kiOpH cs sh (mapExpr (.op o a)) = edRecL (.op o a) cs sh := by
  rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;>
    exact (option_bind_eq_obind _ _).trans (obind_congr ha fun _ => option_bind_eq_obind _ _)

private theorem edRecL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    evalExprDXG kiOpH cs sh (mapExpr e) = edRecL e cs sh := by
  induction e generalizing cs with
  | var v => dsimp only [mapExpr, evalExprDXG, edRecL]; rw [lEnvGet_eq]
  | unit | bool _ | nat _ => rfl
  | none | nil => dsimp only [mapExpr, evalExprDXG, edRecL]; rw [ltBot_eq]
  | inl _ ih | inr _ ih =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, ih cs sh]
    exact obind_congr rfl fun _ => by rw [ltBot_eq]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | some _ ih | len _ ih | tconst _ ih =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, ih cs sh]; rfl
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, i1 cs sh]
    exact obind_congr rfl fun ra => by rw [option_bind_eq_obind, i2 ra.2.2 sh]; rfl
  | ite _ _ _ ic i1 i2 =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, ic cs sh]
    exact obind_congr rfl fun rc => by
      rw [option_bind_eq_obind, i1 rc.2.2 sh]
      exact obind_congr rfl fun ra => by
        rw [option_bind_eq_obind, i2 ra.2.2 sh]
        exact obind_congr rfl fun _ => by rw [ltJoin_eq]
  | tset _ _ _ im ii ia =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, im cs sh]
    exact obind_congr rfl fun rm => by
      rw [option_bind_eq_obind, ii rm.2.2 sh]
      exact obind_congr rfl fun ri => by
        rw [option_bind_eq_obind, ia ri.2.2 sh]
        exact obind_congr rfl fun _ => by rw [ltJoin_eq]
  | @caseOpt _ a _ _ _ _ ie in0 is0 =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, ie cs sh]
    exact obind_congr rfl fun re => by
      rw [option_bind_eq_obind, in0 re.2.2 sh]
      exact obind_congr rfl fun rn => by
        rw [option_bind_eq_obind, is0 rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)]
        exact obind_congr rfl fun _ => by rw [ltJoin_eq]
  | caseSum _ _ _ ie il ir =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, ie cs sh]
    exact obind_congr rfl fun re => by
      rw [option_bind_eq_obind, il re.2.2 (.cons re.2.1.1 sh)]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ir rl.2.2 (.cons re.2.1.2 sh)]
        exact obind_congr rfl fun _ => by rw [ltJoin_eq]
  | letE _ _ ix ib =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, ix cs sh]
    exact obind_congr rfl fun rx => by rw [option_bind_eq_obind, ib rx.2.2 (.cons rx.2.1 sh)]; rfl
  | op o a ia => exact evalOp_eq_ki o a cs sh (ia cs sh)
  | cons _ _ ix il | appendL _ _ _ ix il =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind, ix cs sh]
    exact obind_congr rfl fun rx => by
      rw [option_bind_eq_obind, il rx.2.2 sh]
      exact obind_congr rfl fun _ => by rw [ltJoin_eq]
  | @findB _ a _ _ _ il ip | @anyB _ a _ _ _ il ip | @mapB _ a _ _ _ _ il ip =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, il pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ip rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)]
        exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]
  | @foldrB _ a u _ _ _ _ il iz if0 =>
    dsimp only [mapExpr, evalExprDXG]; rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, il pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, iz rl.2.2 sh]
        exact obind_congr rfl fun rz => by
          rw [option_bind_eq_obind, if0 rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))]
          exact obind_congr rfl fun rf0 => by
            rw [option_bind_eq_obind, ltJoin_eq,
              if0 rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons (ltJoin u rz.2.1 rf0.2.1) sh))]
            exact obind_congr rfl fun rf => by
              rw [option_bind_eq_obind, ltLe_eq]
              exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]

/-! ### Guard Refinement directly on Legacy `Expr pqxdhOps` -/

private noncomputable def mapVarShpL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (v : Var Γ t) (f : BShp (embedTy t) → BShp (embedTy t)) (sh : EnvBShp (embedCtx Γ)) :
    EnvBShp (embedCtx Γ) :=
  @Var.rec pqSig
    (fun Γ t _ => (BShp (embedTy t) → BShp (embedTy t)) → EnvBShp (embedCtx Γ) → EnvBShp (embedCtx Γ))
    (fun f sh => match sh with | .cons s sh' => .cons (f s) sh')
    (fun _ ih f sh => match sh with | .cons s sh' => .cons s (ih f sh'))
    Γ t v f sh

private theorem mapVarShpL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (v : Var Γ t) (f : BShp (embedTy t) → BShp (embedTy t)) (sh : EnvBShp (embedCtx Γ)) :
    mapVarShp (embedVar v) f sh = mapVarShpL v f sh := by
  induction v with
  | zero => cases sh; rfl
  | succ _ ih =>
    cases sh with
    | cons s sh' => exact congrArg (fun x => EnvBShp.cons s x) (ih f sh')

private noncomputable def mapPathShpL {Γ : List (Ty pqSig)} {t : Ty pqSig} :
    Expr pqxdhOps Γ t → (BShp (embedTy t) → BShp (embedTy t)) →
    EnvBShp (embedCtx Γ) → EnvBShp (embedCtx Γ)
  | .var v, f, sh => mapVarShpL v f sh
  | .fst e, f, sh => mapPathShpL e (fun s => (f s.1, s.2)) sh
  | .snd e, f, sh => mapPathShpL e (fun s => (s.1, f s.2)) sh
  | _, _, sh => sh

private theorem mapPathShpL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (f : BShp (embedTy t) → BShp (embedTy t)) (sh : EnvBShp (embedCtx Γ)) :
    mapPathShp (mapExpr e) f sh = mapPathShpL e f sh := by
  induction e with
  | var v => exact mapVarShpL_eq v f sh
  | fst _ ih => exact ih _ sh
  | snd _ ih => exact ih _ sh
  | op o _ =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> rfl
  | _ => rfl

private def asBoolLitL : ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}, Expr pqxdhOps Γ t → Option Bool
  | _, _, .bool b => some b
  | _, _, _ => none

private def asNatLitL : ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}, Expr pqxdhOps Γ t → Option ℕ
  | _, _, .nat k => some k
  | _, _, _ => none

private theorem asBoolLitL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    KiV2SigGdhDXBase.asBoolLit (mapExpr e) = asBoolLitL e := by
  cases e with
  | op o _ =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> rfl
  | _ => rfl

private theorem asNatLitL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    KiV2SigGdhDXBase.asNatLit (mapExpr e) = asNatLitL e := by
  cases e with
  | op o _ =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> rfl
  | _ => rfl

private noncomputable def refineEqNOpL {Γ : List (Ty pqSig)} (k : ℕ) (sh : EnvBShp (embedCtx Γ)) :
    (o : pqxdhOps.Op) → Expr pqxdhOps Γ (pqxdhOps.dom o) → EnvBShp (embedCtx Γ)
  | .inl (.len _), a => mapPathShpL a (fun _ => (⟨k, 0⟩ : BLin)) sh
  | _, _ => sh

private noncomputable def refineEqNL {Γ : List (Ty pqSig)} (k : ℕ) (sh : EnvBShp (embedCtx Γ)) :
    ∀ {t : Ty pqSig}, Expr pqxdhOps Γ t → EnvBShp (embedCtx Γ)
  | _, .op o a => refineEqNOpL k sh o a
  | _, _ => sh

private theorem refineEqNL_eq {Γ : List (Ty pqSig)} (k : ℕ) (sh : EnvBShp (embedCtx Γ))
    {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    refineEqN k sh (mapExpr e) = refineEqNL k sh e := by
  cases e with
  | op o a =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _)
    all_goals first | rfl | exact mapPathShpL_eq a _ sh
  | _ => rfl

private noncomputable def refineNotOptL {Γ : List (Ty pqSig)} (sh : EnvBShp (embedCtx Γ)) :
    ∀ {t : Ty pqSig}, Expr pqxdhOps Γ t → EnvBShp (embedCtx Γ)
  | _, .caseOpt e0 n s =>
    if asBoolLitL n == some false && asBoolLitL s == some true then
      mapPathShpL e0 (fun _ => declShpExact _) sh
    else sh
  | _, _ => sh

private theorem refineNotOptL_eq {Γ : List (Ty pqSig)} (sh : EnvBShp (embedCtx Γ))
    {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    refineNotOpt sh (mapExpr e) = refineNotOptL sh e := by
  cases e with
  | caseOpt e0 n s =>
    dsimp only [mapExpr, refineNotOpt, refineNotOptL]
    rw [asBoolLitL_eq, asBoolLitL_eq]
    split_ifs <;> [exact mapPathShpL_eq e0 _ sh; rfl]
  | op o _ =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> rfl
  | _ => rfl

private noncomputable def refineTrueAuxL :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}, Expr pqxdhOps Γ t → EnvBShp (embedCtx Γ) → EnvBShp (embedCtx Γ)
  | _, _, .and a b, sh => refineTrueAuxL b (refineTrueAuxL a sh)
  | _, _, .eqN x y, sh => match asNatLitL y with | some k => refineEqNL k sh x | none => sh
  | _, _, .caseOpt e0 n s, sh =>
    if asBoolLitL n == some false then
      mapPathShpL e0 (fun s0 => match refineTrueAuxL s (.cons s0 sh) with | .cons s0' _ => s0') sh
    else sh
  | _, _, .not e, sh => refineNotOptL sh e
  | _, _, _, sh => sh

private theorem refineTrueAuxL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (sh : EnvBShp (embedCtx Γ)) :
    refineTrueAux (mapExpr e) sh = refineTrueAuxL e sh := by
  induction e with
  | and _ _ iha ihb => dsimp only [mapExpr, refineTrueAux, refineTrueAuxL]; rw [iha, ihb]
  | eqN x y =>
    dsimp only [mapExpr, refineTrueAux, refineTrueAuxL]; rw [asNatLitL_eq]
    cases asNatLitL y with | none => rfl | some k => exact refineEqNL_eq k sh x
  | caseOpt e0 n s _ _ ihs =>
    dsimp only [mapExpr, refineTrueAux, refineTrueAuxL]; rw [asBoolLitL_eq]
    split_ifs
    · rw [mapPathShpL_eq]
      refine congrArg (fun f => mapPathShpL e0 f sh) (funext fun s0 => ?_)
      rw [ihs (.cons s0 sh)]
      cases refineTrueAuxL s (.cons s0 sh); rfl
    · rfl
  | not e => exact refineNotOptL_eq sh e
  | op o _ =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> rfl
  | _ => rfl

private noncomputable def refineEnvAuxL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (sh : EnvBShp (embedCtx Γ)) :
    EnvBShp (embedCtx Γ) × EnvBShp (embedCtx Γ) :=
  match e with
  | .not e' => (sh, refineTrueAuxL e' sh)
  | _ => (refineTrueAuxL e sh, sh)

private theorem refineEnvAuxL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (sh : EnvBShp (embedCtx Γ)) :
    refineEnvAux (mapExpr e) sh = refineEnvAuxL e sh := by
  have he := refineTrueAuxL_eq e sh
  cases e with
  | not e' => exact Prod.ext rfl (refineTrueAuxL_eq e' sh)
  | op o _ =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;>
      exact Prod.ext he rfl
  | _ => exact Prod.ext he rfl

/-! ### Fused `Comp` Evaluators (`cdRecL` on `mapL`, `cdRecG` on `mapG`) -/

private noncomputable def legSampResKi (s : SignalPqxdh.LegacyCosted.PSamp)
    (cs : List LoopCapTag) : Option (DXRes (embedTy s.ty)) :=
  evalCompDXG kiOpH kiTruncCH cs .nil (pqSigDdhToAuthC (mapSamp aiSigDdh (Γ := []) s))

private noncomputable def legQueryResKi {Γ : List (Ty pqSig)} (g : (LegS).Tag)
    (e : Expr pqxdhOps Γ ((LegS).dom g)) (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    Option (DXRes (embedTy ((LegS).cod g))) :=
  match g, e with
  | .inl .x25519, e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl .x25519)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl .x25519Base, e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl .x25519Base)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl .isCanonical, e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl .isCanonical)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl .pow8, e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl .pow8)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl .sigPkGen, e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl .sigPkGen)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl (.sigSign m), e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl (.sigSign m))) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl (.sigVerify m), e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl (.sigVerify m))) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl .kemKeyGen, e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl .kemKeyGen)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl .kemEncaps, e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl .kemEncaps)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl .kemDecaps, e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl .kemDecaps)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl (.hkdfDerive96 w), e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inl (.inl (.hkdfDerive96 w))) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inr (.inl m), e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inr (.inl m)) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inr (.inr ()), e => obind (edRecL e cs sh) fun re => obind (kiTruncQOut (.inr (.inr ())) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .inl .rootCreateChain, _ => evalCompDXG kiOpH kiTruncCH cs .nil (.ret (.pair (aop (.pbytesLit 32 []) .unit) (aop (.pbytesLit 32 []) .unit)))
  | .inl .chainKdfSeed, _ => evalCompDXG kiOpH kiTruncCH cs .nil (.ret (aop (.pbytesLit 32 []) .unit))
  | .inl .chainKdfNext, _ => evalCompDXG kiOpH kiTruncCH cs .nil (.ret (aop (.pbytesLit 32 []) .unit))
  | .inl (.spqrInitSend _ _), _ => some (FuelPoly.zero, ltBot _, cs)
  | .inl (.spqrInitRecv _ _), _ => some (FuelPoly.zero, ltBot _, cs)
  | .inl (.deriveMsgKeys _), _ => evalCompDXG kiOpH kiTruncCH cs .nil (.ret (.pair (aop (.pbytesLit 32 []) .unit) (.pair (aop (.pbytesLit 32 []) .unit) (aop (.pbytesLit 16 []) .unit))))
  | .inl (.aeadEnc _ _ c), _ => evalCompDXG kiOpH kiTruncCH cs .nil (.ret (aop (.pbytesLit c []) .unit))
  | .inl (.aeadDec _ _ _), _ => some (FuelPoly.zero, ltBot _, cs)

private theorem evalCompDXG_legQueryKi {Γ : List (Ty pqSig)} (g : (LegS).Tag)
    (e : Expr pqxdhOps Γ ((LegS).dom g)) (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    evalCompDXG kiOpH kiTruncCH cs sh (mapL (.query g e)) = legQueryResKi g e cs sh := by
  rcases g with pt | (m | ⟨⟩)
  · cases pt <;> first
      | exact (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq e cs sh) fun _ => option_bind_eq_obind _ _)
      | rfl
  · exact (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq e cs sh) fun _ => option_bind_eq_obind _ _)
  · exact (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq e cs sh) fun _ => option_bind_eq_obind _ _)

private noncomputable def cdRecL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps LegS Γ t) :
    Bool → List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)) :=
  @Comp.rec pqSig _ _ pqxdhOps LegS
    (fun Γ t _ => Bool → List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)))
    (fun e _ cs sh => edRecL e cs sh)
    (fun _ _ fc fk g cs sh =>
      obind (fc g cs sh) fun rc => obind (fk g rc.2.2 (.cons rc.2.1 sh)) fun rk =>
        some (rc.1.add rk.1, rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd g cs sh =>
      obind (edRecL b cs sh) fun rb =>
        if g then
          let p := refineEnvAuxL b sh
          obind (fc true rb.2.2 p.1) fun rc => obind (fd true rc.2.2 p.2) fun rd =>
            some (rb.1.add (rc.1.max rd.1), ltJoin t rc.2.1 rd.2.1, rd.2.2)
        else
          obind (fc false rb.2.2 sh) fun rc => obind (fd false rc.2.2 sh) fun rd =>
            some (rb.1.add (rc.1.max rd.1), ltJoin t rc.2.1 rd.2.1, rd.2.2))
    (fun {_ a b} e _ _ fn fs _ cs sh =>
      obind (edRecL e cs sh) fun re => obind (fn false re.2.2 sh) fun rn =>
        obind (fs false rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun rs =>
          some (re.1.add (rn.1.max rs.1), ltJoin b rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ u} e _ _ fl fr _ cs sh =>
      obind (edRecL e cs sh) fun re => obind (fl false re.2.2 (.cons re.2.1.1 sh)) fun rl =>
        obind (fr false rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
          some (re.1.add (rl.1.max rr.1), ltJoin u rl.2.1 rr.2.1, rr.2.2))
    (fun s _ _ cs _ => legSampResKi s cs)
    (fun g e _ cs sh => legQueryResKi g e cs sh)
    (fun {_ a} _ e _ fb _ cs sh =>
      obind (popCap cs) fun pc => obind (edRecL e pc.2 sh) fun re =>
        obind (fb false re.2.2 (.cons re.2.1 sh)) fun rb0 =>
          let inv := ltJoin a re.2.1 rb0.2.1
          obind (fb false re.2.2 (.cons inv sh)) fun rb =>
            obind (guardB (ltLe a rb.2.1 inv)) fun _ =>
              obind (rb.1.mulTag pc.1) fun m => some (re.1.add m, inv, rb.2.2))
    (fun {_ a} _ l _ fp _ cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp false rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, rl.2.1, rp.2.2))
    (fun {_ a} _ l _ fp _ cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp false rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, (), rp.2.2))
    (fun {_ a _} _ l _ ff _ cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (ff false rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rf =>
          obind (rf.1.mulTag pc.1) fun m => some (rl.1.add m, rf.2.1, rf.2.2))
    (fun {_ t0} _ l _ mk fp _ cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp false rl.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun rp =>
          obind (edRecL mk rp.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun rm =>
            obind ((rp.1.add rm.1).mulTag pc.1) fun m =>
              some (rl.1.add m, ((), ltJoin t0 rl.2.1 rm.2.1), rm.2.2))
    (fun {_ a u} _ l z _ ff _ cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl => obind (edRecL z rl.2.2 sh) fun rz =>
        obind (ff false rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
          let inv := ltJoin u rz.2.1 rf0.2.1
          obind (ff false rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons inv sh))) fun rf =>
            obind (guardB (ltLe u rf.2.1 inv)) fun _ =>
              obind (rf.1.mulTag pc.1) fun m => some ((rl.1.add rz.1).add m, inv, rf.2.2))
    Γ t c

private theorem cdRecL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps LegS Γ t) (guard : Bool)
    (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    (if guard then evalGuardedDXG cs sh (mapL c) else evalCompDXG kiOpH kiTruncCH cs sh (mapL c)) =
      cdRecL c guard cs sh := by
  induction c generalizing guard cs with
  | ret e =>
    cases guard <;> exact edRecL_eq e cs sh
  | bind c1 c2 ihc ihk =>
    change (if guard then evalGuardedDXG cs sh (.bind (mapL c1) (mapL c2))
      else evalCompDXG kiOpH kiTruncCH cs sh (.bind (mapL c1) (mapL c2))) = _
    cases guard
    · have h1 : evalCompDXG kiOpH kiTruncCH cs sh (mapL c1) = cdRecL c1 false cs sh := ihc false cs sh
      exact (option_bind_eq_obind _ _).trans (obind_congr h1 fun rc =>
        (option_bind_eq_obind _ _).trans (obind_congr (ihk false rc.2.2 (.cons rc.2.1 sh)) fun _ => rfl))
    · have h1 : evalGuardedDXG cs sh (mapL c1) = cdRecL c1 true cs sh := ihc true cs sh
      exact (option_bind_eq_obind _ _).trans (obind_congr h1 fun rc =>
        (option_map_eq_obind _ _).trans (obind_congr (ihk true rc.2.2 (.cons rc.2.1 sh)) fun _ => rfl))
  | ite b c1 c2 ihc ihd =>
    change (if guard then evalGuardedDXG cs sh (.ite (mapExpr b) (mapL c1) (mapL c2))
      else evalCompDXG kiOpH kiTruncCH cs sh (.ite (mapExpr b) (mapL c1) (mapL c2))) = _
    cases guard
    · exact (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq b cs sh) fun rb =>
        (option_bind_eq_obind _ _).trans (obind_congr (ihc false rb.2.2 sh) fun rc =>
          (option_bind_eq_obind _ _).trans (obind_congr (ihd false rc.2.2 sh) fun _ => by rw [ltJoin_eq])))
    · dsimp only [↓reduceIte, evalGuardedDXG]
      rw [refineEnvAuxL_eq b sh]
      exact (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq b cs sh) fun rb =>
        (option_bind_eq_obind _ _).trans (obind_congr (ihc true rb.2.2 (refineEnvAuxL b sh).1) fun rc =>
          (option_map_eq_obind _ _).trans (obind_congr (ihd true rc.2.2 (refineEnvAuxL b sh).2) fun _ => by rw [ltJoin_eq])))
  | @caseOpt _ a _ e c1 c2 ihn ihs =>
    change (if guard then evalGuardedDXG cs sh (.caseOpt (mapExpr e) (mapL c1) (mapL c2))
      else evalCompDXG kiOpH kiTruncCH cs sh (.caseOpt (mapExpr e) (mapL c1) (mapL c2))) = _
    cases guard <;>
      exact (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq e cs sh) fun re =>
        (option_bind_eq_obind _ _).trans (obind_congr (ihn false re.2.2 sh) fun rn =>
          (option_bind_eq_obind _ _).trans (obind_congr (ihs false rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun _ => by rw [ltJoin_eq])))
  | caseSum e c1 c2 ihl ihr =>
    change (if guard then evalGuardedDXG cs sh (.caseSum (mapExpr e) (mapL c1) (mapL c2))
      else evalCompDXG kiOpH kiTruncCH cs sh (.caseSum (mapExpr e) (mapL c1) (mapL c2))) = _
    cases guard <;>
      exact (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq e cs sh) fun re =>
        (option_bind_eq_obind _ _).trans (obind_congr (ihl false re.2.2 (.cons re.2.1.1 sh)) fun rl =>
          (option_bind_eq_obind _ _).trans (obind_congr (ihr false rl.2.2 (.cons re.2.1.2 sh)) fun _ => by rw [ltJoin_eq])))
  | sample s _ =>
    cases guard <;> cases s <;> rfl
  | query g e =>
    have hq := evalCompDXG_legQueryKi g e cs sh
    cases guard
    · exact hq
    · rcases g with pt | (m | ⟨⟩)
      · cases pt <;> exact hq
      · exact hq
      · exact hq
  | iter k e b ihb =>
    change (if guard then evalGuardedDXG cs sh (.iter k (mapExpr e) (mapL b))
      else evalCompDXG kiOpH kiTruncCH cs sh (.iter k (mapExpr e) (mapL b))) = _
    cases guard <;>
      exact (option_bind_eq_obind _ _).trans (obind_congr rfl fun pc =>
        (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq e pc.2 sh) fun re =>
          (option_bind_eq_obind _ _).trans (obind_congr (ihb false re.2.2 (.cons re.2.1 sh)) fun rb0 => by
            rw [option_bind_eq_obind, ltJoin_eq]
            exact obind_congr (ihb false re.2.2 (.cons (ltJoin _ re.2.1 rb0.2.1) sh)) fun _ => by
              rw [option_bind_eq_obind, ltLe_eq]
              exact obind_congr rfl fun _ => option_bind_eq_obind _ _)))
  | @findM _ a k l p ihp =>
    change (if guard then evalGuardedDXG cs sh (.findM k (mapExpr l) (mapL p))
      else evalCompDXG kiOpH kiTruncCH cs sh (.findM k (mapExpr l) (mapL p))) = _
    cases guard <;>
      exact (option_bind_eq_obind _ _).trans (obind_congr rfl fun pc =>
        (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq l pc.2 sh) fun rl =>
          (option_bind_eq_obind _ _).trans (obind_congr (ihp false rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun _ =>
            option_bind_eq_obind _ _)))
  | @anyM _ a k l p ihp =>
    change (if guard then evalGuardedDXG cs sh (.anyM k (mapExpr l) (mapL p))
      else evalCompDXG kiOpH kiTruncCH cs sh (.anyM k (mapExpr l) (mapL p))) = _
    cases guard <;>
      exact (option_bind_eq_obind _ _).trans (obind_congr rfl fun pc =>
        (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq l pc.2 sh) fun rl =>
          (option_bind_eq_obind _ _).trans (obind_congr (ihp false rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun _ =>
            option_bind_eq_obind _ _)))
  | @mapM _ a _ k l p ihp =>
    change (if guard then evalGuardedDXG cs sh (.mapM k (mapExpr l) (mapL p))
      else evalCompDXG kiOpH kiTruncCH cs sh (.mapM k (mapExpr l) (mapL p))) = _
    cases guard <;>
      exact (option_bind_eq_obind _ _).trans (obind_congr rfl fun pc =>
        (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq l pc.2 sh) fun rl =>
          (option_bind_eq_obind _ _).trans (obind_congr (ihp false rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun _ =>
            option_bind_eq_obind _ _)))
  | @consumeFirstM _ t0 k l p mk ihp =>
    change (if guard then evalGuardedDXG cs sh (.consumeFirstM k (mapExpr l) (mapL p) (mapExpr mk))
      else evalCompDXG kiOpH kiTruncCH cs sh (.consumeFirstM k (mapExpr l) (mapL p) (mapExpr mk))) = _
    cases guard <;>
      exact (option_bind_eq_obind _ _).trans (obind_congr rfl fun pc =>
        (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq l pc.2 sh) fun rl =>
          (option_bind_eq_obind _ _).trans (obind_congr (ihp false rl.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun rp =>
            (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq mk rp.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun _ =>
              (option_bind_eq_obind _ _).trans (obind_congr rfl fun _ => by rw [ltJoin_eq])))))
  | @foldM _ a u k l z f ihf =>
    change (if guard then evalGuardedDXG cs sh (.foldM k (mapExpr l) (mapExpr z) (mapL f))
      else evalCompDXG kiOpH kiTruncCH cs sh (.foldM k (mapExpr l) (mapExpr z) (mapL f))) = _
    cases guard <;>
      exact (option_bind_eq_obind _ _).trans (obind_congr rfl fun pc =>
        (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq l pc.2 sh) fun rl =>
          (option_bind_eq_obind _ _).trans (obind_congr (edRecL_eq z rl.2.2 sh) fun rz =>
            (option_bind_eq_obind _ _).trans (obind_congr (ihf false rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 => by
              rw [option_bind_eq_obind, ltJoin_eq]
              exact obind_congr (ihf false rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons (ltJoin u rz.2.1 rf0.2.1) sh))) fun _ => by
                rw [option_bind_eq_obind, ltLe_eq]
                exact obind_congr rfl fun _ => option_bind_eq_obind _ _))))

private noncomputable def cdRecG {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)) :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface
    (fun Γ t _ => List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)))
    (fun e cs sh => edRecL e cs sh)
    (fun _ _ fc fk cs sh =>
      obind (fc cs sh) fun rc => obind (fk rc.2.2 (.cons rc.2.1 sh)) fun rk =>
        some (rc.1.add rk.1, rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd cs sh =>
      obind (edRecL b cs sh) fun rb => obind (fc rb.2.2 sh) fun rc => obind (fd rc.2.2 sh) fun rd =>
        some (rb.1.add (rc.1.max rd.1), ltJoin t rc.2.1 rd.2.1, rd.2.2))
    (fun {_ a b} e _ _ fn fs cs sh =>
      obind (edRecL e cs sh) fun re => obind (fn re.2.2 sh) fun rn =>
        obind (fs rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun rs =>
          some (re.1.add (rn.1.max rs.1), ltJoin b rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ u} e _ _ fl fr cs sh =>
      obind (edRecL e cs sh) fun re => obind (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
        obind (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
          some (re.1.add (rl.1.max rr.1), ltJoin u rl.2.1 rr.2.1, rr.2.2))
    (fun s _ cs _ => legSampResKi s cs)
    (fun g e cs sh => match g, e with
      | .inl pt, e => legQueryResKi (.inl pt) e cs sh
      | .inr (), e => legQueryResKi (.inr (.inr ())) e cs sh)
    (fun {_ a} _ e _ fb cs sh =>
      obind (popCap cs) fun pc => obind (edRecL e pc.2 sh) fun re =>
        obind (fb re.2.2 (.cons re.2.1 sh)) fun rb0 =>
          let inv := ltJoin a re.2.1 rb0.2.1
          obind (fb re.2.2 (.cons inv sh)) fun rb =>
            obind (guardB (ltLe a rb.2.1 inv)) fun _ =>
              obind (rb.1.mulTag pc.1) fun m => some (re.1.add m, inv, rb.2.2))
    (fun {_ a} _ l _ fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, rl.2.1, rp.2.2))
    (fun {_ a} _ l _ fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, (), rp.2.2))
    (fun {_ a _} _ l _ ff cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (ff rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun rf =>
          obind (rf.1.mulTag pc.1) fun m => some (rl.1.add m, rf.2.1, rf.2.2))
    (fun {_ t0} _ l _ mk fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun rp =>
          obind (edRecL mk rp.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun rm =>
            obind ((rp.1.add rm.1).mulTag pc.1) fun m =>
              some (rl.1.add m, ((), ltJoin t0 rl.2.1 rm.2.1), rm.2.2))
    (fun {_ a u} _ l z _ ff cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl => obind (edRecL z rl.2.2 sh) fun rz =>
        obind (ff rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
          let inv := ltJoin u rz.2.1 rf0.2.1
          obind (ff rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons inv sh))) fun rf =>
            obind (guardB (ltLe u rf.2.1 inv)) fun _ =>
              obind (rf.1.mulTag pc.1) fun m => some ((rl.1.add rz.1).add m, inv, rf.2.2))
    Γ t c

private theorem cdRecG_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    cdRecL (liftGdhToSigDdh c) false cs sh = cdRecG c cs sh := by
  induction c generalizing cs with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | bind _ _ ih1 ih2 =>
    exact obind_congr (ih1 cs sh) fun rc => obind_congr (ih2 rc.2.2 (.cons rc.2.1 sh)) fun _ => rfl
  | ite _ _ _ ih1 ih2 =>
    exact obind_congr rfl fun rb => obind_congr (ih1 rb.2.2 sh) fun rc => obind_congr (ih2 rc.2.2 sh) fun _ => rfl
  | @caseOpt _ a _ _ _ _ ih1 ih2 =>
    exact obind_congr rfl fun re => obind_congr (ih1 re.2.2 sh) fun rn =>
      obind_congr (ih2 rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun _ => rfl
  | caseSum _ _ _ ih1 ih2 =>
    exact obind_congr rfl fun re => obind_congr (ih1 re.2.2 (.cons re.2.1.1 sh)) fun rl =>
      obind_congr (ih2 rl.2.2 (.cons re.2.1.2 sh)) fun _ => rfl
  | iter _ _ _ ih =>
    exact obind_congr rfl fun pc => obind_congr rfl fun re =>
      obind_congr (ih re.2.2 (.cons re.2.1 sh)) fun rb0 =>
        obind_congr (ih re.2.2 (.cons (ltJoin _ re.2.1 rb0.2.1) sh)) fun _ => rfl
  | @findM _ a _ _ _ ih | @anyM _ a _ _ _ ih | @mapM _ a _ _ _ _ ih =>
    exact obind_congr rfl fun pc => obind_congr rfl fun rl =>
      obind_congr (ih rl.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 sh)) fun _ => rfl
  | @consumeFirstM _ t0 _ _ _ _ ih =>
    exact obind_congr rfl fun pc => obind_congr rfl fun rl =>
      obind_congr (ih rl.2.2 (@EnvBShp.cons (embedTy t0) _ rl.2.1 sh)) fun _ => rfl
  | @foldM _ a u _ _ _ _ ih =>
    exact obind_congr rfl fun pc => obind_congr rfl fun rl => obind_congr rfl fun rz =>
      obind_congr (ih rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
        obind_congr (ih rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons (ltJoin u rz.2.1 rf0.2.1) sh))) fun _ => rfl

/-! ### Fused `@Expr.rec`/`@Comp.rec` for `compNoDhB`, `compInRangeB`, `noUnsupB`, `eraseLoopsC`, `compLoopCapsP` -/

private def isLegPB32ListTy : Ty pqSig → Bool
  | .list (.base (.bytes m)) => (m : Nat) == 32
  | _ => false

private def isLegDhSecretsTy : Ty pqSig → Ty pqSig → Bool
  | a, .prod b (.prod c d) => isLegPB32ListTy a && isLegPB32ListTy b && isLegPB32ListTy c && isLegPB32ListTy d
  | _, _ => false

private theorem isLegDhSecretsTy_eq (t u : Ty pqSig) :
    isDhSecretsTy (.prod (embedTy t) (embedTy u)) = isLegDhSecretsTy t u := by
  have hL : ∀ x : Ty pqSig, AuthNoDhSecrets.isPB32ListTy (embedTy x) = isLegPB32ListTy x := by
    intro x; cases x with
    | base b => cases b <;> rfl
    | list y => cases y with | base b => cases b <;> rfl | _ => rfl
    | _ => rfl
  cases u with
  | base b => cases b <;> rfl
  | prod b cd =>
    cases cd with
    | base b' => cases b' <;> rfl
    | prod c d => dsimp only [embedTy, isDhSecretsTy, isLegDhSecretsTy]; rw [hL, hL, hL, hL]
    | _ => rfl
  | _ => rfl

private noncomputable def eNoDhRecL {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) : Bool :=
  @Expr.rec pqSig pqxdhOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ a b c => a && b && c)
    (fun {_ t u} _ _ a b => !isLegDhSecretsTy t u && a && b)
    (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun _ a => a)
    true (fun _ a => a)
    (fun _ _ _ a b c => a && b && c) (fun _ _ _ a b c => a && b && c)
    (fun _ _ a b => a && b) (fun _ _ a => a)
    true (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ _ a b c => a && b && c)
    (fun _ a => a) (fun _ _ a b => a && b) (fun _ _ _ a b c => a && b && c)
    Γ t e

private theorem eNoDhRecL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    exprNoDhB (mapExpr e) = eNoDhRecL e := by
  induction e with
  | pair _ _ i1 i2 =>
    dsimp only [mapExpr, exprNoDhB]; rw [isLegDhSecretsTy_eq, i1, i2]; rfl
  | op o _ ia =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> exact ia
  | _ => simp only [mapExpr, exprNoDhB, eNoDhRecL, *]

private noncomputable def cNoDhRecL {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps LegS Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps LegS (fun _ _ _ => Bool)
    (fun e => eNoDhRecL e)
    (fun _ _ a b => a && b)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun _ _ => true)
    (fun g e => match g with
      | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
      | .inl (.sigSign _) | .inl (.sigVerify _) | .inl .kemKeyGen | .inl .kemEncaps
      | .inl .kemDecaps | .inl (.hkdfDerive96 _) | .inr _ => eNoDhRecL e
      | .inl _ => true)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ l _ mk p => eNoDhRecL l && p && eNoDhRecL mk)
    (fun _ l z _ f => eNoDhRecL l && eNoDhRecL z && f)
    Γ t c

private theorem cNoDhRecL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps LegS Γ t) :
    compNoDhB (mapL c) = cNoDhRecL c := by
  induction c with
  | ret e => exact eNoDhRecL_eq e
  | bind _ _ i1 i2 => exact congrArg₂ (· && ·) i1 i2
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    exact congrArg₂ (· && ·) (congrArg₂ (· && ·) (eNoDhRecL_eq b) i1) i2
  | sample s _ => cases s <;> rfl
  | query g e =>
    rcases g with pt | (m | ⟨⟩)
    · cases pt <;> first | exact eNoDhRecL_eq e | rfl
    · exact eNoDhRecL_eq e
    · exact eNoDhRecL_eq e
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 =>
    exact congrArg₂ (· && ·) (eNoDhRecL_eq e) i1
  | consumeFirstM _ l _ mk i1 =>
    exact congrArg₂ (· && ·) (congrArg₂ (· && ·) (eNoDhRecL_eq l) i1) (eNoDhRecL_eq mk)
  | foldM _ l z _ i1 =>
    exact congrArg₂ (· && ·) (congrArg₂ (· && ·) (eNoDhRecL_eq l) (eNoDhRecL_eq z)) i1

private noncomputable def cNoDhRecG {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface (fun _ _ _ => Bool)
    (fun e => eNoDhRecL e)
    (fun _ _ a b => a && b)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun b _ _ x y => eNoDhRecL b && x && y)
    (fun _ _ => true)
    (fun g e => match g with
      | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
      | .inl (.sigSign _) | .inl (.sigVerify _) | .inl .kemKeyGen | .inl .kemEncaps
      | .inl .kemDecaps | .inl (.hkdfDerive96 _) | .inr () => eNoDhRecL e
      | .inl _ => true)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ e _ b => eNoDhRecL e && b)
    (fun _ l _ mk p => eNoDhRecL l && p && eNoDhRecL mk)
    (fun _ l z _ f => eNoDhRecL l && eNoDhRecL z && f)
    Γ t c

private theorem cNoDhRecG_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    cNoDhRecL (liftGdhToSigDdh c) = cNoDhRecG c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with pt | ⟨⟩ <;> [cases pt <;> rfl; rfl]
  | bind _ _ i1 i2 => exact congrArg₂ (· && ·) i1 i2
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl i1) i2
  | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1 =>
    exact congrArg₂ (· && ·) rfl i1
  | consumeFirstM _ _ _ _ i1 => exact congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl i1) rfl
  | foldM _ _ _ _ i1 => exact congrArg₂ (· && ·) rfl i1

private noncomputable def inRangeRecL {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps LegS Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps LegS (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ => true)
    (fun g _ => match g with
      | .inl (.sigSign m) | .inl (.sigVerify m) | .inr (.inl m) => m.val.ble CanonComp.tightWidths.sig.val
      | .inl (.hkdfDerive96 m) => m.val.ble CanonComp.tightWidths.hkdf.val
      | _ => true)
    (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b)
    (fun _ _ _ _ b => b) (fun _ _ _ _ b => b)
    Γ t c

private theorem inRangeRecL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps LegS Γ t) :
    compInRangeB (mapL c) = inRangeRecL c := by
  induction c with
  | ret _ => rfl
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact congrArg₂ (· && ·) i1 i2
  | sample s _ => cases s <;> rfl
  | query g _ =>
    rcases g with pt | (m | ⟨⟩)
    · cases pt <;> rfl
    · rfl
    · rfl
  | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
  | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1

private noncomputable def inRangeRecG {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ => true)
    (fun g _ => match g with
      | .inl (.sigSign m) | .inl (.sigVerify m) => m.val.ble CanonComp.tightWidths.sig.val
      | .inl (.hkdfDerive96 m) => m.val.ble CanonComp.tightWidths.hkdf.val
      | _ => true)
    (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b)
    (fun _ _ _ _ b => b) (fun _ _ _ _ b => b)
    Γ t c

private theorem inRangeRecG_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    inRangeRecL (liftGdhToSigDdh c) = inRangeRecG c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with pt | ⟨⟩ <;> [cases pt <;> rfl; rfl]
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact congrArg₂ (· && ·) i1 i2
  | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
  | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1

private noncomputable def capsERecL {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) : List ℕ :=
  @Expr.rec pqSig pqxdhOps (fun _ _ _ => List ℕ)
    (fun _ => []) [] (fun _ => []) (fun _ => [])
    (fun _ _ a b => a ++ b) (fun _ _ a b => a ++ b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a ++ b) (fun _ _ a b => a ++ b)
    (fun _ a => a) (fun _ _ a b => a ++ b)
    (fun _ _ _ a b c => a ++ b ++ c) (fun _ _ a b => a ++ b)
    (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun _ a => a)
    [] (fun _ a => a)
    (fun _ _ _ a b c => a ++ b ++ c) (fun _ _ _ a b c => a ++ b ++ c)
    (fun _ _ a b => a ++ b) (fun _ _ a => a)
    [] (fun _ _ a b => a ++ b) (fun _ a => a)
    (fun _ _ a b => a ++ b) (fun _ _ _ a b => a ++ b)
    (fun K _ _ a b => K :: (a ++ b)) (fun K _ _ a b => K :: (a ++ b))
    (fun K _ _ a b => K :: (a ++ b)) (fun K _ _ _ a b c => K :: (a ++ b ++ c))
    (fun _ a => a) (fun _ _ a b => a ++ b) (fun _ _ _ a b c => a ++ b ++ c)
    Γ t e

private theorem capsERecL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    exprLoopCapsP e = capsERecL e := by
  induction e <;> simp only [exprLoopCapsP, capsERecL, *]

private noncomputable def capsRec {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) : List ℕ :=
  @Comp.rec pqSig ι T pqxdhOps I (fun _ _ _ => List ℕ)
    (fun e => capsERecL e)
    (fun _ _ a b => a ++ b)
    (fun b _ _ c d => capsERecL b ++ c ++ d)
    (fun e _ _ n s => capsERecL e ++ n ++ s)
    (fun e _ _ l r => capsERecL e ++ l ++ r)
    (fun _ e => capsERecL e) (fun _ e => capsERecL e)
    (fun n e _ b => n :: (capsERecL e ++ b))
    (fun K l _ p => K :: (capsERecL l ++ p))
    (fun K l _ p => K :: (capsERecL l ++ p))
    (fun K l _ f => K :: (capsERecL l ++ f))
    (fun K l _ mk p => K :: (capsERecL l ++ p ++ capsERecL mk))
    (fun K l z _ f => K :: (capsERecL l ++ capsERecL z ++ f))
    Γ t c

private theorem capsRec_eq {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    compLoopCapsP c = capsRec c := by
  induction c <;> simp only [compLoopCapsP, capsRec, capsERecL_eq, *]

private noncomputable def noUnsupRecL {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps LegS Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps LegS (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ a => (capsERecL a).isEmpty)
    (fun g _ => match g with
      | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
      | .inl (.sigSign _) | .inl (.sigVerify _) | .inl .kemKeyGen | .inl .kemEncaps
      | .inl .kemDecaps | .inl (.hkdfDerive96 _) | .inr _ => true
      | .inl _ => false)
    (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b)
    (fun _ _ _ _ b => b) (fun _ _ _ _ b => b)
    Γ t c

private theorem noUnsupRecL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps LegS Γ t) :
    noUnsupB c = noUnsupRecL c := by
  induction c with
  | sample _ a => dsimp only [noUnsupB, noUnsupRecL]; rw [capsERecL_eq]
  | query g _ => rcases g with pt | _ <;> [cases pt <;> rfl; rfl]
  | _ => simp only [noUnsupB, noUnsupRecL, *]

private noncomputable def noUnsupRecG {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ a => (capsERecL a).isEmpty)
    (fun g _ => match g with
      | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
      | .inl (.sigSign _) | .inl (.sigVerify _) | .inl .kemKeyGen | .inl .kemEncaps
      | .inl .kemDecaps | .inl (.hkdfDerive96 _) | .inr () => true
      | .inl _ => false)
    (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ _ b => b)
    (fun _ _ _ _ b => b) (fun _ _ _ _ b => b)
    Γ t c

private theorem noUnsupRecG_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    noUnsupB (liftGdhToSigDdh c) = noUnsupRecG c := by
  rw [noUnsupRecL_eq]
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with pt | ⟨⟩ <;> [cases pt <;> rfl; rfl]
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact congrArg₂ (· && ·) i1 i2
  | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
  | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1

private noncomputable def eraseERecL {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    Expr pqxdhOps Γ t :=
  @Expr.rec pqSig pqxdhOps (fun Γ t _ => Expr pqxdhOps Γ t)
    (fun v => .var v) .unit (fun b => .bool b) (fun n => .nat n)
    (fun _ _ a b => .add a b) (fun _ _ a b => .sub a b)
    (fun k _ a => .mulK k a) (fun k _ a => .divK k a) (fun k _ a => .modK k a)
    (fun _ _ a b => .lt a b) (fun _ _ a b => .eqN a b)
    (fun _ a => .not a) (fun _ _ a b => .and a b)
    (fun _ _ _ c a b => .ite c a b) (fun _ _ a b => .pair a b)
    (fun _ a => .fst a) (fun _ a => .snd a) (fun _ a => .inl a) (fun _ a => .inr a)
    .none (fun _ a => .some a)
    (fun _ _ _ e n s => .caseOpt e n s) (fun _ _ _ e l r => .caseSum e l r)
    (fun _ _ x b => .letE x b) (fun o _ a => .op o a)
    .nil (fun _ _ x l => .cons x l) (fun _ l => .len l)
    (fun _ _ n l => .take n l) (fun _ _ _ a b => .appendL 0 a b)
    (fun _ _ _ l p => .findB 0 l p) (fun _ _ _ l p => .anyB 0 l p)
    (fun _ _ _ l f => .mapB 0 l f) (fun _ _ _ _ l z f => .foldrB 0 l z f)
    (fun _ a => .tconst a) (fun _ _ m i => .tget m i) (fun _ _ _ m i a => .tset m i a)
    Γ t e

private theorem eraseERecL_eq {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    eraseLoopsE e = eraseERecL e := by
  induction e <;> simp only [eraseLoopsE, eraseERecL, *]

private noncomputable def eraseRec {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    Comp pqxdhOps I Γ t :=
  @Comp.rec pqSig ι T pqxdhOps I (fun Γ t _ => Comp pqxdhOps I Γ t)
    (fun e => .ret (eraseERecL e))
    (fun _ _ c k => .bind c k)
    (fun b _ _ c d => .ite (eraseERecL b) c d)
    (fun e _ _ n s => .caseOpt (eraseERecL e) n s)
    (fun e _ _ l r => .caseSum (eraseERecL e) l r)
    (fun s e => .sample s (eraseERecL e))
    (fun g e => .query g (eraseERecL e))
    (fun _ e _ b => .iter 0 (eraseERecL e) b)
    (fun _ l _ p => .findM 0 (eraseERecL l) p)
    (fun _ l _ p => .anyM 0 (eraseERecL l) p)
    (fun _ l _ f => .mapM 0 (eraseERecL l) f)
    (fun _ l _ mk p => .consumeFirstM 0 (eraseERecL l) p (eraseERecL mk))
    (fun _ l z _ f => .foldM 0 (eraseERecL l) (eraseERecL z) f)
    Γ t c

private theorem eraseRec_eq {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    eraseLoopsC c = eraseRec c := by
  induction c <;> simp only [eraseLoopsC, eraseRec, eraseERecL_eq, *]

private theorem eraseRec_congr {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} {c c0 : Comp pqxdhOps I Γ t}
    (h : eraseRec c = eraseRec c0) :
    eraseLoopsC c = eraseLoopsC c0 := by
  rw [eraseRec_eq, eraseRec_eq]; exact h

private theorem kiCertOK_mapL_of_fast (guard : Bool) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {cs : List LoopCapTag} {sh : EnvBShp (embedCtx Γ)} {out : BShp (embedTy t)} {fp : FuelPoly}
    (c : Comp pqxdhOps LegS Γ t)
    (h : (match cdRecL c guard cs sh with
          | some r => r.2.2.isEmpty && ltLe t r.2.1 out && polyLe r.1 fp && cNoDhRecL c && inRangeRecL c
          | none => false) = true) :
    kiCertOK guard cs sh out fp (mapL c) = true := by
  unfold kiCertOK
  simp only [cdRecL_eq, cNoDhRecL_eq, inRangeRecL_eq, ltLe_eq]
  cases hc : cdRecL c guard cs sh with
  | none => simp [hc] at h
  | some r => rw [hc] at h; exact h

private theorem kiCertOK_mapG_of_fast {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {cs : List LoopCapTag} {sh : EnvBShp (embedCtx Γ)} {out : BShp (embedTy t)} {fp : FuelPoly}
    (c : Comp pqxdhOps pqGapDhIface Γ t)
    (h : (match cdRecG c cs sh with
          | some r => r.2.2.isEmpty && ltLe t r.2.1 out && polyLe r.1 fp && cNoDhRecG c && inRangeRecG c
          | none => false) = true) :
    kiCertOK false cs sh out fp (mapG c) = true := by
  refine kiCertOK_mapL_of_fast false (liftGdhToSigDdh c) ?_
  rw [cdRecG_eq, cNoDhRecG_eq, inRangeRecG_eq]
  exact h

/-! ## Whole-Arm `Gdh` Certificates -/

local macro "mkGdhArm" nm:ident sh:term:max cs:term:max fn:term:max : command =>
  `(theorem $nm (f : KeyIndKFuels) :
      KiArmCert (.cons gdh1Shp (.cons $sh .nil)) (respShp, gdh1Shp) polyOn (kiAF f) f.kOff (mapL ($fn f.kOn)) := by
    refine kiArmCert_mk $cs (kiCertOK_mapL false (c := $fn f.kOn) (c0 := $fn 0) (eraseRec_congr rfl) ?_) ?_
    · refine kiCertOK_mapL_of_fast false ($fn 0) ?_
      as_aux_lemma => kernel_rfl
    · rw [compLoopCaps_mapL _ (noUnsupRecL_eq _ ▸ rfl), capsRec_eq]
      repeat first | exact trivial | refine ⟨le_rfl, ?_⟩)

mkGdhArm arm_gdhInitP none [.kOn] gdhKindInitPrinLeg
mkGdhArm arm_gdhCorrupt none [.kOn, .kOn]
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB M bSt u))
mkGdhArm arm_gdhSpk (none, none) (List.replicate 4 .kOn) gdhKindGenSpkLegH
mkGdhArm arm_gdhOpk (none, (none, none)) [.kOn] gdhKindGenOpkLeg

set_option maxRecDepth 4096 in
theorem arm_gdhIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    KiArmCert (.cons (gdh1Shp, fgShp) (.cons initQRawShp .nil)) (respShp, (gdh1Shp, fgShp)) polyOn
      (kiAF f) f.kOff (mapL (gdhKindInitiateSessLegH S f opk)) := by
  refine kiArmCert_mk (List.replicate 11 .kOn ++ [.kRo] ++ List.replicate 7 .kOn)
    (kiCertOK_mapL true (c := gdhKindInitiateSessLegH S f opk)
      (c0 := gdhKindInitiateSessLegH kiS0 kiF0 opk) (erase_gdhIni S f opk) ?_) ?_
  · refine kiCertOK_mapL_of_fast true (gdhKindInitiateSessLegH kiS0 kiF0 opk) ?_
    cases opk <;> (as_aux_lemma => kernel_rfl)
  · have hU : noUnsupB (gdhKindInitiateSessLegH kiS0 kiF0 opk) = true := by
      rw [noUnsupRecL_eq]; cases opk <;> (as_aux_lemma => kernel_rfl)
    rw [compLoopCaps_mapL _ (noUnsupB_of_erase (erase_gdhIni S f opk) hU), caps_gdhIni]
    repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩

local macro "mkGdhSess" nm:ident cs:term:max fn:term:max her:ident hcp:ident : command =>
  `(set_option maxRecDepth 4096 in
    theorem $nm (S : Setup) (f : KeyIndKFuels) :
        KiArmCert (.cons (gdh1Shp, fgShp) (.cons accQRawShp .nil)) (respShp, (gdh1Shp, fgShp)) polyOn
          (kiAF f) f.kOff (mapL ($fn S f)) := by
      refine kiArmCert_mk $cs (kiCertOK_mapL true (c := $fn S f) (c0 := $fn kiS0 kiF0) ($her S f) ?_) ?_
      · refine kiCertOK_mapL_of_fast true ($fn kiS0 kiF0) ?_
        as_aux_lemma => kernel_rfl
      · have hU : noUnsupB ($fn kiS0 kiF0) = true := by
          rw [noUnsupRecL_eq]; as_aux_lemma => kernel_rfl
        rw [compLoopCaps_mapL _ (noUnsupB_of_erase ($her S f) hU), ($hcp)]
        repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩)

mkGdhSess arm_gdhAccNoOpk (List.replicate 6 .kOn ++ [.kRo, .kOn, .kOn])
  gdhKindAcceptNoOpkSessLegH erase_gdhAccNoOpk caps_gdhAccNoOpk
mkGdhSess arm_gdhAccOpk (List.replicate 7 .kOn ++ [.kRo, .kOn, .kOn, .kOn, .kRo, .kOn, .kOn, .kOn])
  gdhKindAcceptOpkSessLegH erase_gdhAccOpk caps_gdhAccOpk

mkGdhArm arm_gdhTest (declShp 32 1568 _) (List.replicate 6 .kOn)
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB M bSt sid))
mkGdhArm arm_gdhReveal (declShp 32 1568 _) (List.replicate 4 .kOn)
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB M bSt sid))

theorem arm_gdhReg (f : KeyIndKFuels) :
    KiArmCert (.cons gdh1Shp (.cons (⟨116508, 0⟩ : BLin) .nil)) (respShp, gdh1Shp) polyOn
      (kiAF f) f.kOff
      (mapL (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))) := by
  refine kiArmCert_mk (guard := true) [] ?_ ?_
  · refine kiCertOK_mapL_of_fast true (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)) ?_
    as_aux_lemma => kernel_rfl
  · have hU : noUnsupB (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)) = true := by
      rw [noUnsupRecL_eq]; as_aux_lemma => kernel_rfl
    rw [compLoopCaps_mapL _ hU, capsRec_eq]
    trivial

mkGdhArm arm_gdhRevSpk (none, none) [.kOn, .kOn]
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB M bSt x))

set_option maxRecDepth 4096 in
theorem arm_gdhFin (S : Setup) (f : KeyIndKFuels) :
    KiArmCert (.cons (paShp, simShp) (.cons () .nil)) (⟨32, 0⟩ : BLin) polyFin (kiAF f)
      (f.kOn + f.kOff) (pqSigDdhToAuthC (liftGdhAtomic gdhLift1Key (gdhFinishKH S f))) := by
  dsimp only [liftGdhAtomic, gdhLift1Key]
  rw [liftGdhComp_eq_liftGdhToSigDdh]
  change KiArmCert _ _ _ _ _ (mapG (gdhFinishKH S f))
  refine kiArmCert_mk ([.kDh, .kDh] ++ List.replicate 6 .kOn ++ List.replicate 6 .kDh)
    (kiCertOK_mapG false (c := gdhFinishKH S f) (c0 := gdhFinishKH kiS0 kiF0)
      (eraseRec_congr rfl) ?_) ?_
  · refine kiCertOK_mapG_of_fast (gdhFinishKH kiS0 kiF0) ?_
    as_aux_lemma => kernel_rfl
  · let d := min f.kOn S.N_dh
    let s := min f.kOn S.N_sess_tot
    rw [compLoopCaps_mapG _ (noUnsupRecG_eq _ ▸ rfl), capsRec_eq,
      show capsRec (gdhFinishKH S f) =
        [f.kOff, f.kOff, d, d, d, f.kOn, s, d, f.kOff, f.kOff, f.kOff, f.kOff, f.kOff, f.kOff] from rfl]
    repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩ |
      refine ⟨Nat.le_add_left _ _, ?_⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXGdh
