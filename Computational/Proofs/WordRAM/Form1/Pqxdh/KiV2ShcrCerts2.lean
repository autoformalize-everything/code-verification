/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Split Kernel-Reduced `evalCompDXG` Certificates (`KiV2ShcrCerts2`)

Untrusted proof module (`std3` axioms only). Isolates `cert_initPost` and `cert_accPost` so
`PqCanonKiShcrCerts`, `KiV2ShcrCerts2`, and `PqCanonKiShcrArms` each stay strictly `<= 60s`
and `< 4.5 GB` RSS.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts2

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (accQTy initQTy)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps pqAtomicSig pqPrimIface)
open SignalPqxdh.AtomicLift (aiPrim compRename embedCtx embedTy embedVar exprRename liftRen
  mapComp mapExpr mapSamp tlPrimKeyInd)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2 runAt4 runAt5)
open AuthMkSimDynXEval (BLin BShp CompHooks DXRes EnvBShp FuelPoly LoopCapTag evalCompDXG
  evalExprDXG guardB natAdd natJoin natLe natMulK popCap)
open AuthMkSimDynXHooks (auMkOpH)
open CanonComp (castPB tightWidths)
open CanonCompWidenX (canonAuthPTagQueryG pnatSubX wdX widenPBEX widenSigDomG)
open PqCanonKiShcrCerts (accArmPost2G bytesBot canonX certPairOK certPairOK_congr_cXP
  csAccPost csInitPost erase_accArmPost2G erase_initArmPost2G initArmPost2G kiHonestCH kiRawCH
  kiS0 polyLe polyOn rShpHon rShpRaw stShpHon stShpRaw)
open WireIso (pqPrimToAuthC)

/-! ## §1. Fused `@Ty.rec` / `@Var.rec` / `@Expr.rec` / `@Comp.rec` `evalCompDXG` Evaluator -/

private noncomputable def tBot (t : Ty pqAtomicSig) : BShp t :=
  @Ty.rec pqAtomicSig (fun t => BShp t)
    (fun _ => ⟨0, 0⟩) () () (some ⟨0, 0⟩)
    (fun _ a => a) (fun _ _ a b => (a, b)) (fun _ _ a b => (a, b))
    (fun _ a => a) (fun _ a => a) t

private noncomputable def tJoin (t : Ty pqAtomicSig) : BShp t → BShp t → BShp t :=
  @Ty.rec pqAtomicSig (fun t => BShp t → BShp t → BShp t)
    (fun _ a b => BLin.max a b) (fun _ _ => ()) (fun _ _ => ()) (fun a b => natJoin a b)
    (fun _ fa a b => fa a b)
    (fun _ _ fa fb a b => (fa a.1 b.1, fb a.2 b.2))
    (fun _ _ fa fb a b => (fa a.1 b.1, fb a.2 b.2))
    (fun _ fa a b => fa a b) (fun _ fa a b => fa a b) t

private noncomputable def tLe (t : Ty pqAtomicSig) : BShp t → BShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => BShp t → BShp t → Bool)
    (fun _ a b => BLin.le a b) (fun _ _ => true) (fun _ _ => true) (fun a b => natLe a b)
    (fun _ fa a b => fa a b)
    (fun _ _ fa fb a b => fa a.1 b.1 && fb a.2 b.2)
    (fun _ _ fa fb a b => fa a.1 b.1 && fb a.2 b.2)
    (fun _ fa a b => fa a b) (fun _ fa a b => fa a b) t

private theorem tBot_eq (t : Ty pqAtomicSig) : BShp.bot t = tBot t := by
  induction t <;> simp only [BShp.bot, tBot, *]

private theorem tJoin_eq (t : Ty pqAtomicSig) (a b : BShp t) : BShp.join t a b = tJoin t a b := by
  induction t <;> simp only [BShp.join, tJoin, *]

private theorem tLe_eq (t : Ty pqAtomicSig) (a b : BShp t) : BShp.le t a b = tLe t a b := by
  induction t <;> simp only [BShp.le, tLe, *]

private noncomputable def ltBot (t : Ty pqSig) : BShp (embedTy t) :=
  @Ty.rec pqSig (fun t => BShp (embedTy t))
    (fun _ => ⟨0, 0⟩) () () (some ⟨0, 0⟩)
    (fun _ a => a) (fun _ _ a b => (a, b)) (fun _ _ a b => (a, b))
    (fun _ a => a) (fun _ a => a) t

private noncomputable def ltJoin (t : Ty pqSig) : BShp (embedTy t) → BShp (embedTy t) → BShp (embedTy t) :=
  @Ty.rec pqSig (fun t => BShp (embedTy t) → BShp (embedTy t) → BShp (embedTy t))
    (fun _ a b => BLin.max a b) (fun _ _ => ()) (fun _ _ => ()) (fun a b => natJoin a b)
    (fun _ fa a b => fa a b)
    (fun _ _ fa fb a b => (fa a.1 b.1, fb a.2 b.2))
    (fun _ _ fa fb a b => (fa a.1 b.1, fb a.2 b.2))
    (fun _ fa a b => fa a b) (fun _ fa a b => fa a b) t

private noncomputable def ltLe (t : Ty pqSig) : BShp (embedTy t) → BShp (embedTy t) → Bool :=
  @Ty.rec pqSig (fun t => BShp (embedTy t) → BShp (embedTy t) → Bool)
    (fun _ a b => BLin.le a b) (fun _ _ => true) (fun _ _ => true) (fun a b => natLe a b)
    (fun _ fa a b => fa a b)
    (fun _ _ fa fb a b => fa a.1 b.1 && fb a.2 b.2)
    (fun _ _ fa fb a b => fa a.1 b.1 && fb a.2 b.2)
    (fun _ fa a b => fa a b) (fun _ fa a b => fa a b) t

private theorem ltBot_eq (t : Ty pqSig) : tBot (embedTy t) = ltBot t := by
  induction t with
  | base b => cases b <;> rfl
  | unit | bool | nat => rfl
  | prod _ _ i1 i2 | sum _ _ i1 i2 => exact Prod.ext i1 i2
  | opt _ i1 | list _ i1 | tbl _ i1 => exact i1

private theorem ltJoin_eq (t : Ty pqSig) (a b : BShp (embedTy t)) :
    tJoin (embedTy t) a b = ltJoin t a b := by
  induction t with
  | base b => cases b; rfl
  | unit | bool | nat => rfl
  | prod _ _ i1 i2 | sum _ _ i1 i2 => exact Prod.ext (i1 a.1 b.1) (i2 a.2 b.2)
  | opt _ i1 | list _ i1 | tbl _ i1 => exact i1 a b

private theorem ltLe_eq (t : Ty pqSig) (a b : BShp (embedTy t)) :
    tLe (embedTy t) a b = ltLe t a b := by
  induction t with
  | base b => cases b; rfl
  | unit | bool | nat => rfl
  | prod _ _ i1 i2 | sum _ _ i1 i2 => exact congrArg₂ (· && ·) (i1 a.1 b.1) (i2 a.2 b.2)
  | opt _ i1 | list _ i1 | tbl _ i1 => exact i1 a b

private noncomputable def envGet {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvBShp Γ) (v : Var Γ t) : BShp t :=
  @Var.rec pqAtomicSig (fun Γ t _ => EnvBShp Γ → BShp t)
    (fun sh => match sh with | .cons s _ => s)
    (fun _ ih sh => match sh with | .cons _ sh' => ih sh')
    Γ t v sh

private theorem envGet_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvBShp Γ) (v : Var Γ t) : EnvBShp.get sh v = envGet sh v := by
  induction v with
  | zero => cases sh; rfl
  | succ _ ih => cases sh; exact ih _

private noncomputable def lEnvGet {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (sh : EnvBShp (embedCtx Γ)) (v : Var Γ t) : BShp (embedTy t) :=
  @Var.rec pqSig (fun Γ t _ => EnvBShp (embedCtx Γ) → BShp (embedTy t))
    (fun sh => match sh with | .cons s _ => s)
    (fun _ ih sh => match sh with | .cons _ sh' => ih sh')
    Γ t v sh

private theorem lEnvGet_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (sh : EnvBShp (embedCtx Γ)) (v : Var Γ t) : envGet sh (embedVar v) = lEnvGet sh v := by
  induction v with
  | zero => cases sh; rfl
  | succ _ ih => cases sh; exact ih _

private def obind {α β : Type} (x : Option α) (f : α → Option β) : Option β :=
  match x with | some a => f a | none => none

private theorem obind_congr {α β : Type} {x y : Option α} {f g : α → Option β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) : obind x f = obind y g := by
  rw [hxy]; cases y with | none => rfl | some a => exact hfg a

private theorem obind_assoc {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → Option γ) :
    obind (obind x f) g = obind x (fun a => obind (f a) g) := by
  cases x <;> rfl

private theorem obind_some {α β : Type} (a : α) (f : α → Option β) :
    obind (some a) f = f a := rfl

private theorem option_bind_eq_obind {α β : Type} (x : Option α) (f : α → Option β) :
    x.bind f = obind x f := by
  cases x <;> rfl

private theorem fp_zero_add (p : FuelPoly) : FuelPoly.zero.add p = p := by
  cases p; simp [FuelPoly.zero, FuelPoly.add]

private theorem fp_add_zero (p : FuelPoly) : p.add FuelPoly.zero = p := by
  cases p; simp [FuelPoly.zero, FuelPoly.add]

private theorem fp_add_assoc (p q r : FuelPoly) : (p.add q).add r = p.add (q.add r) := by
  cases p; cases q; cases r; simp [FuelPoly.add, Nat.add_assoc]

private def evalLegOpDX : (o : pqxdhOps.Op) → BShp (embedTy (pqxdhOps.dom o)) →
    Option (FuelPoly × BShp (embedTy (pqxdhOps.cod o)))
  | .inl (.lit w v), s => auMkOpH (.pbytesLit w v) s
  | .inl (.cat m n), s => auMkOpH (.pbytesCat m n) s
  | .inl (.cons b w), s => auMkOpH (.pbytesCons b w) s
  | .inl (.widen w d), s => auMkOpH (.pbytesWiden w d) s
  | .inl (.takeK w k), s => auMkOpH (.pbytesTakeK w k) s
  | .inl (.take w), s => auMkOpH (.pbytesTake w) s
  | .inl (.drop w), s => auMkOpH (.pbytesDrop w) s
  | .inl (.len w), s => auMkOpH (.pbytesLen w) s
  | .inl (.eq m n), s => auMkOpH (.pbytesEq m n) s
  | .inl .varint, s => auMkOpH .pbVarint s
  | .inr (.lit k), s => auMkOpH (.pu32Lit k) s
  | .inr .ofNat, s => auMkOpH .pu32OfNat s
  | .inr .toNat, s => auMkOpH .pu32ToNat s
  | .inr .eq, s => auMkOpH .pu32Eq s

private noncomputable def edRecA {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : List LoopCapTag → EnvBShp Γ → Option (DXRes t) :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun Γ t _ => List LoopCapTag → EnvBShp Γ → Option (DXRes t))
    (fun v cs sh => some (.zero, envGet sh v, cs))
    (fun cs _ => some (.zero, (), cs))
    (fun _ cs _ => some (.zero, (), cs))
    (fun n cs _ => some (.zero, some ⟨n, 0⟩, cs))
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
        some (rc.1.add (ra.1.max rb.1), tJoin t ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
      some (ra.1.add rb.1, (ra.2.1, rb.2.1), rb.2.2))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1.1, ra.2.2))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1.2, ra.2.2))
    (fun {_ _ u} _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, (ra.2.1, tBot u), ra.2.2))
    (fun {_ t _} _ fb cs sh => obind (fb cs sh) fun rb => some (rb.1, (tBot t, rb.2.1), rb.2.2))
    (fun {_ t} cs _ => some (.zero, tBot t, cs))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun {_ a u} _ _ _ fe fn fs cs sh =>
      obind (fe cs sh) fun re => obind (fn re.2.2 sh) fun rn =>
        obind (fs rn.2.2 (@EnvBShp.cons a _ re.2.1 sh)) fun rs =>
          some (re.1.add (rn.1.max rs.1), tJoin u rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr cs sh =>
      obind (fe cs sh) fun re => obind (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
        obind (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
          some (re.1.add (rl.1.max rr.1), tJoin v rl.2.1 rr.2.1, rr.2.2))
    (fun _ _ fx fb cs sh => obind (fx cs sh) fun rx => obind (fb rx.2.2 (.cons rx.2.1 sh)) fun rb =>
      some (rx.1.add rb.1, rb.2.1, rb.2.2))
    (fun o _ fa cs sh => obind (fa cs sh) fun ra => obind (auMkOpH o ra.2.1) fun ro =>
      some (ra.1.add ro.1, ro.2, ra.2.2))
    (fun {_ t} cs _ => some (.zero, tBot t, cs))
    (fun {_ t} _ _ fx fl cs sh => obind (fx cs sh) fun rx => obind (fl rx.2.2 sh) fun rl =>
      some (rx.1.add rl.1, tJoin t rx.2.1 rl.2.1, rl.2.2))
    (fun _ fl cs sh => obind (fl cs sh) fun rl => some (rl.1, none, rl.2.2))
    (fun _ _ fn fl cs sh => obind (fn cs sh) fun rn => obind (fl rn.2.2 sh) fun rl =>
      some (rn.1.add rl.1, rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
      some (ra.1.add rb.1, tJoin t ra.2.1 rb.2.1, rb.2.2))
    (fun {_ a} _ _ _ fl fp cs sh =>
      obind (popCap cs) fun pc => obind (fl pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, rl.2.1, rp.2.2))
    (fun {_ a} _ _ _ fl fp cs sh =>
      obind (popCap cs) fun pc => obind (fl pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, (), rp.2.2))
    (fun {_ a _} _ _ _ fl ff cs sh =>
      obind (popCap cs) fun pc => obind (fl pc.2 sh) fun rl =>
        obind (ff rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)) fun rf =>
          obind (rf.1.mulTag pc.1) fun m => some (rl.1.add m, rf.2.1, rf.2.2))
    (fun {_ a u} _ _ _ _ fl fz ff cs sh =>
      obind (popCap cs) fun pc => obind (fl pc.2 sh) fun rl => obind (fz rl.2.2 sh) fun rz =>
        obind (ff rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
        let inv := tJoin u rz.2.1 rf0.2.1
        obind (ff rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons inv sh))) fun rf =>
          obind (guardB (tLe u rf.2.1 inv)) fun _ =>
            obind (rf.1.mulTag pc.1) fun m => some ((rl.1.add rz.1).add m, inv, rf.2.2))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fm fi cs sh => obind (fm cs sh) fun rm => obind (fi rm.2.2 sh) fun ri =>
      some (rm.1.add ri.1, rm.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fa cs sh =>
      obind (fm cs sh) fun rm => obind (fi rm.2.2 sh) fun ri => obind (fa ri.2.2 sh) fun ra =>
        some ((rm.1.add ri.1).add ra.1, tJoin t rm.2.1 ra.2.1, ra.2.2))
    Γ t e

private noncomputable def edRecL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) : List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)) :=
  @Expr.rec pqSig pqxdhOps (fun Γ t _ => List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)))
    (fun v cs sh => some (.zero, lEnvGet sh v, cs))
    (fun cs _ => some (.zero, (), cs))
    (fun _ cs _ => some (.zero, (), cs))
    (fun n cs _ => some (.zero, some ⟨n, 0⟩, cs))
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
    (fun {_ t} cs _ => some (.zero, ltBot t, cs))
    (fun _ fa cs sh => obind (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun {_ a u} _ _ _ fe fn fs cs sh =>
      obind (fe cs sh) fun re => obind (fn re.2.2 sh) fun rn =>
        obind (fs rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun rs =>
          some (re.1.add (rn.1.max rs.1), ltJoin u rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr cs sh =>
      obind (fe cs sh) fun re => obind (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
        obind (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
          some (re.1.add (rl.1.max rr.1), ltJoin v rl.2.1 rr.2.1, rr.2.2))
    (fun _ _ fx fb cs sh => obind (fx cs sh) fun rx => obind (fb rx.2.2 (.cons rx.2.1 sh)) fun rb =>
      some (rx.1.add rb.1, rb.2.1, rb.2.2))
    (fun o _ fa cs sh => obind (fa cs sh) fun ra => obind (evalLegOpDX o ra.2.1) fun ro =>
      some (ra.1.add ro.1, ro.2, ra.2.2))
    (fun {_ t} cs _ => some (.zero, ltBot t, cs))
    (fun {_ t} _ _ fx fl cs sh => obind (fx cs sh) fun rx => obind (fl rx.2.2 sh) fun rl =>
      some (rx.1.add rl.1, ltJoin t rx.2.1 rl.2.1, rl.2.2))
    (fun _ fl cs sh => obind (fl cs sh) fun rl => some (rl.1, none, rl.2.2))
    (fun _ _ fn fl cs sh => obind (fn cs sh) fun rn => obind (fl rn.2.2 sh) fun rl =>
      some (rn.1.add rl.1, rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb cs sh => obind (fa cs sh) fun ra => obind (fb ra.2.2 sh) fun rb =>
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
    (fun _ _ fm fi cs sh => obind (fm cs sh) fun rm => obind (fi rm.2.2 sh) fun ri =>
      some (rm.1.add ri.1, rm.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fa cs sh =>
      obind (fm cs sh) fun rm => obind (fi rm.2.2 sh) fun ri => obind (fa ri.2.2 sh) fun ra =>
        some ((rm.1.add ri.1).add ra.1, ltJoin t rm.2.1 ra.2.1, ra.2.2))
    Γ t e

private theorem edRecA_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    evalExprDXG auMkOpH cs sh e = edRecA e cs sh := by
  induction e generalizing cs with
  | var v => exact congrArg (fun x => some (FuelPoly.zero, x, cs)) (envGet_eq sh v)
  | unit | bool _ | nat _ => rfl
  | none | nil => exact congrArg (fun x => some (FuelPoly.zero, x, cs)) (tBot_eq _)
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 =>
    dsimp only [evalExprDXG]
    rw [option_bind_eq_obind, i1 cs sh]
    exact obind_congr rfl fun ra => by rw [option_bind_eq_obind, i2 ra.2.2 sh]; rfl
  | mulK _ _ i1 | divK _ _ i1 | modK _ _ i1 | not _ i1 | fst _ i1 | snd _ i1
  | some _ i1 | len _ i1 | tconst _ i1 =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, i1 cs sh]; rfl
  | inl _ i1 =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, i1 cs sh]
    exact obind_congr rfl fun ra => by rw [tBot_eq]
  | inr _ i1 =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, i1 cs sh]
    exact obind_congr rfl fun rb => by rw [tBot_eq]
  | ite _ _ _ ic ia ib | tset _ _ _ ic ia ib =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, ic cs sh]
    exact obind_congr rfl fun rc => by
      rw [option_bind_eq_obind, ia rc.2.2 sh]
      exact obind_congr rfl fun ra => by
        rw [option_bind_eq_obind, ib ra.2.2 sh]
        exact obind_congr rfl fun rb => by rw [tJoin_eq]
  | @caseOpt _ a _ _ _ _ ie in0 is0 =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, ie cs sh]
    exact obind_congr rfl fun re => by
      rw [option_bind_eq_obind, in0 re.2.2 sh]
      exact obind_congr rfl fun rn => by
        rw [option_bind_eq_obind, is0 rn.2.2 (@EnvBShp.cons a _ re.2.1 sh)]
        exact obind_congr rfl fun rs => by rw [tJoin_eq]
  | caseSum _ _ _ ie il ir =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, ie cs sh]
    exact obind_congr rfl fun re => by
      rw [option_bind_eq_obind, il re.2.2 (.cons re.2.1.1 sh)]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ir rl.2.2 (.cons re.2.1.2 sh)]
        exact obind_congr rfl fun rr => by rw [tJoin_eq]
  | letE _ _ ix ib =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, ix cs sh]
    exact obind_congr rfl fun rx => by rw [option_bind_eq_obind, ib rx.2.2 (.cons rx.2.1 sh)]; rfl
  | op _ _ ia =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, ia cs sh]
    exact obind_congr rfl fun ra => by rw [option_bind_eq_obind]
  | cons _ _ ix il | appendL _ _ _ ix il =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind, ix cs sh]
    exact obind_congr rfl fun rx => by
      rw [option_bind_eq_obind, il rx.2.2 sh]
      exact obind_congr rfl fun rl => by rw [tJoin_eq]
  | @findB _ a _ _ _ il ip | @anyB _ a _ _ _ il ip | @mapB _ a _ _ _ _ il ip =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, il pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ip rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)]
        exact obind_congr rfl fun rp => by rw [option_bind_eq_obind]
  | @foldrB _ a u _ _ _ _ il iz if0 =>
    dsimp only [evalExprDXG]; rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, il pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, iz rl.2.2 sh]
        exact obind_congr rfl fun rz => by
          rw [option_bind_eq_obind, if0 rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons rz.2.1 sh))]
          exact obind_congr rfl fun rf0 => by
            rw [option_bind_eq_obind, tJoin_eq,
              if0 rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons (tJoin u rz.2.1 rf0.2.1) sh))]
            exact obind_congr rfl fun rf => by
              rw [option_bind_eq_obind, tLe_eq]
              exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]

private noncomputable def pullBShp : {Γ Δ : List (Ty pqAtomicSig)} →
    (∀ {a}, Var Γ a → Var Δ a) → EnvBShp Δ → EnvBShp Γ
  | [], _, _, _ => .nil
  | _ :: _, _, r, sh => .cons (envGet sh (r .zero)) (pullBShp (fun v => r (.succ v)) sh)

private theorem envGet_pullBShp {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (sh : EnvBShp Δ) (v : Var Γ t) :
    envGet (pullBShp r sh) v = envGet sh (r v) := by
  induction v with
  | zero => rfl
  | succ _ ih => exact ih _

private theorem pullBShp_ext {Γ Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (r1 : ∀ {a}, Var Γ a → Var Δ₁ a) (r2 : ∀ {a}, Var Γ a → Var Δ₂ a)
    (sh1 : EnvBShp Δ₁) (sh2 : EnvBShp Δ₂)
    (h : ∀ {a} (v : Var Γ a), envGet sh1 (r1 v) = envGet sh2 (r2 v)) :
    pullBShp r1 sh1 = pullBShp r2 sh2 := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg₂ EnvBShp.cons (h .zero) (ih _ _ (fun v => h (.succ v)))

private theorem pullBShp_liftRen {Γ Δ : List (Ty pqAtomicSig)} {a0 : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (s : BShp a0) (sh : EnvBShp Δ) :
    pullBShp (fun {a} => liftRen (u := a0) (t := a) r) (.cons s sh) = .cons s (pullBShp r sh) :=
  congrArg (EnvBShp.cons s) (pullBShp_ext (fun v => Var.succ (r v)) r (.cons s sh) sh fun _ => rfl)

private theorem edRecA_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp Δ) :
    edRecA (exprRename r e) cs sh = edRecA e cs (pullBShp r sh) := by
  induction e generalizing Δ cs with
  | var v => exact congrArg (fun x => some (FuelPoly.zero, x, cs)) (envGet_pullBShp r sh v).symm
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | tget _ _ i1 i2 =>
    exact obind_congr (i1 r cs sh) fun ra => obind_congr (i2 r ra.2.2 sh) fun _ => rfl
  | mulK _ _ i1 | divK _ _ i1 | modK _ _ i1 | not _ i1 | fst _ i1 | snd _ i1
  | inl _ i1 | inr _ i1 | some _ i1 | len _ i1 | tconst _ i1 =>
    exact obind_congr (i1 r cs sh) fun _ => rfl
  | op _ _ i1 => exact obind_congr (i1 r cs sh) fun _ => rfl
  | ite _ _ _ ic ia ib | tset _ _ _ ic ia ib =>
    exact obind_congr (ic r cs sh) fun rc => obind_congr (ia r rc.2.2 sh) fun ra =>
      obind_congr (ib r ra.2.2 sh) fun _ => rfl
  | caseOpt _ _ _ ie in0 is0 =>
    exact obind_congr (ie r cs sh) fun re => obind_congr (in0 r re.2.2 sh) fun rn =>
      obind_congr ((is0 (liftRen r) rn.2.2 (.cons re.2.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun _ => rfl
  | caseSum _ _ _ ie il ir =>
    exact obind_congr (ie r cs sh) fun re =>
      obind_congr ((il (liftRen r) re.2.2 (.cons re.2.1.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun rl =>
      obind_congr ((ir (liftRen r) rl.2.2 (.cons re.2.1.2 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun _ => rfl
  | letE _ _ ix ib =>
    exact obind_congr (ix r cs sh) fun rx =>
      obind_congr ((ib (liftRen r) rx.2.2 (.cons rx.2.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun _ => rfl
  | findB _ _ _ il ip | anyB _ _ _ il ip | mapB _ _ _ il ip =>
    exact obind_congr rfl fun pc => obind_congr (il r pc.2 sh) fun rl =>
      obind_congr ((ip (liftRen r) rl.2.2 (.cons rl.2.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun _ => rfl
  | foldrB _ _ _ _ il iz if0 =>
    refine obind_congr rfl fun pc => obind_congr (il r pc.2 sh) fun rl =>
      obind_congr (iz r rl.2.2 sh) fun rz => ?_
    refine obind_congr ((if0 (liftRen (liftRen r)) rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))).trans
      (by rw [pullBShp_liftRen, pullBShp_liftRen]; rfl)) fun rf0 => ?_
    exact obind_congr ((if0 (liftRen (liftRen r)) rz.2.2
      (.cons rl.2.1 (.cons (tJoin _ rz.2.1 rf0.2.1) sh))).trans
      (by rw [pullBShp_liftRen, pullBShp_liftRen]; rfl)) fun _ => rfl

private theorem edRecA_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    edRecA (mapExpr e) cs sh = edRecL e cs sh := by
  induction e generalizing cs with
  | var v => exact congrArg (fun x => some (FuelPoly.zero, x, cs)) (lEnvGet_eq sh v)
  | unit | bool _ | nat _ => rfl
  | none | nil => exact congrArg (fun x => some (FuelPoly.zero, x, cs)) (ltBot_eq _)
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 =>
    exact obind_congr (i1 cs sh) fun ra => obind_congr (i2 ra.2.2 sh) fun _ => rfl
  | mulK _ _ i1 | divK _ _ i1 | modK _ _ i1 | not _ i1 | fst _ i1 | snd _ i1
  | some _ i1 | len _ i1 | tconst _ i1 =>
    exact obind_congr (i1 cs sh) fun _ => rfl
  | inl _ i1 =>
    exact obind_congr (i1 cs sh) fun ra => congrArg (fun x => some (ra.1, (ra.2.1, x), ra.2.2)) (ltBot_eq _)
  | inr _ i1 =>
    exact obind_congr (i1 cs sh) fun rb => congrArg (fun x => some (rb.1, (x, rb.2.1), rb.2.2)) (ltBot_eq _)
  | ite _ _ _ ic ia ib | tset _ _ _ ic ia ib =>
    exact obind_congr (ic cs sh) fun rc => obind_congr (ia rc.2.2 sh) fun ra =>
      obind_congr (ib ra.2.2 sh) fun rb => by rw [ltJoin_eq]
  | caseOpt _ _ _ ie in0 is0 =>
    exact obind_congr (ie cs sh) fun re => obind_congr (in0 re.2.2 sh) fun rn =>
      obind_congr (is0 rn.2.2 (.cons re.2.1 sh)) fun rs => by rw [ltJoin_eq]
  | caseSum _ _ _ ie il ir =>
    exact obind_congr (ie cs sh) fun re => obind_congr (il re.2.2 (.cons re.2.1.1 sh)) fun rl =>
      obind_congr (ir rl.2.2 (.cons re.2.1.2 sh)) fun rr => by rw [ltJoin_eq]
  | letE _ _ ix ib =>
    exact obind_congr (ix cs sh) fun rx => obind_congr (ib rx.2.2 (.cons rx.2.1 sh)) fun _ => rfl
  | op o _ ia =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;>
      exact obind_congr (ia cs sh) fun _ => rfl
  | cons _ _ ix il | appendL _ _ _ ix il =>
    exact obind_congr (ix cs sh) fun rx => obind_congr (il rx.2.2 sh) fun rl => by rw [ltJoin_eq]
  | findB _ _ _ il ip | anyB _ _ _ il ip | mapB _ _ _ il ip =>
    exact obind_congr rfl fun pc => obind_congr (il pc.2 sh) fun rl =>
      obind_congr (ip rl.2.2 (.cons rl.2.1 sh)) fun _ => rfl
  | foldrB _ _ _ _ il iz if0 =>
    refine obind_congr rfl fun pc => obind_congr (il pc.2 sh) fun rl =>
      obind_congr (iz rl.2.2 sh) fun rz =>
      obind_congr (if0 rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))) fun rf0 => ?_
    rw [ltJoin_eq]
    exact obind_congr (if0 rz.2.2 (.cons rl.2.1 (.cons (ltJoin _ rz.2.1 rf0.2.1) sh))) fun rf => by
      rw [ltLe_eq]

private def evalWidenX (k M : ℕ+) (s : BLin) : Option (FuelPoly × BLin) :=
  if k = M then some (.zero, s)
  else if hlt : k.val < M.val then auMkOpH (.pbytesWiden k (pnatSubX M k hlt)) s
  else auMkOpH (.pbytesTakeK k M) s

private theorem evalExprDXG_widenPBEX {Γ : List (Ty pqAtomicSig)} (k M : ℕ+)
    (e : Expr pqAtomicOps Γ (Ty.base (.pbytes k))) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    evalExprDXG auMkOpH cs sh (widenPBEX k M e) =
      obind (edRecA e cs sh) fun re => obind (evalWidenX k M re.2.1) fun rw0 =>
        some (re.1.add rw0.1, rw0.2, re.2.2) := by
  unfold widenPBEX evalWidenX
  by_cases h : k = M
  · subst h; simp only [↓reduceDIte, ↓reduceIte, castPB, edRecA_eq]
    cases edRecA e cs sh with
    | none => rfl
    | some re => simp only [obind, fp_add_zero]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    by_cases hlt : k.val < M.val
    · simp only [hlt, ↓reduceDIte]
      have hc : ∀ (M' : ℕ+) (heq : k + pnatSubX M k hlt = M'),
          evalExprDXG auMkOpH cs sh (castPB heq (Expr.op (O := pqAtomicOps) (ReductionDsl.AtomicPureOp.pbytesWiden k (pnatSubX M k hlt)) e)) =
            obind (edRecA e cs sh) fun re =>
              obind (auMkOpH (.pbytesWiden k (pnatSubX M k hlt)) re.2.1) fun rw0 =>
                some (re.1.add rw0.1, rw0.2, re.2.2) := by
        intro M' heq; subst heq
        dsimp only [castPB, evalExprDXG]; rw [option_bind_eq_obind, edRecA_eq]
        exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]
      exact hc M (CanonCompWidenX.k_add_pnatSubX hlt)
    · simp only [hlt, ↓reduceDIte]
      dsimp only [evalExprDXG]; rw [option_bind_eq_obind, edRecA_eq]
      exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]

private def canonQOut (CH : CompHooks pqAuthPrimIface) :
    (pt : pqPrimIface.Tag) → BShp (pqPrimIface.dom pt) → Option (FuelPoly × BShp (pqPrimIface.cod pt))
  | .sigSign m, s =>
    obind (evalWidenX m tightWidths.sig s.2.1) fun rw0 =>
      obind (CH.qOut (.inl (.sigSign tightWidths.sig)) (s.1, (rw0.2, s.2.2))) fun ro =>
        some (rw0.1.add ro.1, ro.2)
  | .sigVerify m, s =>
    obind (evalWidenX m tightWidths.sig s.2.1) fun rw0 =>
      obind (CH.qOut (.inl (.sigVerify tightWidths.sig)) (s.1, (rw0.2, s.2.2))) fun ro =>
        some (rw0.1.add ro.1, ro.2)
  | .hkdfDerive96 m, s =>
    obind (evalWidenX m tightWidths.hkdf s) fun rw0 =>
      obind (CH.qOut (.inl (.hkdfDerive96 tightWidths.hkdf)) rw0.2) fun ro =>
        some (rw0.1.add ro.1, ro.2)
  | .x25519, s => CH.qOut (.inl .x25519) s
  | .x25519Base, s => CH.qOut (.inl .x25519Base) s
  | .isCanonical, s => CH.qOut (.inl .isCanonical) s
  | .pow8, s => CH.qOut (.inl .pow8) s
  | .sigPkGen, s => CH.qOut (.inl .sigPkGen) s
  | .kemKeyGen, s => CH.qOut (.inl .kemKeyGen) s
  | .kemEncaps, s => CH.qOut (.inl .kemEncaps) s
  | .kemDecaps, s => CH.qOut (.inl .kemDecaps) s

private theorem evalCompDXG_canonQuery (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (pt : pqPrimIface.Tag)
    (e : Expr pqAtomicOps Γ (pqPrimIface.dom pt)) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    evalCompDXG auMkOpH CH cs sh (canonX (pqPrimToAuthC (.query pt e))) =
      obind (edRecA e cs sh) fun re => obind (canonQOut CH pt re.2.1) fun ro =>
        some (re.1.add ro.1, ro.2, re.2.2) := by
  cases pt with
  | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
    dsimp only [pqPrimToAuthC, WireIso.pqPrimToAuthC, canonX, CanonComp.mapQueryComp,
      canonAuthPTagQueryG, evalCompDXG, canonQOut]
    rw [option_bind_eq_obind, edRecA_eq]
    exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]
  | hkdfDerive96 m =>
    dsimp only [pqPrimToAuthC, WireIso.pqPrimToAuthC, canonX, CanonComp.mapQueryComp,
      canonAuthPTagQueryG, wdX, evalCompDXG, canonQOut]
    rw [option_bind_eq_obind, evalExprDXG_widenPBEX]
    cases edRecA e cs sh with
    | none => rfl
    | some re =>
      dsimp only [obind]
      cases evalWidenX m tightWidths.hkdf re.2.1 with
      | none => rfl
      | some rw0 =>
        dsimp only [obind]
        cases CH.qOut (.inl (.hkdfDerive96 tightWidths.hkdf)) rw0.2 with
        | none => rfl
        | some ro => rw [option_bind_eq_obind]; simp only [obind, fp_add_assoc]
  | sigSign m =>
    dsimp only [pqPrimToAuthC, WireIso.pqPrimToAuthC, canonX, CanonComp.mapQueryComp,
      canonAuthPTagQueryG, widenSigDomG, wdX, evalCompDXG, canonQOut]
    by_cases h : m = tightWidths.sig
    · subst h
      simp only [↓reduceDIte, evalWidenX, ↓reduceIte, option_bind_eq_obind, edRecA_eq]
      cases edRecA e cs sh with
      | none => rfl
      | some re =>
        dsimp only [obind]
        cases CH.qOut (.inl (.sigSign tightWidths.sig)) re.2.1 with
        | none => rfl
        | some ro => simp only [fp_zero_add]
    · simp only [h, ↓reduceDIte]
      dsimp only [evalExprDXG]
      rw [option_bind_eq_obind, edRecA_eq]
      cases edRecA e cs sh with
      | none => rfl
      | some re =>
        simp only [obind, Option.bind_some, EnvBShp.get]
        rw [evalExprDXG_widenPBEX]
        have hE : edRecA (.fst (.snd (.var .zero))) re.2.2 (.cons re.2.1 sh) = some (FuelPoly.zero, re.2.1.2.1, re.2.2) := rfl
        rw [hE]
        dsimp only [obind]
        cases hw : evalWidenX m tightWidths.sig re.2.1.2.1 with
        | none => rfl
        | some rw0 =>
          simp only [Option.bind_some]
          cases CH.qOut (.inl (.sigSign tightWidths.sig)) (re.2.1.1, (rw0.2, re.2.1.2.2)) with
          | none => simp only [fp_zero_add, fp_add_zero]; rfl
          | some ro => simp only [fp_zero_add, fp_add_zero, fp_add_assoc]; rfl
  | sigVerify m =>
    dsimp only [pqPrimToAuthC, WireIso.pqPrimToAuthC, canonX, CanonComp.mapQueryComp,
      canonAuthPTagQueryG, widenSigDomG, wdX, evalCompDXG, canonQOut]
    by_cases h : m = tightWidths.sig
    · subst h
      simp only [↓reduceDIte, evalWidenX, ↓reduceIte, option_bind_eq_obind, edRecA_eq]
      cases edRecA e cs sh with
      | none => rfl
      | some re =>
        dsimp only [obind]
        cases CH.qOut (.inl (.sigVerify tightWidths.sig)) re.2.1 with
        | none => rfl
        | some ro => simp only [fp_zero_add]
    · simp only [h, ↓reduceDIte]
      dsimp only [evalExprDXG]
      rw [option_bind_eq_obind, edRecA_eq]
      cases edRecA e cs sh with
      | none => rfl
      | some re =>
        simp only [obind, Option.bind_some, EnvBShp.get]
        rw [evalExprDXG_widenPBEX]
        have hE : edRecA (.fst (.snd (.var .zero))) re.2.2 (.cons re.2.1 sh) = some (FuelPoly.zero, re.2.1.2.1, re.2.2) := rfl
        rw [hE]
        dsimp only [obind]
        cases hw : evalWidenX m tightWidths.sig re.2.1.2.1 with
        | none => rfl
        | some rw0 =>
          simp only [Option.bind_some]
          cases CH.qOut (.inl (.sigVerify tightWidths.sig)) (re.2.1.1, (rw0.2, re.2.1.2.2)) with
          | none => simp only [fp_zero_add, fp_add_zero]; rfl
          | some ro => simp only [fp_zero_add, fp_add_zero, fp_add_assoc]; rfl

private noncomputable def cdRecA (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) : List LoopCapTag → EnvBShp Γ → Option (DXRes t) :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps pqPrimIface
    (fun Γ t _ => List LoopCapTag → EnvBShp Γ → Option (DXRes t))
    (fun e cs sh => edRecA e cs sh)
    (fun _ _ fc fk cs sh => obind (fc cs sh) fun rc => obind (fk rc.2.2 (.cons rc.2.1 sh)) fun rk =>
      some (rc.1.add rk.1, rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd cs sh =>
      obind (edRecA b cs sh) fun rb => obind (fc rb.2.2 sh) fun rc => obind (fd rc.2.2 sh) fun rd =>
        some (rb.1.add (rc.1.max rd.1), tJoin t rc.2.1 rd.2.1, rd.2.2))
    (fun {_ a u} e _ _ fn fs cs sh =>
      obind (edRecA e cs sh) fun re => obind (fn re.2.2 sh) fun rn =>
        obind (fs rn.2.2 (@EnvBShp.cons a _ re.2.1 sh)) fun rs =>
          some (re.1.add (rn.1.max rs.1), tJoin u rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr cs sh =>
      obind (edRecA e cs sh) fun re => obind (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
        obind (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
          some (re.1.add (rl.1.max rr.1), tJoin v rl.2.1 rr.2.1, rr.2.2))
    (fun s e cs sh => obind (edRecA e cs sh) fun re => obind (CH.sOut s re.2.1) fun ro =>
      some (re.1.add ro.1, ro.2, re.2.2))
    (fun pt e cs sh => obind (edRecA e cs sh) fun re => obind (canonQOut CH pt re.2.1) fun ro =>
      some (re.1.add ro.1, ro.2, re.2.2))
    (fun {_ t} _ e _ fb cs sh =>
      obind (popCap cs) fun pc => obind (edRecA e pc.2 sh) fun re =>
        obind (fb re.2.2 (.cons re.2.1 sh)) fun rb0 =>
        let inv := tJoin t re.2.1 rb0.2.1
        obind (fb re.2.2 (.cons inv sh)) fun rb =>
          obind (guardB (tLe t rb.2.1 inv)) fun _ =>
            obind (rb.1.mulTag pc.1) fun m => some (re.1.add m, inv, rb.2.2))
    (fun {_ a} _ l _ fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecA l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, rl.2.1, rp.2.2))
    (fun {_ a} _ l _ fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecA l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)) fun rp =>
          obind (rp.1.mulTag pc.1) fun m => some (rl.1.add m, (), rp.2.2))
    (fun {_ a _} _ l _ ff cs sh =>
      obind (popCap cs) fun pc => obind (edRecA l pc.2 sh) fun rl =>
        obind (ff rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)) fun rf =>
          obind (rf.1.mulTag pc.1) fun m => some (rl.1.add m, rf.2.1, rf.2.2))
    (fun {_ t} _ l _ mk fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecA l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons t _ rl.2.1 sh)) fun rp =>
          obind (edRecA mk rp.2.2 (@EnvBShp.cons t _ rl.2.1 sh)) fun rm =>
            obind ((rp.1.add rm.1).mulTag pc.1) fun m =>
              some (rl.1.add m, ((), tJoin t rl.2.1 rm.2.1), rm.2.2))
    (fun {_ a u} _ l z _ ff cs sh =>
      obind (popCap cs) fun pc => obind (edRecA l pc.2 sh) fun rl => obind (edRecA z rl.2.2 sh) fun rz =>
        obind (ff rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
        let inv := tJoin u rz.2.1 rf0.2.1
        obind (ff rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons inv sh))) fun rf =>
          obind (guardB (tLe u rf.2.1 inv)) fun _ =>
            obind (rf.1.mulTag pc.1) fun m => some ((rl.1.add rz.1).add m, inv, rf.2.2))
    Γ t c

private theorem cdRecA_eq (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    evalCompDXG auMkOpH CH cs sh (canonX (pqPrimToAuthC c)) = cdRecA CH c cs sh := by
  induction c generalizing cs with
  | ret e => exact edRecA_eq e cs sh
  | bind c1 c2 ihc ihk =>
    change evalCompDXG auMkOpH CH cs sh (.bind (canonX (pqPrimToAuthC c1)) (canonX (pqPrimToAuthC c2))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind, ihc cs sh]
    exact obind_congr rfl fun rc => by rw [option_bind_eq_obind, ihk rc.2.2 (.cons rc.2.1 sh)]; rfl
  | ite b c1 c2 ihc ihd =>
    change evalCompDXG auMkOpH CH cs sh (.ite b (canonX (pqPrimToAuthC c1)) (canonX (pqPrimToAuthC c2))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind, edRecA_eq b cs sh]
    exact obind_congr rfl fun rb => by
      rw [option_bind_eq_obind, ihc rb.2.2 sh]
      exact obind_congr rfl fun rc => by
        rw [option_bind_eq_obind, ihd rc.2.2 sh]
        exact obind_congr rfl fun rd => by rw [tJoin_eq]
  | @caseOpt _ a _ e c1 c2 ihn ihs =>
    change evalCompDXG auMkOpH CH cs sh (.caseOpt e (canonX (pqPrimToAuthC c1)) (canonX (pqPrimToAuthC c2))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind, edRecA_eq e cs sh]
    exact obind_congr rfl fun re => by
      rw [option_bind_eq_obind, ihn re.2.2 sh]
      exact obind_congr rfl fun rn => by
        rw [option_bind_eq_obind, ihs rn.2.2 (@EnvBShp.cons a _ re.2.1 sh)]
        exact obind_congr rfl fun rs => by rw [tJoin_eq]
  | caseSum e c1 c2 ihl ihr =>
    change evalCompDXG auMkOpH CH cs sh (.caseSum e (canonX (pqPrimToAuthC c1)) (canonX (pqPrimToAuthC c2))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind, edRecA_eq e cs sh]
    exact obind_congr rfl fun re => by
      rw [option_bind_eq_obind, ihl re.2.2 (.cons re.2.1.1 sh)]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ihr rl.2.2 (.cons re.2.1.2 sh)]
        exact obind_congr rfl fun rr => by rw [tJoin_eq]
  | sample s e =>
    change evalCompDXG auMkOpH CH cs sh (.sample (I := pqAuthPrimIface) s e) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind, edRecA_eq e cs sh]
    exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]
  | query pt e => exact evalCompDXG_canonQuery CH pt e cs sh
  | iter k e b ihb =>
    change evalCompDXG auMkOpH CH cs sh (.iter k e (canonX (pqPrimToAuthC b))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, edRecA_eq e pc.2 sh]
      exact obind_congr rfl fun re => by
        rw [option_bind_eq_obind, ihb re.2.2 (.cons re.2.1 sh)]
        exact obind_congr rfl fun rb0 => by
          rw [option_bind_eq_obind, tJoin_eq, ihb re.2.2 (.cons (tJoin _ re.2.1 rb0.2.1) sh)]
          exact obind_congr rfl fun rb => by
            rw [option_bind_eq_obind, tLe_eq]
            exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]
  | @findM _ a k l p ihp =>
    change evalCompDXG auMkOpH CH cs sh (.findM k l (canonX (pqPrimToAuthC p))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, edRecA_eq l pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ihp rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)]
        exact obind_congr rfl fun rp => by rw [option_bind_eq_obind]
  | @anyM _ a k l p ihp =>
    change evalCompDXG auMkOpH CH cs sh (.anyM k l (canonX (pqPrimToAuthC p))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, edRecA_eq l pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ihp rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)]
        exact obind_congr rfl fun rp => by rw [option_bind_eq_obind]
  | @mapM _ a _ k l p ihp =>
    change evalCompDXG auMkOpH CH cs sh (.mapM k l (canonX (pqPrimToAuthC p))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, edRecA_eq l pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ihp rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh)]
        exact obind_congr rfl fun rp => by rw [option_bind_eq_obind]
  | @consumeFirstM _ t0 k l p mk ihp =>
    change evalCompDXG auMkOpH CH cs sh (.consumeFirstM k l (canonX (pqPrimToAuthC p)) mk) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, edRecA_eq l pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, ihp rl.2.2 (@EnvBShp.cons t0 _ rl.2.1 sh)]
        exact obind_congr rfl fun rp => by
          rw [option_bind_eq_obind, edRecA_eq mk rp.2.2 (@EnvBShp.cons t0 _ rl.2.1 sh)]
          exact obind_congr rfl fun rm => by
            rw [option_bind_eq_obind]
            exact obind_congr rfl fun _ => by rw [tJoin_eq]
  | @foldM _ a u k l z f ihf =>
    change evalCompDXG auMkOpH CH cs sh (.foldM k l z (canonX (pqPrimToAuthC f))) = _
    dsimp only [evalCompDXG]
    rw [option_bind_eq_obind]
    exact obind_congr rfl fun pc => by
      rw [option_bind_eq_obind, edRecA_eq l pc.2 sh]
      exact obind_congr rfl fun rl => by
        rw [option_bind_eq_obind, edRecA_eq z rl.2.2 sh]
        exact obind_congr rfl fun rz => by
          rw [option_bind_eq_obind, ihf rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons rz.2.1 sh))]
          exact obind_congr rfl fun rf0 => by
            rw [option_bind_eq_obind, tJoin_eq,
              ihf rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons (tJoin u rz.2.1 rf0.2.1) sh))]
            exact obind_congr rfl fun rf => by
              rw [option_bind_eq_obind, tLe_eq]
              exact obind_congr rfl fun _ => by rw [option_bind_eq_obind]

private theorem cdRecA_rename (CH : CompHooks pqAuthPrimIface)
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp Δ) :
    cdRecA CH (compRename r c) cs sh = cdRecA CH c cs (pullBShp r sh) := by
  induction c generalizing Δ cs with
  | ret e => exact edRecA_rename r e cs sh
  | bind _ _ ihc ihk =>
    exact obind_congr (ihc r cs sh) fun rc =>
      obind_congr ((ihk (liftRen r) rc.2.2 (.cons rc.2.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun _ => rfl
  | ite b _ _ ihc ihd =>
    exact obind_congr (edRecA_rename r b cs sh) fun rb =>
      obind_congr (ihc r rb.2.2 sh) fun rc => obind_congr (ihd r rc.2.2 sh) fun _ => rfl
  | caseOpt e _ _ ihn ihs =>
    exact obind_congr (edRecA_rename r e cs sh) fun re =>
      obind_congr (ihn r re.2.2 sh) fun rn =>
      obind_congr ((ihs (liftRen r) rn.2.2 (.cons re.2.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun _ => rfl
  | caseSum e _ _ ihl ihr =>
    exact obind_congr (edRecA_rename r e cs sh) fun re =>
      obind_congr ((ihl (liftRen r) re.2.2 (.cons re.2.1.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun rl =>
      obind_congr ((ihr (liftRen r) rl.2.2 (.cons re.2.1.2 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun _ => rfl
  | sample _ e | query _ e => exact obind_congr (edRecA_rename r e cs sh) fun _ => rfl
  | iter _ e _ ihb =>
    refine obind_congr rfl fun pc => obind_congr (edRecA_rename r e pc.2 sh) fun re => ?_
    refine obind_congr ((ihb (liftRen r) re.2.2 (.cons re.2.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
      fun rb0 => ?_
    exact obind_congr ((ihb (liftRen r) re.2.2 (.cons (tJoin _ re.2.1 rb0.2.1) sh)).trans
      (by rw [pullBShp_liftRen]; rfl)) fun _ => rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    exact obind_congr rfl fun pc => obind_congr (edRecA_rename r l pc.2 sh) fun rl =>
      obind_congr ((ihp (liftRen r) rl.2.2 (.cons rl.2.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
    exact obind_congr rfl fun pc => obind_congr (edRecA_rename r l pc.2 sh) fun rl =>
      obind_congr ((ihp (liftRen r) rl.2.2 (.cons rl.2.1 sh)).trans (by rw [pullBShp_liftRen]; rfl))
        fun rp =>
      obind_congr ((edRecA_rename (liftRen r) mk rp.2.2 (.cons rl.2.1 sh)).trans (by rw [pullBShp_liftRen]))
        fun _ => rfl
  | foldM _ l z _ ihf =>
    refine obind_congr rfl fun pc => obind_congr (edRecA_rename r l pc.2 sh) fun rl =>
      obind_congr (edRecA_rename r z rl.2.2 sh) fun rz => ?_
    refine obind_congr ((ihf (liftRen (liftRen r)) rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))).trans
      (by rw [pullBShp_liftRen, pullBShp_liftRen]; rfl)) fun rf0 => ?_
    exact obind_congr ((ihf (liftRen (liftRen r)) rz.2.2
      (.cons rl.2.1 (.cons (tJoin _ rz.2.1 rf0.2.1) sh))).trans
      (by rw [pullBShp_liftRen, pullBShp_liftRen]; rfl)) fun _ => rfl

private noncomputable def legSampRes (CH : CompHooks pqAuthPrimIface)
    (s : SignalPqxdh.LegacyCosted.PSamp) (cs : List LoopCapTag) : Option (DXRes (embedTy s.ty)) :=
  cdRecA CH (mapSamp aiPrim (Γ := []) s) cs .nil

private theorem cdRecA_mapSamp (CH : CompHooks pqAuthPrimIface) {Γ : List (Ty pqAtomicSig)}
    (s : SignalPqxdh.LegacyCosted.PSamp) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    cdRecA CH (mapSamp aiPrim (Γ := Γ) s) cs sh = legSampRes CH s cs := by
  cases s <;> rfl

private noncomputable def legPrimDX (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqSig)} (g : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag)
    (e : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.pqPrimIface.dom g))
    (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) : Option (DXRes (embedTy g.cod)) :=
  match g, e with
  | .x25519, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH .x25519 re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .x25519Base, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH .x25519Base re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .isCanonical, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH .isCanonical re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .pow8, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH .pow8 re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .sigPkGen, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH .sigPkGen re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .sigSign m, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH (.sigSign m) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .sigVerify m, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH (.sigVerify m) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .kemKeyGen, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH .kemKeyGen re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .kemEncaps, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH .kemEncaps re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .kemDecaps, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH .kemDecaps re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .hkdfDerive96 w, e => obind (edRecL e cs sh) fun re => obind (canonQOut CH (.hkdfDerive96 w) re.2.1) fun ro => some (re.1.add ro.1, ro.2, re.2.2)
  | .rootCreateChain, _ => cdRecA CH (.ret (.pair (SignalPqxdh.AtomicLift.aop (.pbytesLit 32 []) .unit) (SignalPqxdh.AtomicLift.aop (.pbytesLit 32 []) .unit))) cs .nil
  | .chainKdfSeed, _ => cdRecA CH (.ret (SignalPqxdh.AtomicLift.aop (.pbytesLit 32 []) .unit)) cs .nil
  | .chainKdfNext, _ => cdRecA CH (.ret (SignalPqxdh.AtomicLift.aop (.pbytesLit 32 []) .unit)) cs .nil
  | .spqrInitSend _ _, _ => some (FuelPoly.zero, ltBot _, cs)
  | .spqrInitRecv _ _, _ => some (FuelPoly.zero, ltBot _, cs)
  | .deriveMsgKeys _, _ => cdRecA CH (.ret (.pair (SignalPqxdh.AtomicLift.aop (.pbytesLit 32 []) .unit) (.pair (SignalPqxdh.AtomicLift.aop (.pbytesLit 32 []) .unit) (SignalPqxdh.AtomicLift.aop (.pbytesLit 16 []) .unit)))) cs .nil
  | .aeadEnc _ _ c, _ => cdRecA CH (.ret (SignalPqxdh.AtomicLift.aop (.pbytesLit c []) .unit)) cs .nil
  | .aeadDec _ _ _, _ => some (FuelPoly.zero, ltBot _, cs)

private noncomputable def cdRecL (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)) :=
  @Comp.rec pqSig _ _ pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
    (fun Γ t _ => List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)))
    (fun e cs sh => edRecL e cs sh)
    (fun _ _ fc fk cs sh => obind (fc cs sh) fun rc => obind (fk rc.2.2 (.cons rc.2.1 sh)) fun rk =>
      some (rc.1.add rk.1, rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd cs sh =>
      obind (edRecL b cs sh) fun rb => obind (fc rb.2.2 sh) fun rc => obind (fd rc.2.2 sh) fun rd =>
        some (rb.1.add (rc.1.max rd.1), ltJoin t rc.2.1 rd.2.1, rd.2.2))
    (fun {_ a u} e _ _ fn fs cs sh =>
      obind (edRecL e cs sh) fun re => obind (fn re.2.2 sh) fun rn =>
        obind (fs rn.2.2 (@EnvBShp.cons (embedTy a) _ re.2.1 sh)) fun rs =>
          some (re.1.add (rn.1.max rs.1), ltJoin u rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr cs sh =>
      obind (edRecL e cs sh) fun re => obind (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
        obind (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
          some (re.1.add (rl.1.max rr.1), ltJoin v rl.2.1 rr.2.1, rr.2.2))
    (fun s _ cs _ => legSampRes CH s cs)
    (fun g e cs sh => legPrimDX CH g e cs sh)
    (fun {_ t} _ e _ fb cs sh =>
      obind (popCap cs) fun pc => obind (edRecL e pc.2 sh) fun re =>
        obind (fb re.2.2 (.cons re.2.1 sh)) fun rb0 =>
        let inv := ltJoin t re.2.1 rb0.2.1
        obind (fb re.2.2 (.cons inv sh)) fun rb =>
          obind (guardB (ltLe t rb.2.1 inv)) fun _ =>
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
    (fun {_ t} _ l _ mk fp cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl =>
        obind (fp rl.2.2 (@EnvBShp.cons (embedTy t) _ rl.2.1 sh)) fun rp =>
          obind (edRecL mk rp.2.2 (@EnvBShp.cons (embedTy t) _ rl.2.1 sh)) fun rm =>
            obind ((rp.1.add rm.1).mulTag pc.1) fun m =>
              some (rl.1.add m, ((), ltJoin t rl.2.1 rm.2.1), rm.2.2))
    (fun {_ a u} _ l z _ ff cs sh =>
      obind (popCap cs) fun pc => obind (edRecL l pc.2 sh) fun rl => obind (edRecL z rl.2.2 sh) fun rz =>
        obind (ff rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
        let inv := ltJoin u rz.2.1 rf0.2.1
        obind (ff rz.2.2 (@EnvBShp.cons (embedTy a) _ rl.2.1 (.cons inv sh))) fun rf =>
          obind (guardB (ltLe u rf.2.1 inv)) fun _ =>
            obind (rf.1.mulTag pc.1) fun m => some ((rl.1.add rz.1).add m, inv, rf.2.2))
    Γ t c

private theorem cdRecA_mapComp (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    cdRecA CH (mapComp tlPrimKeyInd c) cs sh = cdRecL CH c cs sh := by
  induction c generalizing cs with
  | ret e => exact edRecA_mapExpr e cs sh
  | bind _ _ ihc ihk =>
    exact obind_congr (ihc cs sh) fun rc => obind_congr (ihk rc.2.2 (.cons rc.2.1 sh)) fun _ => rfl
  | ite b _ _ ihc ihd =>
    exact obind_congr (edRecA_mapExpr b cs sh) fun rb => obind_congr (ihc rb.2.2 sh) fun rc =>
      obind_congr (ihd rc.2.2 sh) fun rd => by rw [ltJoin_eq]
  | caseOpt e _ _ ihn ihs =>
    exact obind_congr (edRecA_mapExpr e cs sh) fun re => obind_congr (ihn re.2.2 sh) fun rn =>
      obind_congr (ihs rn.2.2 (.cons re.2.1 sh)) fun rs => by rw [ltJoin_eq]
  | caseSum e _ _ ihl ihr =>
    exact obind_congr (edRecA_mapExpr e cs sh) fun re =>
      obind_congr (ihl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
      obind_congr (ihr rl.2.2 (.cons re.2.1.2 sh)) fun rr => by rw [ltJoin_eq]
  | sample s _ => exact cdRecA_mapSamp CH s cs sh
  | query g e =>
    cases g <;> first
      | exact obind_congr (edRecA_mapExpr e cs sh) fun _ => rfl
      | rfl
  | iter _ e _ ihb =>
    refine obind_congr rfl fun pc => obind_congr (edRecA_mapExpr e pc.2 sh) fun re =>
      obind_congr (ihb re.2.2 (.cons re.2.1 sh)) fun rb0 => ?_
    rw [ltJoin_eq]
    exact obind_congr (ihb re.2.2 (.cons (ltJoin _ re.2.1 rb0.2.1) sh)) fun rb => by rw [ltLe_eq]
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    exact obind_congr rfl fun pc => obind_congr (edRecA_mapExpr l pc.2 sh) fun rl =>
      obind_congr (ihp rl.2.2 (.cons rl.2.1 sh)) fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
    exact obind_congr rfl fun pc => obind_congr (edRecA_mapExpr l pc.2 sh) fun rl =>
      obind_congr (ihp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
      obind_congr (edRecA_mapExpr mk rp.2.2 (.cons rl.2.1 sh)) fun rm => by rw [ltJoin_eq]
  | foldM _ l z _ ihf =>
    refine obind_congr rfl fun pc => obind_congr (edRecA_mapExpr l pc.2 sh) fun rl =>
      obind_congr (edRecA_mapExpr z rl.2.2 sh) fun rz =>
      obind_congr (ihf rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))) fun rf0 => ?_
    rw [ltJoin_eq]
    exact obind_congr (ihf rz.2.2 (.cons rl.2.1 (.cons (ltJoin _ rz.2.1 rf0.2.1) sh))) fun rf => by
      rw [ltLe_eq]

private theorem pullBShp_id {Γ : List (Ty pqAtomicSig)} (sh : EnvBShp Γ) :
    pullBShp (fun v => v) sh = sh := by
  induction sh with
  | nil => rfl
  | cons s sh ih => exact congrArg (fun x => EnvBShp.cons s x) (by
      have h : ∀ {Γ' Δ' : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
          (r : ∀ {b}, Var Γ' b → Var Δ' b) (s0 : BShp a) (sh0 : EnvBShp Δ'),
          pullBShp (fun v => Var.succ (r v)) (.cons s0 sh0) = pullBShp r sh0 := by
        intro Γ' Δ' a r s0 sh0
        induction Γ' with
        | nil => rfl
        | cons _ _ ih' => exact congrArg (fun t => EnvBShp.cons (envGet sh0 (r .zero)) t) (ih' (fun v => r (.succ v)))
      exact (h (fun v => v) s sh).trans ih)

private theorem pullBShp_comp_succ {Γ Δ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (r : ∀ {b}, Var Γ b → Var Δ b) (s : BShp a) (sh : EnvBShp Δ) :
    pullBShp (fun v => Var.succ (r v)) (.cons s sh) = pullBShp r sh := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun t => EnvBShp.cons (envGet sh (r .zero)) t) (ih (fun v => r (.succ v)))

private theorem pullBShp_succ {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (s : BShp a) (sh : EnvBShp Γ) :
    pullBShp (fun v => Var.succ v) (.cons s sh) = sh :=
  (pullBShp_comp_succ (fun v => v) s sh).trans (pullBShp_id sh)

private theorem pullBShp_succ2 {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (s1 : BShp a) (s2 : BShp b) (sh : EnvBShp Γ) :
    pullBShp (fun v => Var.succ (.succ v)) (.cons s1 (.cons s2 sh)) = sh :=
  (pullBShp_comp_succ (fun v => Var.succ v) s1 (.cons s2 sh)).trans (pullBShp_succ s2 sh)

private theorem pullBShp_succ3 {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    (s1 : BShp a) (s2 : BShp b) (s3 : BShp c) (sh : EnvBShp Γ) :
    pullBShp (fun v => Var.succ (.succ (.succ v))) (.cons s1 (.cons s2 (.cons s3 sh))) = sh :=
  (pullBShp_comp_succ (fun v => Var.succ (.succ v)) s1 (.cons s2 (.cons s3 sh))).trans (pullBShp_succ2 s2 s3 sh)

private theorem pullBShp_succ4 {Γ : List (Ty pqAtomicSig)} {a b c d : Ty pqAtomicSig}
    (s1 : BShp a) (s2 : BShp b) (s3 : BShp c) (s4 : BShp d) (sh : EnvBShp Γ) :
    pullBShp (fun v => Var.succ (.succ (.succ (.succ v)))) (.cons s1 (.cons s2 (.cons s3 (.cons s4 sh)))) = sh :=
  (pullBShp_comp_succ (fun v => Var.succ (.succ (.succ v))) s1 (.cons s2 (.cons s3 (.cons s4 sh)))).trans (pullBShp_succ3 s2 s3 s4 sh)

private theorem cdRecA_ret (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    cdRecA CH (.ret e) cs sh = edRecA e cs sh := rfl

private theorem cdRecA_bind (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ a) (k : Comp pqAtomicOps pqPrimIface (a :: Γ) b)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    cdRecA CH (.bind c k) cs sh =
      obind (cdRecA CH c cs sh) fun rc =>
        obind (cdRecA CH k rc.2.2 (.cons rc.2.1 sh)) fun rk =>
          some (rc.1.add rk.1, rk.2.1, rk.2.2) := rfl

private theorem cdRecA_caseOpt (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt a))
    (cn : Comp pqAtomicOps pqPrimIface Γ b) (cs0 : Comp pqAtomicOps pqPrimIface (a :: Γ) b)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    cdRecA CH (.caseOpt e cn cs0) cs sh =
      obind (edRecA e cs sh) fun re =>
        obind (cdRecA CH cn re.2.2 sh) fun rn =>
          obind (cdRecA CH cs0 rn.2.2 (@EnvBShp.cons a _ re.2.1 sh)) fun rs =>
            some (re.1.add (rn.1.max rs.1), tJoin b rn.2.1 rs.2.1, rs.2.2) := rfl

private theorem cdRecA_caseSum (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {a b u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum a b))
    (cl : Comp pqAtomicOps pqPrimIface (a :: Γ) u) (cr : Comp pqAtomicOps pqPrimIface (b :: Γ) u)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    cdRecA CH (.caseSum e cl cr) cs sh =
      obind (edRecA e cs sh) fun re =>
        obind (cdRecA CH cl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
          obind (cdRecA CH cr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
            some (re.1.add (rl.1.max rr.1), tJoin u rl.2.1 rr.2.1, rr.2.2) := rfl

private theorem cdRecA_runAt2_mapComp (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {a b r : Ty pqSig}
    (e1 : Expr pqAtomicOps Γ (embedTy a)) (e2 : Expr pqAtomicOps Γ (embedTy b))
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a, b] r)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    cdRecA CH (runAt2 e1 e2 (mapComp tlPrimKeyInd c)) cs sh =
      obind (edRecA e2 cs sh) fun r2 => obind (edRecA e1 r2.2.2 sh) fun r1 =>
        obind (cdRecL CH c r1.2.2 (.cons r1.2.1 (.cons r2.2.1 .nil))) fun rc =>
          some (r2.1.add (r1.1.add rc.1), rc.2.1, rc.2.2) := by
  dsimp only [runAt2]
  rw [cdRecA_bind, cdRecA_ret]
  refine obind_congr rfl fun r2 => ?_
  rw [cdRecA_bind, cdRecA_ret, obind_assoc, edRecA_rename, pullBShp_succ]
  refine obind_congr rfl fun r1 => ?_
  rw [obind_assoc, cdRecA_rename, cdRecA_mapComp]
  rfl

private theorem cdRecA_runAt4_mapComp (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {a b c0 d r : Ty pqSig}
    (e1 : Expr pqAtomicOps Γ (embedTy a)) (e2 : Expr pqAtomicOps Γ (embedTy b))
    (e3 : Expr pqAtomicOps Γ (embedTy c0)) (e4 : Expr pqAtomicOps Γ (embedTy d))
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a, b, c0, d] r)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    cdRecA CH (runAt4 e1 e2 e3 e4 (mapComp tlPrimKeyInd c)) cs sh =
      obind (edRecA e4 cs sh) fun r4 => obind (edRecA e3 r4.2.2 sh) fun r3 =>
        obind (edRecA e2 r3.2.2 sh) fun r2 => obind (edRecA e1 r2.2.2 sh) fun r1 =>
        obind (cdRecL CH c r1.2.2 (.cons r1.2.1 (.cons r2.2.1 (.cons r3.2.1 (.cons r4.2.1 .nil))))) fun rc =>
          some (r4.1.add (r3.1.add (r2.1.add (r1.1.add rc.1))), rc.2.1, rc.2.2) := by
  dsimp only [runAt4]
  rw [cdRecA_bind, cdRecA_ret]
  refine obind_congr rfl fun r4 => ?_
  rw [cdRecA_bind, cdRecA_ret, obind_assoc, edRecA_rename, pullBShp_succ]
  refine obind_congr rfl fun r3 => ?_
  rw [cdRecA_bind, cdRecA_ret, obind_assoc, obind_assoc, edRecA_rename, pullBShp_succ2]
  refine obind_congr rfl fun r2 => ?_
  rw [cdRecA_bind, cdRecA_ret, obind_assoc, obind_assoc, edRecA_rename, pullBShp_succ3]
  refine obind_congr rfl fun r1 => ?_
  rw [cdRecA_rename, cdRecA_mapComp, obind_assoc]
  refine obind_congr rfl fun rc => rfl

private theorem cdRecA_runAt5_mapComp (CH : CompHooks pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {a b c0 d e0 r : Ty pqSig}
    (e1 : Expr pqAtomicOps Γ (embedTy a)) (e2 : Expr pqAtomicOps Γ (embedTy b))
    (e3 : Expr pqAtomicOps Γ (embedTy c0)) (e4 : Expr pqAtomicOps Γ (embedTy d))
    (e5 : Expr pqAtomicOps Γ (embedTy e0))
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a, b, c0, d, e0] r)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    cdRecA CH (runAt5 e1 e2 e3 e4 e5 (mapComp tlPrimKeyInd c)) cs sh =
      obind (edRecA e5 cs sh) fun r5 => obind (edRecA e4 r5.2.2 sh) fun r4 =>
        obind (edRecA e3 r4.2.2 sh) fun r3 => obind (edRecA e2 r3.2.2 sh) fun r2 =>
        obind (edRecA e1 r2.2.2 sh) fun r1 =>
        obind (cdRecL CH c r1.2.2 (.cons r1.2.1 (.cons r2.2.1 (.cons r3.2.1 (.cons r4.2.1 (.cons r5.2.1 .nil)))))) fun rc =>
          some (r5.1.add (r4.1.add (r3.1.add (r2.1.add (r1.1.add rc.1)))), rc.2.1, rc.2.2) := by
  dsimp only [runAt5]
  rw [cdRecA_bind, cdRecA_ret]
  refine obind_congr rfl fun r5 => ?_
  rw [cdRecA_bind, cdRecA_ret, obind_assoc, edRecA_rename, pullBShp_succ]
  refine obind_congr rfl fun r4 => ?_
  rw [cdRecA_bind, cdRecA_ret, obind_assoc, obind_assoc, edRecA_rename, pullBShp_succ2]
  refine obind_congr rfl fun r3 => ?_
  rw [cdRecA_bind, cdRecA_ret, obind_assoc, obind_assoc, edRecA_rename, pullBShp_succ3]
  refine obind_congr rfl fun r2 => ?_
  rw [cdRecA_bind, cdRecA_ret, obind_assoc, obind_assoc, edRecA_rename, pullBShp_succ4]
  refine obind_congr rfl fun r1 => ?_
  rw [cdRecA_rename, cdRecA_mapComp, obind_assoc]
  refine obind_congr rfl fun rc => rfl

private theorem certPairOK_of_fast {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cs : List LoopCapTag} {sh1 sh2 : EnvBShp Γ} {out1 out2 : BShp t} {fp : FuelPoly}
    {c : Comp pqAtomicOps pqPrimIface Γ t}
    (h : (match cdRecA kiRawCH c cs sh1, cdRecA kiHonestCH c cs sh2 with
          | some (p1, s1, []), some (_, s2, []) =>
              polyLe p1 fp && tLe t s1 out1 && tLe t s2 out2
          | _, _ => false) = true) :
    certPairOK cs sh1 sh2 out1 out2 fp (canonX (pqPrimToAuthC c)) = true := by
  unfold certPairOK
  simp only [cdRecA_eq, tLe_eq]
  exact h

private theorem cdRecA_initPost_fast (CH : CompHooks pqAuthPrimIface) (opk : Bool)
    (cs : List LoopCapTag) (sh : EnvBShp [embedTy initQTy, _]) :
    cdRecA CH (initArmPost2G kiS0 0 0 opk) cs sh =
      obind (cdRecL CH (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrInitiatePreRoCH kiS0 0 opk)
        cs (.cons (envGet sh (.succ .zero)).1 (.cons (envGet sh .zero) .nil))) fun rPre =>
      let sh1 := EnvBShp.cons rPre.2.1 sh
      let sL := rPre.2.1.1
      let sR := rPre.2.1.2
      let shL := EnvBShp.cons sL sh1
      let shR := EnvBShp.cons sR sh1
      obind (edRecA (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))) rPre.2.2 shL) fun rl =>
      obind (cdRecA CH (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.roShadowQueryC tlPrimKeyInd 0
        (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRoListAtomicE (.fst .v3))
        (.snd .v3) (.fst .v0)) rl.2.2 shR) fun rRo =>
      obind (cdRecL CH (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrInitiatePostRoCH kiS0 0)
        rRo.2.2 (.cons rRo.2.1.1 (.cons rRo.2.1.2.1 (.cons sR (.cons (envGet sh (.succ .zero)).1 .nil))))) fun rPost =>
      let pR := rRo.1.add (rPost.1.add FuelPoly.zero)
      let pAll := rPre.1.add (FuelPoly.zero.add (rl.1.max pR))
      some (pAll, tJoin _ rl.2.1 (rPost.2.1.1, (rPost.2.1.2, rRo.2.1.2.2)), rPost.2.2) := by
  dsimp only [initArmPost2G]
  rw [cdRecA_bind, cdRecA_runAt2_mapComp]
  have hE1 : edRecA (.v0 : Expr pqAtomicOps [embedTy initQTy, _] _) cs sh = some (FuelPoly.zero, envGet sh .zero, cs) := rfl
  have hE2 : edRecA (.fst .v1 : Expr pqAtomicOps [embedTy initQTy, _] _) cs sh = some (FuelPoly.zero, (envGet sh (.succ .zero)).1, cs) := rfl
  rw [hE1, obind_some, hE2, obind_some, obind_assoc]
  refine obind_congr rfl fun rPre => ?_
  rw [obind_some]; simp only [fp_zero_add]
  rw [cdRecA_caseSum]
  have hE3 : edRecA (.v0 : Expr pqAtomicOps (_ :: [embedTy initQTy, _]) _) rPre.2.2 (.cons rPre.2.1 sh) =
      some (FuelPoly.zero, rPre.2.1, rPre.2.2) := rfl
  rw [hE3, obind_some, cdRecA_ret, obind_assoc]
  refine obind_congr rfl fun rl => ?_
  rw [cdRecA_bind, obind_assoc, obind_assoc]
  refine obind_congr rfl fun rRo => ?_
  rw [cdRecA_bind,
    cdRecA_runAt4_mapComp CH (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4)
      (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrInitiatePostRoCH kiS0 0)]
  have hA4 : edRecA (.fst .v4 : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (.cons rPre.2.1.2 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, (envGet sh (.succ .zero)).1, rRo.2.2) := rfl
  have hA3 : edRecA (.v1 : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (.cons rPre.2.1.2 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, rPre.2.1.2, rRo.2.2) := rfl
  have hA2 : edRecA (.fst (.snd .v0) : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (.cons rPre.2.1.2 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, rRo.2.1.2.1, rRo.2.2) := rfl
  have hA1 : edRecA (.fst .v0 : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (.cons rPre.2.1.2 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, rRo.2.1.1, rRo.2.2) := rfl
  dsimp only
  rw [hA4, obind_some, hA3, obind_some, hA2, obind_some, hA1, obind_some, obind_assoc, obind_assoc, obind_assoc]
  refine obind_congr rfl fun rPost => ?_
  rw [obind_some, cdRecA_ret]
  have hRet : edRecA (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))) : Expr pqAtomicOps _ _) rPost.2.2
      (.cons rPost.2.1 (.cons rRo.2.1 (.cons rPre.2.1.2 (.cons rPre.2.1 sh)))) =
      some (FuelPoly.zero.add (FuelPoly.zero.add FuelPoly.zero), (rPost.2.1.1, (rPost.2.1.2, rRo.2.1.2.2)), rPost.2.2) := rfl
  rw [hRet, obind_some, obind_some, obind_some, obind_some]
  simp only [fp_zero_add]

private theorem cdRecA_accPost_fast (CH : CompHooks pqAuthPrimIface) (opk : Bool)
    (cs : List LoopCapTag) (sh : EnvBShp [embedTy accQTy, _]) :
    cdRecA CH (accArmPost2G kiS0 0 0 opk) cs sh =
      obind (cdRecL CH (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrAcceptPreRoCH kiS0 0 opk)
        cs (.cons (envGet sh (.succ .zero)).1 (.cons (envGet sh .zero) .nil))) fun rPre =>
      let sh1 := EnvBShp.cons rPre.2.1 sh
      let shS := @EnvBShp.cons (embedTy SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) _ rPre.2.1 sh1
      obind (edRecA (.pair (@SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.atomicRNoneE kiS0 _) .v2) rPre.2.2 sh1) fun rn =>
      obind (cdRecA CH (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.roShadowQueryC tlPrimKeyInd 0
        (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRoListAtomicE (.fst .v3))
        (.snd .v3) (.fst .v0)) rn.2.2 shS) fun rRo =>
      obind (cdRecL CH (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrAcceptPostRoCH kiS0 0 opk)
        rRo.2.2 (.cons rRo.2.1.1 (.cons rRo.2.1.2.1 (.cons rPre.2.1 (.cons (envGet sh (.succ .zero)).1 (.cons (envGet sh .zero) .nil)))))) fun rPost =>
      let pS := rRo.1.add (rPost.1.add FuelPoly.zero)
      let pAll := rPre.1.add (FuelPoly.zero.add (rn.1.max pS))
      some (pAll, tJoin _ rn.2.1 (rPost.2.1.1, (rPost.2.1.2, rRo.2.1.2.2)), rPost.2.2) := by
  dsimp only [accArmPost2G]
  rw [cdRecA_bind, cdRecA_runAt2_mapComp]
  have hE1 : edRecA (.v0 : Expr pqAtomicOps [embedTy accQTy, _] _) cs sh = some (FuelPoly.zero, envGet sh .zero, cs) := rfl
  have hE2 : edRecA (.fst .v1 : Expr pqAtomicOps [embedTy accQTy, _] _) cs sh = some (FuelPoly.zero, (envGet sh (.succ .zero)).1, cs) := rfl
  rw [hE1, obind_some, hE2, obind_some, obind_assoc]
  refine obind_congr rfl fun rPre => ?_
  rw [obind_some]; simp only [fp_zero_add]
  rw [cdRecA_caseOpt]
  have hE3 : edRecA (.v0 : Expr pqAtomicOps (_ :: [embedTy accQTy, _]) _) rPre.2.2 (.cons rPre.2.1 sh) =
      some (FuelPoly.zero, rPre.2.1, rPre.2.2) := rfl
  rw [hE3, obind_some, cdRecA_ret, obind_assoc]
  refine obind_congr rfl fun rn => ?_
  rw [cdRecA_bind, obind_assoc, obind_assoc]
  refine obind_congr rfl fun rRo => ?_
  rw [cdRecA_bind,
    cdRecA_runAt5_mapComp CH (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) .v3
      (SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrAcceptPostRoCH kiS0 0 opk)]
  have hA5 : edRecA (.v3 : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (@EnvBShp.cons (embedTy SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) _ rPre.2.1 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, envGet sh .zero, rRo.2.2) := rfl
  have hA4 : edRecA (.fst .v4 : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (@EnvBShp.cons (embedTy SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) _ rPre.2.1 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, (envGet sh (.succ .zero)).1, rRo.2.2) := rfl
  have hA3 : edRecA (.v1 : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (@EnvBShp.cons (embedTy SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) _ rPre.2.1 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, rPre.2.1, rRo.2.2) := rfl
  have hA2 : edRecA (.fst (.snd .v0) : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (@EnvBShp.cons (embedTy SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) _ rPre.2.1 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, rRo.2.1.2.1, rRo.2.2) := rfl
  have hA1 : edRecA (.fst .v0 : Expr pqAtomicOps _ _) rRo.2.2 (.cons rRo.2.1 (@EnvBShp.cons (embedTy SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) _ rPre.2.1 (.cons rPre.2.1 sh))) =
      some (FuelPoly.zero, rRo.2.1.1, rRo.2.2) := rfl
  dsimp only
  rw [hA5, obind_some, hA4, obind_some, hA3, obind_some, hA2, obind_some, hA1, obind_some, obind_assoc, obind_assoc, obind_assoc]
  refine obind_congr rfl fun rPost => ?_
  rw [obind_some, cdRecA_ret]
  have hRet : edRecA (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))) : Expr pqAtomicOps _ _) rPost.2.2
      (.cons rPost.2.1 (.cons rRo.2.1 (@EnvBShp.cons (embedTy SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) _ rPre.2.1 (.cons rPre.2.1 sh)))) =
      some (FuelPoly.zero.add (FuelPoly.zero.add FuelPoly.zero), (rPost.2.1.1, (rPost.2.1.2, rRo.2.1.2.2)), rPost.2.2) := rfl
  rw [hRet, obind_some, obind_some, obind_some, obind_some]
  simp only [fp_zero_add]

theorem cert_initPost (S : Setup) (M K : ℕ) (opk : Bool) :
    certPairOK csInitPost
      (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) (.cons stShpRaw .nil))
      (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) (.cons stShpHon .nil))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyOn
      (canonX (pqPrimToAuthC (initArmPost2G S M K opk))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ _ _ (erase_initArmPost2G S M K opk)]
  refine certPairOK_of_fast ?_
  rw [cdRecA_initPost_fast kiRawCH, cdRecA_initPost_fast kiHonestCH]
  cases opk <;> (as_aux_lemma => kernel_rfl)

theorem cert_accPost (S : Setup) (M K : ℕ) (opk : Bool) :
    certPairOK (csAccPost opk)
      (.cons (bytesBot ⟨0, 1⟩ (embedTy accQTy)) (.cons stShpRaw .nil))
      (.cons (bytesBot ⟨0, 1⟩ (embedTy accQTy)) (.cons stShpHon .nil))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyOn
      (canonX (pqPrimToAuthC (accArmPost2G S M K opk))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ _ _ (erase_accArmPost2G S M K opk)]
  refine certPairOK_of_fast ?_
  rw [cdRecA_accPost_fast kiRawCH, cdRecA_accPost_fast kiHonestCH]
  cases opk <;> (as_aux_lemma => kernel_rfl)

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts2
