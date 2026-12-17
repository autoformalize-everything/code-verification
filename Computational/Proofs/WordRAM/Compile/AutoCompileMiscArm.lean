/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeCut  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SigArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import

/-! # Parametric combinators & macros for 14-arm KeyInd handler arms (`AutoCompileMiscArm`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Expr Comp Iface CostedReduction pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec)
open _root_.SignalPqxdh.Costed (pqKeyIndCodec pqSigAndDdhIface PB)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp compRename tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ wkRen1)
open Interface (AnsPred)
open MacroWord.Ser (sEnc)
open NatRange (AEnv aExpr EnvSat OpHooks Shp Caps)
open NatRangeCut (SOK sok_cons_le sok_out_le sok_rename sok_caseSum)
open NatRangeHooks (genIfHooks)
open NatRangePq (pqOpHooks)
open NatRangeUnif (Shp.unif caps_of_le unif_mono)
open SigArmPrelude (SigArmHyp)

section KeyIndResid

private theorem sok_wk1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : Nat} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {X Y t : Ty pqAtomicSig} {p : Shp X} {x : Shp Y}
    {ε : AEnv Γ} {c : Comp pqAtomicOps I (X :: Γ) t} {U : Shp t} (h : SOK w enc A (.cons p ε) c U) :
    SOK w enc A (.cons p (.cons x ε)) (compRename wkRen1 c) U :=
  sok_rename wkRen1 (fun ρ' hρ' => match ρ', hρ' with
    | .cons a (.cons _ ρ), h3 =>
        ⟨.cons a ρ, show EnvSat enc (.cons p ε) (.cons a ρ) from ⟨h3.1, h3.2.2⟩,
         fun v => by cases v <;> rfl⟩) h

theorem sok_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : Nat} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {A : AnsPred I}
    (H : OpHooks pqAtomicOps) (hH : H.Sound enc) (S : Setup)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (ε : AEnv Γ) (qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q) (U : Shp R)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (hq : (aExpr w H ε qE).2)
    (h1 : SOK w enc A (.cons (aExpr w H ε qE).1.1 ε) c1 U)
    (h2 : SOK w enc A (.cons (aExpr w H ε qE).1.2.1 ε) c2 U)
    (h3 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.1 ε) c3 U)
    (h4 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.1 ε) c4 U)
    (h5 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.1 ε) c5 U)
    (h6 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.1 ε) c6 U)
    (h7 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.1 ε) c7 U)
    (h8 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.1 ε) c8 U)
    (h9 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.1 ε) c9 U)
    (h10 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.1 ε) c10 U)
    (h11 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.1 ε) c11 U)
    (h12 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.1 ε) c12 U)
    (h13 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.1 ε) c13 U)
    (h14 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.2 ε) c14 U) :
    SOK w enc A ε (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) U := by
  unfold dispatchKeyIndQ
  exact sok_caseSum H hH hq h1 (sok_caseSum H hH trivial (sok_wk1 h2) (sok_caseSum H hH trivial
    (sok_wk1 (sok_wk1 h3)) (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 h4)))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h5)))) (sok_caseSum H hH trivial
    (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h6))))) (sok_caseSum H hH trivial
    (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h7)))))) (sok_caseSum H hH trivial
    (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h8))))))) (sok_caseSum H hH trivial
    (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h9))))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h10)))))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h11))))))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h12)))))))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h13))))))))))))
    (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h14))))))))))))))))))))))))

variable {w : Nat} {A : AnsPred pqSigAndDdhIface}

theorem keyInd_stepSOKH {S : Setup} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S) rIn aIn aOut out)
    (H : OpHooks pqAtomicOps) (hH : H.Sound sEnc)
    ⦃qE : Expr pqAtomicOps [R.σ, (pqKeyIndCodec S).Q] (pqKeyIndCodec S).Q⦄
    ⦃c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14⦄
    (hdef : R.handle = dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (ε : AEnv [R.σ, (pqKeyIndCodec S).Q]) (U : Shp (.prod (pqKeyIndCodec S).R R.σ))
    (hq : (aExpr w H ε qE).2)
    (h1 : SOK w sEnc A (.cons (aExpr w H ε qE).1.1 ε) c1 U)
    (h2 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.1 ε) c2 U)
    (h3 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.1 ε) c3 U)
    (h4 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.1 ε) c4 U)
    (h5 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.1 ε) c5 U)
    (h6 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.1 ε) c6 U)
    (h7 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.1 ε) c7 U)
    (h8 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.1 ε) c8 U)
    (h9 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.1 ε) c9 U)
    (hRo : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.1 ε) c10 U)
    (h11 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.1 ε) c11 U)
    (h12 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.1 ε) c12 U)
    (h13 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.1 ε) c13 U)
    (h14 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.2 ε) c14 U) :
    SOK w sEnc A ε R.handle U := by
  rw [hdef]
  exact sok_dispatchKeyIndQ H hH S ε qE U c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 hq
    h1 h2 h3 h4 h5 h6 h7 h8 h9 hRo h11 h12 h13 h14

theorem keyInd_armGlueH ⦃Γ : List (Ty pqAtomicSig)⦄ ⦃a t : Ty pqAtomicSig⦄ ⦃ε : AEnv Γ⦄
    ⦃c : Comp pqAtomicOps pqSigAndDdhIface (a :: Γ) t⦄ ⦃s P : Shp a⦄ ⦃U' U : Shp t⦄
    (hP : Shp.Le a s P) (hU : Shp.Le t U' U) (h : SOK w sEnc A (.cons P ε) c U') :
    SOK w sEnc A (.cons s ε) c U :=
  sok_out_le hU (sok_cons_le hP h)

end KeyIndResid

macro "sig_sok_arm" name:ident stTy:term:max payTy:term:max outTy:term:max leg:term:max : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(sok_split $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bp Np Bk Nk δ Bm Nm Kio : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqSigAndDdhIface)
      (h : SigArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound enc A) :
      SOK w enc A (.cons (Shp.unif cap Bk Nk (embedTy $stTy)) (.cons (Shp.unif cap Bp Np (embedTy $payTy)) .nil))
        (mapComp tlSigDdhKeyInd $leg) (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy $outTy))
    sok_pre (have h' := h; cases h'; try natr_unfold_local [])
    sok_with (pqOpHooks cap) hH cap Bk Nk E
      using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000)

macro "sig_assembly_arm" name:ident stKindTy:term:max liftLem:ident armExpr:term:max legSOK:ident : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(theorem $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
      (h : SigArmHyp w cap B_A $S $b Bk Nk Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound sEnc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
      (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) (q : Shp (pqKeyIndCodec $S).Q) :
      SOK w sEnc A (.cons (Shp.unif cap Bk Nk _) (.cons (Shp.unif cap Bk Nk $stKindTy) (.cons q .nil)))
        $armExpr (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec $S).R $stKindTy)) := by
    refine $liftLem (pqOpHooks cap) hH $S (Shp.unif cap Bk Nk _) ?_ ?_ ?_ ?_ ?_
      ($legSOK w cap B_A $S $b Bk Nk Bk Nk δ Bm Nm Kio sEnc A h E hE hEδ hH hS hA) ?_
    · have h' := h; cases h'; sig_sexpr h cap Bm Nm
    · have h' := h; cases h'; sig_sexpr h cap Bm Nm
    · exact caps_of_le w _ _ _ (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _) (h.hCM _ (by decide))
    · exact caps_of_le w _ _ _ (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _) (h.hCM _ (by decide))
    · exact caps_of_le w _ _ _ (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _) (h.hCM _ (by decide))
    · exact unif_mono cap h.hm (by omega) (by omega) _)

macro "sig_sok_ro_arm" name:ident stKindTy:term:max armExpr:term:max : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(sok_split $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
      (h : SigArmHyp w cap B_A $S $b Bk Nk Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound sEnc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
      (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) (q : Shp (pqKeyIndCodec $S).Q) :
      SOK w sEnc A (.cons (Shp.unif cap Bk Nk (PB 192)) (.cons (Shp.unif cap Bk Nk $stKindTy) (.cons q .nil)))
        $armExpr (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec $S).R $stKindTy))
    sok_pre (have h' := h; cases h'; try natr_unfold_local [])
    sok_with (pqOpHooks cap) hH cap Bk Nk E
      using sig_wleaf3 h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000 let_split)

end Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm
