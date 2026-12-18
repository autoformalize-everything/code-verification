/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeCut  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SigArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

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
    (h1 : SOK w enc A (.cons (aExpr w H ε qE).1.1 ε) c1 U) (h2 : SOK w enc A (.cons (aExpr w H ε qE).1.2.1 ε) c2 U)
    (h3 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.1 ε) c3 U) (h4 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.1 ε) c4 U)
    (h5 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.1 ε) c5 U) (h6 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.1 ε) c6 U)
    (h7 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.1 ε) c7 U) (h8 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.1 ε) c8 U)
    (h9 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.1 ε) c9 U) (h10 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.1 ε) c10 U)
    (h11 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.1 ε) c11 U) (h12 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.1 ε) c12 U)
    (h13 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.1 ε) c13 U) (h14 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.2 ε) c14 U) :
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
    (h1 : SOK w sEnc A (.cons (aExpr w H ε qE).1.1 ε) c1 U) (h2 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.1 ε) c2 U)
    (h3 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.1 ε) c3 U) (h4 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.1 ε) c4 U)
    (h5 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.1 ε) c5 U) (h6 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.1 ε) c6 U)
    (h7 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.1 ε) c7 U) (h8 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.1 ε) c8 U)
    (h9 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.1 ε) c9 U) (hRo : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.1 ε) c10 U)
    (h11 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.1 ε) c11 U) (h12 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.1 ε) c12 U)
    (h13 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.1 ε) c13 U) (h14 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.2 ε) c14 U) :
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

/-! ## Direct zero-`simp`, zero-`omega` uniform `USOK` / `UEOK` engine for KeyInd arms -/

section UniformArmLemmas

open _root_.ReductionDsl (AtomicPureOp AtomicSort Var)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiSigDdh embedCtx embedVar mapExpr mapOpExpr
  mapSamp mapSampCast)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (ren2 ren3
  runAt2 runAt3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (ren1 runAt1)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB ofB)
open Computational.Proofs.WordRAM.Compile.NatRangePq (isLenOp lenShp pbW pqOpHooks_opIo
  pqOpHooks_opShp)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Ty.maxW Ty.natFree ofB_le_unif)
open Computational.Proofs.WordRAM.Compile.NatRangeCutSplit (le_ble add_le_add_of_ble add_le_of_le_ble
  add_lit_le_add add_lit_le_add2 lit_add_le_add loop_add_le loop_base_le loop_end_le tyNoNatList
  tyNoList fitB_unif_of_noNatList fitB_unif_of_noList tyIoLin tyIoCap_le_lin opIoOk opIo_le_100Bm
  opGenOk opNatDomOk)
open Computational.Proofs.WordRAM.Compile.NatRangeCutTac (UEOK USOK sok_of_usok2 sok_of_usok2_eq
  ueok_add ueok_and ueok_anyB ueok_anyB_same ueok_appendL ueok_bool ueok_caseOpt
  ueok_caseOpt_same ueok_caseSum ueok_caseSum_same ueok_cons ueok_divK ueok_eqN ueok_findB
  ueok_findB_same ueok_fst ueok_inl ueok_inr ueok_ite ueok_len ueok_letE ueok_letE_same
  ueok_lt ueok_mapB ueok_mapB_same ueok_modK ueok_mono_in ueok_mono_out ueok_mulK ueok_nat
  ueok_nat_self ueok_nil ueok_none ueok_not ueok_op ueok_pair ueok_rename ueok_snd ueok_some
  ueok_sub ueok_take ueok_tconst ueok_tget ueok_tset ueok_unit ueok_var usok_anyM usok_anyM_same
  usok_bind usok_bind_same usok_caseOpt usok_caseOpt_same usok_caseSum usok_caseSum_same
  usok_findM usok_findM_same usok_foldM_step usok_ite usok_iter_step usok_mapM usok_mono_in
  usok_mono_out usok_query usok_rename usok_ret usok_sample)

/-! ### 1. `SigArmHyp` headroom & closed `Nat` arithmetic lemmas -/

section SigArith
variable {w : Nat} {cap : pqAtomicSig.Base → Nat → Nat} {B_A : Nat} {S : Setup} {b : QueryBudget}
  {Bp Np Bk Nk δ Bm Nm Kio : Nat}

theorem sig_le_Bkδ (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {c : Nat} (hc : c ≤ 67108864) : Bk + c ≤ Bk + δ :=
  Nat.add_le_add_left (Nat.le_trans hc h.hδ) Bk
theorem sig_le_Nkδ (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {c : Nat} (hc : c ≤ 67108864) : Nk + c ≤ Nk + δ :=
  Nat.add_le_add_left (Nat.le_trans hc h.hδ) Nk
theorem sig_le_Bm (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {c : Nat} (hc : c ≤ 67208864) : Bk + c ≤ Bm := by
  have := h.hδ; have := h.hBk; omega
theorem sig_le_Nm (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {c : Nat} (hc : c ≤ 67208864) : Nk + c ≤ Nm := by
  have := h.hδ; have := h.hNk; omega
theorem sig_le_Bmδ (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) : Bk + δ ≤ Bm := Nat.le_trans (Nat.le_add_right _ _) h.hBk
theorem sig_le_Nmδ (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) : Nk + δ ≤ Nm := Nat.le_trans (Nat.le_add_right _ _) h.hNk
theorem sig_67M_le_Bm (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) : 67108864 ≤ Bm := by
  have := h.hδ; have := h.hBk; omega
theorem sig_fits_le_Nm (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {n : Nat} (hn : n ≤ Nm) : MainSecurity.Fits w n :=
  Nat.lt_of_le_of_lt hn h.hn
theorem sig_fits_lit (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {c : Nat} (hc : c ≤ 67208864) : MainSecurity.Fits w c :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left c Nk) (sig_le_Nm h hc)) h.hn
theorem sig_fits_le_Nk (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {k : Nat} (hk : k ≤ Nk) : MainSecurity.Fits w k :=
  Nat.lt_of_le_of_lt (Nat.le_trans hk (Nat.le_trans (Nat.le_add_right Nk 0) (sig_le_Nm h (Nat.zero_le _)))) h.hn
theorem sig_lit_le_Nk (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {k : Nat} (hk : k ≤ 65536) : k ≤ Nk :=
  Nat.le_trans hk (Nat.le_trans h.hBk0 h.hBkNk)
theorem sig_caps_unif (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {B N : Nat} (hB : B ≤ Bm)
    (hN : N ≤ Nm) (t : Ty pqAtomicSig) (ht : Ty.maxW pbW t ≤ 65536) : Caps w t (Shp.unif cap B N t) :=
  caps_of_le w t _ _ (unif_mono cap h.hm hB hN t) (h.hCM t ht)
theorem sig_bits_le (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {N : Nat}
    (hN : N ≤ Nk + 67108864) : _root_.ReductionDsl.bits N ≤ Bk + 11 := by
  have hNk0 : 65536 ≤ Nk := Nat.le_trans h.hBk0 h.hBkNk
  have hlog : Nat.log 2 N ≤ Nat.log 2 (2 ^ 11 * Nk) := Nat.log_mono_right (by omega)
  have hpow : ∀ k, Nat.log 2 (2 ^ k * Nk) = Nat.log 2 Nk + k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        have hne : 2 ^ k * Nk ≠ 0 := by positivity
        rw [Nat.pow_succ, Nat.mul_right_comm, Nat.log_mul_base (b := 2) (by decide) hne, ih, Nat.add_assoc]
  have hlog2 := hpow 11
  have hbits : _root_.ReductionDsl.bits N ≤ _root_.ReductionDsl.bits Nk + 11 := by simp only [_root_.ReductionDsl.bits]; omega
  exact Nat.le_trans hbits (Nat.add_le_add_right h.hbNk 11)
theorem sig_io_fits (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {k : Nat} (hk : k ≤ 100 * Bm) :
    MainSecurity.Fits w (opFitsK * w * (k + 1)) := h.hL k (Nat.le_trans hk h.hKio)
theorem sig_mul_le_Nm (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) {m B : Nat} (hm : m ≤ 2048) (hB : B ≤ Bm) :
    m * B ≤ Nm := Nat.le_trans (Nat.mul_le_mul hm hB) h.hBN

end SigArith

/-! ### 2. `pqOpHooks` / `genIfHooks` uniform rules -/

@[expose] def pqQryOk (g : pqSigAndDdhIface.Tag) : Bool :=
  Ty.natFree (pqSigAndDdhIface.cod g) && Nat.ble (Ty.maxW pbW (pqSigAndDdhIface.cod g)) 65536

section PqOpRules
variable {w : Nat} {cap : pqAtomicSig.Base → Nat → Nat} {B_A : Nat} {S : Setup} {b : QueryBudget}
  {Bp Np Bk Nk δ Bm Nm Kio : Nat}
  {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
  {A : AnsPred pqSigAndDdhIface}

theorem ueok_pqOp_gen (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc) {Γ : List (Ty pqAtomicSig)} {B N Ba Na B' N' : Nat}
    (o : AtomicPureOp) (ho : opGenOk o = true) {a : Expr pqAtomicOps Γ (pqAtomicOps.dom o)}
    (ha : UEOK w enc cap B N a Ba Na)
    (hBa : Ba + pqAtomicOps.cost o ≤ B') (hB' : B' ≤ Bm) (hBN' : B' ≤ N') (hN' : N' ≤ Nm) :
    UEOK w enc cap B N (Expr.op (O := pqAtomicOps) o a) B' N' := by
  simp only [opGenOk, Bool.and_eq_true, Bool.not_eq_true'] at ho
  obtain ⟨⟨⟨⟨hNL, hDom⟩, hNF⟩, hMW⟩, hIo⟩ := ho
  have hfit : fitB _ (Shp.unif cap Ba Na (pqAtomicOps.dom o)) ≤ Ba :=
    fitB_unif_of_noNatList cap Ba Na _ hDom
  have hOut : fitB _ (Shp.unif cap Ba Na (pqAtomicOps.dom o)) + pqAtomicOps.cost o ≤ B' :=
    Nat.le_trans (Nat.add_le_add_right hfit _) hBa
  have hShpEq : (pqOpHooks cap).opShp o (Shp.unif cap Ba Na (pqAtomicOps.dom o)) =
      ofB cap (fitB _ (Shp.unif cap Ba Na (pqAtomicOps.dom o)) + pqAtomicOps.cost o) (pqAtomicOps.cod o) := by
    rw [pqOpHooks_opShp, hNL]; rfl
  refine ueok_op (pqOpHooks cap) hH (o := o) ha ?_ ?_ ?_
  · rw [hShpEq]
    exact caps_of_le w _ _ _ (ofB_le_unif cap h.hm (Nat.le_trans hOut hB')
      (Nat.le_trans hOut (Nat.le_trans hBN' hN')) _ hNF) (h.hCM _ (Nat.le_of_ble_eq_true hMW))
  · exact sig_io_fits h (opIo_le_100Bm cap hIo (sig_67M_le_Bm h)
      (Nat.le_trans hfit (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hBa hB'))))
  · rw [hShpEq]
    exact ofB_le_unif cap h.hm hOut (Nat.le_trans hOut hBN') _ hNF

theorem ueok_pqOp_natDom (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc) {Γ : List (Ty pqAtomicSig)} {B N Ba Na B' N' : Nat}
    (o : AtomicPureOp) (ho : opNatDomOk o = true) {a : Expr pqAtomicOps Γ (pqAtomicOps.dom o)}
    (ha : UEOK w enc cap B N a Ba Na) (hBkBa : Bk ≤ Ba) (hNa : Na ≤ Nk + 67108864)
    (hBa : Ba + 11 + pqAtomicOps.cost o ≤ B') (hB' : B' ≤ Bm) (hBN' : B' ≤ N') (hN' : N' ≤ Nm) :
    UEOK w enc cap B N (Expr.op (O := pqAtomicOps) o a) B' N' := by
  simp only [opNatDomOk, Bool.and_eq_true, Bool.not_eq_true'] at ho
  obtain ⟨⟨⟨⟨hNL, hDom⟩, hNF⟩, hMW⟩, hIo⟩ := ho
  have hfit : fitB _ (Shp.unif cap Ba Na (pqAtomicOps.dom o)) ≤ Ba + 11 :=
    fitB_unif_of_noList cap Ba Na (Ba + 11) (Nat.le_add_right Ba 11)
      (Nat.le_trans (sig_bits_le h hNa) (Nat.add_le_add_right hBkBa 11)) _ hDom
  have hOut : fitB _ (Shp.unif cap Ba Na (pqAtomicOps.dom o)) + pqAtomicOps.cost o ≤ B' :=
    Nat.le_trans (Nat.add_le_add_right hfit _) hBa
  have hShpEq : (pqOpHooks cap).opShp o (Shp.unif cap Ba Na (pqAtomicOps.dom o)) =
      ofB cap (fitB _ (Shp.unif cap Ba Na (pqAtomicOps.dom o)) + pqAtomicOps.cost o) (pqAtomicOps.cod o) := by
    rw [pqOpHooks_opShp, hNL]; rfl
  refine ueok_op (pqOpHooks cap) hH (o := o) ha ?_ ?_ ?_
  · rw [hShpEq]
    exact caps_of_le w _ _ _ (ofB_le_unif cap h.hm (Nat.le_trans hOut hB')
      (Nat.le_trans hOut (Nat.le_trans hBN' hN')) _ hNF) (h.hCM _ (Nat.le_of_ble_eq_true hMW))
  · exact sig_io_fits h (opIo_le_100Bm cap hIo (sig_67M_le_Bm h)
      (Nat.le_trans hfit (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hBa hB'))))
  · rw [hShpEq]
    exact ofB_le_unif cap h.hm hOut (Nat.le_trans hOut hBN') _ hNF

theorem ueok_pqOp_pbytesLen (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) (hH : (pqOpHooks cap).Sound enc)
    {Γ : List (Ty pqAtomicSig)} {B N Ba Na : Nat} (wd : ℕ+) (hwd : wd.val ≤ 2048) (ho : opIoOk (.pbytesLen wd) = true)
    {a : Expr pqAtomicOps Γ (pqAtomicOps.dom (.pbytesLen wd))} (ha : UEOK w enc cap B N a Ba Na) (hBa : Ba ≤ Bm) :
    UEOK w enc cap B N (Expr.op (O := pqAtomicOps) (.pbytesLen wd) a) Bm Nm :=
  let hle := sig_mul_le_Nm h hwd hBa
  ueok_op (pqOpHooks cap) hH (.pbytesLen wd) ha (Nat.lt_of_le_of_lt hle h.hn)
    (sig_io_fits h (opIo_le_100Bm cap ho (sig_67M_le_Bm h) hBa)) hle

theorem ueok_pqOp_bytesLen (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) (hH : (pqOpHooks cap).Sound enc)
    {Γ : List (Ty pqAtomicSig)} {B N Ba Na : Nat} (wd : ℕ+) (hwd : wd.val ≤ 2048) (ho : opIoOk (.bytesLen wd) = true)
    {a : Expr pqAtomicOps Γ (pqAtomicOps.dom (.bytesLen wd))} (ha : UEOK w enc cap B N a Ba Na) (hBa : Ba ≤ Bm) :
    UEOK w enc cap B N (Expr.op (O := pqAtomicOps) (.bytesLen wd) a) Bm Nm :=
  let hle := sig_mul_le_Nm h hwd hBa
  ueok_op (pqOpHooks cap) hH (.bytesLen wd) ha (Nat.lt_of_le_of_lt hle h.hn)
    (sig_io_fits h (opIo_le_100Bm cap ho (sig_67M_le_Bm h) hBa)) hle

theorem ueok_pqOp_finVal (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio) (hH : (pqOpHooks cap).Sound enc)
    {Γ : List (Ty pqAtomicSig)} {B N Ba Na N' : Nat} (n : Nat) (hn : n ≤ Nk)
    {a : Expr pqAtomicOps Γ (pqAtomicOps.dom (.finVal n))} (ha : UEOK w enc cap B N a Ba Na) (hBa : Ba ≤ Bm) (hN' : Nk ≤ N') :
    UEOK w enc cap B N (Expr.op (O := pqAtomicOps) (.finVal n) a) B N' :=
  ueok_op (pqOpHooks cap) hH (.finVal n) ha (sig_fits_le_Nk h hn)
    (sig_io_fits h (opIo_le_100Bm cap rfl (sig_67M_le_Bm h) hBa)) (Nat.le_trans hn hN')

theorem usok_pqQuery (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound enc A)
    {Γ : List (Ty pqAtomicSig)} {B N Be Ne : Nat} (g : pqSigAndDdhIface.Tag)
    (hg : pqQryOk g = true) {e : Expr pqAtomicOps Γ (pqSigAndDdhIface.dom g)}
    (he : UEOK w enc cap B N e Be Ne) (hBkB : Bk ≤ B) (hB : B ≤ Bm) (hBN : B ≤ N) (hN : N ≤ Nm) :
    USOK w enc A cap B N (.query g e) B N := by
  simp only [pqQryOk, Bool.and_eq_true] at hg
  have hBA : B_A ≤ B := Nat.le_trans h.hBA hBkB
  refine usok_query (genIfHooks pqSigAndDdhIface cap B_A) hA g he ?_ ?_
  · exact caps_of_le w _ _ _ (ofB_le_unif cap h.hm (Nat.le_trans hBA hB)
      (Nat.le_trans hBA (Nat.le_trans hBN hN)) _ hg.1) (h.hCM _ (Nat.le_of_ble_eq_true hg.2))
  · exact ofB_le_unif cap h.hm hBA (Nat.le_trans hBA hBN) _ hg.1

theorem usok_pqSample_bv256 (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound enc)
    {Γ : List (Ty pqAtomicSig)} {B N : Nat} {e : Expr pqAtomicOps Γ .unit}
    (he : UEOK w enc cap B N e B N) (hBkB : Bk ≤ B) (hB : B ≤ Bm) (hBN : B ≤ N) (hN : N ≤ Nm) :
    USOK w enc A cap B N (.sample (I := pqSigAndDdhIface) (.base .bv256) e) B N := by
  have h1 : 1 ≤ B := Nat.le_trans (by decide) (Nat.le_trans h.hBk0 hBkB)
  refine usok_sample (genIfHooks pqSigAndDdhIface cap B_A) hS (.base .bv256) he ?_ ?_
  · exact caps_of_le w _ _ _ (ofB_le_unif cap h.hm (Nat.le_trans h1 hB)
      (Nat.le_trans h1 (Nat.le_trans hBN hN)) _ rfl) (h.hCM _ (by decide))
  · exact ofB_le_unif cap h.hm h1 (Nat.le_trans h1 hBN) _ rfl

theorem usok_pqSample_bool (A : AnsPred pqSigAndDdhIface)
    (_h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound enc)
    {Γ : List (Ty pqAtomicSig)} {B N : Nat} {e : Expr pqAtomicOps Γ .unit}
    (he : UEOK w enc cap B N e B N) :
    USOK w enc A cap B N (.sample (I := pqSigAndDdhIface) .bool e) B N :=
  usok_sample (genIfHooks pqSigAndDdhIface cap B_A) hS .bool he trivial trivial

/-! ### 3. `runAt1` / `runAt2` / `runAt3` direct `USOK` rules -/

theorem usok_runAt1 {Γ : List (Ty pqAtomicSig)} {X R : Ty pqAtomicSig} {B N B₁ N₁ B' N' : Nat}
    (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') (hB : B ≤ B₁) (hN : N ≤ N₁)
    {aE : Expr pqAtomicOps Γ X} {c : Comp pqAtomicOps pqSigAndDdhIface [X] R}
    (ha : UEOK w enc cap B N aE B₁ N₁) (hcap : Caps w X (Shp.unif cap B₁ N₁ X))
    (hc : USOK w enc A cap B₁ N₁ c B' N') :
    USOK w enc A cap B N (runAt1 aE c) B' N' :=
  usok_bind hm hB hN (usok_ret ha) hcap (usok_rename ren1 hc)

theorem usok_runAt2_same {Γ : List (Ty pqAtomicSig)} {X Y R : Ty pqAtomicSig} {B N B' N' : Nat}
    {aE : Expr pqAtomicOps Γ X} {bE : Expr pqAtomicOps Γ Y} {c : Comp pqAtomicOps pqSigAndDdhIface [X, Y] R}
    (ha : UEOK w enc cap B N aE B N) (hb : UEOK w enc cap B N bE B N)
    (hcapX : Caps w X (Shp.unif cap B N X)) (hcapY : Caps w Y (Shp.unif cap B N Y))
    (hc : USOK w enc A cap B N c B' N') :
    USOK w enc A cap B N (runAt2 aE bE c) B' N' :=
  usok_bind_same (usok_ret hb) hcapY
    (usok_bind_same (usok_ret (ueok_rename .succ ha)) hcapX (usok_rename ren2 hc))

theorem usok_runAt3_same {Γ : List (Ty pqAtomicSig)} {X Y Z R : Ty pqAtomicSig} {B N B' N' : Nat}
    {aE : Expr pqAtomicOps Γ X} {bE : Expr pqAtomicOps Γ Y} {cE : Expr pqAtomicOps Γ Z}
    {m : Comp pqAtomicOps pqSigAndDdhIface [X, Y, Z] R}
    (ha : UEOK w enc cap B N aE B N) (hb : UEOK w enc cap B N bE B N)
    (hc : UEOK w enc cap B N cE B N)
    (hcapX : Caps w X (Shp.unif cap B N X)) (hcapY : Caps w Y (Shp.unif cap B N Y))
    (hcapZ : Caps w Z (Shp.unif cap B N Z))
    (hmc : USOK w enc A cap B N m B' N') :
    USOK w enc A cap B N (runAt3 aE bE cE m) B' N' :=
  usok_bind_same (usok_ret hc) hcapZ
    (usok_bind_same (usok_ret (ueok_rename .succ hb)) hcapY
      (usok_bind_same (usok_ret (ueok_rename (fun v => .succ (.succ v)) ha)) hcapX
        (usok_rename ren3 hmc)))

/-! ### 4. Direct `mapSampCast` / `TagLift.mapQuery` rules (zero unfolding of sample/query translation) -/

abbrev LI := SignalPqxdh.LegacyCosted.pqSigAndDdhIface

theorem usok_mapSampCast (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound enc)
    (Γ : List (Ty pqAtomicSig)) (B N B' N' : Nat) (s : SignalPqxdh.LegacyCosted.PSamp)
    (hs : match s with | .index _ | .msgKeys80 => False | _ => True)
    (hBkB : Bk ≤ B) (hB : B + 96 ≤ B') (hB' : B' ≤ Bm) (hBN' : B' ≤ N') (hN' : N' ≤ Nm)
    (hBN : B ≤ N) (hN : N ≤ N') :
    USOK w enc A cap B N (mapSampCast tlSigDdhKeyInd (Γ := Γ) s) B' N' := by
  have hBmB : B ≤ Bm := Nat.le_trans (Nat.le_add_right B 96) (Nat.le_trans hB hB')
  have hNmN : N ≤ Nm := Nat.le_trans hN hN'
  have hcap256 : Caps w (Ty.base (S := pqAtomicSig) AtomicSort.bv256)
      (Shp.unif cap B N (Ty.base (S := pqAtomicSig) AtomicSort.bv256)) :=
    sig_caps_unif h hBmB hNmN (Ty.base (S := pqAtomicSig) AtomicSort.bv256) (by decide)
  have hSmp256 : ∀ {Γ' : List (Ty pqAtomicSig)},
      USOK w enc A cap B N (.sample (I := pqSigAndDdhIface) (.base .bv256) (.unit : Expr pqAtomicOps Γ' .unit)) B N :=
    usok_pqSample_bv256 A h hS ueok_unit hBkB hBmB hBN hNmN
  have h32 : B + 32 ≤ Bm := Nat.le_trans (by omega) hB'
  have hN32 : B + 32 ≤ N' := Nat.le_trans (by omega) hBN'
  cases s with
  | bool => exact usok_mono_out h.hm (Nat.le_trans (Nat.le_add_right B 96) hB) hN (usok_pqSample_bool A h hS ueok_unit)
  | index _ | msgKeys80 => cases hs
  | bytes32 =>
      exact usok_bind_same hSmp256 hcap256
        (usok_ret (ueok_pqOp_gen h hH AtomicPureOp.bv256ToPbytes32 rfl (ueok_var .zero)
          (by change B + 32 ≤ B'; omega) hB' hBN' hN'))
  | random64 =>
      refine usok_bind_same hSmp256 hcap256 (usok_bind_same hSmp256 hcap256 (usok_ret ?_))
      exact ueok_pqOp_gen h hH (AtomicPureOp.pbytesCat 32 32) rfl
        (ueok_pair
          (ueok_pqOp_gen h hH AtomicPureOp.bv256ToPbytes32 rfl (ueok_var (.succ .zero)) (Nat.le_refl _) h32 hN32 hN')
          (ueok_pqOp_gen h hH AtomicPureOp.bv256ToPbytes32 rfl (ueok_var .zero) (Nat.le_refl _) h32 hN32 hN'))
        (by change B + 32 + 64 ≤ B'; omega) hB' hBN' hN'
  | drKey96 =>
      refine usok_bind_same hSmp256 hcap256 (usok_bind_same hSmp256 hcap256 (usok_bind_same hSmp256 hcap256 (usok_ret ?_)))
      exact ueok_pair
        (ueok_pqOp_gen h hH AtomicPureOp.bv256ToPbytes32 rfl (ueok_var (.succ (.succ .zero))) (by change B + 32 ≤ B'; omega) hB' hBN' hN')
        (ueok_pair
          (ueok_pqOp_gen h hH AtomicPureOp.bv256ToPbytes32 rfl (ueok_var (.succ .zero)) (by change B + 32 ≤ B'; omega) hB' hBN' hN')
          (ueok_pqOp_gen h hH AtomicPureOp.bv256ToPbytes32 rfl (ueok_var .zero) (by change B + 32 ≤ B'; omega) hB' hBN' hN'))

theorem usok_mapQuery (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc) (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound enc A)
    {Γ : List (Ty pqAtomicSig)} {B N Be Ne : Nat} (B' N' : Nat) (g : LI.Tag)
    (hg : match g with | .inl (.aeadEnc _ _ _) => False | _ => True)
    {e : Expr pqAtomicOps Γ (embedTy (LI.dom g))} (he : UEOK w enc cap B N e Be Ne)
    (hBkB : Bk ≤ B) (hB : B + 32 ≤ B') (hB' : B' ≤ Bm) (hBN' : B' ≤ N') (hN' : N' ≤ Nm)
    (hBN : B ≤ N) (hN : N ≤ N') :
    USOK w enc A cap B N (tlSigDdhKeyInd.mapQuery g e) B' N' := by
  have hBmB : B ≤ Bm := Nat.le_trans (Nat.le_add_right B 32) (Nat.le_trans hB hB')
  have hNmN : N ≤ Nm := Nat.le_trans hN hN'
  have hBB' : B ≤ B' := Nat.le_trans (Nat.le_add_right B 32) hB
  have hLit32 : ∀ {Γ' : List (Ty pqAtomicSig)},
      UEOK w enc cap B N (Expr.op (O := pqAtomicOps) (AtomicPureOp.pbytesLit 32 []) (.unit : Expr pqAtomicOps Γ' .unit)) B' N' :=
    ueok_pqOp_gen h hH (AtomicPureOp.pbytesLit 32 []) rfl (ueok_unit (B' := B) (N' := N)) (by change B + 32 ≤ B'; exact hB) hB' hBN' hN'
  have hLit16 : ∀ {Γ' : List (Ty pqAtomicSig)},
      UEOK w enc cap B N (Expr.op (O := pqAtomicOps) (AtomicPureOp.pbytesLit 16 []) (.unit : Expr pqAtomicOps Γ' .unit)) B' N' :=
    ueok_pqOp_gen h hH (AtomicPureOp.pbytesLit 16 []) rfl (ueok_unit (B' := B) (N' := N)) (by change B + 16 ≤ B'; omega) hB' hBN' hN'
  rcases g with t | (m | ⟨⟩)
  · cases t with
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | sigSign _ | sigVerify _
    | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ =>
        exact usok_mono_out h.hm hBB' hN (usok_pqQuery A h hA (.inl _) rfl he hBkB hBmB hBN hNmN)
    | rootCreateChain => exact usok_ret (ueok_pair hLit32 hLit32)
    | chainKdfSeed | chainKdfNext => exact usok_ret hLit32
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadDec _ _ _ => exact usok_ret ueok_none
    | deriveMsgKeys _ => exact usok_ret (ueok_pair hLit32 (ueok_pair hLit32 hLit16))
    | aeadEnc _ _ _ => cases hg
  · exact usok_mono_out h.hm hBB' hN (usok_pqQuery A h hA (.inr (.inl m)) rfl he hBkB hBmB hBN hNmN)
  · exact usok_mono_out h.hm hBB' hN (usok_pqQuery A h hA (.inr (.inr ())) rfl he hBkB hBmB hBN hNmN)

end PqOpRules

end UniformArmLemmas

/-! ## MetaM direct `USOK` / `UEOK` proof-term synthesizer (`usok_arm`) -/

section UsokArmTac
open Lean Meta Elab Tactic
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open Computational.Proofs.WordRAM.Compile.NatRangeCutTac (UEOK USOK sok_of_usok2
  ueok_caseOpt ueok_caseOpt_same ueok_caseSum ueok_caseSum_same ueok_cons
  ueok_findB ueok_findB_same ueok_fst ueok_ite ueok_letE ueok_letE_same
  ueok_mapB ueok_mapB_same ueok_mono_out ueok_pair ueok_rename ueok_snd ueok_some
  ueok_tconst ueok_tget ueok_tset usok_bind usok_bind_same usok_caseOpt usok_caseOpt_same
  usok_caseSum usok_caseSum_same usok_findM usok_findM_same usok_foldM_step usok_ite
  usok_iter_step usok_mapM usok_mono_in usok_mono_out usok_rename)
open Computational.Proofs.WordRAM.Compile.NatRangeCutSplit (BaseInfo OutB rflBoolTrue mkBle
  natExprLit? mkAddNat mkAddLeAdd evalNatConst evalBoolConst unfoldToHead le_ble add_le_of_le_ble
  add_lit_le_add add_lit_le_add2 lit_add_le_add loop_add_le loop_base_le loop_end_le opGenOk
  ueok_var_at ueok_unit_at ueok_bool_at ueok_none_at ueok_nil_at ueok_nat_self_at ueok_nat_at
  ueok_add_at ueok_sub_at ueok_len_at ueok_lt_at ueok_eqN_at ueok_and_at ueok_not_at ueok_inl_at
  ueok_inr_at ueok_anyB_same_at ueok_anyB_at usok_ret_at usok_anyM_same_at usok_anyM_at)

private meta structure SynthEnv where
  (w cap Bk Nk Bm Nm enc A h hm hH hS hA : Expr)
  leNkList : Array (Expr × Expr)
  avl512 : Expr × Expr
  (leNkCache fitsCache maxWCache boolTrueCache : IO.Ref (Std.HashMap Expr Expr))
  lets : IO.Ref (Array (MVarId × Name × Expr × Expr))
  rootLCtx : LocalContext
  rootInsts : LocalInstances

private meta def exprStopNames : List Name :=
  [``Expr.var, ``Expr.unit, ``Expr.bool, ``Expr.nat, ``Expr.add, ``Expr.sub, ``ReductionDsl.Expr.lt, ``Expr.eqN,
   ``Expr.not, ``Expr.and, ``Expr.ite, ``Expr.pair, ``Expr.fst, ``Expr.snd, ``Expr.inl, ``Expr.inr,
   ``Expr.none, ``Expr.some, ``Expr.caseOpt, ``Expr.caseSum, ``ReductionDsl.Expr.letE, ``Expr.op, ``Expr.nil,
   ``Expr.cons, ``Expr.len, ``Expr.findB, ``Expr.anyB, ``Expr.mapB, ``Expr.tconst, ``Expr.tget,
   ``Expr.tset, ``Computational.Proofs.SignalPqxdh.AtomicLift.exprRename]

private meta def compStopNames : List Name :=
  [``Comp.ret, ``Comp.bind, ``Comp.ite, ``Comp.caseOpt, ``Comp.caseSum, ``Comp.sample, ``Comp.query,
   ``Comp.iter, ``Comp.findM, ``Comp.anyM, ``Comp.mapM, ``Comp.foldM, ``compRename,
   ``Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast,
   ``Computational.Proofs.SignalPqxdh.AtomicLift.TagLift.mapQuery,
   ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.runAt1,
   ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.runAt2,
   ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.runAt3]

private meta def isMapQueryApp (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm _ => nm == ``Computational.Proofs.SignalPqxdh.AtomicLift.TagLift.mapQuery
  | .proj nm idx _ => nm == ``Computational.Proofs.SignalPqxdh.AtomicLift.TagLift && idx == 3
  | _ => false

private meta def hoistLet (env : SynthEnv) (baseName : Name) (ty val : Expr) : MetaM Expr := do
  let m ← withLCtx env.rootLCtx env.rootInsts (mkFreshExprMVar ty .syntheticOpaque baseName)
  env.lets.modify (·.push (m.mvarId!, baseName, ty, val))
  return m

private meta def getBoolTrue (env : SynthEnv) (lhs : Expr) : MetaM Expr := do
  let lhs ← instantiateMVars lhs
  if let some p := (← env.boolTrueCache.get).get? lhs then return p
  unless ← evalBoolConst lhs do
    throwError "usok_arm: boolean guard did not reduce to true:{indentExpr lhs}"
  let fv ← hoistLet env `hOk (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs (mkConst ``Bool.true)) rflBoolTrue
  env.boolTrueCache.modify (·.insert lhs fv)
  return fv

private meta def getMaxW (env : SynthEnv) (ty : Expr) : MetaM Expr := do
  let lhs ← instantiateMVars (← mkAppM ``NatRangeUnif.Ty.maxW #[mkConst ``NatRangePq.pbW, ty])
  if let some p := (← env.maxWCache.get).get? lhs then return p
  let fv ← hoistLet env `hMW (← instantiateMVars (← mkAppM ``LE.le #[lhs, mkNatLit 65536])) (mkApp3 (mkConst ``le_ble) lhs (mkNatLit 65536) rflBoolTrue)
  env.maxWCache.modify (·.insert lhs fv)
  return fv

private meta def mkCapsAt (env : SynthEnv) (bi : BaseInfo) (ty : Expr) (cB cN : Nat) : MetaM Expr := do
  mkAppM ``sig_caps_unif #[env.h, ← bi.mkLeBm cB, ← bi.mkLeNm cN, ty, ← getMaxW env ty]

private meta partial def getLeNk (env : SynthEnv) (n : Expr) : MetaM (Option Expr) := do
  if let some p := (← env.leNkCache.get).get? n then return some p
  if let some k ← natExprLit? n then
    if k ≤ 65536 then
      let p ← mkAppM ``sig_lit_le_Nk #[env.h, ← mkBle k 65536]
      env.leNkCache.modify (·.insert n p); return some p
  let tryDirect (x : Expr) : MetaM (Option Expr) := do
    for (lhs, pf) in env.leNkList do
      if ← withReducible (isDefEq lhs x) then return some pf
    if x.isAppOfArity ``Min.min 4 then
      let a := x.getArg! 2; let b := x.getArg! 3
      if let some ha ← getLeNk env a then return some (← mkAppM ``Nat.le_trans #[mkApp2 (mkConst ``Nat.min_le_left) a b, ha])
      if let some hb ← getLeNk env b then return some (← mkAppM ``Nat.le_trans #[mkApp2 (mkConst ``Nat.min_le_right) a b, hb])
    return none
  if let some p ← tryDirect n then env.leNkCache.modify (·.insert n p); return some p
  let n' ← whnf n
  if n' != n then
    if let some p ← tryDirect n' then env.leNkCache.modify (·.insert n p); return some p
  return none

private meta def getFitsK (env : SynthEnv) (n : Expr) : MetaM Expr := do
  if let some p := (← env.fitsCache.get).get? n then return p
  if let some k ← natExprLit? n then
    if k ≤ 67208864 then
      let p ← mkAppM ``sig_fits_lit #[env.h, ← mkBle k 67208864]
      env.fitsCache.modify (·.insert n p); return p
  if let some hle ← getLeNk env n then
    let p ← mkAppM ``sig_fits_le_Nk #[env.h, hle]
    env.fitsCache.modify (·.insert n p); return p
  throwError "usok_arm: cannot prove Fits w for{indentExpr n}"

private meta def coerceOut (env : SynthEnv) (bi : BaseInfo) (ob : OutB) (pf : Expr)
    (cB' cN' : Nat) : MetaM Expr := do
  match ob with
  | .off cB cN =>
      if cB == cB' && cN == cN' then return pf
      mkAppM ``ueok_mono_out #[env.hm, ← mkAddLeAdd bi.baseB cB cB', ← mkAddLeAdd bi.baseN cN cN', pf]
  | .lit cB k =>
      let hkNk ← mkAppM ``sig_lit_le_Nk #[env.h, ← mkBle k 65536]
      let hN ← mkAppM ``Nat.le_trans #[hkNk, ← bi.mkNkLe cN']
      mkAppM ``ueok_mono_out #[env.hm, ← mkAddLeAdd bi.baseB cB cB', hN, pf]
  | .nm => throwError "usok_arm: cannot coerce Nm bound to ({cB'}, {cN'})"

private meta def coerceToOff (env : SynthEnv) (bi : BaseInfo) (cB0 cN0 : Nat) (ob : OutB) (pf : Expr) :
    MetaM (Nat × Nat × Expr) := do
  match ob with
  | .off cB cN => return (cB, cN, pf)
  | .lit cB k =>
      let cB' := max cB cB0; let cN' := max cN0 cB'
      return (cB', cN', ← coerceOut env bi (.lit cB k) pf cB' cN')
  | .nm => throwError "usok_arm: unexpected Nm bound in value position"

private meta partial def synthExpr (env : SynthEnv) (bi : BaseInfo) (cB cN : Nat) (e0 : Expr) :
    MetaM (OutB × Expr) := do
  let e ← unfoldToHead exprStopNames (fun _ => false) ``Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr e0
  let fn := e.getAppFn.constName?.getD .anonymous
  let as := e.getAppArgs
  let curB ← mkAddNat bi.baseB cB; let curN ← mkAddNat bi.baseN cN
  match fn with
  | ``Computational.Proofs.SignalPqxdh.AtomicLift.exprRename =>
      let (ob, pf) ← synthExpr env bi cB cN as.back!
      return (ob, ← mkAppM ``ueok_rename #[as[as.size - 2]!, pf])
  | ``ReductionDsl.Expr.var =>
      return (.off cB cN, ← mkAppM ``ueok_var_at #[env.w, env.enc, env.cap, as[2]!, as[3]!, curB, curN, as[4]!])
  | ``ReductionDsl.Expr.unit =>
      return (.off cB cN, ← mkAppM ``ueok_unit_at #[env.w, env.enc, env.cap, as[2]!, curB, curN])
  | ``ReductionDsl.Expr.bool =>
      return (.off cB cN, ← mkAppM ``ueok_bool_at #[env.w, env.enc, env.cap, as[2]!, curB, curN, as[3]!])
  | ``ReductionDsl.Expr.none =>
      return (.off cB cN, ← mkAppM ``ueok_none_at #[env.w, env.enc, env.cap, as[2]!, as[3]!, curB, curN])
  | ``ReductionDsl.Expr.nil =>
      return (.off cB cN, ← mkAppM ``ueok_nil_at #[env.w, env.enc, env.cap, as[2]!, as[3]!, curB, curN])
  | ``ReductionDsl.Expr.nat =>
      let n := as[3]!
      if let some k ← natExprLit? n then
        if k ≤ 65536 then
          let hf ← mkAppM ``sig_fits_lit #[env.h, ← mkBle k 67208864]
          return (.lit cB k, ← mkAppM ``ueok_nat_self_at #[env.w, env.enc, env.cap, as[2]!, curB, curN, n, hf])
      let some hk ← getLeNk env n | throwError "usok_arm: cannot bound Expr.nat{indentExpr n}"
      let hf ← mkAppM ``sig_fits_le_Nk #[env.h, hk]
      let hle ← mkAppM ``Nat.le_trans #[hk, ← bi.mkNkLe cN]
      return (.off cB cN, ← mkAppM ``ueok_nat_at #[env.w, env.enc, env.cap, as[2]!, curB, curN, n, hf, hle])
  | ``ReductionDsl.Expr.add =>
      let (oba, pfa) ← synthExpr env bi cB cN as[3]!
      let (obb, pfb) ← synthExpr env bi cB cN as[4]!
      match oba, obb with
      | .lit _ k1, .lit _ k2 =>
          let k := k1 + k2
          let hf ← mkAppM ``sig_fits_lit #[env.h, ← mkBle k 67208864]
          return (.lit cB k, ← mkAppM ``ueok_add_at #[pfa, pfb, hf, mkApp (mkConst ``Nat.le_refl) (mkNatLit k)])
      | .off _ cNa, .lit _ k =>
          let cN' := cNa + k
          let hle := mkApp5 (mkConst ``add_lit_le_add) bi.baseN (mkNatLit cNa) (mkNatLit k) (mkNatLit cN') rflBoolTrue
          let hf ← mkAppM ``sig_fits_le_Nm #[env.h, ← mkAppM ``Nat.le_trans #[hle, ← bi.mkLeNm cN']]
          return (.off cB cN', ← mkAppM ``ueok_add_at #[pfa, pfb, hf, hle])
      | .lit _ k, .off _ cNb =>
          let cN' := k + cNb
          let hle := mkApp5 (mkConst ``lit_add_le_add) (mkNatLit k) bi.baseN (mkNatLit cNb) (mkNatLit cN') rflBoolTrue
          let hf ← mkAppM ``sig_fits_le_Nm #[env.h, ← mkAppM ``Nat.le_trans #[hle, ← bi.mkLeNm cN']]
          return (.off cB cN', ← mkAppM ``ueok_add_at #[pfa, pfb, hf, hle])
      | _, _ => throwError "usok_arm: unsupported non-literal Expr.add{indentExpr e}"
  | ``ReductionDsl.Expr.sub =>
      let (oba, pfa) ← synthExpr env bi cB cN as[3]!
      let (_, pfb) ← synthExpr env bi cB cN as[4]!
      let ob' := match oba with | .off _ cNa => .off cB cNa | .lit _ k => .lit cB k | .nm => .nm
      return (ob', ← mkAppM ``ueok_sub_at #[pfa, pfb])
  | ``ReductionDsl.Expr.lt | ``ReductionDsl.Expr.eqN | ``ReductionDsl.Expr.and =>
      let (_, pfa) ← synthExpr env bi cB cN as[3]!; let (_, pfb) ← synthExpr env bi cB cN as[4]!
      let rule := match fn with | ``ReductionDsl.Expr.lt => ``ueok_lt_at | ``ReductionDsl.Expr.eqN => ``ueok_eqN_at | _ => ``ueok_and_at
      return (.off cB cN, ← mkAppM rule #[pfa, pfb])
  | ``ReductionDsl.Expr.not =>
      let (_, pfa) ← synthExpr env bi cB cN as[3]!
      return (.off cB cN, ← mkAppM ``ueok_not_at #[pfa])
  | ``ReductionDsl.Expr.fst | ``ReductionDsl.Expr.snd | ``ReductionDsl.Expr.some | ``ReductionDsl.Expr.tconst =>
      let (ob, pfa) ← synthExpr env bi cB cN as.back!
      let (cB1, cN1, pfa) ← coerceToOff env bi cB cN ob pfa
      let rule := match fn with | ``ReductionDsl.Expr.fst => ``ueok_fst | ``ReductionDsl.Expr.snd => ``ueok_snd | ``ReductionDsl.Expr.some => ``ueok_some | _ => ``ueok_tconst
      return (.off cB1 cN1, ← mkAppM rule #[pfa])
  | ``ReductionDsl.Expr.inl | ``ReductionDsl.Expr.inr =>
      let (ob, pfa) ← synthExpr env bi cB cN as.back!
      let (cB1, cN1, pfa) ← coerceToOff env bi cB cN ob pfa
      let (rule, tyArg) := if fn == ``ReductionDsl.Expr.inl then (``ueok_inl_at, as[4]!) else (``ueok_inr_at, as[3]!)
      return (.off cB1 cN1, ← mkAppM rule #[tyArg, pfa])
  | ``ReductionDsl.Expr.pair =>
      let (oba, pfa) ← synthExpr env bi cB cN as[5]!; let (obb, pfb) ← synthExpr env bi cB cN as[6]!
      let (cBa, cNa, pfa) ← coerceToOff env bi cB cN oba pfa; let (cBb, cNb, pfb) ← coerceToOff env bi cB cN obb pfb
      let cB' := max cBa cBb; let cN' := max cNa cNb
      return (.off cB' cN', ← mkAppM ``ueok_pair #[← coerceOut env bi (.off cBa cNa) pfa cB' cN', ← coerceOut env bi (.off cBb cNb) pfb cB' cN'])
  | ``ReductionDsl.Expr.ite =>
      let (_, pfc) ← synthExpr env bi cB cN as[4]!; let (oba, pfa) ← synthExpr env bi cB cN as[5]!; let (obb, pfb) ← synthExpr env bi cB cN as[6]!
      let (cBa, cNa, pfa) ← coerceToOff env bi cB cN oba pfa; let (cBb, cNb, pfb) ← coerceToOff env bi cB cN obb pfb
      let cB' := max cBa cBb; let cN' := max cNa cNb
      return (.off cB' cN', ← mkAppM ``ueok_ite #[pfc, ← coerceOut env bi (.off cBa cNa) pfa cB' cN', ← coerceOut env bi (.off cBb cNb) pfb cB' cN'])
  | ``ReductionDsl.Expr.caseOpt =>
      let (obe, pfe) ← synthExpr env bi cB cN as[5]!; let (cB1, cN1, pfe) ← coerceToOff env bi cB cN obe pfe
      let (obn, pfn) ← synthExpr env bi cB cN as[6]!; let (obs, pfs) ← synthExpr env bi cB1 cN1 as[7]!
      let (cBn, cNn, pfn) ← coerceToOff env bi cB cN obn pfn; let (cBs, cNs, pfs) ← coerceToOff env bi cB1 cN1 obs pfs
      let cB' := max cBn cBs; let cN' := max cNn cNs
      let pfn ← coerceOut env bi (.off cBn cNn) pfn cB' cN'; let pfs ← coerceOut env bi (.off cBs cNs) pfs cB' cN'
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``ueok_caseOpt_same #[pfe, pfn, pfs]
        else mkAppM ``ueok_caseOpt #[env.hm, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, pfe, pfn, pfs]
      return (.off cB' cN', pf)
  | ``ReductionDsl.Expr.caseSum =>
      let (obe, pfe) ← synthExpr env bi cB cN as[6]!; let (cB1, cN1, pfe) ← coerceToOff env bi cB cN obe pfe
      let (obl, pfl) ← synthExpr env bi cB1 cN1 as[7]!; let (obr, pfr) ← synthExpr env bi cB1 cN1 as[8]!
      let (cBl, cNl, pfl) ← coerceToOff env bi cB1 cN1 obl pfl; let (cBr, cNr, pfr) ← coerceToOff env bi cB1 cN1 obr pfr
      let cB' := max cBl cBr; let cN' := max cNl cNr
      let pfl ← coerceOut env bi (.off cBl cNl) pfl cB' cN'; let pfr ← coerceOut env bi (.off cBr cNr) pfr cB' cN'
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``ueok_caseSum_same #[pfe, pfl, pfr]
        else mkAppM ``ueok_caseSum #[env.hm, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, pfe, pfl, pfr]
      return (.off cB' cN', pf)
  | ``ReductionDsl.Expr.letE =>
      let (obe, pfe) ← synthExpr env bi cB cN as[5]!; let (cB1, cN1, pfe) ← coerceToOff env bi cB cN obe pfe
      let (obb, pfb) ← synthExpr env bi cB1 cN1 as[6]!; let (cB2, cN2, pfb) ← coerceToOff env bi cB1 cN1 obb pfb
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``ueok_letE_same #[pfe, pfb]
        else mkAppM ``ueok_letE #[env.hm, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, pfe, pfb]
      return (.off cB2 cN2, pf)
  | ``ReductionDsl.Expr.cons =>
      let (obx, pfx) ← synthExpr env bi cB cN as[4]!; let (obl, pfl) ← synthExpr env bi cB cN as[5]!
      let (cBx, cNx, pfx) ← coerceToOff env bi cB cN obx pfx; let (cBl, cNl, pfl) ← coerceToOff env bi cB cN obl pfl
      let cB' := max cBx cBl; let cN' := max (max cNx (cNl + 1)) cB'
      let pfx ← coerceOut env bi (.off cBx cNx) pfx cB' cN'; let pfl ← coerceOut env bi (.off cBl cNl) pfl cB' cNl
      let hle := mkApp5 (mkConst ``add_lit_le_add) bi.baseN (mkNatLit cNl) (mkNatLit 1) (mkNatLit cN') rflBoolTrue
      let hf ← mkAppM ``sig_fits_le_Nm #[env.h, ← mkAppM ``Nat.le_trans #[hle, ← bi.mkLeNm cN']]
      return (.off cB' cN', ← mkAppM ``ueok_cons #[pfx, pfl, hf, hle, env.hm, ← mkAddLeAdd bi.baseN cNl cN'])
  | ``ReductionDsl.Expr.len =>
      let (obl, pfl) ← synthExpr env bi cB cN as.back!; let (_, cNl, pfl) ← coerceToOff env bi cB cN obl pfl
      return (.off cB cNl, ← mkAppM ``ueok_len_at #[pfl])
  | ``ReductionDsl.Expr.findB | ``ReductionDsl.Expr.anyB =>
      let K := as[4]!; let hK ← getFitsK env K
      let (obl, pfl) ← synthExpr env bi cB cN as[5]!; let (cB1, cN1, pfl) ← coerceToOff env bi cB cN obl pfl
      let (_, pfp) ← synthExpr env bi cB1 cN1 as[6]!
      let isFind := fn == ``ReductionDsl.Expr.findB
      let pf ← if cB1 == cB && cN1 == cN then mkAppM (if isFind then ``ueok_findB_same else ``ueok_anyB_same_at) #[K, hK, pfl, pfp]
        else mkAppM (if isFind then ``ueok_findB else ``ueok_anyB_at) #[env.hm, K, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, hK, pfl, pfp]
      return (if isFind then .off cB1 cN1 else .off cB cN, pf)
  | ``ReductionDsl.Expr.mapB =>
      let K := as[5]!; let hK ← getFitsK env K
      let (obl, pfl) ← synthExpr env bi cB cN as[6]!; let (cB1, cN1, pfl) ← coerceToOff env bi cB cN obl pfl
      let (obf, pff) ← synthExpr env bi cB1 cN1 as[7]!; let (cBf, cNf, pff) ← coerceToOff env bi cB1 cN1 obf pff
      let cN' := max cNf cN1; let pff ← coerceOut env bi (.off cBf cNf) pff cBf cN'; let hlen ← mkAddLeAdd bi.baseN cN1 cN'
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``ueok_mapB_same #[K, hK, pfl, pff, hlen]
        else mkAppM ``ueok_mapB #[env.hm, K, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, hK, pfl, pff, hlen]
      return (.off cBf cN', pf)
  | ``ReductionDsl.Expr.tget =>
      let (obm, pfm) ← synthExpr env bi cB cN as[4]!
      let (cBm, cNm, pfm) ← coerceToOff env bi cB cN obm pfm
      let (_, pfi) ← synthExpr env bi cB cN as[5]!
      return (.off cBm cNm, ← mkAppM ``ueok_tget #[pfm, pfi])
  | ``ReductionDsl.Expr.tset =>
      let (obm, pfm) ← synthExpr env bi cB cN as[4]!
      let (_, pfi) ← synthExpr env bi cB cN as[5]!
      let (oba, pfa) ← synthExpr env bi cB cN as[6]!
      let (cBm, cNm, pfm) ← coerceToOff env bi cB cN obm pfm
      let (cBa, cNa, pfa) ← coerceToOff env bi cB cN oba pfa
      let cB' := max cBm cBa; let cN' := max cNm cNa
      return (.off cB' cN', ← mkAppM ``ueok_tset #[← coerceOut env bi (.off cBm cNm) pfm cB' cN', pfi,
        ← coerceOut env bi (.off cBa cNa) pfa cB' cN'])
  | ``ReductionDsl.Expr.op =>
      let o := as[3]!; let a := as[4]!
      let (oba, pfa) ← synthExpr env bi cB cN a
      let (cBa, cNa, pfa) ← coerceToOff env bi cB cN oba pfa
      let oWhnf ← whnf o
      if oWhnf.isAppOfArity ``ReductionDsl.AtomicPureOp.pbytesLen 1 then
        let wd := oWhnf.appArg!
        let wdVal ← evalNatConst (← mkAppM ``PNat.val #[wd])
        return (.nm, ← mkAppM ``ueok_pqOp_pbytesLen #[env.h, env.hH, wd, ← mkBle wdVal 2048, rflBoolTrue, pfa, ← bi.mkLeBm cBa])
      if oWhnf.isAppOfArity ``ReductionDsl.AtomicPureOp.bytesLen 1 then
        let wd := oWhnf.appArg!
        let wdVal ← evalNatConst (← mkAppM ``PNat.val #[wd])
        return (.nm, ← mkAppM ``ueok_pqOp_bytesLen #[env.h, env.hH, wd, ← mkBle wdVal 2048, rflBoolTrue, pfa, ← bi.mkLeBm cBa])
      if oWhnf.isAppOfArity ``ReductionDsl.AtomicPureOp.finVal 1 then
        let n := oWhnf.appArg!
        let some hn ← getLeNk env n | throwError "usok_arm: cannot bound finVal{indentExpr n}"
        return (.off cB cN, ← mkAppM ``ueok_pqOp_finVal #[env.h, env.hH, n, hn, pfa, ← bi.mkLeBm cBa, ← bi.mkNkLe cN])
      let cost ← evalNatConst (← mkAppM ``ReductionDsl.Ops.cost #[mkConst ``ReductionDsl.pqAtomicOps, o])
      let genLhs ← mkAppM ``opGenOk #[o]
      if ← evalBoolConst genLhs then
        let cB' := cBa + cost; let cN' := max cNa cB'
        let hBa := mkApp5 (mkConst ``add_lit_le_add) bi.baseB (mkNatLit cBa) (mkNatLit cost) (mkNatLit cB') rflBoolTrue
        return (.off cB' cN', ← mkAppM ``ueok_pqOp_gen #[env.h, env.hH, o, ← getBoolTrue env genLhs, pfa, hBa,
          ← bi.mkLeBm cB', ← bi.mkBLeN cB' cN', ← bi.mkLeNm cN'])
      else
        let cB' := cBa + 11 + cost; let cN' := max cNa cB'
        let hBa := mkApp6 (mkConst ``add_lit_le_add2) bi.baseB (mkNatLit cBa) (mkNatLit 11) (mkNatLit cost) (mkNatLit cB') rflBoolTrue
        let natLhs ← mkAppM ``Computational.Proofs.WordRAM.Compile.NatRangeCutSplit.opNatDomOk #[o]
        return (.off cB' cN', ← mkAppM ``ueok_pqOp_natDom #[env.h, env.hH, o, ← getBoolTrue env natLhs, pfa,
          ← bi.mkBkLe cBa, ← bi.mkLeNk67 cNa, hBa, ← bi.mkLeBm cB', ← bi.mkBLeN cB' cN', ← bi.mkLeNm cN'])
  | _ => throwError "usok_arm: unsupported Expr head `{fn}`:{indentExpr e}"

private meta partial def synthComp (env : SynthEnv) (bi : BaseInfo) (cB cN : Nat) (c0 : Expr) :
    MetaM (Nat × Nat × Expr) := do
  let c ← unfoldToHead compStopNames isMapQueryApp ``Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr c0
  let as := c.getAppArgs
  let align2 (r1 r2 : Nat × Nat × Expr) : MetaM (Nat × Nat × Expr × Expr) := do
    let (b1, n1, p1) := r1; let (b2, n2, p2) := r2
    let b' := max b1 b2; let n' := max n1 n2
    let p1' ← if b1 == b' && n1 == n' then pure p1 else mkAppM ``usok_mono_out #[env.hm, ← mkAddLeAdd bi.baseB b1 b', ← mkAddLeAdd bi.baseN n1 n', p1]
    let p2' ← if b2 == b' && n2 == n' then pure p2 else mkAppM ``usok_mono_out #[env.hm, ← mkAddLeAdd bi.baseB b2 b', ← mkAddLeAdd bi.baseN n2 n', p2]
    return (b', n', p1', p2')
  if isMapQueryApp c then
    let g := as[as.size - 2]!
    let (_, pfe) ← synthExpr env bi cB cN as.back!
    let cB' := cB + 32; let cN' := max cN cB'
    let hB := mkApp5 (mkConst ``add_lit_le_add) bi.baseB (mkNatLit cB) (mkNatLit 32) (mkNatLit cB') rflBoolTrue
    return (cB', cN', ← mkAppM ``usok_mapQuery #[env.A, env.h, env.hH, env.hA,
      ← mkAddNat bi.baseB cB', ← mkAddNat bi.baseN cN', g, mkConst ``True.intro, pfe,
      ← bi.mkBkLe cB, hB, ← bi.mkLeBm cB', ← bi.mkBLeN cB' cN', ← bi.mkLeNm cN',
      ← bi.mkBLeN cB cN, ← mkAddLeAdd bi.baseN cN cN'])
  let fn := c.getAppFn.constName?.getD .anonymous
  match fn with
  | ``Computational.Proofs.SignalPqxdh.AtomicLift.compRename =>
      let (cB1, cN1, pf) ← synthComp env bi cB cN as.back!
      return (cB1, cN1, ← mkAppM ``usok_rename #[as[as.size - 2]!, pf])
  | ``Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast =>
      let Γ := as[as.size - 2]!; let s := as.back!
      let cB' := cB + 96; let cN' := max cN cB'
      let hB := mkApp5 (mkConst ``add_lit_le_add) bi.baseB (mkNatLit cB) (mkNatLit 96) (mkNatLit cB') rflBoolTrue
      return (cB', cN', ← mkAppM ``usok_mapSampCast #[env.A, env.h, env.hH, env.hS, Γ,
        ← mkAddNat bi.baseB cB, ← mkAddNat bi.baseN cN, ← mkAddNat bi.baseB cB', ← mkAddNat bi.baseN cN',
        s, mkConst ``True.intro, ← bi.mkBkLe cB, hB, ← bi.mkLeBm cB', ← bi.mkBLeN cB' cN',
        ← bi.mkLeNm cN', ← bi.mkBLeN cB cN, ← mkAddLeAdd bi.baseN cN cN'])
  | ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.runAt1 =>
      let (oba, pfa) ← synthExpr env bi cB cN as[6]!
      let (cB1, cN1, pfa) ← coerceToOff env bi cB cN oba pfa
      let hcap ← mkCapsAt env bi as[4]! cB1 cN1
      let (cB2, cN2, pfc) ← synthComp env bi cB1 cN1 as[7]!
      return (cB2, cN2, ← mkAppM ``usok_runAt1 #[env.hm, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, pfa, hcap, pfc])
  | ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.runAt2 =>
      let (oba, pfa) ← synthExpr env bi cB cN as[7]!; let (obb, pfb) ← synthExpr env bi cB cN as[8]!
      let (cBa, cNa, pfa) ← coerceToOff env bi cB cN oba pfa; let (cBb, cNb, pfb) ← coerceToOff env bi cB cN obb pfb
      if cBa == cB && cNa == cN && cBb == cB && cNb == cN then
        let (cB2, cN2, pfc) ← synthComp env bi cB cN as[9]!
        return (cB2, cN2, ← mkAppM ``usok_runAt2_same #[pfa, pfb, ← mkCapsAt env bi as[4]! cB cN, ← mkCapsAt env bi as[5]! cB cN, pfc])
      else synthComp env bi cB cN ((← unfoldDefinition? c).getD c)
  | ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.runAt3 =>
      let (oba, pfa) ← synthExpr env bi cB cN as[8]!; let (obb, pfb) ← synthExpr env bi cB cN as[9]!; let (obc, pfc) ← synthExpr env bi cB cN as[10]!
      let (cBa, cNa, pfa) ← coerceToOff env bi cB cN oba pfa; let (cBb, cNb, pfb) ← coerceToOff env bi cB cN obb pfb; let (cBc, cNc, pfc) ← coerceToOff env bi cB cN obc pfc
      if cBa == cB && cNa == cN && cBb == cB && cNb == cN && cBc == cB && cNc == cN then
        let (cB2, cN2, pfm) ← synthComp env bi cB cN as[11]!
        return (cB2, cN2, ← mkAppM ``usok_runAt3_same #[pfa, pfb, pfc, ← mkCapsAt env bi as[4]! cB cN, ← mkCapsAt env bi as[5]! cB cN, ← mkCapsAt env bi as[6]! cB cN, pfm])
      else synthComp env bi cB cN ((← unfoldDefinition? c).getD c)
  | ``ReductionDsl.Comp.ret =>
      let (obe, pfe) ← synthExpr env bi cB cN as.back!
      let (cB1, cN1, pfe) ← coerceToOff env bi cB cN obe pfe
      return (cB1, cN1, ← mkAppM ``usok_ret_at #[env.A, pfe])
  | ``ReductionDsl.Comp.bind =>
      let (cB1, cN1, pfc) ← synthComp env bi cB cN as[8]!
      let hcap ← mkCapsAt env bi as[6]! cB1 cN1
      let (cB2, cN2, pfk) ← synthComp env bi cB1 cN1 as[9]!
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``usok_bind_same #[pfc, hcap, pfk]
        else mkAppM ``usok_bind #[env.hm, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, pfc, hcap, pfk]
      return (cB2, cN2, pf)
  | ``ReductionDsl.Comp.ite =>
      let (_, pfb) ← synthExpr env bi cB cN as[7]!
      let r1 ← synthComp env bi cB cN as[8]!; let r2 ← synthComp env bi cB cN as[9]!
      let (cB', cN', p1, p2) ← align2 r1 r2
      return (cB', cN', ← mkAppM ``usok_ite #[pfb, p1, p2])
  | ``ReductionDsl.Comp.caseOpt =>
      let (obe, pfe) ← synthExpr env bi cB cN as[8]!; let (cB1, cN1, pfe) ← coerceToOff env bi cB cN obe pfe
      let (cB', cN', p1, p2) ← align2 (← synthComp env bi cB cN as[9]!) (← synthComp env bi cB1 cN1 as[10]!)
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``usok_caseOpt_same #[pfe, p1, p2]
        else mkAppM ``usok_caseOpt #[env.hm, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, pfe, p1, p2]
      return (cB', cN', pf)
  | ``ReductionDsl.Comp.caseSum =>
      let (obe, pfe) ← synthExpr env bi cB cN as[9]!; let (cB1, cN1, pfe) ← coerceToOff env bi cB cN obe pfe
      let (cB', cN', p1, p2) ← align2 (← synthComp env bi cB1 cN1 as[10]!) (← synthComp env bi cB1 cN1 as[11]!)
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``usok_caseSum_same #[pfe, p1, p2]
        else mkAppM ``usok_caseSum #[env.hm, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, pfe, p1, p2]
      return (cB', cN', pf)
  | ``ReductionDsl.Comp.findM =>
      let K := as[7]!; let hK ← getFitsK env K
      let (obl, pfl) ← synthExpr env bi cB cN as[8]!; let (cB1, cN1, pfl) ← coerceToOff env bi cB cN obl pfl
      let (_, _, pfp) ← synthComp env bi cB1 cN1 as[9]!
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``usok_findM_same #[K, hK, pfl, pfp]
        else mkAppM ``usok_findM #[env.hm, K, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, hK, pfl, pfp]
      return (cB1, cN1, pf)
  | ``ReductionDsl.Comp.anyM =>
      let K := as[7]!; let hK ← getFitsK env K
      let (obl, pfl) ← synthExpr env bi cB cN as[8]!; let (cB1, cN1, pfl) ← coerceToOff env bi cB cN obl pfl
      let (_, _, pfp) ← synthComp env bi cB1 cN1 as[9]!
      let pf ← if cB1 == cB && cN1 == cN then mkAppM ``usok_anyM_same_at #[K, hK, pfl, pfp]
        else mkAppM ``usok_anyM_at #[env.hm, K, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, hK, pfl, pfp]
      return (cB, cN, pf)
  | ``ReductionDsl.Comp.mapM =>
      let K := as[8]!; let hK ← getFitsK env K
      let (obl, pfl) ← synthExpr env bi cB cN as[9]!
      let (cB1, cN1, pfl) ← coerceToOff env bi cB cN obl pfl
      let (cBf, cNf, pff) ← synthComp env bi cB1 cN1 as[10]!
      let cN' := max cNf cN1
      let pff ← if cNf == cN' then pure pff else mkAppM ``usok_mono_out #[env.hm, mkApp (mkConst ``Nat.le_refl) (← mkAddNat bi.baseB cBf), ← mkAddLeAdd bi.baseN cNf cN', pff]
      return (cBf, cN', ← mkAppM ``usok_mapM #[env.hm, K, ← mkAddLeAdd bi.baseB cB cB1, ← mkAddLeAdd bi.baseN cN cN1, hK, pfl, pff, ← mkAddLeAdd bi.baseN cN1 cN'])
  | ``ReductionDsl.Comp.sample =>
      let s := as[as.size - 2]!
      let (obe, pfe) ← synthExpr env bi cB cN as.back!
      let (cBe, cNe, pfe) ← coerceToOff env bi cB cN obe pfe
      if cBe != cB || cNe != cN then throwError "usok_arm: non-unit sample arg grew offsets"
      let sW ← whnf s
      if sW.isAppOf ``ReductionDsl.UniformSamplerTag.bool then
        return (cB, cN, ← mkAppM ``usok_pqSample_bool #[env.A, env.h, env.hS, pfe])
      else
        return (cB, cN, ← mkAppM ``usok_pqSample_bv256 #[env.A, env.h, env.hS, pfe,
          ← bi.mkBkLe cB, ← bi.mkLeBm cB, ← bi.mkBLeN cB cN, ← bi.mkLeNm cN])
  | ``ReductionDsl.Comp.query =>
      let g := as[as.size - 2]!
      let (_, pfe) ← synthExpr env bi cB cN as.back!
      let qLhs ← mkAppM ``pqQryOk #[g]
      return (cB, cN, ← mkAppM ``usok_pqQuery #[env.A, env.h, env.hA, g, ← getBoolTrue env qLhs, pfe,
        ← bi.mkBkLe cB, ← bi.mkLeBm cB, ← bi.mkBLeN cB cN, ← bi.mkLeNm cN])
  | ``ReductionDsl.Comp.iter | ``ReductionDsl.Comp.foldM =>
      let isIter := fn == ``ReductionDsl.Comp.iter
      let nE := if isIter then as[7]! else as[8]!
      let hn ← getFitsK env nE
      let (M, hM) ← if let some m ← natExprLit? nE then pure (m, mkApp (mkConst ``Nat.le_refl) (mkNatLit m))
        else if ← withReducible (isDefEq env.avl512.1 nE) then pure (512, env.avl512.2)
        else throwError "usok_arm: cannot bound loop count{indentExpr nE}"
      let (cB0, cN0, pfInit, pfL?) ← if isIter then
          let (obe, pfe) ← synthExpr env bi cB cN as[8]!
          let (b0, n0, pfe) ← coerceToOff env bi cB cN obe pfe
          pure (b0, n0, pfe, none)
        else
          let (obl, pfl) ← synthExpr env bi cB cN as[9]!
          let (obz, pfz) ← synthExpr env bi cB cN as[10]!
          let (bl, nl, pfl) ← coerceToOff env bi cB cN obl pfl
          let (bz, nz, pfz) ← coerceToOff env bi cB cN obz pfz
          let b0 := max bl bz; let n0 := max nl nz
          pure (b0, n0, ← coerceOut env bi (.off bz nz) pfz b0 n0, some (← coerceOut env bi (.off bl nl) pfl b0 n0))
      let d := if M == 0 then 0 else min 16384 ((bi.slack - cN0) / M)
      let B0 ← mkAddNat bi.baseB cB0; let N0 ← mkAddNat bi.baseN cN0
      let limB ← bi.mkLeBm bi.slack; let limN ← bi.mkLeNm bi.slack; let lim67 ← bi.mkLeNk67 bi.slack
      let hBody ← withLocalDeclD `uOff (mkConst ``Nat) fun o => do
        let hoTy ← mkAppM ``LE.le #[← mkAddNat o d, mkNatLit (M * d)]
        withLocalDeclD `huOff hoTy fun ho => do
          let baseBL ← mkAppM ``HAdd.hAdd #[B0, o]; let baseNL ← mkAppM ``HAdd.hAdd #[N0, o]
          let biLoop : BaseInfo := {
            baseB := baseBL, baseN := baseNL, slack := d
            mkLeBm := fun k => do
              if k > d then throwError "usok_arm: loop body B growth {k} > {d}"
              mkAppOptM ``loop_add_le #[some bi.baseB, some env.Bm, some o, some (mkNatLit d), some (mkNatLit M), some (mkNatLit cB0), some (mkNatLit bi.slack), some (mkNatLit k), some limB, some ho, some rflBoolTrue, some rflBoolTrue]
            mkLeNm := fun k => do
              if k > d then throwError "usok_arm: loop body N growth {k} > {d}"
              mkAppOptM ``loop_add_le #[some bi.baseN, some env.Nm, some o, some (mkNatLit d), some (mkNatLit M), some (mkNatLit cN0), some (mkNatLit bi.slack), some (mkNatLit k), some limN, some ho, some rflBoolTrue, some rflBoolTrue]
            mkBkLe := fun k => do mkAppOptM ``loop_base_le #[some env.Bk, some bi.baseB, some (mkNatLit cB0), some o, some (mkNatLit k), some (← bi.mkBkLe 0)]
            mkNkLe := fun k => do mkAppOptM ``loop_base_le #[some env.Nk, some bi.baseN, some (mkNatLit cN0), some o, some (mkNatLit k), some (← bi.mkNkLe 0)]
            mkLeNk67 := fun k => do
              if k > d then throwError "usok_arm: loop body N67 growth {k} > {d}"
              mkAppOptM ``loop_add_le #[some bi.baseN, some (← mkAddNat env.Nk 67108864), some o, some (mkNatLit d), some (mkNatLit M), some (mkNatLit cN0), some (mkNatLit bi.slack), some (mkNatLit k), some lim67, some ho, some rflBoolTrue, some rflBoolTrue]
            mkBLeN := fun kB kN => do
              let hoLe ← mkAppM ``Nat.add_le_add_right #[← bi.mkBLeN cB0 cN0, o]
              mkAppOptM ``add_le_of_le_ble #[none, none, some (mkNatLit kB), some (mkNatLit kN), some hoLe, some rflBoolTrue] }
          let (dBa, dNa, pfb) ← synthComp env biLoop 0 0 as.back!
          let pfb' ← mkAppM ``usok_mono_out #[env.hm, ← mkAddLeAdd baseBL dBa d, ← mkAddLeAdd baseNL dNa d, pfb]
          mkLambdaFVars #[o, ho] pfb'
      let cBend := cB0 + M * d; let cNend := cN0 + M * d
      let hEndB := mkApp6 (mkConst ``loop_end_le) bi.baseB (mkNatLit cB0) (mkNatLit M) (mkNatLit d) (mkNatLit cBend) rflBoolTrue
      let hEndN := mkApp6 (mkConst ``loop_end_le) bi.baseN (mkNatLit cN0) (mkNatLit M) (mkNatLit d) (mkNatLit cNend) rflBoolTrue
      let tyAcc := if isIter then as[6]! else as[7]!
      let hcap ← mkAppM ``sig_caps_unif #[env.h, ← mkAppM ``Nat.le_trans #[hEndB, ← bi.mkLeBm cBend], ← mkAppM ``Nat.le_trans #[hEndN, ← bi.mkLeNm cNend], tyAcc, ← getMaxW env tyAcc]
      let pfStep ← if isIter then
          mkAppM ``usok_iter_step #[env.hm, mkNatLit M, mkNatLit d, hn, hM, pfInit, ← mkAddLeAdd bi.baseB cB cB0, ← mkAddLeAdd bi.baseN cN cN0, hBody, hcap]
        else
          mkAppM ``usok_foldM_step #[env.hm, mkNatLit M, mkNatLit d, hn, hM, pfL?.get!, pfInit, ← mkAddLeAdd bi.baseB cB cB0, ← mkAddLeAdd bi.baseN cN cN0, hBody, hcap]
      return (cBend, cNend, ← mkAppM ``usok_mono_out #[env.hm, hEndB, hEndN, pfStep])
  | _ => throwError "usok_arm: unsupported Comp head `{fn}`:{indentExpr c}"

/-- Close a `SOK` (or `USOK`) arm goal directly via `USOK`/`UEOK` with zero `simp` and zero `omega`. -/
elab "usok_arm" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut hF? : Option Expr := none; let mut hHF? : Option Expr := none
    let mut hSF? : Option Expr := none; let mut hAF? : Option Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``SigArmHyp then hF? := some d.toExpr
      else if ty.isAppOf ``NatRange.OpHooks.Sound then hHF? := some d.toExpr
      else if ty.isAppOf ``NatRange.IfHooks.SmpSound then hSF? := some d.toExpr
      else if ty.isAppOf ``NatRange.IfHooks.AnsSound then hAF? := some d.toExpr
    let some hF := hF? | throwError "usok_arm: SigArmHyp not found"
    let some hHF := hHF? | throwError "usok_arm: OpHooks.Sound not found"
    let some hSF := hSF? | throwError "usok_arm: SmpSound not found"
    let some hAF := hAF? | throwError "usok_arm: AnsSound not found"
    let hTy := (← inferType hF).getAppArgs
    let w := hTy[0]!; let cap := hTy[1]!; let Bk := hTy[7]!; let Nk := hTy[8]!; let Bm := hTy[10]!; let Nm := hTy[11]!
    let gTy ← instantiateMVars (← g.getType)
    let (g, enc, A, comp) ← if gTy.isAppOf ``SOK then
        let gs := gTy.getAppArgs; let enc := gs[6]!; let A := gs[7]!; let comp := gs[11]!
        let m ← mkFreshExprMVar (← mkAppM ``USOK #[w, enc, A, cap, Bk, Nk, comp, ← mkAppM ``HAdd.hAdd #[Bk, hTy[9]!], ← mkAppM ``HAdd.hAdd #[Nk, hTy[9]!]])
        g.assign (← mkAppM ``sok_of_usok2 #[← mkProjection hF `hm, ← mkProjection hF `hBp, ← mkProjection hF `hNp, m])
        pure (m.mvarId!, enc, A, comp)
      else if gTy.isAppOf ``USOK then let gs := gTy.getAppArgs; pure (g, gs[6]!, gs[7]!, gs[13]!)
      else throwError "usok_arm: expected SOK or USOK goal"
    let hm ← mkProjection hF `hm; let mut leNkList : Array (Expr × Expr) := #[]
    for fld in #[`hNid, `hNrecv, `hNopk, `hNnoopk, `hNso, `hNsno, `hkTotal, `hkOn, `hkOff, `hkFg, `hkAvl, `hAvlH, `hBkNk, `hNp] do
      let pf ← mkProjection hF fld; leNkList := leNkList.push ((← inferType pf).getArg! 2, pf)
    let avlPf ← mkProjection hF `hAvl512
    let env : SynthEnv := {
      w, cap, Bk, Nk, Bm, Nm, enc, A, h := hF, hm, hH := hHF, hS := hSF, hA := hAF,
      leNkList, avl512 := ((← inferType avlPf).getArg! 2, avlPf),
      leNkCache := ← IO.mkRef {}, fitsCache := ← IO.mkRef {}, maxWCache := ← IO.mkRef {},
      boolTrueCache := ← IO.mkRef {},
      lets := ← IO.mkRef #[], rootLCtx := ← getLCtx, rootInsts := ← getLocalInstances }
    let bi0 : BaseInfo := {
      baseB := Bk, baseN := Nk, slack := 67108864
      mkLeBm := fun k => do mkAppM ``sig_le_Bm #[hF, ← mkBle k 67208864]
      mkLeNm := fun k => do mkAppM ``sig_le_Nm #[hF, ← mkBle k 67208864]
      mkBkLe := fun k => pure (mkApp2 (mkConst ``Nat.le_add_right) Bk (mkNatLit k))
      mkNkLe := fun k => pure (mkApp2 (mkConst ``Nat.le_add_right) Nk (mkNatLit k))
      mkLeNk67 := fun k => mkAddLeAdd Nk k 67108864
      mkBLeN := fun kB kN => do mkAppM ``Nat.add_le_add #[← mkProjection hF `hBkNk, ← mkBle kB kN] }
    let (cB, cN, pf) ← synthComp env bi0 0 0 comp
    let pfOut ← mkAppM ``usok_mono_out #[hm, ← mkAppM ``sig_le_Bkδ #[hF, ← mkBle cB 67108864], ← mkAppM ``sig_le_Nkδ #[hF, ← mkBle cN 67108864], pf]
    let pfIn ← instantiateMVars (← mkAppM ``usok_mono_in #[hm, mkApp2 (mkConst ``Nat.le_add_right) Bk (mkNatLit 0), mkApp2 (mkConst ``Nat.le_add_right) Nk (mkNatLit 0), pfOut])
    let mut subst : Std.HashMap MVarId Expr := {}; let mut fvs : Array (Expr × Name × Expr × Expr) := #[]
    for (mid, nm, ty, val) in ← env.lets.get do
      let fv := mkFVar (← mkFreshFVarId); subst := subst.insert mid fv
      fvs := fvs.push (fv, nm, ← instantiateMVars ty, ← instantiateMVars val)
    let mut finalPf := pfIn.replace fun | .mvar mid => subst.get? mid | _ => none
    for (fv, nm, ty, val) in fvs.reverse do finalPf := mkLet nm ty val (finalPf.abstract #[fv])
    finalPf ← instantiateMVars finalPf
    if finalPf.hasMVar then
      let mvs := (finalPf.collectMVars {}).result
      let info ← mvs.mapM fun m => do return s!"?{(← m.getDecl).userName} : {← ppExpr (← m.getDecl).type}"
      throwError "usok_arm: residual mvars: {info}"
    g.assign finalPf; setGoals []

end UsokArmTac

section SharedArms
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdhKindRoArm sig1KeyActiveKindStTy sigHasForgeryAtomicE sigGetFgAtomicE sigSetFgAtomicE sigKindRoArm)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (atomicRNoneE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (gdhLift1Key
  keyIndKFuelsOfBudget roParsedShadowAtomicC simShadowAtomicTy)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.NatRange (sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (sok_bind sok_runAt2 exprFitsW_rename)
open Computational.Proofs.WordRAM.Compile.NatRangeCutSplit (le_ble)
open Computational.Proofs.WordRAM.Compile.NatRangeCutTac (USOK sok_of_usok2_eq)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (keyIndRespTy)

private theorem sok_ite_direct {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {w : Nat} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {A : AnsPred pqSigAndDdhIface}
    {ε : AEnv Γ} {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps pqSigAndDdhIface Γ t} {U : Shp t}
    (hb : ∀ ρ, EnvSat enc ε ρ → Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w enc b ρ)
    (hc : SOK w enc A ε c U) (hd : SOK w enc A ε d U) : SOK w enc A ε (.ite b c d) U := fun ρ hρ => by
  refine ⟨⟨hb ρ hρ, by split <;> [exact (hc ρ hρ).1; exact (hd ρ hρ).1]⟩, fun y hy => ?_⟩
  simp only [Computational.Proofs.WordRAM.Compile.Interface.wireEval] at hy
  split at hy <;> [exact (hc ρ hρ).2 y hy; exact (hd ρ hρ).2 y hy]

theorem sok_ret_pair_rNone {w : Nat} {cap : pqAtomicSig.Base → Nat → Nat} {B_A : Nat} {S : Setup}
    {b : QueryBudget} {Bk Nk δ Bm Nm Kio : Nat} {A : AnsPred pqSigAndDdhIface}
    {t1 t2 : Ty pqAtomicSig} {q : Shp (pqKeyIndCodec S).Q}
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio) :
    SOK w sEnc A (.cons (Shp.unif cap Bk Nk t1) (.cons (Shp.unif cap Bk Nk t2) (.cons q .nil)))
      (.ret (.pair atomicRNoneE .v1))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec S).R t2))
  | .cons _ (.cons _ (.cons _ .nil)), hρ => by
      refine ⟨⟨trivial, trivial⟩, fun y hy => ?_⟩
      rw [mem_gsupp_pure hy]
      exact ⟨trivial, sat_mono sEnc t2 _ _ _ (unif_mono cap h.hm (Nat.le_add_right Bk δ) (Nat.le_add_right Nk δ) t2) hρ.2.1⟩

theorem usok_roParsedShadowAtomic (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqSigAndDdhIface) (h : SigArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound enc A) :
    USOK w enc A cap Bk Nk (roParsedShadowAtomicC gdhLift1Key (keyIndKFuelsOfBudget S b)) (Bk + δ) (Nk + δ) := by
  usok_arm

theorem sok_gdhKindRoArm (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup)
    (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound sEnc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) (q : Shp (pqKeyIndCodec S).Q) :
    SOK w sEnc A (.cons (Shp.unif cap Bk Nk (PB 192)) (.cons (Shp.unif cap Bk Nk gdh1KeyActiveKindStateTy) (.cons q .nil)))
      (gdhKindRoArm S (keyIndKFuelsOfBudget S b))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)) := by
  have hRo := usok_roParsedShadowAtomic w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio sEnc A h hH hS hA
  have hCapA := sig_caps_unif h (sig_le_Bm h (Nat.zero_le _)) (sig_le_Nm h (Nat.zero_le _)) simShadowAtomicTy (le_ble rfl)
  have hCapB := sig_caps_unif h (sig_le_Bm h (Nat.zero_le _)) (sig_le_Nm h (Nat.zero_le _)) (PB 192) (le_ble rfl)
  have hCapR := sig_caps_unif h (sig_le_Bmδ h) (sig_le_Nmδ h) (.prod (embedTy keyIndRespTy) simShadowAtomicTy) (le_ble rfl)
  unfold gdhKindRoArm
  refine sok_bind _ (sok_runAt2 (pqOpHooks cap) hH (Shp.unif cap Bk Nk simShadowAtomicTy) (Shp.unif cap Bk Nk (PB 192))
    ⟨trivial, trivial⟩ ⟨NatRange.le_refl _ _, NatRange.le_refl _ _⟩ hCapA trivial (NatRange.le_refl _ _) hCapB
    (sok_of_usok2_eq hRo)) hCapR fun ρ hρ => ?_
  match ρ with
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
      refine ⟨⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, fun y hy => ?_⟩
      rw [mem_gsupp_pure hy]
      have hst := sat_mono sEnc gdh1KeyActiveKindStateTy _ _ _ (unif_mono cap h.hm (Nat.le_add_right Bk δ) (Nat.le_add_right Nk δ) _) hρ.2.2.1
      exact ⟨hρ.1.1, ⟨⟨⟨⟨hst.1.1.1.1, hρ.1.2.1⟩, hst.1.1.2⟩, hst.1.2⟩, hρ.1.2.2⟩⟩

theorem sok_sigKindRoArm (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup)
    (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound sEnc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) (q : Shp (pqKeyIndCodec S).Q) :
    SOK w sEnc A (.cons (Shp.unif cap Bk Nk (PB 192)) (.cons (Shp.unif cap Bk Nk sig1KeyActiveKindStTy) (.cons q .nil)))
      (sigKindRoArm S (keyIndKFuelsOfBudget S b))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)) := by
  have hRo := usok_roParsedShadowAtomic w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio sEnc A h hH hS hA
  have hCapA := sig_caps_unif h (sig_le_Bm h (Nat.zero_le _)) (sig_le_Nm h (Nat.zero_le _)) simShadowAtomicTy (le_ble rfl)
  have hCapB := sig_caps_unif h (sig_le_Bm h (Nat.zero_le _)) (sig_le_Nm h (Nat.zero_le _)) (PB 192) (le_ble rfl)
  have hCapR := sig_caps_unif h (sig_le_Bmδ h) (sig_le_Nmδ h) (.prod (embedTy keyIndRespTy) simShadowAtomicTy) (le_ble rfl)
  have hNone : SOK w sEnc A (.cons (Shp.unif cap Bk Nk (PB 192)) (.cons (Shp.unif cap Bk Nk sig1KeyActiveKindStTy) (.cons q .nil)))
      (.ret (.pair atomicRNoneE .v1))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)) :=
    sok_ret_pair_rNone h
  have hMain : SOK w sEnc A (.cons (Shp.unif cap Bk Nk (PB 192)) (.cons (Shp.unif cap Bk Nk sig1KeyActiveKindStTy) (.cons q .nil)))
      (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.runAt2
          (.pair (sigGetFgAtomicE (.fst .v1)) (.snd .v1)) .v0
          (roParsedShadowAtomicC gdhLift1Key (keyIndKFuelsOfBudget S b)))
        (.ret (.pair (.fst .v0) (.pair (sigSetFgAtomicE (.fst .v2) (.fst (.snd .v0))) (.snd (.snd .v0))))))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)) := by
    refine sok_bind _ (sok_runAt2 (pqOpHooks cap) hH (Shp.unif cap Bk Nk simShadowAtomicTy) (Shp.unif cap Bk Nk (PB 192))
      ⟨⟨trivial, trivial⟩, trivial⟩ ⟨NatRange.le_refl _ _, NatRange.le_refl _ _⟩ hCapA trivial (NatRange.le_refl _ _) hCapB
      (sok_of_usok2_eq hRo)) hCapR fun ρ hρ => ?_
    match ρ with
    | .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
        refine ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩, fun y hy => ?_⟩
        rw [mem_gsupp_pure hy]
        have hst := sat_mono sEnc sig1KeyActiveKindStTy _ _ _ (unif_mono cap h.hm (Nat.le_add_right Bk δ) (Nat.le_add_right Nk δ) _) hρ.2.2.1
        exact ⟨hρ.1.1, ⟨⟨hst.1.1, ⟨hρ.1.2.1, ⟨hst.1.2.2.1, ⟨hst.1.2.2.2.1, ⟨hst.1.2.2.2.2.1, hst.1.2.2.2.2.2⟩⟩⟩⟩⟩, hρ.1.2.2⟩⟩
  unfold sigKindRoArm
  refine sok_ite_direct (fun ρ _ => ?_) hNone hMain
  match ρ with
  | .cons p (.cons st (.cons qv .nil)) =>
      unfold sigHasForgeryAtomicE
      refine ⟨trivial, (exprFitsW_rename w sEnc _ _ (.cons st.1 .nil)
        (.cons st.1 (.cons p (.cons st (.cons qv .nil))))
        (fun | .zero => rfl | .succ v => nomatch v)).mpr ⟨trivial, by split <;> trivial⟩⟩

open Computational.Proofs.SignalPqxdh.AtomicLift (finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (finPairToNatE
  finTripleToNatE initPayToNatE accPayToNatE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.WordRAM.Compile.NatRangeCutSplit (opIo_le_100Bm)

section PayOk
variable {w B_A Bk Nk δ Bm Nm Kio : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
  {S : Setup} {b : QueryBudget} {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ}

private theorem payOk_finVal_e (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio) {n : Nat}
    (hn : n ≤ Nk) {e : Expr pqAtomicOps Γ (.base (.fin n))}
    (he : (aExpr w (pqOpHooks cap) ε e).2) (hs : (aExpr w (pqOpHooks cap) ε e).1 = (Bk, cap (.fin n) Bk)) :
    (aExpr w (pqOpHooks cap) ε (aop (.finVal n) e)).2 :=
  ⟨he, sig_fits_le_Nk h hn, sig_io_fits h (opIo_le_100Bm cap rfl (sig_67M_le_Bm h)
    (by change (aExpr w (pqOpHooks cap) ε e).1.1 ≤ Bm; rw [hs]; exact sig_le_Bm h (Nat.zero_le _)))⟩
theorem payOk_finVal (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio) {n : Nat} (hn : n ≤ Nk) :
    (aExpr w (pqOpHooks cap) (.cons (Shp.unif cap Bk Nk (.base (.fin n))) ε) (aop (.finVal n) .v0)).2 :=
  payOk_finVal_e h hn trivial rfl
theorem payOk_finPair (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio) {n1 n2 : Nat} (h1 : n1 ≤ Nk) (h2 : n2 ≤ Nk) :
    (aExpr w (pqOpHooks cap) (.cons (Shp.unif cap Bk Nk (.prod (.base (.fin n1)) (.base (.fin n2)))) ε) (finPairToNatE n1 n2 .v0)).2 :=
  ⟨payOk_finVal_e h h1 trivial rfl, payOk_finVal_e h h2 trivial rfl⟩
theorem payOk_finTriple (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio) {n1 n2 n3 : Nat} (h1 : n1 ≤ Nk) (h2 : n2 ≤ Nk) (h3 : n3 ≤ Nk) :
    (aExpr w (pqOpHooks cap) (.cons (Shp.unif cap Bk Nk (.prod (.base (.fin n1)) (.prod (.base (.fin n2)) (.base (.fin n3))))) ε) (finTripleToNatE n1 n2 n3 .v0)).2 :=
  ⟨payOk_finVal_e h h1 trivial rfl, payOk_finVal_e h h2 trivial rfl, payOk_finVal_e h h3 trivial rfl⟩
theorem payOk_initPay (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio) {N_s : Nat} (h2 : N_s ≤ Nk) :
    (aExpr w (pqOpHooks cap) (.cons (Shp.unif cap Bk Nk _) ε) (initPayToNatE N_s S .v0)).2 :=
  ⟨payOk_finVal_e h h.hNid trivial rfl, payOk_finVal_e h h2 trivial rfl, trivial⟩
theorem payOk_accPay (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio) {N_o : Nat} (h3 : N_o ≤ Nk) :
    (aExpr w (pqOpHooks cap) (.cons (Shp.unif cap Bk Nk _) ε) (accPayToNatE N_o S .v0)).2 :=
  ⟨payOk_finVal_e h h.hNid trivial rfl, payOk_finVal_e h h.hNrecv trivial rfl, payOk_finVal_e h h3 trivial rfl, trivial⟩
theorem payOk_finSid (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio) :
    (aExpr w (pqOpHooks cap) (.cons (Shp.unif cap Bk Nk _) ε) (finSidToNatExpr S .v0)).2 ∧
    Shp.Le _ (aExpr w (pqOpHooks cap) (.cons (Shp.unif cap Bk Nk _) ε) (finSidToNatExpr S .v0)).1
      (Shp.unif cap Bk Nk (embedTy SignalPqxdh.LegacyCosted.sidT)) := by
  refine ⟨⟨trivial, ⟨payOk_finVal_e h h.hNid trivial rfl, payOk_finVal_e h h.hNso trivial rfl⟩,
    ⟨trivial, ⟨payOk_finVal_e h h.hNid trivial rfl, payOk_finVal_e h h.hNsno trivial rfl⟩,
      ⟨trivial, ⟨payOk_finVal_e h h.hNid trivial rfl, payOk_finVal_e h h.hNrecv trivial rfl, payOk_finVal_e h h.hNopk trivial rfl⟩,
        ⟨payOk_finVal_e h h.hNid trivial rfl, payOk_finVal_e h h.hNrecv trivial rfl, payOk_finVal_e h h.hNnoopk trivial rfl⟩⟩⟩⟩, ?_⟩
  have h0 : ∀ {a : Nat}, a ≤ Nk → max a 0 ≤ Nk := fun ha => Nat.max_le.2 ⟨ha, Nat.zero_le _⟩
  have hL : ∀ {a : Nat}, a ≤ Nk → max 0 a ≤ Nk := fun ha => Nat.max_le.2 ⟨Nat.zero_le _, ha⟩
  exact ⟨⟨h0 h.hNid, h0 h.hNso⟩, ⟨hL (h0 h.hNid), hL (h0 h.hNsno)⟩,
    ⟨hL (hL (h0 h.hNid)), hL (hL (h0 h.hNrecv)), hL (hL (h0 h.hNopk))⟩,
    ⟨hL (hL (hL h.hNid)), hL (hL (hL h.hNrecv)), hL (hL (hL h.hNnoopk))⟩⟩
end PayOk

end SharedArms

macro "sig_sok_arm" name:ident stTy:term:max payTy:term:max outTy:term:max leg:term:max : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(theorem $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bp Np Bk Nk δ Bm Nm Kio : Nat) (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqSigAndDdhIface)
      (h : SigArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound enc A) :
      SOK w enc A (.cons (Shp.unif cap Bk Nk (embedTy $stTy)) (.cons (Shp.unif cap Bp Np (embedTy $payTy)) .nil))
        (mapComp tlSigDdhKeyInd $leg) (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy $outTy)) := by
    clear E hE hEδ
    usok_arm)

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
    · first
      | exact trivial
      | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_finVal h h.hNid
      | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_finPair h h.hNid h.hNrecv
      | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_finTriple h h.hNid h.hNrecv h.hNopk
      | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_initPay h h.hNso
      | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_initPay h h.hNsno
      | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_accPay h h.hNopk
      | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_accPay h h.hNnoopk
      | exact (Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_finSid h).1
      | (have h' := h; cases h'; sig_sexpr h cap Bm Nm)
    · first
      | exact Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _
      | exact h.hNid
      | exact ⟨h.hNid, h.hNrecv⟩
      | exact ⟨h.hNid, h.hNrecv, h.hNopk⟩
      | exact ⟨h.hNid, h.hNso, Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _⟩
      | exact ⟨h.hNid, h.hNsno, Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _⟩
      | exact ⟨h.hNid, h.hNrecv, h.hNopk, Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _⟩
      | exact ⟨h.hNid, h.hNrecv, h.hNnoopk, Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _⟩
      | exact (Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.payOk_finSid h).2
      | (have h' := h; cases h'; sig_sexpr h cap Bm Nm)
    · exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_caps_unif h (Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_le_Bm h (Nat.zero_le _)) (Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_le_Nm h (Nat.zero_le _)) _ (Computational.Proofs.WordRAM.Compile.NatRangeCutSplit.le_ble rfl)
    · exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_caps_unif h (Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_le_Bm h (Nat.zero_le _)) (Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_le_Nm h (Nat.zero_le _)) _ (Computational.Proofs.WordRAM.Compile.NatRangeCutSplit.le_ble rfl)
    · exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_caps_unif h (Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_le_Bmδ h) (Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sig_le_Nmδ h) _ (Computational.Proofs.WordRAM.Compile.NatRangeCutSplit.le_ble rfl)
    · exact unif_mono cap h.hm (Nat.le_add_right Bk δ) (Nat.le_add_right Nk δ) _)

macro "sig_sok_ro_arm" name:ident stKindTy:term:max armExpr:term:max : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(theorem $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
      (h : SigArmHyp w cap B_A $S $b Bk Nk Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound sEnc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
      (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) (q : Shp (pqKeyIndCodec $S).Q) :
      SOK w sEnc A (.cons (Shp.unif cap Bk Nk (PB 192)) (.cons (Shp.unif cap Bk Nk $stKindTy) (.cons q .nil)))
        $armExpr (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec $S).R $stKindTy)) := by
    clear E hE hEδ
    first
    | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sok_sigKindRoArm w cap B_A $S $b Bk Nk δ Bm Nm Kio A h hH hS hA q
    | exact Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm.sok_gdhKindRoArm w cap B_A $S $b Bk Nk δ Bm Nm Kio A h hH hS hA q)

end Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm
