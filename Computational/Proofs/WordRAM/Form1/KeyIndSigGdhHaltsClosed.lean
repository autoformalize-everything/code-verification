/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`gdhσA`, `SigArmHyp`, `SOK`, `pqCap`, `pqOpHooks` in statements)
public import Computational.Proofs.WordRAM.Compile.GdhAssemblyH
import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.BlobLenLe

/-!
# Closed `SOK` (`gdh`) and uniform `NatRange` helpers for `KeyInd` (`KeyIndSigGdhHaltsClosed`)

Untrusted, proof-side only. Provides:
1. Hook soundness (`pqCap_sound`, `pqOpHooks_pqCap_sound`, `sigDdh_smpSound`) and uniform
   `NatsLe` / `Sat` / `BaseFits` helpers (`NatsLe`, `keyIndQ_natsLe`, `sat_unif_of_fits`,
   `baseFits_of_fits`).
2. Plain `SOK` closure at `pqOpHooks cap` for `gdh1KeyKindInitC` and `gdh1KeyKindFinishCH`
   (`gdhInit_sok`, `gdhFin_sok`).
3. Concrete `KeyInd` parameter schedules (`sigNk0`, `gdhIdxCap`, `gdhNk0`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Ty Var Expr Comp Iface pqAtomicSig pqAtomicOps PB pqSigAndDdhIface
  pqKeyIndCodec keyIndQT keyIndQenc bits pqAtomicOps_sizeHonest pqAtomicSamplers_sizeHonest
  pqAtomicSig_ioCapSound)
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery activeIdCount activeSpkCount activeOpkCount
  activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps B)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT Ext v bindV findMV eMap eCaseOpt slice32
  ddhQ paMode paU paV smBase smLog stSpks natEq paramsTy simTy gdhStateTy keyIndSessionEntryTy
  keyIndRespEntryTy spkBundleEntryTy gPrim sBool sIndex paMk emptySimE logFindC spkPowsC
  respDh1CandC findMapStepC initDh1CandHC bernoulliRatioGdhC chooseArm2C litB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedCtx embedVar mapExpr mapComp
  tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  initParams1KeyKindC gdh1KeyKindBaseInit gdh1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindFinishCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndSentinel
  runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget emptyFgShadowE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (extractMode0KCH
  gdhFinishKH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (atomicLeafIO_empty)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv OpHooks Sat Shp Caps aExpr le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (CapSound lenCap_sound fitB genIfHooks
  genIfHooks_smpSound)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqCap pbW pqOpHooks pqOpHooks_sound)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif Ty.maxW caps_of_le unif_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeReach (Shp.snd)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_of_aok sok_bind sok_ite sok_caseOpt
  sok_ret sok_foldM sok_cons_le sok_runAt2)
open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.GdhResid1SH (gdhRH)
open Computational.Proofs.WordRAM.Compile.GdhAssemblyH (gdhσA)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)

/-! ## 1. Hook soundness and uniform `Sat` / `BaseFits` helpers -/

theorem pqCap_sound : CapSound sEnc pqCap :=
  lenCap_sound sEnc 768 (atomicLeafIO_empty 0).len_le pqAtomicSig_ioCapSound

theorem pqOpHooks_pqCap_sound : (pqOpHooks pqCap).Sound sEnc :=
  pqOpHooks_sound sEnc pqCap pqCap_sound pqAtomicOps_sizeHonest pqAtomicSig_ioCapSound

theorem sigDdh_smpSound (B_A : Nat) :
    (genIfHooks pqSigAndDdhIface pqCap B_A).SmpSound sEnc :=
  genIfHooks_smpSound sEnc pqSigAndDdhIface pqCap pqCap_sound B_A pqAtomicSamplers_sizeHonest

/-- Every `.nat` leaf in `v` is at most `N`. -/
@[expose] def NatsLe (N : Nat) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ => True
  | .nat, k => k ≤ N
  | .opt _, Option.none => True
  | .opt t, Option.some a => NatsLe N t a
  | .prod t u, v => NatsLe N t v.1 ∧ NatsLe N u v.2
  | .sum t _, Sum.inl a => NatsLe N t a
  | .sum _ u, Sum.inr b => NatsLe N u b
  | .list t, l => ∀ x ∈ l, NatsLe N t x
  | .tbl t, f => ∀ i, NatsLe N t (f i)

private def noNatB : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => noNatB t
  | .prod t u | .sum t u => noNatB t && noNatB u

private theorem natsLe_of_noNatB (N : Nat) :
    ∀ (t : Ty pqAtomicSig), noNatB t = true → ∀ v : t.denote, NatsLe N t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, h, _ => by cases h
  | .opt _, _, Option.none => trivial
  | .opt t, h, Option.some a => natsLe_of_noNatB N t h a
  | .prod t u, h, v => by
    simp only [noNatB, Bool.and_eq_true] at h
    exact ⟨natsLe_of_noNatB N t h.1 v.1, natsLe_of_noNatB N u h.2 v.2⟩
  | .sum t _, h, Sum.inl a => by
    simp only [noNatB, Bool.and_eq_true] at h
    exact natsLe_of_noNatB N t h.1 a
  | .sum _ u, h, Sum.inr b => by
    simp only [noNatB, Bool.and_eq_true] at h
    exact natsLe_of_noNatB N u h.2 b
  | .list _, h, _ | .tbl _, h, _ => by cases h

theorem keyIndQ_natsLe (N : Nat) (S : Setup) (t : KeyIndQuery S) :
    NatsLe N (pqKeyIndCodec S).Q ((pqKeyIndCodec S).qenc t) :=
  natsLe_of_noNatB N (keyIndQT S) rfl (keyIndQenc t)

theorem sat_unif_of_fits {B N : Nat} (hBN : B ≤ N) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      t.Fits B v → NatsLe N t v → Sat sEnc t (Shp.unif pqCap B N t) v
  | .base b, v, hf, _ => ⟨hf, pqCap_sound b v B hf⟩
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, hn => hn
  | .opt _, Option.none, _, _ => trivial
  | .opt t, Option.some a, hf, hn => sat_unif_of_fits hBN t a hf hn
  | .prod t u, v, hf, hn =>
    ⟨sat_unif_of_fits hBN t v.1 hf.1 hn.1, sat_unif_of_fits hBN u v.2 hf.2 hn.2⟩
  | .sum t _, Sum.inl a, hf, hn => sat_unif_of_fits hBN t a hf hn
  | .sum _ u, Sum.inr b, hf, hn => sat_unif_of_fits hBN u b hf hn
  | .list t, _, hf, hn =>
    ⟨hf.1.trans hBN, fun x hx => sat_unif_of_fits hBN t x (hf.2 x hx) (hn x hx)⟩
  | .tbl t, _, hf, hn => fun i => sat_unif_of_fits hBN t _ (hf i) (hn i)

theorem baseFits_of_fits (W : Nat) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), t.Fits W v → t.BaseFits W v
  | .base _, _, h => h
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => trivial
  | .opt _, Option.none, _ => trivial
  | .opt t, Option.some a, h => baseFits_of_fits W t a h
  | .prod t u, v, h => ⟨baseFits_of_fits W t v.1 h.1, baseFits_of_fits W u v.2 h.2⟩
  | .sum t _, Sum.inl a, h => baseFits_of_fits W t a h
  | .sum _ u, Sum.inr b, h => baseFits_of_fits W u b h
  | .list t, _, h => fun x hx => baseFits_of_fits W t x (h.2 x hx)
  | .tbl t, _, h => fun i => baseFits_of_fits W t _ (h i)

/-! ## 2. Plain `SOK` at `pqOpHooks cap` for `gdh1KeyKindInitC` and `gdh1KeyKindFinishCH` -/

private theorem sok_foldM_const {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : Nat} {A : AnsPred I} (H : OpHooks pqAtomicOps) (hH : H.Sound sEnc)
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {ε : AEnv Γ} {Kf : Nat}
    {l : Expr pqAtomicOps Γ (.list t)} {z : Expr pqAtomicOps Γ u}
    {f : Comp pqAtomicOps I (t :: u :: Γ) u} (U : Shp u)
    (hK : MainSecurity.Fits w Kf) (hl : (aExpr w H ε l).2) (hz : (aExpr w H ε z).2)
    (h0 : Shp.Le u (aExpr w H ε z).1 U)
    (hb : SOK w sEnc A (.cons (show Shp t from (aExpr w H ε l).1.2) (.cons U ε)) f U)
    (hcap : Caps w u U) :
    SOK w sEnc A ε (.foldM Kf l z f) U :=
  sok_foldM H hH (fun _ => U) hK hl hz h0 (fun _ _ => hb) (fun _ _ => hcap) (fun _ _ => le_refl u U)

section PlainInit

private theorem two_pow_bits_double_le {a m : Nat} (ha : 1 ≤ a) (hm : 2 * a ≤ m) :
    2 ^ (bits a + 1) + 2 ^ (bits a + 1) ≤ 2 ^ (bits m + 1) := by
  have hpow : 2 ^ (Nat.log 2 a + 1) ≤ m := by
    have := Nat.pow_log_le_self 2 (by omega : a ≠ 0); rw [Nat.pow_succ]; omega
  have hb : bits a + 2 ≤ bits m + 1 := by
    unfold bits; have := Nat.le_log_of_pow_le (by decide) hpow; omega
  have h1 := Nat.pow_le_pow_right (n := 2) (by decide) hb
  rw [show bits a + 2 = (bits a + 1) + 1 by omega, Nat.pow_succ] at h1; omega

private theorem two_pow_bits_le_of_le {a b Nin : Nat} (hab : a ≤ b)
    (hb : 2 ^ (bits b + 1) ≤ Nin) : 2 ^ (bits a + 1) ≤ Nin :=
  (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (bits_mono hab))).trans hb

private theorem mul_factors_le {x y tot : Nat} (hxy : x * y ≠ 0) (hle : x * y ≤ tot) :
    x ≤ tot ∧ y ≤ tot := by
  have hx : 1 ≤ x := Nat.pos_of_ne_zero fun h0 => hxy (by simp [h0])
  have hy : 1 ≤ y := Nat.pos_of_ne_zero fun h0 => hxy (by simp [h0])
  exact ⟨(Nat.le_mul_of_pos_right x hy).trans hle, (Nat.le_mul_of_pos_left y hx).trans hle⟩

private theorem sIndex_sok {w B_A Nm : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
    {A : AnsPred pqSigAndDdhIface}
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
    (hNmW : Nm < 2 ^ w) {Δ : List PT} (ε : AEnv (embedCtx Δ)) (N U : Nat)
    (hU : 2 ^ (bits N + 1) ≤ U) (hUNm : U ≤ Nm) :
    SOK w sEnc A ε (mapComp tlSigDdhKeyInd (liftGdhComp (gPrim (sIndex N (Γ := Δ))))) U := by
  refine sok_of_aok (pqOpHooks cap) (genIfHooks pqSigAndDdhIface cap B_A) hH hS hA ?_ ?_
  all_goals
    dsimp only [liftGdhComp, gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
      sIndex, mapComp]
    simp only [Computational.Proofs.WordRAM.Compile.NatRangeKeyInd.mapSampCast_sigDdh]
    dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp,
      Computational.Proofs.SignalPqxdh.AtomicLift.aiSigDdh,
      Computational.Proofs.WordRAM.Compile.NatRange.aComp, aExpr,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.genIfHooks_smpShp,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.fitB, Caps, MainSecurity.Fits,
      Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le]
    rw [Nat.zero_add]
  · exact ⟨trivial, by omega⟩
  · exact hU

private theorem bernoulliRatioGdhC_sok {w B_A Nm Nin : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
    {A : AnsPred pqSigAndDdhIface}
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
    (hNinNm : Nin + 2 ≤ Nm) (hNmW : Nm < 2 ^ w)
    {Δ : List PT} (ε : AEnv (embedCtx Δ)) (A0 B0 : Nat)
    (hAB : 2 ^ (bits (A0 + B0) + 1) ≤ Nin) :
    SOK w sEnc A ε (mapComp tlSigDdhKeyInd (liftGdhComp (bernoulliRatioGdhC (Δ := Δ) A0 B0))) () := by
  unfold bernoulliRatioGdhC
  have hStep : ∀ (m : Nat) (neg : Bool), 1 ≤ m → 2 * m ≤ A0 + B0 →
      SOK w sEnc A ε (mapComp tlSigDdhKeyInd (liftGdhComp
        (bindV (gPrim (sIndex (A0 + B0))) fun x =>
         bindV (gPrim (sIndex m)) fun y1 =>
         bindV (gPrim (sIndex m)) fun y2 =>
         .ret (if neg then .not (.lt (v x) (.add (.add (v y1) (v y2)) (.nat 1)))
               else .lt (v x) (.add (.add (v y1) (v y2)) (.nat 1)))))) () := by
    intro m neg hm1 h2m
    have hDbl := (two_pow_bits_double_le hm1 h2m).trans hAB
    set uy := 2 ^ (bits m + 1)
    have huyNin : uy ≤ Nin := by omega
    refine sok_bind Nin (sIndex_sok hH hS hA hNmW ε (A0 + B0) Nin hAB (by omega))
      (show Nin < 2 ^ w by omega) ?_
    refine sok_bind uy
      (sIndex_sok (Δ := .nat :: Δ) hH hS hA hNmW (.cons Nin ε) m uy (Nat.le_refl _) (by omega))
      (show uy < 2 ^ w by omega) ?_
    refine sok_bind uy
      (sIndex_sok (Δ := .nat :: .nat :: Δ) hH hS hA hNmW (.cons uy (.cons Nin ε)) m uy
        (Nat.le_refl _) (by omega))
      (show uy < 2 ^ w by omega) ?_
    cases neg <;> exact sok_ret (pqOpHooks cap) hH
      ⟨trivial, ⟨trivial, trivial, show uy + uy < 2 ^ w by omega⟩,
        show 1 < 2 ^ w by omega, show uy + uy + 1 < 2 ^ w by omega⟩ trivial
  split_ifs with hA0 hB0 hle
  · exact sok_ret (pqOpHooks cap) hH trivial trivial
  · exact sok_ret (pqOpHooks cap) hH trivial trivial
  · exact hStep A0 false (by omega) (by omega)
  · exact hStep B0 true (by omega) (by omega)

private theorem chooseArm2C_sok {w B_A Nm Nin : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
    {A : AnsPred pqSigAndDdhIface}
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
    (hNinNm : Nin + 2 ≤ Nm) (hNmW : Nm < 2 ^ w)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {α : PT}
    (ε : AEnv (embedCtx Δ)) {U : Shp (embedTy α)} (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Δ' α)
    (hw12 : 2 ^ (bits (w1 + w2) + 1) ≤ Nin)
    (h10 : SOK w sEnc A ε (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := Δ)))) U)
    (h20 : SOK w sEnc A ε (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := Δ)))) U)
    (h1b : SOK w sEnc A (.cons () ε)
      (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := .bool :: Δ)))) U)
    (h2b : SOK w sEnc A (.cons () ε)
      (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := .bool :: Δ)))) U) :
    SOK w sEnc A ε
      (mapComp tlSigDdhKeyInd (liftGdhComp (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2))) U := by
  unfold chooseArm2C
  split_ifs with hw1 hw2
  · exact h20
  · exact h10
  · refine sok_bind () (bernoulliRatioGdhC_sok hH hS hA hNinNm hNmW ε w1 w2 hw12) trivial ?_
    exact sok_ite (pqOpHooks cap) hH trivial h1b h2b

private def unifCtxPlain (cap : pqAtomicSig.Base → Nat → Nat) (Bin Nin : Nat) :
    (Δ : List PT) → AEnv (embedCtx Δ)
  | [] => .nil
  | t :: Δ => .cons (Shp.unif cap Bin Nin (embedTy t)) (unifCtxPlain cap Bin Nin Δ)

private theorem unifCtxPlain_get (cap : pqAtomicSig.Base → Nat → Nat) (Bin Nin : Nat) :
    ∀ {Δ : List PT} {τ : PT} (x : Var Δ τ),
      (unifCtxPlain cap Bin Nin Δ).get (embedVar x) = Shp.unif cap Bin Nin (embedTy τ)
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ x => unifCtxPlain_get cap Bin Nin x

private theorem unifCtxPlain_get_uv (cap : pqAtomicSig.Base → Nat → Nat) (Bin Nin w : Nat)
    (Δ : List PT) (uv : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] (.prod (B 32) (B 32)))
    [Ext [.prod (B 32) (B 32), .prod (B 32) (B 32)] Δ] :
    aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr (v (Δ := Δ) uv)) =
      (Shp.unif cap Bin Nin (embedTy (.prod (B 32) (B 32))), True) := by
  dsimp only [v, mapExpr, aExpr]
  rw [unifCtxPlain_get]

private theorem paRet_unif_sok {w B_A : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
    {S : Setup} {b : QueryBudget} {Bk0 Nk0 δ Bm Nm Kio Bin Nin : Nat}
    {A : AnsPred pqSigAndDdhIface}
    (hH : (pqOpHooks cap).Sound sEnc)
    (hE : SigArmHyp w cap B_A S b Bk0 Nk0 Bk0 Nk0 δ Bm Nm Kio)
    (hNin : Nin + 4 ≤ Nk0)
    {Δ : List PT} [Ext [.prod (B 32) (B 32), .prod (B 32) (B 32)] Δ]
    (e1 e2 e3 e4 : Expr pqxdhOps Δ .nat) (b1 b2 b3 : Bool) (mode : Nat) (hm : mode ≤ 3)
    (he1 : (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr e1)).2 ∧
      (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr e1)).1 ≤ Nin)
    (he2 : (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr e2)).2 ∧
      (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr e2)).1 ≤ Nin)
    (he3 : (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr e3)).2 ∧
      (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr e3)).1 ≤ Nin)
    (he4 : (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr e4)).2 ∧
      (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr e4)).1 ≤ Nin)
    (swapUV : Bool) :
    SOK w sEnc A (unifCtxPlain cap Bin Nin Δ)
      (mapComp tlSigDdhKeyInd (liftGdhComp
        (.ret (paMk
          (cond swapUV (.snd (v (.zero : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] _)))
            (.fst (v (.zero : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] _))))
          (cond swapUV (.fst (v (.zero : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] _)))
            (.snd (v (.zero : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] _))))
          (.fst (v (.zero : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] _)))
          (.bool b1) e1 (.bool b2) e2 e3 (.bool b3) e4 (.nat mode)))))
      (Shp.unif cap Bin (Nin + 4) (embedTy paramsTy)) := by
  have hNmW : Nm < 2 ^ w := hE.hn
  have hNkNm : Nk0 ≤ Nm := by have := hE.hNk; omega
  have huv := unifCtxPlain_get_uv cap Bin Nin w Δ .zero
  have hNin4 : Nin ≤ Nin + 4 := by omega
  have hModeW : mode < 2 ^ w := by omega
  have hModeNin4 : mode ≤ Nin + 4 := by omega
  have hClose : ∀ (uE vE : Expr pqxdhOps Δ (B 32))
      (hu : aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr uE) =
        (Shp.unif cap Bin Nin (PB 32), True))
      (hv : aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ) (mapExpr vE) =
        (Shp.unif cap Bin Nin (PB 32), True)),
      SOK w sEnc A (unifCtxPlain cap Bin Nin Δ)
        (mapComp tlSigDdhKeyInd (liftGdhComp
          (.ret (paMk uE vE
            (.fst (v (.zero : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] _)))
            (.bool b1) e1 (.bool b2) e2 e3 (.bool b3) e4 (.nat mode)))))
        (Shp.unif cap Bin (Nin + 4) (embedTy paramsTy)) := by
    intro uE vE hu hv
    refine sok_ret (pqOpHooks cap) hH ?_ ?_
    · dsimp only [liftGdhComp, mapComp, paMk, mapExpr, aExpr]
      rw [hu, hv, huv]
      exact ⟨trivial, trivial, trivial, trivial, he1.1, trivial, he2.1, he3.1,
        trivial, he4.1, hModeW⟩
    · dsimp only [liftGdhComp, mapComp, paMk, mapExpr, aExpr]
      rw [hu, hv, huv]
      dsimp only [Shp.unif, embedTy, Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le]
      exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, trivial,
        Nat.le_trans he1.2 hNin4, trivial, Nat.le_trans he2.2 hNin4, Nat.le_trans he3.2 hNin4,
        trivial, Nat.le_trans he4.2 hNin4, hModeNin4⟩
  have hFst : aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ)
      (mapExpr (.fst (v (.zero : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] _)))) =
      (Shp.unif cap Bin Nin (PB 32), True) := by
    dsimp only [mapExpr, aExpr]; rw [huv]; rfl
  have hSnd : aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ)
      (mapExpr (.snd (v (.zero : Var [.prod (B 32) (B 32), .prod (B 32) (B 32)] _)))) =
      (Shp.unif cap Bin Nin (PB 32), True) := by
    dsimp only [mapExpr, aExpr]; rw [huv]; rfl
  cases swapUV
  · exact hClose _ _ hFst hSnd
  · exact hClose _ _ hSnd hFst

private theorem natLit_aExprPlain {w Nm Bin Nin : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
    (hNmW : Nm < 2 ^ w) (hNinNm : Nin ≤ Nm) {Δ : List PT} (n : Nat) (hn : n ≤ Nin) :
    (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ)
        (mapExpr (.nat n : Expr pqxdhOps Δ .nat))).2 ∧
      (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin Δ)
        (mapExpr (.nat n : Expr pqxdhOps Δ .nat))).1 ≤ Nin := by
  dsimp only [mapExpr, aExpr, MainSecurity.Fits]
  exact ⟨by omega, hn⟩

private theorem var0_aExprPlain {w Bin Nin : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
    {Δ : List PT} :
    (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin (.nat :: Δ))
        (mapExpr (v (.zero : Var (.nat :: Δ) .nat)))).2 ∧
      (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin (.nat :: Δ))
        (mapExpr (v (.zero : Var (.nat :: Δ) .nat)))).1 ≤ Nin :=
  ⟨trivial, le_rfl⟩

private theorem var1_aExprPlain {w Bin Nin : Nat} {cap : pqAtomicSig.Base → Nat → Nat}
    {Δ : List PT} :
    (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin (.nat :: .nat :: Δ))
        (mapExpr (v (.zero : Var (.nat :: Δ) .nat) (Δ := .nat :: .nat :: Δ)))).2 ∧
      (aExpr w (pqOpHooks cap) (unifCtxPlain cap Bin Nin (.nat :: .nat :: Δ))
        (mapExpr (v (.zero : Var (.nat :: Δ) .nat) (Δ := .nat :: .nat :: Δ)))).1 ≤ Nin :=
  ⟨trivial, le_rfl⟩

private theorem initParams1KeyKindC_sok (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat)
    (B_A : Nat) (S : Setup) (b : QueryBudget) (Bin Nin Bk0 Nk0 δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface)
    (hE : SigArmHyp w cap B_A S b Bk0 Nk0 Bk0 Nk0 δ Bm Nm Kio)
    (hNin : Nin + 64 ≤ Nk0)
    (hTot : 2 ^ (bits (fgActiveTotalIndexCount S b.q_on) + 1) ≤ Nin)
    (hSent : keyIndSentinel S b ≤ Nin)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (unifCtxPlain cap Bin Nin [.prod (B 32) (B 32), .prod (B 32) (B 32)])
      (mapComp tlSigDdhKeyInd (liftGdhComp
        (initParams1KeyKindC S b
          (Γ₁ := [.prod (B 32) (B 32), .prod (B 32) (B 32)])
          (Δ := [.prod (B 32) (B 32), .prod (B 32) (B 32)]) .zero)))
      (Shp.unif cap Bin (Nin + 4) (embedTy paramsTy)) := by
  have hNmW : Nm < 2 ^ w := hE.hn
  have hNkNm : Nk0 ≤ Nm := by have := hE.hNk; omega
  have hNinNm2 : Nin + 2 ≤ Nm := by omega
  have hNinNm : Nin ≤ Nm := by omega
  have hNinW : Nin < 2 ^ w := by omega
  let n_id := activeIdCount S b.q_on
  let n_spk := activeSpkCount S b.q_on
  let n_opk := activeOpkCount S b.q_on
  let n_send := activeSendCount S b.q_on
  let n_send_opk := activeSendOpkCount S b.q_on
  let nA := n_id * n_spk
  let nC := n_send * n_spk
  let nB := n_send * n_id
  let nD := n_send_opk * n_opk
  let tot := fgActiveTotalIndexCount S b.q_on
  have hTotEq : (nA + nC) + (nB + nD) = tot := by
    dsimp only [nA, nC, nB, nD, tot, fgActiveTotalIndexCount, n_id, n_spk, n_opk, n_send, n_send_opk]
    omega
  have hBind2 : ∀ {Δ : List PT} [Ext [.prod (B 32) (B 32), .prod (B 32) (B 32)] Δ]
      {x y : Nat} (hxy : x * y ≠ 0) (hle : x * y ≤ tot)
      {k : Var (.nat :: Δ) .nat → Var (.nat :: .nat :: Δ) .nat →
        Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (.nat :: .nat :: Δ) paramsTy},
      SOK w sEnc A (unifCtxPlain cap Bin Nin (.nat :: .nat :: Δ))
        (mapComp tlSigDdhKeyInd (liftGdhComp (k .zero .zero)))
        (Shp.unif cap Bin (Nin + 4) (embedTy paramsTy)) →
      SOK w sEnc A (unifCtxPlain cap Bin Nin Δ)
        (mapComp tlSigDdhKeyInd (liftGdhComp
          (bindV (gPrim (sIndex x)) fun a => bindV (gPrim (sIndex y)) fun b => k a b)))
        (Shp.unif cap Bin (Nin + 4) (embedTy paramsTy)) := by
    intro Δ _ x y hxy hle k hk
    obtain ⟨h1, h2⟩ := mul_factors_le hxy hle
    exact sok_bind Nin (sIndex_sok (Δ := Δ) hH hS hA hNmW _ x Nin
        (two_pow_bits_le_of_le h1 hTot) hNinNm) hNinW
      (sok_bind Nin (sIndex_sok (Δ := .nat :: Δ) hH hS hA hNmW _ y Nin
        (two_pow_bits_le_of_le h2 hTot) hNinNm) hNinW hk)
  have hLit0 := fun {Δ : List PT} => natLit_aExprPlain (cap := cap) (Bin := Bin) hNmW hNinNm (Δ := Δ) 0 (by omega)
  have hLitS := fun {Δ : List PT} => natLit_aExprPlain (cap := cap) (Bin := Bin) hNmW hNinNm (Δ := Δ) _ hSent
  unfold initParams1KeyKindC; dsimp only
  by_cases htot0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [htot0, ↓reduceIte]
    exact paRet_unif_sok hH hE (by omega) _ _ _ _ false true false 0 (by omega) hLitS hLitS hLitS hLitS false
  · simp only [htot0, ↓reduceIte]
    have hwTop : 2 ^ (bits ((nA + nC) + (nB + nD)) + 1) ≤ Nin := by rw [hTotEq]; exact hTot
    have hwAC : 2 ^ (bits (nA + nC) + 1) ≤ Nin := two_pow_bits_le_of_le (by omega : nA + nC ≤ tot) hTot
    have hwBD : 2 ^ (bits (nB + nD) + 1) ≤ Nin := two_pow_bits_le_of_le (by omega : nB + nD ≤ tot) hTot
    let Δ0 : List PT := [.prod (B 32) (B 32), .prod (B 32) (B 32)]
    let Δ1 : List PT := .bool :: Δ0
    let Δ2 : List PT := .bool :: Δ1
    refine chooseArm2C_sok hH hS hA hNinNm2 hNmW (unifCtxPlain cap Bin Nin Δ0) (nA + nC) (nB + nD)
      _ _ hwTop
      (chooseArm2C_sok hH hS hA hNinNm2 hNmW (unifCtxPlain cap Bin Nin Δ0) nA nC _ _ hwAC ?_ ?_ ?_ ?_)
      (chooseArm2C_sok hH hS hA hNinNm2 hNmW (unifCtxPlain cap Bin Nin Δ0) nB nD _ _ hwBD ?_ ?_ ?_ ?_)
      (chooseArm2C_sok hH hS hA hNinNm2 hNmW (unifCtxPlain cap Bin Nin Δ1) nA nC _ _ hwAC ?_ ?_ ?_ ?_)
      (chooseArm2C_sok hH hS hA hNinNm2 hNmW (unifCtxPlain cap Bin Nin Δ1) nB nD _ _ hwBD ?_ ?_ ?_ ?_)
    all_goals {
      first
      | change SOK _ _ _ (unifCtxPlain cap Bin Nin Δ0) _ _
      | change SOK _ _ _ (unifCtxPlain cap Bin Nin Δ1) _ _
      | change SOK _ _ _ (unifCtxPlain cap Bin Nin Δ2) _ _
      split_ifs with hz
      · first
        | refine paRet_unif_sok (Nin := Nin) hH hE (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ false
        | refine paRet_unif_sok (Nin := Nin) hH hE (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ true
        · omega
        all_goals first | exact hLit0 | exact hLitS
      · refine hBind2 hz ?_ ?_
        · dsimp only [nA, nC, nB, nD, n_id, n_spk, n_opk, n_send, n_send_opk] at hTotEq ⊢; omega
        · first
          | refine paRet_unif_sok (Nin := Nin) hH hE (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ false
          | refine paRet_unif_sok (Nin := Nin) hH hE (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ true
          · omega
          all_goals first | exact var0_aExprPlain | exact var1_aExprPlain | exact hLitS }

set_option linter.unreachableTactic false in
sok_split gdhInitTail1SOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup)
    (b : QueryBudget) (Bin Nin Bk0 Nk0 δ Bm Nm Kio : Nat)
    (hBin : 256 ≤ Bin)
    (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bk0 Nk0 Bk0 Nk0 δ Bm Nm Kio)
    (hBout : Bin + 64 ≤ Bk0) (hNout : Nin + 64 ≤ Nk0)
    (hSent : keyIndSentinel S b ≤ Nin)
    (hBud : activeSigBudget S b ≤ Nin)
    (hbNin : bits (Nin + 4) ≤ Bk0)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (.cons (Shp.unif cap Bin (Nin + 4) (embedTy paramsTy))
        (.cons (Shp.unif cap Bin Nin (.prod (PB 32) (PB 32)))
          (.cons (Shp.unif cap Bin Nin (.prod (PB 32) (PB 32))) .nil)))
      (mapComp tlSigDdhKeyInd
        (bindV (liftGdhComp (gPrim (sBool (Γ := [paramsTy, .prod (B 32) (B 32), .prod (B 32) (B 32)]))))
          fun secb =>
            let gSt := Expr.pair
              (v (.zero : Var [paramsTy, .prod (B 32) (B 32), .prod (B 32) (B 32)] paramsTy))
              (emptySimE (v secb))
            .ret (.pair .unit (.pair (.pair gSt (.nat (activeSigBudget S b)))
              (.pair .none (.nat 0))))))
      (Shp.unif cap (Bin + 32) (Nin + 32) (embedTy (.prod .unit gdh1KeyActiveStateTy)))
  sok_pre (have h' := h; cases h'; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap Bin (Nin + 4) 8
    using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000

set_option linter.unreachableTactic false in
sok_split gdhInitTail2SOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup)
    (b : QueryBudget) (Bin Nin Bk0 Nk0 δ Bm Nm Kio : Nat)
    (hBin : 256 ≤ Bin) (hNin : 256 ≤ Nin)
    (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bk0 Nk0 Bk0 Nk0 δ Bm Nm Kio)
    (hBout : Bin + 64 ≤ Bk0) (hNout : Nin + 64 ≤ Nk0)
    (hbNin : bits (Nin + 32) ≤ Bk0)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (.cons (Shp.unif cap (Bin + 32) (Nin + 32) (embedTy (.prod .unit gdh1KeyActiveStateTy)))
        (.cons (Shp.unif cap Bin Nin (.prod (PB 32) (PB 32))) .nil))
      (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) emptyFgShadowE)))
      (Shp.unif cap (Bin + 64) (Nin + 64) (.prod .unit gdh1KeyActiveKindStateTy))
  sok_pre (have h' := h; cases h'; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap (Bin + 32) (Nin + 32) 8
    using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000

/-- **Closed plain `SOK` for `(fgKeyInd1KeyGapDhKindAtomicProgH S b).init` at `pqOpHooks cap`.** -/
theorem gdhInit_sok (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat)
    (hH : (pqOpHooks cap).Sound sEnc) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bin Nin Bk0 Nk0 δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
    (hE : SigArmHyp w cap B_A S b Bk0 Nk0 Bk0 Nk0 δ Bm Nm Kio)
    (hBout : Bin + 64 ≤ Bk0) (hNout : Nin + 64 ≤ Nk0) (hNin : 256 ≤ Nin)
    (hTot : 2 ^ (bits (fgActiveTotalIndexCount S b.q_on) + 1) ≤ Nin)
    (hSent : keyIndSentinel S b ≤ Nin)
    (hBud : activeSigBudget S b ≤ Nin)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
    (xA : Shp (.prod (PB 32) (PB 32)))
    (hxA : Shp.Le (.prod (PB 32) (PB 32)) xA (Shp.unif cap Bin Nin (.prod (PB 32) (PB 32)))) :
    ∃ U, SOK w sEnc A (.cons xA .nil) (gdhRH S b).init U ∧
      Shp.Le (gdhRH S b).σ (Shp.snd U) (gdhσA cap Bk0 Nk0 δ 0) := by
  have hBk0 := hE.hBk0
  have hbNin4 : bits (Nin + 4) ≤ Bk0 := (bits_mono (by omega : Nin + 4 ≤ Nk0)).trans hE.hbNk
  have hbNin32 : bits (Nin + 32) ≤ Bk0 := (bits_mono (by omega : Nin + 32 ≤ Nk0)).trans hE.hbNk
  set Bin' := max Bin 256
  have hxA' : Shp.Le (.prod (PB 32) (PB 32)) xA
      (Shp.unif cap Bin' Nin (.prod (PB 32) (PB 32))) :=
    Computational.Proofs.WordRAM.Compile.NatRange.le_trans (.prod (PB 32) (PB 32)) _ _ _ hxA
      (unif_mono cap hE.hm (Nat.le_max_left Bin 256) (Nat.le_refl Nin) _)
  have hCapUV : Caps w (.prod (PB 32) (PB 32)) (Shp.unif cap Bin' Nin (.prod (PB 32) (PB 32))) :=
    caps_of_le w _ _ _
      (unif_mono cap hE.hm (by have := hE.hBk; omega) (by have := hE.hNk; omega) _)
      (hE.hCM _ (by decide))
  have hCapPa : Caps w (embedTy paramsTy) (Shp.unif cap Bin' (Nin + 4) (embedTy paramsTy)) :=
    caps_of_le w _ _ _
      (unif_mono cap hE.hm (by have := hE.hBk; omega) (by have := hE.hNk; omega) _)
      (hE.hCM _ (by decide))
  have hCapBase : Caps w (embedTy (.prod .unit gdh1KeyActiveStateTy))
      (Shp.unif cap (Bin' + 32) (Nin + 32) (embedTy (.prod .unit gdh1KeyActiveStateTy))) :=
    caps_of_le w _ _ _
      (unif_mono cap hE.hm (by have := hE.hBk; omega) (by have := hE.hNk; omega) _)
      (hE.hCM _ (by decide))
  have hUV : SOK w sEnc A
      (.cons (Shp.unif cap Bin' Nin (.prod (PB 32) (PB 32))) .nil)
      (.ret (.pair (.fst (.var .zero)) (.snd (.var .zero))))
      (Shp.unif cap Bin' Nin (.prod (PB 32) (PB 32))) :=
    sok_ret (pqOpHooks cap) hH ⟨trivial, trivial⟩ (le_refl (.prod (PB 32) (PB 32)) _)
  have hBase : SOK w sEnc A
      (.cons (Shp.unif cap Bin' Nin (.prod (PB 32) (PB 32))) .nil)
      (mapComp tlSigDdhKeyInd (gdh1KeyKindBaseInit S b))
      (Shp.unif cap (Bin' + 32) (Nin + 32) (embedTy (.prod .unit gdh1KeyActiveStateTy))) :=
    sok_bind _ hUV hCapUV
      (sok_bind _
        (initParams1KeyKindC_sok w cap B_A S b Bin' Nin Bk0 Nk0 δ Bm Nm Kio A
          hE hNout hTot hSent hH hS hA)
        hCapPa
        (gdhInitTail1SOK w cap B_A S b Bin' Nin Bk0 Nk0 δ Bm Nm Kio
          (Nat.le_max_right Bin 256) A hE (by omega) hNout hSent hBud hbNin4 hH hS hA))
  have hCore : SOK w sEnc A
      (.cons (Shp.unif cap Bin' Nin (.prod (PB 32) (PB 32))) .nil)
      (gdh1KeyKindInitC S b)
      (Shp.unif cap (Bin' + 64) (Nin + 64) (.prod .unit gdh1KeyActiveKindStateTy)) :=
    sok_bind _ hBase hCapBase
      (gdhInitTail2SOK w cap B_A S b Bin' Nin Bk0 Nk0 δ Bm Nm Kio
        (Nat.le_max_right Bin 256) hNin A hE (by omega) hNout hbNin32 hH hS hA)
  exact ⟨Shp.unif cap (Bin' + 64) (Nin + 64) (.prod .unit gdh1KeyActiveKindStateTy),
    sok_cons_le hxA' hCore,
    unif_mono cap hE.hm (by omega) (by omega) _⟩

end PlainInit

section PlainFinish

sok_split gdhFinLogModesSOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface) (E : Nat)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (.cons (Shp.unif cap Bk Nk (embedTy simTy))
        (.cons (Shp.unif cap Bk Nk (embedTy paramsTy))
          (.cons (Shp.unif cap Bk Nk (embedTy gdhStateTy))
            (.cons (Shp.unif cap Bk Nk .bool) .nil))))
      (let f := keyIndKFuelsOfBudget S b
       let pa : Var [paramsTy, gdhStateTy, .bool] paramsTy := .zero
       let sm : Var [simTy, paramsTy, gdhStateTy, .bool] simTy := .zero
       mapComp tlSigDdhKeyInd (liftGdhComp (Γ := [simTy, paramsTy, gdhStateTy, .bool])
         (.ite (natEq (paMode (v pa)) (.nat 1))
           (logFindC f.kOff 96 pa sm)
           (.ite (natEq (paMode (v pa)) (.nat 2))
             (logFindC f.kOff 64 pa sm)
             (logFindC f.kOff 128 pa sm)))))
      (Shp.unif cap (Bk + δ) (Nk + δ) (PB 32))
  sok_pre (have h' := h; cases h'; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap Bk Nk E
    using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000 let_split

set_option linter.unreachableTactic false in
sok_split gdhFinFind1SOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface) (E : Nat)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (.cons (Shp.unif cap Bk Nk (embedTy simTy))
        (.cons (Shp.unif cap Bk Nk (embedTy paramsTy))
          (.cons (Shp.unif cap Bk Nk (embedTy gdhStateTy))
            (.cons (Shp.unif cap Bk Nk .bool) .nil))))
      (let f := keyIndKFuelsOfBudget S b
       let pa : Var [paramsTy, gdhStateTy, .bool] paramsTy := .zero
       let sm : Var [simTy, paramsTy, gdhStateTy, .bool] simTy := .zero
       mapComp tlSigDdhKeyInd (liftGdhComp (Γ := [simTy, paramsTy, gdhStateTy, .bool])
         (findMV f.kOff (eMap f.kOff (smLog (v sm)) fun sec => slice32 32 (v sec))
           fun z => ddhQ (paU (v pa)) (paV (v pa)) (v z))))
      (Shp.unif cap (Bk + 8 * E) (Nk + 8 * E) (.opt (PB 32)))
  sok_pre (have h' := h; cases h'; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap Bk Nk E
    using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000 let_split

set_option linter.unreachableTactic false in
sok_split gdhSpkPowsSOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface) (E : Nat)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (.cons (Shp.unif cap (Bk + 8 * E) (Nk + 8 * E) (.opt (PB 32)))
        (.cons (Shp.unif cap Bk Nk (embedTy simTy))
          (.cons (Shp.unif cap Bk Nk (embedTy paramsTy))
            (.cons (Shp.unif cap Bk Nk (embedTy gdhStateTy))
              (.cons (Shp.unif cap Bk Nk .bool) .nil)))))
      (let f := keyIndKFuelsOfBudget S b
       let sm : Var [simTy, paramsTy, gdhStateTy, .bool] simTy := .zero
       mapComp tlSigDdhKeyInd (liftGdhComp
         (spkPowsC S f.kOn (stSpks (smBase
           (v sm (Δ := [.opt (B 32), simTy, paramsTy, gdhStateTy, .bool])))))))
      (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy (.list (.prod (B 32) (B 32)))))
  sok_pre (have h' := h; cases h'; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap (Bk + 8 * E) (Nk + 8 * E) E
    using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000

sok_split gdhFold1BodySOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface) (E : Nat)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy keyIndSessionEntryTy))
        (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
          (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy (.list (.prod (B 32) (B 32)))))
            (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy (.list (.prod (B 32) (B 32)))))
              (.cons (Shp.unif cap (Bk + 8 * E) (Nk + 8 * E) (.opt (PB 32)))
                (.cons (Shp.unif cap Bk Nk (embedTy simTy))
                  (.cons (Shp.unif cap Bk Nk (embedTy paramsTy))
                    (.cons (Shp.unif cap Bk Nk (embedTy gdhStateTy))
                      (.cons (Shp.unif cap Bk Nk .bool) .nil)))))))))
      (let f := keyIndKFuelsOfBudget S b
       let pa : Var [paramsTy, gdhStateTy, .bool] paramsTy := .zero
       let spkPows : Var [.list (.prod (B 32) (B 32)), .opt (B 32), simTy, paramsTy, gdhStateTy,
         .bool] (.list (.prod (B 32) (B 32))) := .zero
       let advPows : Var [.list (.prod (B 32) (B 32)), .list (.prod (B 32) (B 32)), .opt (B 32),
         simTy, paramsTy, gdhStateTy, .bool] (.list (.prod (B 32) (B 32))) := .zero
       let Δf := keyIndSessionEntryTy :: .opt (B 32) :: .list (.prod (B 32) (B 32)) ::
         .list (.prod (B 32) (B 32)) :: .opt (B 32) :: simTy :: paramsTy :: gdhStateTy :: [.bool]
       let s : Var Δf keyIndSessionEntryTy := .zero
       let acc : Var Δf (.opt (B 32)) := .succ .zero
       mapComp tlSigDdhKeyInd (liftGdhComp (Γ := Δf)
         (findMapStepC pa acc (initDh1CandHC S f.kOn spkPows advPows s))))
      (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
  sok_pre (have h' := h; cases h'; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap (Bk + 16 * E) (Nk + 16 * E) 0
    using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000 let_split

sok_split gdhFold2BodySOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface) (E : Nat)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy keyIndRespEntryTy))
        (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
          (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E)
              (embedTy (.list (.prod (.prod .nat .nat) spkBundleEntryTy))))
            (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
              (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy (.list (.prod (B 32) (B 32)))))
                (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy (.list (.prod (B 32) (B 32)))))
                  (.cons (Shp.unif cap (Bk + 8 * E) (Nk + 8 * E) (.opt (PB 32)))
                    (.cons (Shp.unif cap Bk Nk (embedTy simTy))
                      (.cons (Shp.unif cap Bk Nk (embedTy paramsTy))
                        (.cons (Shp.unif cap Bk Nk (embedTy gdhStateTy))
                          (.cons (Shp.unif cap Bk Nk .bool) .nil)))))))))))
      (let f := keyIndKFuelsOfBudget S b
       let pa : Var [paramsTy, gdhStateTy, .bool] paramsTy := .zero
       let spks : Var [.list (.prod (.prod .nat .nat) spkBundleEntryTy), .opt (B 32),
         .list (.prod (B 32) (B 32)), .list (.prod (B 32) (B 32)), .opt (B 32), simTy, paramsTy,
         gdhStateTy, .bool] (.list (.prod (.prod .nat .nat) spkBundleEntryTy)) := .zero
       let Δf := keyIndRespEntryTy :: .opt (B 32) ::
         .list (.prod (.prod .nat .nat) spkBundleEntryTy) :: .opt (B 32) ::
         .list (.prod (B 32) (B 32)) :: .list (.prod (B 32) (B 32)) :: .opt (B 32) ::
         simTy :: paramsTy :: gdhStateTy :: [.bool]
       let r : Var Δf keyIndRespEntryTy := .zero
       let acc : Var Δf (.opt (B 32)) := .succ .zero
       mapComp tlSigDdhKeyInd (liftGdhComp (Γ := Δf)
         (findMapStepC pa acc (respDh1CandC S f.kOn spks r))))
      (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
  sok_pre (have h' := h; cases h'; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap (Bk + 16 * E) (Nk + 16 * E) 0
    using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000 let_split

set_option linter.unreachableTactic false in
sok_split gdhFinTailRetSOK (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bk Nk δ Bm Nm Kio : Nat)
    (A : AnsPred pqSigAndDdhIface) (E : Nat)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A) :
    SOK w sEnc A
      (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
        (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E)
            (embedTy (.list (.prod (.prod .nat .nat) spkBundleEntryTy))))
          (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
            (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy (.list (.prod (B 32) (B 32)))))
              (.cons (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (embedTy (.list (.prod (B 32) (B 32)))))
                (.cons (Shp.unif cap (Bk + 8 * E) (Nk + 8 * E) (.opt (PB 32)))
                  (.cons (Shp.unif cap Bk Nk (embedTy simTy))
                    (.cons (Shp.unif cap Bk Nk (embedTy paramsTy))
                      (.cons (Shp.unif cap Bk Nk (embedTy gdhStateTy))
                        (.cons (Shp.unif cap Bk Nk .bool) .nil))))))))))
      (let f3 : Var [.opt (B 32), .list (.prod (.prod .nat .nat) spkBundleEntryTy),
           .opt (B 32), .list (.prod (B 32) (B 32)), .list (.prod (B 32) (B 32)),
           .opt (B 32), simTy, paramsTy, gdhStateTy, .bool] (.opt (B 32)) := .zero
       mapComp tlSigDdhKeyInd (liftGdhComp
         (Γ := [.opt (B 32), .list (.prod (.prod .nat .nat) spkBundleEntryTy),
           .opt (B 32), .list (.prod (B 32) (B 32)), .list (.prod (B 32) (B 32)),
           .opt (B 32), simTy, paramsTy, gdhStateTy, .bool])
         (.ret (eCaseOpt (v f3) (litB 32 (List.replicate 32 0)) fun z => v z))))
      (Shp.unif cap (Bk + δ) (Nk + δ) (PB 32))
  sok_pre (have h' := h; cases h'; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap (Bk + 16 * E) (Nk + 16 * E) E
    using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000

/-- **Closed plain `SOK` for `(fgKeyInd1KeyGapDhKindAtomicProgH S b).finish` at `pqOpHooks cap`.** -/
theorem gdhFin_sok (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat)
    (hH : (pqOpHooks cap).Sound sEnc) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface) (E : Nat)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
    (bA : Shp Ty.bool) :
    SOK w sEnc A
      (.cons (Shp.unif cap Bk Nk gdh1KeyActiveKindStateTy) (.cons bA .nil))
      (gdhRH S b).finish
      (Shp.unif cap (Bk + δ) (Nk + δ) (PB 32)) := by
  have hCap8 : ∀ t : Ty pqAtomicSig, Ty.maxW pbW t ≤ 65536 →
      Caps w t (Shp.unif cap (Bk + 8 * E) (Nk + 8 * E) t) := fun t ht =>
    caps_of_le w t _ _
      (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) t) (h.hCM t ht)
  have hCap16 : ∀ t : Ty pqAtomicSig, Ty.maxW pbW t ≤ 65536 →
      Caps w t (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) t) := fun t ht =>
    caps_of_le w t _ _
      (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) t) (h.hCM t ht)
  have hCap0 : ∀ t : Ty pqAtomicSig, Ty.maxW pbW t ≤ 65536 →
      Caps w t (Shp.unif cap Bk Nk t) := fun t ht =>
    caps_of_le w t _ _
      (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) t) (h.hCM t ht)
  show SOK w sEnc A _
    (runAt2 (.fst (.fst (.fst .v0))) .v1
      (mapComp tlSigDdhKeyInd (liftGdhComp (gdhFinishKH S (keyIndKFuelsOfBudget S b))))) _
  refine sok_runAt2 (pqOpHooks cap) hH
    (Shp.unif cap Bk Nk (embedTy gdhStateTy))
    (Shp.unif cap Bk Nk Ty.bool)
    trivial (le_refl _ _) (hCap0 _ (by decide))
    trivial trivial trivial ?_
  unfold gdhFinishKH
  dsimp only
  refine sok_bind (Shp.unif cap Bk Nk (embedTy paramsTy))
    (sok_ret (pqOpHooks cap) hH trivial (le_refl (embedTy paramsTy) _))
    (hCap0 _ (by decide)) ?_
  refine sok_bind (Shp.unif cap Bk Nk (embedTy simTy))
    (sok_ret (pqOpHooks cap) hH trivial (le_refl (embedTy simTy) _))
    (hCap0 _ (by decide)) ?_
  refine sok_ite (pqOpHooks cap) hH ?_ ?_
    (gdhFinLogModesSOK w cap B_A S b Bk Nk δ Bm Nm Kio A E h hE hEδ hH hS hA)
  · have h' := h; cases h'; sig_sexpr h cap Bm Nm
  · unfold extractMode0KCH
    dsimp only
    refine sok_bind (Shp.unif cap (Bk + 8 * E) (Nk + 8 * E) (.opt (PB 32)))
      (gdhFinFind1SOK w cap B_A S b Bk Nk δ Bm Nm Kio A E h hE hEδ hH hS hA)
      (hCap8 _ (by decide)) ?_
    refine sok_caseOpt (pqOpHooks cap) hH trivial ?_ ?_
    · refine sok_bind (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E)
          (embedTy (.list (.prod (B 32) (B 32)))))
        (gdhSpkPowsSOK w cap B_A S b Bk Nk δ Bm Nm Kio A E h hE hEδ hH hS hA)
        (hCap16 _ (by decide)) ?_
      refine sok_bind (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E)
          (embedTy (.list (.prod (B 32) (B 32)))))
        (sok_ret (pqOpHooks cap) hH trivial
          (unif_mono cap h.hm (B := Bk) (B' := Bk + 16 * E) (n := Nk) (n' := Nk + 16 * E)
            (by omega) (by omega) (embedTy (.list (.prod (B 32) (B 32))))))
        (hCap16 _ (by decide)) ?_
      refine sok_bind (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
        (sok_foldM_const (pqOpHooks cap) hH
          (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
          (by have := h.hkOn; have := h.hNk; have := h.hn; unfold MainSecurity.Fits;
              have := Nat.min_le_left (keyIndKFuelsOfBudget S b).kOn S.N_dh; omega)
          trivial trivial
          ⟨Nat.zero_le _, Nat.zero_le _⟩
          (sok_cons_le
            (unif_mono cap h.hm (B := Bk) (B' := Bk + 16 * E) (n := Nk) (n' := Nk + 16 * E)
              (by omega) (by omega) (embedTy keyIndSessionEntryTy))
            (gdhFold1BodySOK w cap B_A S b Bk Nk δ Bm Nm Kio A E h hE hEδ hH hS hA))
          (hCap16 _ (by decide)))
        (hCap16 _ (by decide)) ?_
      refine sok_caseOpt (pqOpHooks cap) hH trivial ?_ ?_
      · refine sok_bind (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E)
            (embedTy (.list (.prod (.prod .nat .nat) spkBundleEntryTy))))
          (sok_ret (pqOpHooks cap) hH trivial
            (unif_mono cap h.hm (B := Bk) (B' := Bk + 16 * E) (n := Nk) (n' := Nk + 16 * E)
              (by omega) (by omega) (embedTy (.list (.prod (.prod .nat .nat) spkBundleEntryTy)))))
          (hCap16 _ (by decide)) ?_
        refine sok_bind (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
          (sok_foldM_const (pqOpHooks cap) hH
            (Shp.unif cap (Bk + 16 * E) (Nk + 16 * E) (.opt (PB 32)))
            (by have := h.hkOn; have := h.hNk; have := h.hn; unfold MainSecurity.Fits;
                have := Nat.min_le_left (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot; omega)
            trivial trivial
            ⟨Nat.zero_le _, Nat.zero_le _⟩
            (sok_cons_le
              (unif_mono cap h.hm (B := Bk) (B' := Bk + 16 * E) (n := Nk) (n' := Nk + 16 * E)
                (by omega) (by omega) (embedTy keyIndRespEntryTy))
              (gdhFold2BodySOK w cap B_A S b Bk Nk δ Bm Nm Kio A E h hE hEδ hH hS hA))
            (hCap16 _ (by decide)))
          (hCap16 _ (by decide)) ?_
        exact gdhFinTailRetSOK w cap B_A S b Bk Nk δ Bm Nm Kio A E h hE hEδ hH hS hA
      · exact sok_ret (pqOpHooks cap) hH trivial
          (unif_mono cap h.hm (B := Bk + 16 * E) (B' := Bk + δ) (n := Nk + 16 * E) (n' := Nk + δ)
            (by omega) (by omega) (PB 32))
    · exact sok_ret (pqOpHooks cap) hH trivial
        (unif_mono cap h.hm (B := Bk + 8 * E) (B' := Bk + δ) (n := Nk + 8 * E) (n' := Nk + δ)
          (by omega) (by omega) (PB 32))

end PlainFinish

/-! ## 3. Concrete `KeyInd` parameters -/

@[expose] def sigNk0 (S : Setup) (b : QueryBudget) (n : Nat) : Nat :=
  n + 25769803776 + 8 * b.q_total + S.N_id + S.N_recv + S.N_opk + S.N_no_opk +
    S.N_send_opk + S.N_send_no_opk

@[expose] def gdhIdxCap (S : Setup) (q_on : Nat) : Nat :=
  2 ^ (bits (fgActiveTotalIndexCount S q_on) + 1)

@[expose] def gdhNk0 (S : Setup) (b : QueryBudget) (n : Nat) : Nat :=
  sigNk0 S b n + gdhIdxCap S b.q_on

end Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed
