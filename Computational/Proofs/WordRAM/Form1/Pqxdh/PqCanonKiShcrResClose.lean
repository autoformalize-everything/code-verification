/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim2 -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.ElfNative -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRangePq
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer

/-! # Core Invariants, `KiShcrWidthHyps`, `NoDhSecretsKeyInd`, & `RespLeaf` (`PqCanonKiShcrResClose`) -/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndCoreFuels
  shcrKindFinishC shcrKindStTy)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len
  encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (AvoidsDhSecrets compNoDhB_sound
  containsDhSecretsB envAvoidsDh_of_all)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (gsupp_canonAuthPrimReSamp_subset
  nativeAnsAG_const_eq nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimC
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_anyML_mono
  gsupp_consumeFirstML_mono gsupp_findML_mono gsupp_foldML_mono gsupp_iterM_mono
  gsupp_mapML_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide (fits_of_ramWidthOK
  pqxdhRAMTimeMin_ge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE_eval clampFixedVal
  clampFixedVal_of_not_needsClamp clampPhase1 clampPhase3 needsClamp
  pqPrimToAuthC_clampPhase1 pqPrimToAuthC_clampPhase3 queriesIn_clampPhase1
  queriesIn_clampPhase3 renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide keyIndNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd
  flatSer_time_bits_noNat_le noDhSecretsKeyInd_of_avoidsDh pbSer pbSer_bits regLen_ge13)
open MainSecurity (Fits)
open MainSecurity.RAMBound (RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicSort Comp Env Iface PB Ty bits drKeyT hdrT pqAtomicOps pqAtomicSig
  pqKeyIndCodec pqPrimIface)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32)
open SignalPqxdh.Costed (pqAuthPrimIface)
open SignalPqxdh.Security.RAM (ramWireMin)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose

open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicSort Comp Env Iface PB Ty bits drKeyT hdrT
  pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (ramWireMin)
open SignalPqxdh.AtomicLift (embedTy)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindResumeCH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndCoreFuels
  shcrKindFinishC shcrKindStTy)

@[expose] def primPullA (A : AnsPred pqAuthPrimIface) : AnsPred pqPrimIface :=
  fun pt x y => A (.inl pt) x y

theorem gsupp_pqPrimToAuthC (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ) :
    gsupp pqAuthPrimIface A (wireEval (pqPrimToAuthC c) ρ) =
      gsupp pqPrimIface (primPullA A) (wireEval c ρ) := by
  induction c with
  | ret _ => rfl
  | sample _ _ =>
    ext y
    simp only [pqPrimToAuthC, wireEval, RoBothAvlReach.gsupp_coins_eq]
  | query pt e =>
    ext y
    exact ⟨fun hy => Compile.QueryG.mem_gsupp_query _ pt (e.eval ρ) y (gsupp_query_inr_subset A (.inl pt) _ hy),
      fun hy => Compile.QueryG.mem_gsupp_query A (.inl pt) (e.eval ρ) y (gsupp_query_inr_subset (primPullA A) pt _ hy)⟩
  | bind _ _ i1 i2 =>
    ext y
    simp only [pqPrimToAuthC, wireEval, RoBothAvlReach.mem_gsupp_bind_iff, i1, i2]
  | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    dsimp only [pqPrimToAuthC, wireEval]; cases e.eval ρ <;> first | exact i1 _ | exact i2 _
  | iter _ _ _ ih =>
    dsimp only [pqPrimToAuthC, wireEval]
    exact Set.Subset.antisymm (gsupp_iterM_mono _ A (fun _ => (ih _).subset) _ _)
      (gsupp_iterM_mono A _ (fun _ => (ih _).symm.subset) _ _)
  | findM _ _ _ ih =>
    dsimp only [pqPrimToAuthC, wireEval]
    exact Set.Subset.antisymm (gsupp_findML_mono _ A (fun _ => (ih _).subset) _)
      (gsupp_findML_mono A _ (fun _ => (ih _).symm.subset) _)
  | anyM _ _ _ ih =>
    dsimp only [pqPrimToAuthC, wireEval]
    exact Set.Subset.antisymm (gsupp_anyML_mono _ A (fun _ => (ih _).subset) _)
      (gsupp_anyML_mono A _ (fun _ => (ih _).symm.subset) _)
  | mapM _ _ _ ih =>
    dsimp only [pqPrimToAuthC, wireEval]
    exact Set.Subset.antisymm (gsupp_mapML_mono _ A (fun _ => (ih _).subset) _)
      (gsupp_mapML_mono A _ (fun _ => (ih _).symm.subset) _)
  | consumeFirstM _ _ _ _ ih =>
    dsimp only [pqPrimToAuthC, wireEval]
    exact Set.Subset.antisymm (gsupp_consumeFirstML_mono _ A _ (fun _ => (ih _).subset) _)
      (gsupp_consumeFirstML_mono A _ _ (fun _ => (ih _).symm.subset) _)
  | foldM _ _ _ _ ih =>
    dsimp only [pqPrimToAuthC, wireEval]
    exact Set.Subset.antisymm (gsupp_foldML_mono _ A (fun _ _ => (ih _).subset) _ _)
      (gsupp_foldML_mono A _ (fun _ _ => (ih _).symm.subset) _ _)

theorem wireEval_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) (x : rIn.denote) :
    wireEval (clampPhase1 c) (.cons x .nil) = wireEval c (.cons (clampFixedVal rIn x) .nil) := by
  unfold clampPhase1
  cases hn : needsClamp rIn with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn]
  | true =>
    simp only [↓reduceIte, wireEval, pure_bind, clampFixedE_eval, _root_.ReductionDsl.Expr.eval, ReductionDsl.Env.get]
    exact Compile.NatRangeCut.wireEval_rename c renClamp1 _ _ fun | .zero => rfl | .succ v' => nomatch v'

theorem wireEval_clampPhase3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : rIn2.denote) :
    wireEval (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) =
      wireEval c (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil))) := by
  unfold clampPhase3
  cases hn : needsClamp rIn2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn]
  | true =>
    simp only [↓reduceIte, wireEval, pure_bind, clampFixedE_eval, _root_.ReductionDsl.Expr.eval, ReductionDsl.Env.get]
    exact Compile.NatRangeCut.wireEval_rename c renClamp3 _ _
      fun | .zero | .succ .zero | .succ (.succ .zero) => rfl | .succ (.succ (.succ v)) => nomatch v

theorem gsupp_canonKiPrim_subset {w : ℕ} (hw0 : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (hR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c)) (ρ : Env Γ) :
    gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA cap)
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))) ρ) ⊆
      gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA cap)) (wireEval c ρ) := by
  have hsub := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0)
    (fun s x => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)).subset)
    tightWidths (fun _ => cap) (fun _ => le_rfl) (pqPrimToAuthC c) hR ρ
  simp only [nativeAnsAG_reSamp_eq, nativeAnsAG_const_eq] at hsub
  exact hsub.trans (gsupp_pqPrimToAuthC (pqAuthPrimAnsBridge.nativeAnsA cap) c ρ).subset

theorem shcrKH_clampPhase1_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC (clampPhase1 (shcr1KeyKindInitC S b))) :=
  pqPrimToAuthC_clampPhase1 _ ▸ (queriesIn_clampPhase1 _ _).mpr (shcrKH_toAuth_inRange S b).init

theorem shcrKH_clampPhase3_resume_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b))) :=
  pqPrimToAuthC_clampPhase3 _ ▸ (queriesIn_clampPhase3 _ _).mpr (shcrKH_toAuth_inRange S b).resume

theorem shcrKH_clampPhase3_finish_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths)
      (pqPrimToAuthC (clampPhase3 (shcrKindFinishC (keyIndCoreFuels S b).M_on))) :=
  pqPrimToAuthC_clampPhase3 _ ▸ (queriesIn_clampPhase3 _ _).mpr (shcrKH_toAuth_inRange S b).finish

@[expose] def kiShcrNBase (S : Setup) (b : QueryBudget) : ℕ :=
  max (max (_root_.SignalPqxdh.activeSpkCount S b.q_on) (_root_.SignalPqxdh.activeSendCount S b.q_on))
    (30 * b.q_total + 2 ^ 34)

@[expose] def kiShcrNTop (S : Setup) (b : QueryBudget) : ℕ :=
  kiShcrNBase S b + 100000 * (b.q_total + 2)

structure KiShcrWidthHyps (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop where
  win : RAMWordWindow w
  wire_min : ramWireMin ≤ n
  setup32 : SetupFits32 S
  widthOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n)) (keyIndNIO n)
  clamped_or_w66 : PqCanonRes.KeyIndBudgetClamped b ∨ 66 ≤ w

theorem KiShcrWidthHyps.ofUnboundedSide {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : PqCanonRes.KeyIndBudgetClamped b) : KiShcrWidthHyps S b w n :=
  ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2, Or.inl hb⟩

theorem KiShcrWidthHyps.hw64 {S : Setup} {b : QueryBudget} {w n : ℕ} (h : KiShcrWidthHyps S b w n) : 64 ≤ w := h.win.1
theorem KiShcrWidthHyps.hw192 {S : Setup} {b : QueryBudget} {w n : ℕ} (h : KiShcrWidthHyps S b w n) : w ≤ 192 := h.win.2

private theorem KiShcrWidthHyps.time_bounds {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    1024 * (b.q_total + 1) * (2 ^ 18 + 1) ≤ pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) ∧
    Fits w (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n)) := by
  have := pqxdhRAMTimeMin_ge S b b.q_ro (keyIndNIO n)
  have := Nat.mul_le_mul_left (1024 * (b.q_total + 1)) (show 2 ^ 18 + 1 ≤ keyIndNIO n + 1 by
    dsimp only [keyIndNIO]
    omega)
  have := Nat.le_mul_of_pos_right (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1)
    (show 0 < w + 1 by omega)
  exact ⟨by nlinarith, fits_of_ramWidthOK h.widthOK (by omega)⟩

theorem KiShcrWidthHyps.bits_roCap_le_165 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : bits (keyIndCoreFuels S b).roCap ≤ 165 := by
  obtain ⟨_, hFit⟩ := h.time_bounds
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h.hw192
  have := Nat.min_le_right b.q_ro b.q_total
  have := Nat.min_le_right b.q_on b.q_total
  dsimp only [Fits, keyIndCoreFuels] at hFit ⊢
  exact bits_le_of_lt_two_pow (by decide) (by omega)

theorem KiShcrWidthHyps.fits_kiShcrNTop {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : Fits w (kiShcrNTop S b + 1) := by
  obtain ⟨_, hTFit⟩ := h.time_bounds
  have hw64 := h.hw64
  rcases h.clamped_or_w66 with hcl | hw66
  · have hbase : kiShcrNBase S b = 30 * b.q_total + 2 ^ 34 :=
      max_eq_right (max_le ((Nat.min_le_left _ _).trans hcl.2 |>.trans (by omega))
        ((Nat.min_le_left _ _).trans hcl.2 |>.trans (by omega)))
    have := Nat.mul_le_mul (show 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) ≤
        2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 by omega) (show 65 ≤ w + 1 by omega)
    exact fits_of_ramWidthOK h.widthOK (by
      unfold kiShcrNTop
      rw [hbase]
      omega)
  · obtain ⟨f1, f2, _, _, f5, f6⟩ := h.setup32
    have h1 : _root_.SignalPqxdh.activeSpkCount S b.q_on ≤ 2 ^ 64 :=
      (Nat.min_le_right _ _).trans ((Nat.mul_le_mul f1 f2).trans (by decide))
    have := Nat.mul_le_mul f1 f5
    have := Nat.mul_le_mul f1 f6
    have h2 : _root_.SignalPqxdh.activeSendCount S b.q_on ≤ 2 ^ 65 :=
      (Nat.min_le_right _ _).trans (by
        dsimp only [_root_.SignalPqxdh.Setup.N_send_tot, _root_.SignalPqxdh.Setup.N_send_opk_tot,
          _root_.SignalPqxdh.Setup.N_send_no_opk_tot]
        omega)
    have hpow65 : 2 ^ 65 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2w : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
      rw [← Nat.mul_two, ← Nat.pow_succ, show (w - 1).succ = w by omega]
    dsimp only [Fits, kiShcrNTop, kiShcrNBase] at hTFit ⊢
    generalize 2 ^ (w - 1) = P at hpow65 h2w
    generalize 2 ^ w = Q at hTFit h2w ⊢
    omega

theorem KiShcrWidthHyps.fits_valLev_consts {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    Fits w (9 * (4000000 + 10 * 116509) + 512) ∧
    Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * 116509 + 16) + 1)) := by
  have := h.hw192
  have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h.hw64
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 h.hw192)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (by omega : w + 4000000 + 10 * 116509 + 16 ≤ 4000000 + 10 * 116509 + 208)) 1)
  unfold Fits opFitsK
  exact ⟨by omega, by omega⟩

theorem KiShcrWidthHyps.widenRoom_valLev {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    WidenRoom w (1000000 + 2 * 116509) ∧ WidenRoom w (keyIndAnsCap / 9) := by
  have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h.hw64
  have := Nat.mul_le_mul_right (2 * ((2 ^ 50 + 31) / 32 + 1) + 1) (Nat.mul_le_mul_left opFitsK h.hw192)
  have hw50 : WidenRoom w (2 ^ 50) := by
    unfold WidenRoom Fits opFitsK at *
    exact ⟨by omega, by omega⟩
  exact ⟨hw50.mono (by decide), hw50.mono (by unfold keyIndAnsCap; decide)⟩

theorem KiShcrWidthHyps.widenRoom_nIO {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : WidenRoom w (keyIndNIO n) := by
  have := h.hw64
  have := pqxdhRAMTimeMin_ge S b b.q_ro (keyIndNIO n)
  have : keyIndNIO n + 1 ≤ (b.q_total + 1) * (keyIndNIO n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨fits_of_ramWidthOK h.widthOK (by
      unfold opFitsK
      have : (keyIndNIO n + 31) / 32 ≤ keyIndNIO n + 1 := by omega
      nlinarith),
    fits_of_ramWidthOK h.widthOK (by nlinarith)⟩

private theorem noDh_of_gsupp {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ)
    (hΓ : Γ.all (fun ty => !containsDhSecretsB ty) = true)
    (hB : Form1.AuthNoDhSecrets.compNoDhB c = true) {v : t.denote}
    (hv : v ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) (wireEval c ρ)) :
    AvoidsDhSecrets t v :=
  compNoDhB_sound (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
    (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) c ρ
    (envAvoidsDh_of_all (fun ty ht => (Bool.not_eq_true' _).mp (List.all_eq_true.mp hΓ ty ht)) ρ) hB v hv

theorem kiShcr_noDh_pre (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    {r : ((pqKeyIndCodec S).R).denote} {s' : shcrKindStTy.denote}
    (hv : Sum.inl (r, s') ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (wireEval (canonKiShcrHR2 S b w hw0).handlePre (.cons s (.cons q .nil)))) :
    NoDhSecretsKeyInd r :=
  noDhSecretsKeyInd_of_avoidsDh r (noDh_of_gsupp _ _ rfl (PqTagCapLeavesClosed.shcrKH_noDh_handlePre S b)
    (gsupp_canonKiPrim_subset hw0 keyIndAnsCap _ (shcrKH_toAuth_inRange S b).handlePre _ hv)).2.1

attribute [local irreducible] shcr1KeyKindResumeCH in
theorem kiShcr_noDh_res (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote}
    {pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote} (y : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      NoDhSecretsKeyInd v.1 := fun v hv =>
  noDhSecretsKeyInd_of_avoidsDh v.1 (noDh_of_gsupp (shcr1KeyKindResumeCH S b) _ rfl
    (PqTagCapLeavesClosed.shcrKH_noDh_resume S b)
    (wireEval_clampPhase3 (shcr1KeyKindResumeCH S b) s pv y ▸
      gsupp_canonKiPrim_subset hw0 keyIndAnsCap (clampPhase3 (shcr1KeyKindResumeCH S b))
        (shcrKH_clampPhase3_resume_inRange S b) (.cons s (.cons pv (.cons y .nil))) hv)).2.1

theorem kiShcr_noDh_post (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    {v : (((pqKeyIndCodec S).R).prod shcrKindStTy).denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (wireEval (canonKiShcrHR2 S b w hw0).handlePost (.cons s (.cons q .nil)))) :
    NoDhSecretsKeyInd v.1 :=
  noDhSecretsKeyInd_of_avoidsDh v.1 (noDh_of_gsupp _ _ rfl (PqTagCapLeavesClosed.shcrKH_noDh_handlePost S b)
    (gsupp_canonKiPrim_subset hw0 keyIndAnsCap _ (shcrKH_toAuth_inRange S b).handlePost _ hv)).2.1

@[expose] def RespLeaf (B : ℕ) : (b : AtomicSort) → ReductionDsl.AtomicSort.den 0 Empty b → Prop
  | .pbytes m, x | .bytes m, x => if m.val = 1568 then x.length ≤ max 1568 B else x.length ≤ B
  | _, _ => True

theorem pbSer_time_le_any (w : ℕ) (k : ℕ+) {π : List Bool} (hπ : π.length ≤ 1) (x : Bytes) :
    (pbSer w k π).time x ≤ 24 * (9 * x.length + 2) + 46 := by
  have hf := flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 (PB k) trivial trivial π x
  change (pbSer w k π).time x ≤ 24 * ((pbSer w k π).bits x).length +
    DslBitCodecProofs.tyNodes (PB k) * (2 * (π.length + DslBitCodecProofs.tyNodes (PB k)) + 42) at hf
  rw [pbSer_bits, encode_bytes_len] at hf
  dsimp only [DslBitCodecProofs.tyNodes] at hf
  omega

theorem keyIndRdec_encode_len_le_of_respLeaf_tight {B : ℕ} {S : Setup} (t : KeyIndQuery S)
    {r : ((pqKeyIndCodec S).R).denote} (hno : NoDhSecretsKeyInd r)
    (hB : LeafAll (RespLeaf B) ((pqKeyIndCodec S).R) r) :
    (MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤
      45 * B + 9 * max 1568 B + 200 := by
  have := le_max_right 1568 B
  have hu32 : ∀ u : UInt32, (MainSecurity.BitCodec.encode u).length = 32 := fun _ => List.length_ofFn
  have hidx : ∀ idx ≤ 10, (MainSecurity.BitCodec.encode idx).length ≤ 12 := fun idx _ => by
    have := encode_nat_len_le idx
    have := Nat.log_lt_of_lt_pow (by omega) (show idx + 1 < 2 ^ 4 by omega)
    omega
  have hdrLen : ∀ h : (hdrT (ℓ := 0) (Pt := Empty)).denote, LeafAll (RespLeaf B) _ h →
      (MainSecurity.BitCodec.encode (_root_.ReductionDsl.hdrOfV (ℓ := 0) (Pt := Empty) h)).length ≤
        18 * B + 9 * max 1568 B + 110 :=
    fun ⟨(ik : Bytes), (ek : Bytes), (spkId : UInt32), (opk? : Option UInt32), (kId : UInt32),
        (kCt : Bytes)⟩ hh => by
      have hop : (MainSecurity.BitCodec.encode opk?).length ≤ 33 := by
        cases opk? with
        | none => decide
        | some o => change (true :: MainSecurity.BitCodec.encode o).length ≤ 33; rw [List.length_cons, hu32]
      have : ik.length ≤ B ∧ ek.length ≤ B ∧ kCt.length ≤ max 1568 B := ⟨hh.1, hh.2.1, hh.2.2.2.2.2⟩
      change (MainSecurity.BitCodec.encode ik ++ MainSecurity.BitCodec.encode ek ++ MainSecurity.BitCodec.encode spkId ++
        MainSecurity.BitCodec.encode opk? ++ MainSecurity.BitCodec.encode kId ++ MainSecurity.BitCodec.encode kCt).length ≤ _
      simp only [List.length_append, encode_bytes_len, hu32]; omega
  have dkLen : ∀ dk : (drKeyT (ℓ := 0) (Pt := Empty)).denote, LeafAll (RespLeaf B) _ dk →
      (MainSecurity.BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk)).length ≤
        27 * B + 10 := fun ⟨(rk : Bytes), (ck : Bytes), (pk : Bytes)⟩ hd => by
    have : rk.length ≤ B ∧ ck.length ≤ B ∧ pk.length ≤ B := ⟨hd.1, hd.2.1, hd.2.2⟩
    change (MainSecurity.BitCodec.encode rk ++ MainSecurity.BitCodec.encode ck ++ MainSecurity.BitCodec.encode pk).length ≤ _
    simp only [List.length_append, encode_bytes_len]; omega
  have h1 (idx : ℕ) (a : Bytes) (hi : idx ≤ 10) (_ : a.length ≤ B) :
      (MainSecurity.BitCodec.encode idx ++ MainSecurity.BitCodec.encode a).length ≤ 45 * B + 9 * max 1568 B + 200 := by
    have := hidx idx hi; rw [List.length_append, encode_bytes_len]; omega
  have h2 (idx : ℕ) (a b : Bytes) (hi : idx ≤ 10) (_ : a.length ≤ B) (_ : b.length ≤ B) :
      ((MainSecurity.BitCodec.encode idx ++ MainSecurity.BitCodec.encode a) ++ MainSecurity.BitCodec.encode b).length ≤
        45 * B + 9 * max 1568 B + 200 := by
    have := hidx idx hi
    simp only [List.length_append, encode_bytes_len]; omega
  rcases r with ⟨⟩ | ⟨a, b⟩ | pk | ⟨a, b⟩ |
    ⟨(ikB : Bytes), (spkId : UInt32), (spkB : Bytes), (spkSig : Bytes),
      (opkB? : Option (UInt32 × Bytes)), (pqspkId : UInt32), (pqspkB : Bytes), (pqspkSig : Bytes)⟩ |
    hdr | ⟨dk, hdr⟩ | ⟨⟩ | dk | _ | sk
  · exact (hidx 0 (by decide)).trans (by omega)
  · exact h2 1 a b (by decide) hB.1 hB.2
  · exact h1 2 pk (by decide) hB
  · exact h2 3 a b (by decide) hB.1 hB.2
  · have h4 : (MainSecurity.BitCodec.encode opkB?).length ≤ 9 * B + 35 := by
      rcases opkB? with _ | ⟨oid, opk⟩
      · exact (by decide : (MainSecurity.BitCodec.encode (none : Option (UInt32 × Bytes))).length ≤ 1).trans (by omega)
      · have : opk.length ≤ B := hB.2.2.2.2.1.2
        change (true :: (MainSecurity.BitCodec.encode oid ++ MainSecurity.BitCodec.encode opk)).length ≤ _
        simp only [List.length_cons, List.length_append, encode_bytes_len, hu32]
        omega
    have := hidx 4 (by decide)
    have : ikB.length ≤ B ∧ spkB.length ≤ B ∧ spkSig.length ≤ B ∧
        pqspkB.length ≤ max 1568 B ∧ pqspkSig.length ≤ B :=
      ⟨hB.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2⟩
    change (MainSecurity.BitCodec.encode (4 : ℕ) ++ (MainSecurity.BitCodec.encode ikB ++ MainSecurity.BitCodec.encode spkId ++
      MainSecurity.BitCodec.encode spkB ++ MainSecurity.BitCodec.encode spkSig ++ MainSecurity.BitCodec.encode opkB? ++
      MainSecurity.BitCodec.encode pqspkId ++ MainSecurity.BitCodec.encode pqspkB ++ MainSecurity.BitCodec.encode pqspkSig)).length ≤ _
    simp only [List.length_append, encode_bytes_len, hu32]; omega
  · have := hidx 5 (by decide); have := hdrLen hdr hB
    change (MainSecurity.BitCodec.encode (5 : ℕ) ++
      MainSecurity.BitCodec.encode (_root_.ReductionDsl.hdrOfV (ℓ := 0) (Pt := Empty) hdr)).length ≤ _
    rw [List.length_append]; omega
  · have := hidx 6 (by decide); have := dkLen dk hB.1; have := hdrLen hdr hB.2
    change ((MainSecurity.BitCodec.encode (6 : ℕ) ++
      MainSecurity.BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk)) ++
      MainSecurity.BitCodec.encode (_root_.ReductionDsl.hdrOfV (ℓ := 0) (Pt := Empty) hdr)).length ≤ _
    simp only [List.length_append]; omega
  · exact (hidx 7 (by decide)).trans (by omega)
  · have := hidx 8 (by decide); have := dkLen dk hB
    change (MainSecurity.BitCodec.encode (8 : ℕ) ++
      MainSecurity.BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk)).length ≤ _
    rw [List.length_append]; omega
  · exact hno.elim
  · exact h1 10 sk (by decide) hB

theorem keyIndRdec_encode_len_le_of_respLeaf {B : ℕ} {S : Setup} (t : KeyIndQuery S)
    {r : ((pqKeyIndCodec S).R).denote} (hno : NoDhSecretsKeyInd r)
    (hB : LeafAll (RespLeaf B) ((pqKeyIndCodec S).R) r) :
    (MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤
      54 * B + 18 * max 1568 B + 200 :=
  (keyIndRdec_encode_len_le_of_respLeaf_tight t hno hB).trans (by omega)

theorem keyIndRdec_honest_encode_len_le {S : Setup} {n : ℕ} (hn : ramWireMin ≤ n)
    (t : KeyIndQuery S) {r : ((pqKeyIndCodec S).R).denote}
    (hno : NoDhSecretsKeyInd r) (hB : LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) r) :
    (MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ n := by
  have hl := keyIndRdec_encode_len_le_of_respLeaf t hno hB
  have : 54 * 64 + 18 * max 1568 64 + 200 ≤ ramWireMin := by unfold ramWireMin; decide
  omega

theorem pair_bytes_sum_le_of_encode {x : Bytes × Bytes} {B : ℕ}
    (h : (MainSecurity.BitCodec.encode x).length ≤ B) : 9 * (x.1.length + x.2.length) ≤ B := by
  change (MainSecurity.BitCodec.encode x.1 ++ MainSecurity.BitCodec.encode x.2).length ≤ B at h
  rw [List.length_append, encode_bytes_len, encode_bytes_len] at h
  omega

theorem pair_bytes_len_le_of_encode {x : Bytes × Bytes} {B : ℕ}
    (h : (MainSecurity.BitCodec.encode x).length ≤ B) : x.1.length ≤ B ∧ x.2.length ≤ B :=
  let _ := pair_bytes_sum_le_of_encode h
  ⟨by omega, by omega⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
