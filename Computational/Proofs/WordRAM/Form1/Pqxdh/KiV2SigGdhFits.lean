/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangePq -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeUnif -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap1AuthSigCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW -- proof-setup: allow-public-import
import Mathlib.Tactic.NormNum
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GdhAssemblyH
import Computational.Proofs.WordRAM.Compile.GdhResid1SH
import Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit
import Computational.Proofs.WordRAM.Compile.SigAssemblyH
import Computational.Proofs.WordRAM.Compile.SigResid1SH
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.PqT1TightHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms

/-!
# Constant-`Bk` `compFitsW` & `BlobAI` Pullback for `KeyInd` `sig`/`gdh` (`KiV2SigGdhFits`)
-/

public section

set_option autoImplicit false

open scoped ReductionDsl
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename mapComp tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdh1KeyKindInitC initParams1KeyKindC sig1KeyActiveKindStTy sig1KeyKindBaseInit
  sig1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndSentinel_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (keyIndKFuelsOfBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GdhAssemblyH (gdh_arm_c1 gdh_arm_c10 gdh_arm_c11
  gdh_arm_c12 gdh_arm_c13 gdh_arm_c14 gdh_arm_c2 gdh_arm_c3 gdh_arm_c4 gdh_arm_c5 gdh_arm_c6
  gdh_arm_c7 gdh_arm_c8 gdh_arm_c9 gdhσA)
open Computational.Proofs.WordRAM.Compile.GdhResid1SH (gdh_armGlueH gdh_stepSOKH)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat envSat_cons sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK compFitsW_rename wireEval_rename)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks genIfHooks_ansSound
  lenCap)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pbW pqCap pqCap_mono pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (caps_unif_le)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.SigAssembly (sig_arm_c1 sig_arm_c10 sig_arm_c11
  sig_arm_c12 sig_arm_c13 sig_arm_c14 sig_arm_c2 sig_arm_c4 sig_arm_c9)
open Computational.Proofs.WordRAM.Compile.SigAssemblyH (sig_arm_c3H sig_arm_c5H sig_arm_c6H
  sig_arm_c7H sig_arm_c8H)
open Computational.Proofs.WordRAM.Compile.SigResid1SH (sig_armGlueH sig_stepSOKH)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed (gdhFin_sok gdhIdxCap
  gdhInit_sok gdhNk0 keyIndQ_natsLe pqCap_sound pqOpHooks_pqCap_sound sat_unif_of_fits
  sigDdh_smpSound sigNk0)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (CodShort)
open Computational.Proofs.WordRAM.Form1.PqTagCap1AuthSigCaps (sigFinSOK sigInitSOK sigδ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange
  canonAuthSigDdhQuery tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (KiCodShort authDeclAns
  authPullA_authDeclAns_eq compFitsW_canonKiTruncReSamp_of_authQFit
  fits_of_ge64_keyIndAnsCap kiCodShortAns widenRoom_of_ge64_keyIndAnsCap_div9)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (gsupp_mapQueryComp_subset_in
  gsupp_pqSigDdhToAuthC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (declLe_truncE_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (NonRootSigDdhTag
  pqSigDdhToAuthC_queriesIn_nonRoot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts (kiAns kiTruncX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn1 clampPhase1 needsClamp pqSigDdhToAuthR_clampIn1
  redQueriesIn_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped
  two_pow_18_le_keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide keyIndNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open MainSecurity (Fits)
open MainSecurity.RAMBound (RAMWidthOK RAMWordWindow ramQueryIOK ramTime0 ramTimeK
  ramWireMax)
open ReductionDsl (Comp Env Expr Iface Ty Var bits bits_mono pqAtomicOps pqAtomicSig
  pqKeyIndCodec pqSigAndDdhIface)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 activeIdCount
  activeOpkCount activeSendCount activeSendOpkCount activeSpkCount)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps)
open SignalPqxdh.Security (le_stepCostBudget_of_lead_le stepCostBudget
  stepCostBudgetSplitRAM stepCostLead_floor_le)
open SignalPqxdh.Security.RAM (gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit sigWire)
open SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bernoulliRatioGdhC chooseArm2C)
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhFits

open OracleComp
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplitRAM stepCostLead_floor_le
  le_stepCostBudget_of_lead_le)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit
  sigWire)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bernoulliRatioGdhC chooseArm2C)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open SignalPqxdh.AtomicLift (compRename mapComp tlSigDdhKeyInd)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndSentinel_le)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (keyIndKFuelsOfBudget)
open SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Abstract.ShortAnsWitness (encode_prod_len)
open Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)

private abbrev SIf := pqSigAndDdhIface
private abbrev AIf := pqAuthSigAndDdhIface
private abbrev LegS := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
abbrev pb32 : Ty pqAtomicSig := .base (.pbytes 32)
local notation "SComp" => Comp pqAtomicOps pqSigAndDdhIface
abbrev SigSt := sig1KeyActiveKindStTy
abbrev GdhSt := gdh1KeyActiveKindStateTy
local notation "SigP" => sigKeyInd1KeyKindAtomicProgH
local notation "GdhP" => fgKeyInd1KeyGapDhKindAtomicProgH
abbrev kQ (S : Setup) := (pqKeyIndCodec S).Q
abbrev kR (S : Setup) := (pqKeyIndCodec S).R
local notation "kF" => keyIndKFuelsOfBudget
abbrev QFitA {Γ t} (c : SComp Γ t) :=
  compQFit authDeclAns (AuthSigDdhArgLen (2 ^ 32)) (pqSigDdhToAuthC c)
local notation "kG" => keyIndGame
local notation "NIO" => keyIndNIO
abbrev uShp := Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif pqCap
abbrev kiLow (w : ℕ) (hw : 0 < w) {Γ t} (c : SComp Γ t) :=
  reSampC (pqBaseSampFn w hw) (kiTruncX c)
abbrev KiFits (w : ℕ) (hw : 0 < w) {Γ t} (c : SComp Γ t) :=
  compFitsW (I := kiSdJ w hw) w sEnc kiAns (kiLow w hw c)
abbrev KiSupp (w : ℕ) (hw : 0 < w) {Γ t} (c : SComp Γ t) (ρ : Env Γ) :=
  gsupp (kiSdJ w hw) kiAns (wireEval (kiLow w hw c) ρ)

/-! ## §1. `kiCodShortAns` Gsupp Pullback, `compQFit` Bridge, & `BaseFits` Pull -/

private theorem pqBaseSampFn_supp_sub (w : ℕ) (hw : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw s x) ⊆ support (AIf.smp.samp s x) :=
  fun s x => (support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s x)).subset

private theorem gsupp_kiLow_subset_kiCodShort {w : ℕ} (hw : 0 < w) (A : AnsPred AIf) {Γ t}
    (c : SComp Γ t) (ρ : Env Γ) :
    gsupp (kiSdJ w hw) A (wireEval (kiLow w hw c) ρ) ⊆ gsupp SIf kiCodShortAns (wireEval c ρ) := by
  have hT : ∀ {Γ'} (g : AIf.Tag) (e : Expr pqAtomicOps Γ' (AIf.dom g)) ρ' y,
      y ∈ gsupp AIf A (wireEval (truncQ (canonAuthSigDdhQuery tightWidths g e)) ρ') →
      y ∈ gsupp AIf authDeclAns (wireEval (.query g e) ρ') := fun g e ρ' y hy => by
    obtain ⟨a, _, hy'⟩ := mem_gsupp_bind hy
    cases mem_gsupp_pure hy'
    exact mem_gsupp_query authDeclAns g (e.eval ρ') _ fun _ => declLe_truncE_eval _ (.var .zero) (.cons a ρ')
  rw [← authPullA_authDeclAns_eq]
  exact fun _ hv => gsupp_pqSigDdhToAuthC_subset authDeclAns c ρ
    (gsupp_mapQueryComp_subset_in _ NonRootSigDdhTag authDeclAns A
      (fun g hg e ρ' y hy => by
        rcases g with (pt | _) | (m | ⟨⟩)
        · exact hT _ e ρ' y hy
        · exact hg.elim
        · exact hT _ e ρ' y hy
        · exact mem_gsupp_query authDeclAns _ (e.eval ρ') y fun h => h.elim)
      (pqSigDdhToAuthC c) (pqSigDdhToAuthC_queriesIn_nonRoot c) ρ
      (gsupp_reSampC_subset _ (pqBaseSampFn_supp_sub w hw) A _ ρ hv))

private theorem kiCodShortAns_ansSound {B_A : ℕ} (hB : 1 ≤ B_A) :
    (genIfHooks SIf pqCap B_A).AnsSound sEnc kiCodShortAns := by
  refine genIfHooks_ansSound sEnc SIf pqCap pqCap_sound B_A kiCodShortAns fun g _ y hy =>
    ReductionDsl.Ty.fits_mono hB _ _ ?_
  have fp (m : ℕ+) (bs : Bytes) (h : bs.length ≤ m.val) :
      (ReductionDsl.Ty.base (.pbytes m) : Ty pqAtomicSig).Fits 1 bs :=
    (_root_.ReductionDsl.fits_pbytes_iff 0 Empty m 1 bs).mpr (by simpa using h)
  dsimp only [kiCodShortAns, KiCodShort, CodShort] at hy
  rcases g with pt | (_ | ⟨⟩)
  · cases pt with
    | x25519 | x25519Base | pow8 | sigPkGen => exact fp 32 y hy
    | isCanonical | sigVerify _ => trivial
    | sigSign _ => exact fp 64 y hy
    | kemKeyGen => exact ⟨fp 1568 y.1 hy.1, fp 3168 y.2 hy.2⟩
    | kemEncaps => cases y with | none => trivial | some p => exact ⟨fp 32 p.1 (hy p rfl).1, fp 1568 p.2 (hy p rfl).2⟩
    | kemDecaps => cases y with | none => trivial | some s => exact fp 32 s (hy s rfl)
    | hkdfDerive96 _ => exact ⟨fp 32 y.1 hy.1, fp 32 y.2.1 hy.2.1, fp 32 y.2.2 hy.2.2⟩
  · exact fp 64 y hy
  · trivial

private theorem sat_unif_pull_base {B B' N : ℕ} :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      Sat sEnc t (uShp B' N t) v → t.BaseFits B v → Sat sEnc t (uShp B N t) v
  | .base b, v, _, hb => ⟨hb, pqCap_sound b v B hb⟩
  | .unit, _, _, _ | .bool, _, _, _ | .opt _, .none, _, _ => trivial
  | .nat, _, hs, _ => hs
  | .opt t, .some a, hs, hb => sat_unif_pull_base t a hs hb
  | .prod t u, v, hs, hb => ⟨sat_unif_pull_base t v.1 hs.1 hb.1, sat_unif_pull_base u v.2 hs.2 hb.2⟩
  | .sum t _, .inl a, hs, hb => sat_unif_pull_base t a hs hb
  | .sum _ u, .inr b, hs, hb => sat_unif_pull_base u b hs hb
  | .list t, _, hs, hb => ⟨hs.1, fun x hx => sat_unif_pull_base t x (hs.2 x hx) (hb x hx)⟩
  | .tbl t, _, hs, hb => fun i => sat_unif_pull_base t _ (hs i) (hb i)

private theorem qFitA_of_noQ {Γ t} (c : SComp Γ t) (h : QueriesIn (fun _ => False) c) :
    ∀ ρ, QFitA c ρ := by
  induction c with
  | ret _ | sample _ _ => intros; trivial
  | query _ _ => exact h.elim
  | bind _ _ i1 i2 => exact fun ρ => ⟨i1 h.1 ρ, fun _ _ => i2 h.2 _⟩
  | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
      intro ρ; dsimp only [QFitA, pqSigDdhToAuthC, compQFit]
      cases e.eval ρ <;> first | exact i1 h.1 _ | exact i2 h.2 _
  | _ => rename_i ih; intro _; dsimp only [QFitA, pqSigDdhToAuthC, compQFit]; intros; exact ih h _

private theorem queriesIn_false_rename {ι T} {I : Iface (ι := ι) pqAtomicSig T} {Γ Δ t}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t) (h : QueriesIn (fun _ => False) c) :
    QueriesIn (fun _ => False) (compRename ξ c) := by
  induction c generalizing Δ <;> simp_all [compRename, QueriesIn]

private theorem queriesIn_false_mapComp {Γ t} (c : Comp pqxdhOps LegS Γ t)
    (h : QueriesIn (fun _ => False) c) : QueriesIn (fun _ => False) (mapComp tlSigDdhKeyInd c) := by
  induction c with
  | sample s _ => cases s <;> trivial
  | _ => simp_all [mapComp, QueriesIn]

private theorem queriesIn_false_liftGdh {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t)
    (h : QueriesIn (fun _ => False) c) : QueriesIn (fun _ => False) (liftGdhComp c) := by
  induction c <;> simp_all [liftGdhComp, QueriesIn]

private theorem widenRoom_of_ge64_2pow32 {w : ℕ} (hW : RAMWordWindow w) : WidenRoom w (2 ^ 32) := by
  have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hW.1
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hW.2))
    (lt_of_lt_of_le (by norm_num : 16 * 192 * (2 * ((2 ^ 32 + 31) / 32 + 1) + 1) < 2 ^ 64) h64),
    lt_of_lt_of_le (by norm_num : 9 * 2 ^ 32 + 1 < 2 ^ 64) h64⟩

/-! ## §2. Constant-`Bk` Schedule, Unconditional `SigArmHyp`, & Query `Sat` -/

@[expose] def kiCloseBk (n : ℕ) : ℕ := NIO n + 65536
@[expose] def kiCloseBm (n : ℕ) : ℕ := kiCloseBk n + sigδ + 100000
@[expose] def kiCloseKio (n : ℕ) : ℕ := 2048 * kiCloseBm n
@[expose] def kiSigNk (S : Setup) (b : QueryBudget) (n m : ℕ) : ℕ := sigNk0 S b (NIO n) + m * sigδ
@[expose] def kiSigNm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  max (kiCloseKio n) (sigNk0 S b (NIO n) + (b.q_total + 2) * sigδ + 100000)
@[expose] def kiGdhNk (S : Setup) (b : QueryBudget) (n m : ℕ) : ℕ := gdhNk0 S b (NIO n) + m * sigδ
@[expose] def kiGdhNm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  max (kiCloseKio n) (gdhNk0 S b (NIO n) + (b.q_total + 2) * sigδ + 100000)
@[expose] def kiGdhNin (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  NIO n + 17179869184 + 8 * b.q_total + gdhIdxCap S b.q_on

local notation "Bk" => kiCloseBk
local notation "Bm" => kiCloseBm
local notation "Kio" => kiCloseKio

private theorem compFitsW_kiT_of_qFit {w : ℕ} (hW : RAMWordWindow w) {Γ t} (c : SComp Γ t)
    (hR : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c))
    (ρ : Env Γ) (hq : QFitA c ρ) (hFits : compFitsW w sEnc kiCodShortAns c ρ) :
    KiFits w (by have := hW.1; omega) c ρ :=
  compFitsW_canonKiTruncReSamp_of_authQFit (pqBaseSampFn w (by have := hW.1; omega))
    (pqBaseSampFn_supp_sub w (by have := hW.1; omega)) tightWidths (fits_of_ge64_keyIndAnsCap hW.1)
    (widenRoom_of_ge64_keyIndAnsCap_div9 hW.1) (widenRoom_of_ge64_2pow32 hW) c hR ρ hq hFits

private theorem bits_le_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) (hk : 1 ≤ k) : bits x ≤ k := by
  unfold bits
  rcases Nat.eq_zero_or_pos x with rfl | _
  · have : Nat.log 2 0 = 0 := rfl; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h; omega

private theorem ramWidthOK_65_lt {w T n : ℕ} (hw64 : 64 ≤ w) (hO : RAMWidthOK w T n) :
    65 * (T + n + 1) < 2 ^ w :=
  lt_of_le_of_lt (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
    (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((T + n + 1) * (w + 1)))
      (Nat.pow_le_pow_right (by decide) hO))

private theorem kiCloseKio_fits_w {w n : ℕ} (hW : RAMWordWindow w) (hn : n ≤ ramWireMax) :
    opFitsK * w * (Kio n + 1) < 2 ^ w := by
  change n ≤ 2 ^ 20 at hn
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hW.2))
    (lt_of_lt_of_le (by unfold kiCloseKio kiCloseBm kiCloseBk keyIndNIO sigδ; omega : _ < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hW.1))

private theorem pqxdhRAMTimeMin_quad_lin_lb (S : Setup) (b : QueryBudget) (n : ℕ) :
    let mOn := min b.q_on b.q_total
    32637976576 * (mOn * (mOn + 1) + 1) + 268436480 * (b.q_total + 1) ≤
      pqxdhRAMTimeMin S b b.q_ro (NIO n) := by
  dsimp only; set mOn := min b.q_on b.q_total
  have hmOn : mOn ≤ b.q_total := Nat.min_le_right _ _
  have hnIO := two_pow_18_le_keyIndNIO n
  have hio2 : 268436480 * (b.q_total + 1) ≤ 1024 * ((b.q_total + 1) * (NIO n + 1)) := by nlinarith
  have hC : 32637976576 = 2 ^ 16 * 498016 := by decide
  refine le_min ?_ ?_
  · unfold pqxdhRAMTime MainSecurity.RAMBound.ramTime ramTimeK ramQueryIOK ramTime0
    rw [← Form1.PqT1TightHalts.stepCostBudget_eq_RAM]
    have h1 : 498016 * (b.q_total + 1) * (b.q_total + 1) ≤ stepCostBudget S b :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (le_stepCostBudget_of_lead_le stepCostLead_floor_le S b))))
    have hq : 498016 * (mOn * (mOn + 1) + 1) ≤ stepCostBudget S b :=
      (by nlinarith : 498016 * (mOn * (mOn + 1) + 1) ≤ 498016 * (b.q_total + 1) * (b.q_total + 1)).trans h1
    have h2 : 32637976576 * (mOn * (mOn + 1) + 1) ≤ 2 ^ 16 * stepCostBudget S b := by
      rw [hC, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hq
    exact (Nat.add_le_add h2 hio2).trans (Nat.le_add_right _ _)
  · unfold pqxdhRAMTimeSplit MainSecurity.RAMBound.ramTime ramTimeK ramQueryIOK ramTime0
    have hd := stepCostBudgetSplitRAM_decomp S b b.q_ro
    change 587776 * (mOn * (mOn + 1)) + 587776 + 40960 * min b.q_ro b.q_total ≤ _ at hd
    have hq : 498016 * (mOn * (mOn + 1) + 1) ≤ stepCostBudgetSplitRAM S b b.q_ro :=
      (Nat.mul_le_mul_right _ (by decide : 498016 ≤ 587776)).trans
        (by rw [Nat.mul_add, Nat.mul_one]; exact (Nat.le_add_right _ _).trans hd)
    have h2 : 32637976576 * (mOn * (mOn + 1) + 1) ≤ 2 ^ 16 * stepCostBudgetSplitRAM S b b.q_ro := by
      rw [hC, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hq
    exact (Nat.add_le_add h2 hio2).trans (Nat.le_add_right _ _)

private theorem kiClose_sigArmHyp_of_nm {S : Setup} {b : QueryBudget} {w n Bp Np Nk Nm : ℕ}
    (hs : UnboundedSide S b w n) (hBp : Bp ≤ Bk n) (hNp : Np ≤ Nk)
    (hNkNm : Nk + sigδ + 100000 ≤ Nm) (hBN : Kio n ≤ Nm) (hNm : Nm < 2 ^ w)
    (hNk0 : sigNk0 S b (NIO n) ≤ Nk) :
    SigArmHyp w pqCap 64 S b Bp Np (Bk n) Nk sigδ (Bm n) Nm (Kio n) := by
  obtain ⟨hW, _, hn, _, hRW⟩ := hs
  have hKio_lt := kiCloseKio_fits_w hW hn
  have hpow192 : (2 : ℕ) ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hW.2
  have hbNk_le : bits Nk ≤ Bk n := by
    have := bits_le_of_lt_pow (lt_of_le_of_lt (by omega : Nk ≤ Nm) (lt_of_lt_of_le hNm hpow192)) (by decide)
    unfold kiCloseBk keyIndNIO; omega
  have := Nat.min_le_right b.q_on b.q_total; have := Nat.min_le_right b.q_ro b.q_total
  have := Nat.min_le_left (2 * S.N_sess_tot + 2 * b.q_on + b.q_ro) (min b.q_on b.q_total + min b.q_ro b.q_total)
  have hkAvl_le : (kF S b).kAvl ≤ 3 * b.q_total + 1 := by dsimp only [keyIndKFuelsOfBudget]; omega
  have hbAvl_le : bits (kF S b).kAvl ≤ 256 := by
    have h65 := ramWidthOK_65_lt hW.1 hRW; have hlb := pqxdhRAMTimeMin_quad_lin_lb S b n
    refine bits_le_of_lt_pow (lt_of_le_of_lt ?_
      (lt_of_lt_of_le (lt_of_lt_of_le h65 hpow192) (by norm_num : 2 ^ 192 ≤ 2 ^ 256))) (by decide)
    dsimp only at hlb; generalize pqxdhRAMTimeMin S b b.q_ro (NIO n) = T at hlb ⊢
    generalize min b.q_on b.q_total * (min b.q_on b.q_total + 1) = Qon at hlb; omega
  have hCapLt : ∀ x, pbW x ≤ 65536 → pqCap x (Bm n) < 2 ^ w := fun x hx => by
    have h1024 : 2097152 * Bm n + 1024 < 2 ^ w := lt_of_le_of_lt (by
      have := Nat.mul_le_mul_right (Kio n + 1) (Nat.mul_le_mul_left opFitsK hW.1)
      unfold kiCloseKio opFitsK at this ⊢; omega) hKio_lt
    cases x with
    | pbytes _ | bytes _ =>
      have := Nat.mul_le_mul_right (Bm n) hx; simp only [pqCap, lenCap, ReductionDsl.AtomicSort.ioCap, pbW] at this ⊢; omega
    | ghostSt | binSt => simp [pbW] at hx
    | _ => simp only [pqCap, lenCap, ReductionDsl.AtomicSort.ioCap]; omega
  unfold sigNk0 at hNk0; clear hpow192 hRW
  refine ⟨hNm, lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hW.1),
    pqCap_mono, hBp, hNp, by unfold sigδ; decide, by unfold kiCloseBm; omega, hNkNm, hBN,
    by unfold kiCloseBk; omega, caps_unif_le w pqCap (Bm n) Nm pbW 65536 hCapLt hNm,
    fun j hj => lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.succ_le_succ hj)) hKio_lt,
    by unfold kiCloseKio; omega, by unfold kiCloseBk; omega, by unfold kiCloseBk; omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, by omega, ?_, ?_, hbAvl_le, (bits_mono hNp).trans hbNk_le, hbNk_le⟩ <;>
    (dsimp only [keyIndKFuelsOfBudget, avlHeightCap] at hkAvl_le hbAvl_le ⊢; omega)

private theorem kiArmHyp_step {S : Setup} {b : QueryBudget} {w n Bp Np m extra : ℕ}
    (hs : UnboundedSide S b w n) (hm : m ≤ b.q_total)
    (hEx : extra ≤ 16 * (min b.q_on b.q_total * (min b.q_on b.q_total + 1)) + 4)
    (hBp : Bp ≤ Bk n) (hNp : Np ≤ sigNk0 S b (NIO n) + extra + m * sigδ) :
    SigArmHyp w pqCap 64 S b Bp Np (Bk n) (sigNk0 S b (NIO n) + extra + m * sigδ) sigδ
      (Bm n) (max (Kio n) (sigNk0 S b (NIO n) + extra + (b.q_total + 2) * sigδ + 100000)) (Kio n) := by
  refine kiClose_sigArmHyp_of_nm hs hBp hNp ?_ (Nat.le_max_left _ _) ?_ (by omega)
  · have := Nat.mul_le_mul_right sigδ (show m + 1 ≤ b.q_total + 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact (by omega : _ ≤ sigNk0 S b (NIO n) + extra + (b.q_total + 2) * sigδ + 100000).trans (Nat.le_max_right _ _)
  · obtain ⟨hW, _, hn, ⟨h1, h2, h3, h4, h5, h6⟩, hRW⟩ := hs
    refine Nat.max_lt.2 ⟨lt_of_le_of_lt ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_left _ (by unfold opFitsK; have := hW.1; omega))) (kiCloseKio_fits_w hW hn), ?_⟩
    have hlb := pqxdhRAMTimeMin_quad_lin_lb S b n; dsimp only at hlb
    have hEq : sigNk0 S b (NIO n) + extra + (b.q_total + 2) * sigδ + 100000 =
        (S.N_id + S.N_recv + S.N_opk + S.N_no_opk + S.N_send_opk + S.N_send_no_opk) +
          67108872 * b.q_total + 25904121504 + extra + NIO n := by unfold sigNk0 sigδ; ring
    have hB : sigNk0 S b (NIO n) + extra + (b.q_total + 2) * sigδ + 100000 ≤
        2 * pqxdhRAMTimeMin S b b.q_ro (NIO n) + NIO n + 1 := by
      rw [hEq]; generalize min b.q_on b.q_total * (min b.q_on b.q_total + 1) = Q at hEx hlb; omega
    exact lt_of_le_of_lt (hB.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 65))) (ramWidthOK_65_lt hW.1 hRW)

private theorem kiSig_sigArmHyp_step {S : Setup} {b : QueryBudget} {w n Bp Np m : ℕ}
    (hs : UnboundedSide S b w n) (hm : m ≤ b.q_total) (hBp : Bp ≤ Bk n) (hNp : Np ≤ kiSigNk S b n m) :
    SigArmHyp w pqCap 64 S b Bp Np (Bk n) (kiSigNk S b n m) sigδ (Bm n) (kiSigNm S b n) (Kio n) := by
  simpa [kiSigNk, kiSigNm] using kiArmHyp_step (extra := 0) hs hm (Nat.zero_le _) hBp (by simpa [kiSigNk] using hNp)

private theorem kiGdh_sigArmHyp_step {S : Setup} {b : QueryBudget} {w n Bp Np m : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (hm : m ≤ b.q_total)
    (hBp : Bp ≤ Bk n) (hNp : Np ≤ kiGdhNk S b n m) :
    SigArmHyp w pqCap 64 S b Bp Np (Bk n) (kiGdhNk S b n m) sigδ (Bm n) (kiGdhNm S b n) (Kio n) := by
  have h1 : ∀ M, 2 ^ (bits M + 1) ≤ 4 * M + 4 := fun M => by
    rcases Nat.eq_zero_or_pos M with rfl | _
    · decide
    · have := Nat.pow_log_le_self 2 (by omega : M ≠ 0)
      unfold bits; rw [Nat.pow_succ, Nat.pow_succ]; omega
  have h2 : fgActiveTotalIndexCount S b.q_on ≤ 4 * (b.q_on * b.q_on) := by
    dsimp only [fgActiveTotalIndexCount, activeIdCount, activeSpkCount, activeOpkCount,
      activeSendCount, activeSendOpkCount]
    have := Nat.mul_le_mul (Nat.min_le_left b.q_on S.N_id) (Nat.min_le_left b.q_on S.N_spk_tot)
    have := Nat.mul_le_mul (Nat.min_le_left b.q_on S.N_send_tot) (Nat.min_le_left b.q_on S.N_spk_tot)
    have := Nat.mul_le_mul (Nat.min_le_left b.q_on S.N_send_tot) (Nat.min_le_left b.q_on S.N_id)
    have := Nat.mul_le_mul (Nat.min_le_left b.q_on S.N_send_opk_tot) (Nat.min_le_left b.q_on S.N_opk_tot)
    omega
  refine kiArmHyp_step (extra := gdhIdxCap S b.q_on) hs hm ?_ hBp hNp
  rw [Nat.min_eq_left hb.2]; have := h1 (fgActiveTotalIndexCount S b.q_on); unfold gdhIdxCap; nlinarith

private def tyFin32 : Ty pqAtomicSig → Prop
  | .base (.fin M) => M ≤ 2 ^ 32
  | .base (.pbytes _) | .base .pu32 | .unit | .bool => True
  | .base _ => False
  | .opt a => tyFin32 a
  | .prod a b | .sum a b => tyFin32 a ∧ tyFin32 b
  | .nat | .list _ | .tbl _ => False

private theorem fits_of_respLeaf {n : ℕ} :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), tyFin32 t →
      Form1.BlobLenReach.LeafAll (PqCanonKiShcrResClose.RespLeaf 116508) t v → t.Fits (Bk n) v
  | .base b, v, hf, hl => by
      cases b with
      | fin M =>
          change max 1 (bits v.val) ≤ Bk n
          have := bits_le_of_lt_pow (lt_of_lt_of_le v.isLt hf) (by decide)
          unfold kiCloseBk keyIndNIO; omega
      | pbytes m =>
          dsimp only [Form1.BlobLenReach.LeafAll, PqCanonKiShcrResClose.RespLeaf] at hl
          rw [_root_.ReductionDsl.fits_pbytes_iff]
          have hle : v.length ≤ Bk n := by
            unfold kiCloseBk keyIndNIO; split_ifs at hl <;> omega
          exact hle.trans (Nat.le_mul_of_pos_right _ m.pos)
      | pu32 => change 1 ≤ _; unfold kiCloseBk keyIndNIO; omega
      | _ => exact hf.elim
  | .unit, _, _, _ | .bool, _, _, _ | .opt _, none, _, _ => trivial
  | .opt a, some x, hf, hl => fits_of_respLeaf a x hf hl
  | .prod a b, (x, y), hf, hl => ⟨fits_of_respLeaf a x hf.1 hl.1, fits_of_respLeaf b y hf.2 hl.2⟩
  | .sum a _, .inl x, hf, hl => fits_of_respLeaf a x hf.1 hl
  | .sum _ b, .inr y, hf, hl => fits_of_respLeaf b y hf.2 hl
  | .nat, _, hf, _ | .list _, _, hf, _ | .tbl _, _, hf, _ => hf.elim

private theorem keyIndQ_sat_unif_encQ {S : Setup} {n Nk : ℕ} (hn : n ≤ ramWireMax) (hS : SetupFits32 S)
    (hBN : Bk n ≤ Nk) {t : KeyIndQuery S} (hq : ((kG S).encQ t).length ≤ n) :
    Sat sEnc (kQ S) (uShp (Bk n) Nk (kQ S)) ((pqKeyIndCodec S).qenc t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have htf : tyFin32 (kQ S) := by
    simp only [tyFin32, and_true, true_and]
    exact ⟨h1, h1, ⟨h1, h2⟩, ⟨h1, h2, h3⟩, ⟨h1, h5⟩, ⟨h1, h6⟩, ⟨h1, h2, h3⟩, ⟨h1, h2, h4⟩,
      ⟨⟨h1, h5⟩, ⟨h1, h6⟩, ⟨h1, h2, h3⟩, ⟨h1, h2, h4⟩⟩, ⟨⟨h1, h5⟩, ⟨h1, h6⟩, ⟨h1, h2, h3⟩, ⟨h1, h2, h4⟩⟩, ⟨h1, h2⟩⟩
  exact sat_unif_of_fits hBN (kQ S) ((pqKeyIndCodec S).qenc t)
    (fits_of_respLeaf (kQ S) _ htf (PqCanonKiShcrArms.keyIndQ_respLeaf116508 (hq.trans hn)))
    (keyIndQ_natsLe Nk S t)

/-! ## §3. Closed `kiLow` Init, Step, & Finish `compFitsW` + `Sat` Pullbacks -/

local macro "gl" f:ident h:ident c:ident : term =>
  `($f (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _)
    (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _)
    ($c _ pqCap 64 _ _ _ _ sigδ _ _ _ kiCodShortAns $h 1024
    le_rfl (by unfold sigδ; decide) pqOpHooks_pqCap_sound (sigDdh_smpSound 64)
    (kiCodShortAns_ansSound (by decide)) _))
local macro "gl0" f:ident h:ident c:ident : term =>
  `($f (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _)
    (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _)
    ($c _ pqCap 64 _ _ _ _ sigδ _ _ _ kiCodShortAns $h 1024
    le_rfl (by unfold sigδ; decide) pqOpHooks_pqCap_sound _))
local macro "stepGlue" fn:ident f:ident h:ident Nk:term:max c1:ident c2:ident c3:ident c4:ident c5:ident
    c6:ident c7:ident c8:ident c9:ident c10:ident c11:ident c12:ident c13:ident c14:ident : term =>
  `($fn (pqOpHooks pqCap) pqOpHooks_pqCap_sound _ _ rfl
    (.cons (uShp (Bk _) $Nk _) (.cons (uShp (Bk _) $Nk _) .nil)) (uShp (Bk _ + sigδ) ($Nk + sigδ) _) trivial
    (gl $f $h $c1) (gl $f $h $c2) (gl $f $h $c3) (gl $f $h $c4) (gl $f $h $c5) (gl $f $h $c6) (gl $f $h $c7)
    (gl $f $h $c8) (gl $f $h $c9) (gl $f $h $c10) (gl0 $f $h $c11) (gl $f $h $c12) (gl $f $h $c13) (gl $f $h $c14))

private theorem clampFixed_pb32_fitsW {w n : ℕ} (hW : RAMWordWindow w) (hn : n ≤ ramWireMax)
    (pk : Bytes) (hpk : pk.length ≤ NIO n) :
    exprFitsW w sEnc (clampFixedE pb32 (.var .zero)) (.cons pk .nil) ∧
      ValFitsW w sEnc pb32 (pk.take 32) := by
  change n ≤ 2 ^ 20 at hn
  have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hW.1
  have htk : (pk.take 32).length ≤ 32 := List.length_take_le 32 pk
  have hvOut : Fits w (sEnc (S := pqAtomicSig) (.pbytes 32) (pk.take 32)).length := by
    rw [Form1.ByteRange.sEnc_pbytes_length]; exact lt_of_lt_of_le (by omega : _ < 2 ^ 64) h64
  refine ⟨⟨trivial, hvOut, ?_⟩, hvOut⟩
  show opFitsK * w * (((pk.length + 31) / 32 + 1) + (((pk.take 32).length + 31) / 32 + 1) + 1) < 2 ^ w
  refine lt_of_lt_of_le ?_ h64; unfold opFitsK keyIndNIO at *
  have := Nat.div_le_div_right (c := 32) (by omega : pk.length + 31 ≤ 2 ^ 20 + 2 ^ 18 + 31)
  have : ((pk.take 32).length + 31) / 32 ≤ 1 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hW.2) (by omega : _ ≤ 41000)) (by norm_num)

private theorem clampPhase1_kiLow_fits {w : ℕ} (hW : RAMWordWindow w) {rIn out : Ty pqAtomicSig}
    (hn : needsClamp rIn = true) (c : SComp [rIn] out) (x : rIn.denote)
    (hR : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC (clampPhase1 c)))
    (hNoQ : QueriesIn (fun _ => False) c)
    (hcf : exprFitsW w sEnc (clampFixedE rIn (.var .zero)) (.cons x .nil) ∧
      ValFitsW w sEnc rIn (clampFixedVal rIn x))
    {P : out.denote → Prop}
    (hBody : compFitsW w sEnc kiCodShortAns c (.cons (clampFixedVal rIn x) .nil) ∧
      ∀ v ∈ gsupp SIf kiCodShortAns (wireEval c (.cons (clampFixedVal rIn x) .nil)), P v) :
    let hw0 : 0 < w := by have := hW.1; omega
    KiFits w hw0 (clampPhase1 c) (.cons x .nil) ∧
      ∀ v ∈ KiSupp w hw0 (clampPhase1 c) (.cons x .nil), P v := by
  have hNoQ' : QueriesIn (fun _ => False) (clampPhase1 c) := by
    unfold clampPhase1; simp only [hn, ↓reduceIte]; exact ⟨trivial, queriesIn_false_rename renClamp1 c hNoQ⟩
  have hw := wireEval_rename (I := SIf) c renClamp1 (.cons (clampFixedVal rIn x) .nil)
    (.cons (clampFixedVal rIn x) (.cons x .nil)) (fun | .zero => rfl | .succ u' => nomatch u')
  have hf := compFitsW_rename w sEnc kiCodShortAns c renClamp1 (.cons (clampFixedVal rIn x) .nil)
    (.cons (clampFixedVal rIn x) (.cons x .nil)) (fun | .zero => rfl | .succ u' => nomatch u')
  refine ⟨compFitsW_kiT_of_qFit hW _ hR _ (qFitA_of_noQ _ hNoQ' _) ?_, fun v hv => ?_⟩
  · unfold clampPhase1; simp only [hn, ↓reduceIte]
    refine ⟨hcf.1, fun y hy => ?_⟩
    have hy' : y = clampFixedVal rIn x := by
      simpa [clampFixedE_eval, ReductionDsl.Expr.eval, ReductionDsl.Env.get] using mem_gsupp_pure hy
    subst hy'; exact ⟨hcf.2, hf.symm ▸ hBody.1⟩
  · have hv0 := gsupp_kiLow_subset_kiCodShort (by have := hW.1; omega) kiAns (clampPhase1 c) _ hv
    unfold clampPhase1 at hv0
    simp only [hn, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval, ReductionDsl.Expr.eval, ReductionDsl.Env.get, hw] at hv0
    exact hBody.2 v hv0

section
attribute [local irreducible] compFitsW wireEval reSampC kiTruncX

theorem sigH_clampInit_fits_and_sat {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (pk : Bytes) (hpk : ((sigWire (kG S)).cIn.encode pk).length ≤ NIO n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    KiFits w hw0 (clampIn1 (SigP S b)).init (.cons pk .nil) ∧
    ∀ v ∈ KiSupp w hw0 (clampIn1 (SigP S b)).init (.cons pk .nil),
      Sat sEnc SigSt (uShp (Bk n) (kiSigNk S b n 0) SigSt) v.2 := by
  have hpkLen : pk.length ≤ NIO n := by
    change (MainSecurity.BitCodec.encode pk).length ≤ _ at hpk; rw [Native.PqLay.bytes_encode_length] at hpk; omega
  have hBody := sigInitSOK w pqCap 64 S b 1 1 (Bk n) (kiSigNk S b n 0) sigδ (Bm n) (kiSigNm S b n)
    (Kio n) kiCodShortAns
    (kiSig_sigArmHyp_step (Bp := 1) (Np := 1) hs (Nat.zero_le _) (by unfold kiCloseBk; omega)
      (by unfold kiSigNk sigNk0; omega))
    (by have := keyIndSentinel_le S b; unfold kiSigNk sigNk0; omega)
    (by have : activeSigBudget S b ≤ b.q_total := Nat.min_le_left _ _; unfold kiSigNk sigNk0; omega)
    pqOpHooks_pqCap_sound (.cons (pk.take 32) .nil) (envSat_cons sEnc (sat_unif_of_fits (Nat.le_refl 1)
      pb32 (pk.take 32) ((_root_.ReductionDsl.fits_pbytes_iff 0 Empty 32 1 (pk.take 32)).mpr (by simp)) trivial) trivial)
  exact clampPhase1_kiLow_fits hs.1 (rIn := pb32) rfl (sig1KeyKindInitC S b) pk
    (pqSigDdhToAuthR_clampIn1 _ ▸ redQueriesIn_clampIn1 _ _ (sigKH_toAuth_inRange S b)).init
    ⟨queriesIn_false_mapComp _ (by unfold sig1KeyKindBaseInit; dsimp only; split_ifs <;> trivial), trivial⟩
    (clampFixed_pb32_fitsW hs.1 hs.2.2.1 pk hpkLen) ⟨hBody.1, fun v hv => (hBody.2 v hv).2⟩

theorem gdhH_clampInit_fits_and_sat {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (uv : Bytes × Bytes)
    (huv : ((gdhWire (kG S)).cIn.encode uv).length ≤ NIO n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    KiFits w hw0 (clampIn1 (GdhP S b)).init (.cons uv .nil) ∧
    ∀ v ∈ KiSupp w hw0 (clampIn1 (GdhP S b)).init (.cons uv .nil),
      Sat sEnc GdhSt (uShp (Bk n) (kiGdhNk S b n 0) GdhSt) v.2 := by
  have huvLen : uv.1.length ≤ NIO n ∧ uv.2.length ≤ NIO n := by
    change (MainSecurity.BitCodec.encode uv).length ≤ _ at huv
    rw [encode_prod_len, Native.PqLay.bytes_encode_length, Native.PqLay.bytes_encode_length] at huv; omega
  have h1 := clampFixed_pb32_fitsW hs.1 hs.2.2.1 uv.1 huvLen.1
  have h2 := clampFixed_pb32_fitsW hs.1 hs.2.2.1 uv.2 huvLen.2
  obtain ⟨U, hsok, hUle⟩ := gdhInit_sok w pqCap pqOpHooks_pqCap_sound 64 S b 256 (kiGdhNin S b n)
    (Bk n) (kiGdhNk S b n 0) sigδ (Bm n) (kiGdhNm S b n) (Kio n) kiCodShortAns
    (kiGdh_sigArmHyp_step hs hb (Nat.zero_le _) le_rfl le_rfl) (by unfold kiCloseBk; omega)
    (by unfold kiGdhNin kiGdhNk gdhNk0 sigNk0; omega) (by unfold kiGdhNin; omega)
    (by show gdhIdxCap S b.q_on ≤ kiGdhNin S b n; unfold kiGdhNin; omega)
    (by have := keyIndSentinel_le S b; unfold kiGdhNin; omega)
    (by have : activeSigBudget S b ≤ b.q_total := Nat.min_le_left _ _; unfold kiGdhNin; omega)
    (sigDdh_smpSound 64) (kiCodShortAns_ansSound (by decide))
    (uShp 256 (kiGdhNin S b n) (.prod pb32 pb32)) (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _)
  rw [show gdhσA pqCap (Bk n) (kiGdhNk S b n 0) sigδ 0 = uShp (Bk n) (kiGdhNk S b n 0) GdhSt by
    dsimp only [gdhσA]; simp] at hUle
  have hBody := hsok (.cons (uv.1.take 32, uv.2.take 32) .nil) (envSat_cons sEnc
    (sat_unif_of_fits (by unfold kiGdhNin; omega) (.prod pb32 pb32) (uv.1.take 32, uv.2.take 32)
      ⟨(_root_.ReductionDsl.fits_pbytes_iff 0 Empty 32 256 _).mpr ((List.length_take_le 32 uv.1).trans (by decide)),
       (_root_.ReductionDsl.fits_pbytes_iff 0 Empty 32 256 _).mpr ((List.length_take_le 32 uv.2).trans (by decide))⟩
      ⟨trivial, trivial⟩) trivial)
  have hCh {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {α : PT} (w1 w2 : ℕ)
      {c1 c2 : ∀ {Δ'} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α}
      (h1 : ∀ {Δ'} [Ext Γ₁ Δ'], QueriesIn (fun _ => False) (@c1 Δ' _))
      (h2 : ∀ {Δ'} [Ext Γ₁ Δ'], QueriesIn (fun _ => False) (@c2 Δ' _)) :
      QueriesIn (fun _ => False) (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2) := by
    unfold chooseArm2C bernoulliRatioGdhC
    split_ifs <;> simp [QueriesIn, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sIndex,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, h1, h2]
  have hNoQ : QueriesIn (fun _ => False) (gdh1KeyKindInitC S b) := by
    refine ⟨queriesIn_false_mapComp _ ⟨trivial, queriesIn_false_liftGdh _ ?_, trivial, trivial⟩, trivial⟩
    unfold initParams1KeyKindC; dsimp only
    by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
    · simp only [h0, ↓reduceIte]; trivial
    · simp only [h0, ↓reduceIte]
      refine hCh _ _ (fun {_} [_] => hCh _ _ ?_ ?_) (fun {_} [_] => hCh _ _ ?_ ?_) <;>
        (intro _ _; split_ifs <;> simp [QueriesIn, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sIndex,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase])
  exact clampPhase1_kiLow_fits hs.1 (rIn := .prod pb32 pb32) rfl (gdh1KeyKindInitC S b) uv
    (pqSigDdhToAuthR_clampIn1 _ ▸ redQueriesIn_clampIn1 _ _ (gdhKH_toAuth_inRange S b)).init hNoQ
    ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ ⟨hBody.1, fun v hv => sat_mono sEnc _ _ _ v.2 hUle (hBody.2 v hv).2⟩

end

private theorem step_fits_and_pull_of_sok {S : Setup} {w n : ℕ} {stTy : Ty pqAtomicSig} {Nk : ℕ}
    (hW : RAMWordWindow w) (hn : n ≤ ramWireMax) (hS : SetupFits32 S) (hBN : Bk n ≤ Nk)
    (c : SComp [stTy, kQ S] (.prod (kR S) stTy))
    (hR : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c))
    (hSok : SOK w sEnc kiCodShortAns (.cons (uShp (Bk n) Nk stTy) (.cons (uShp (Bk n) Nk (kQ S)) .nil))
      c (uShp (Bk n + sigδ) (Nk + sigδ) (.prod (kR S) stTy)))
    (s : stTy.denote) (t : KeyIndQuery S) (hq : ((kG S).encQ t).length ≤ n)
    (hSat : Sat sEnc stTy (uShp (Bk n) Nk stTy) s)
    (hQFit : QFitA c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (hBaseOut : ∀ v ∈ KiSupp w (by have := hW.1; omega) c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)),
      stTy.BaseFits (Bk n) v.2) :
    let hw0 : 0 < w := by have := hW.1; omega
    KiFits w hw0 c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ∧
    ∀ v ∈ KiSupp w hw0 c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)),
      Sat sEnc stTy (uShp (Bk n) (Nk + sigδ) stTy) v.2 := by
  have hE := hSok (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
    (envSat_cons sEnc hSat (envSat_cons sEnc (keyIndQ_sat_unif_encQ hn hS hBN hq) trivial))
  exact ⟨compFitsW_kiT_of_qFit hW c hR _ hQFit hE.1,
    fun v hv => sat_unif_pull_base stTy v.2
      (hE.2 v (gsupp_kiLow_subset_kiCodShort (by have := hW.1; omega) kiAns c _ hv)).2 (hBaseOut v hv)⟩

theorem sigH_step_fits_and_pull {S : Setup} {b : QueryBudget} {w n m : ℕ}
    (hs : UnboundedSide S b w n) (hm : m < b.q_total) (s : SigSt.denote) (t : KeyIndQuery S)
    (hq : ((kG S).encQ t).length ≤ n) (hSat : Sat sEnc SigSt (uShp (Bk n) (kiSigNk S b n m) SigSt) s)
    (hQFit : QFitA (SigP S b).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (hBaseOut : ∀ v ∈ KiSupp w (by have := hs.1.1; omega) (SigP S b).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)), SigSt.BaseFits (Bk n) v.2) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    KiFits w hw0 (SigP S b).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ∧
    ∀ v ∈ KiSupp w hw0 (SigP S b).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)),
      Sat sEnc SigSt (uShp (Bk n) (kiSigNk S b n (m + 1)) SigSt) v.2 := by
  have hArm := kiSig_sigArmHyp_step hs (Nat.le_of_lt hm) le_rfl le_rfl
  rw [show kiSigNk S b n (m + 1) = kiSigNk S b n m + sigδ by unfold kiSigNk; ring]
  exact step_fits_and_pull_of_sok hs.1 hs.2.2.1 hs.2.2.2.1 (by unfold kiCloseBk kiSigNk sigNk0; omega) _
    (sigKH_toAuth_inRange S b).handle
    (stepGlue sig_stepSOKH sig_armGlueH hArm (kiSigNk S b n m) sig_arm_c1 sig_arm_c2 sig_arm_c3H sig_arm_c4 sig_arm_c5H
      sig_arm_c6H sig_arm_c7H sig_arm_c8H sig_arm_c9 sig_arm_c10 sig_arm_c11 sig_arm_c12 sig_arm_c13 sig_arm_c14)
    s t hq hSat hQFit hBaseOut

theorem gdhH_step_fits_and_pull {S : Setup} {b : QueryBudget} {w n m : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (hm : m < b.q_total)
    (s : GdhSt.denote) (t : KeyIndQuery S) (hq : ((kG S).encQ t).length ≤ n)
    (hSat : Sat sEnc GdhSt (uShp (Bk n) (kiGdhNk S b n m) GdhSt) s)
    (hQFit : QFitA (GdhP S b).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (hBaseOut : ∀ v ∈ KiSupp w (by have := hs.1.1; omega) (GdhP S b).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)), GdhSt.BaseFits (Bk n) v.2) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    KiFits w hw0 (GdhP S b).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ∧
    ∀ v ∈ KiSupp w hw0 (GdhP S b).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)),
      Sat sEnc GdhSt (uShp (Bk n) (kiGdhNk S b n (m + 1)) GdhSt) v.2 := by
  have hArm := kiGdh_sigArmHyp_step hs hb (Nat.le_of_lt hm) le_rfl le_rfl
  rw [show kiGdhNk S b n (m + 1) = kiGdhNk S b n m + sigδ by unfold kiGdhNk; ring]
  exact step_fits_and_pull_of_sok hs.1 hs.2.2.1 hs.2.2.2.1 (by unfold kiCloseBk kiGdhNk gdhNk0 sigNk0; omega) _
    (gdhKH_toAuth_inRange S b).handle
    (stepGlue gdh_stepSOKH gdh_armGlueH hArm (kiGdhNk S b n m) gdh_arm_c1 gdh_arm_c2 gdh_arm_c3 gdh_arm_c4 gdh_arm_c5
      gdh_arm_c6 gdh_arm_c7 gdh_arm_c8 gdh_arm_c9 gdh_arm_c10 gdh_arm_c11 gdh_arm_c12 gdh_arm_c13 gdh_arm_c14)
    s t hq hSat hQFit hBaseOut

theorem sigH_fin_fits {S : Setup} {b : QueryBudget} {w n m : ℕ}
    (hs : UnboundedSide S b w n) (hm : m ≤ b.q_total) (s : SigSt.denote) (c₀ : Bool)
    (hSat : Sat sEnc SigSt (uShp (Bk n) (kiSigNk S b n m) SigSt) s) :
    KiFits w (by have := hs.1.1; omega) (SigP S b).finish (.cons s (.cons c₀ .nil)) :=
  compFitsW_kiT_of_qFit hs.1 _ (sigKH_toAuth_inRange S b).finish _
    (qFitA_of_noQ _ (by dsimp only [sigKeyInd1KeyKindAtomicProgH]; exact ⟨trivial, trivial, trivial⟩) _)
    (sigFinSOK w pqCap 64 S b (Bk n) (kiSigNk S b n m) sigδ (Bm n) (kiSigNm S b n)
      (Kio n) kiCodShortAns (kiSig_sigArmHyp_step hs hm le_rfl le_rfl) pqOpHooks_pqCap_sound
      (.cons s (.cons c₀ .nil)) (envSat_cons sEnc hSat (envSat_cons sEnc trivial trivial))).1

theorem gdhH_fin_fits {S : Setup} {b : QueryBudget} {w n m : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (hm : m ≤ b.q_total)
    (s : GdhSt.denote) (c₀ : Bool) (hSat : Sat sEnc GdhSt (uShp (Bk n) (kiGdhNk S b n m) GdhSt) s)
    (hQFit : QFitA (GdhP S b).finish (.cons s (.cons c₀ .nil))) :
    KiFits w (by have := hs.1.1; omega) (GdhP S b).finish (.cons s (.cons c₀ .nil)) :=
  compFitsW_kiT_of_qFit hs.1 _ (gdhKH_toAuth_inRange S b).finish _ hQFit
    (gdhFin_sok w pqCap pqOpHooks_pqCap_sound 64 S b (Bk n) (kiGdhNk S b n m) sigδ (Bm n)
      (kiGdhNm S b n) (Kio n) kiCodShortAns 1024 (kiGdh_sigArmHyp_step hs hb hm le_rfl le_rfl)
      le_rfl (by unfold sigδ; decide) (sigDdh_smpSound 64) (kiCodShortAns_ansSound (by decide)) ()
      (.cons s (.cons c₀ .nil)) (envSat_cons sEnc hSat (envSat_cons sEnc trivial trivial))).1

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhFits
