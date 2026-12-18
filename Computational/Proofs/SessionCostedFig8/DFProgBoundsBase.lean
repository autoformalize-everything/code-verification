/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8WeightedParts -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.SessionCostedFig8.ProgBoundsDefs
import Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
import Computational.Proofs.SessionCostedFig8.SizeWSimp
import Computational.Proofs.ReductionDsl.CostWBounds
import Computational.Proofs.GameHop.ReductionDsl.CostUB
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Cost Bounds for Atomic `DeliverForge` Reductions

Proves `GRedBounded` within `ratchetCostBudget` for the compiled atomic `DeliverForge` reductions
(`challSimDFAtomicProg`, `redCKAAuthDFAtomicProg`, `redPRNGAuthDFAtomicProg`, and
`redFSAuthDFAtomicProg`).-/

public section

namespace Computational.Proofs.SessionCostedFig8.DFProgBoundsBase

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction bits reductionSizeBudget
  AtomicUnifBase atomicSig atomicFig8Ops atomicFig8Ops_sizeHonest atomicSamplers_sizeHonest
  atomicSig_ioCapSound atomicFig8Ops_noTbl)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (smOpC smSampC smQueryC ckaOpC ckaSampC
  ckaQueryC prngQueryC fsQueryC)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound compCostW_le_of_parts
  bits_le_add_one)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW
  compilePureAuxRed_totalCost_le compilePureAuxRed_totalQueries_le)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed_gRedBounded)
open Computational.Proofs.SessionCostedFig8.Bundles (exprSizeW compSizeW smOpS smSampS smQueryS
  ckaOpS ckaSampS ckaQueryS)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded
  bits_B0_le_ratchetCostBudget bits_le_ratchetCostBudget_of_le_linear
  bits_qep_le_ratchetCostBudget cInTransitE_sizeW_le commitEC_sizeW_le compSizeW_bind
  compSizeW_caseSum compSizeW_ret compSizeW_sample exprSizeW_bool exprSizeW_fst exprSizeW_inl
  exprSizeW_inr exprSizeW_pair exprSizeW_snd exprSizeW_unit exprSizeW_v0 exprSizeW_v1
  exprSizeW_var hooksCKAC_sizeBounded hooksFSC_sizeBounded hooksPRNGC_sizeBounded
  implEC_sizeW_le initCKAEStateC_sizeW_le initFSEStateC_sizeW_le initPRNGEStateC_sizeW_le
  modeCfgEC_injectFullE_sizeW pureEngineExprs_sizeW_le size_le_ratchetSizeBudget
  vRecvC_sizeW_le)

section DFWrappers

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt)

local notation "Fig8Msg" => LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ
local notation "Fig8Ct" => ℕ × LibsignalCiphertextWithSalt32
local notation "Fig8DDH" => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "Fig8SS" => CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)
local notation "Fig8RS" => CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "Fig8SpecDF" => CryptoGames.SM.specDF (Fig8St Pt) Fig8Msg (BitVec 256) (Fig8C Pt)
local notation "Fig8CkaCodecDF" => CryptoGames.CKA.ckaSMCodecDF (BitVec 256) Fig8DDH (BitVec 256)
  Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct
local notation "Fig8PrngCodecDF" => CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) Fig8DDH
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct

omit [SampleableType Pt] in
private theorem compileDFAtomic_gRedBounded_core
    {S : Sig} {O : Ops S} {ι_s ι_q : Type} {T_s : OracleSpec ι_s} {T_q : OracleSpec ι_q}
    {I : Iface S (unifSpec + T_s)} {Cd : _root_.ReductionDsl.GameCodec S T_q}
    {I_t : Iface (atomicSig ℓ Pt) (unifSpec + T_s)}
    {C_t : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) T_q}
    {auxT : Ty (atomicSig ℓ Pt)}
    (B : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle S (atomicSig ℓ Pt)
      O (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I I_t auxT)
    (A : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxAdapters B.fSort
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Cd C_t auxT
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O I T_q Cd .unit .unit .bool .bool)
    (dfltAIn : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] .unit)
    (dfltR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] C_t.R)
    (dfltOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] .bool)
    (opC : O.Op → ℕ) (sampC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    (opS : O.Op → ℕ) (sampS : I.smp.Samp → ℕ) (qS : I.Tag → ℕ)
    (q qep qOut : ℕ)
    (hparts : compCostW opC sampC qC R.init + compCostW opC sampC qC R.finish + 100000 ≤
        fig8AtomicStepBound q qep ∧
      compCostW opC sampC qC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : compSizeW opS sampS qS R.init + compSizeW opS sampS qS R.handle +
        compSizeW opS sampS qS R.finish + 520 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (hOpC : ℓ < 10 ^ 6 → ∀ o, (B.opMacro o).cost + 1 ≤ opC o)
    (hSampC : ∀ s, (B.sampMacro s).cost + 2 ≤ sampC s)
    (hQC : ℓ < 10 ^ 6 → ∀ g, (B.queryMacro g).cost + 2 ≤ qC g)
    (hOpS : ∀ o, (B.opMacro o).size + 1 ≤ opS o)
    (hSampS : ∀ s, (B.sampMacro s).size + 2 ≤ sampS s)
    (hQS : ∀ g, (B.queryMacro g).size + 2 ≤ qS g)
    (hSampQ : ∀ s, (B.sampMacro s).queries (fun _ => 1) (fun _ => 0) ≤ 0)
    (hQQ : ∀ g, (B.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hAdC : A.splitIn.cost + A.adaptAIn.cost + A.adaptAOut.cost + A.adaptOut.cost ≤ 50000 ∧
      A.adaptQ.cost + A.adaptR.cost + C_t.codecCost ≤ 100000)
    (hAdS : A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
      A.adaptAOut.size + A.adaptOut.size ≤ 446)
    (hU : I_t.uCost ≤ 200000)
    (hDfltC : (dfltAIn.cost + 3) + (dfltOut.cost + 1) ≤ 100000 ∧
      max I_t.uCost (dfltR.cost + 3 + C_t.codecCost) ≤ 200000)
    (hDfltS : (dfltAIn.size + 3) + (dfltR.size + 3) + (dfltOut.size + 1) ≤ reductionSizeBudget)
    (hS : _root_.ReductionDsl.SampSizeHonest I_t.smp)
    (hIO : _root_.ReductionDsl.IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I_t C_t) :
    GRedBounded
      (Computational.Proofs.ReductionDsl.MacroLift.guardRed (ℓ < 10 ^ 6)
        (Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxRed B A R)
        dfltAIn dfltR dfltOut)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  refine guardRed_gRedBounded _ _ _ _ _ _ q qOut _ (fun hℓ => ?_) ?_ (fun _ => ?_) ?_
    (fun _ => ?_) (atomicFig8Ops_sizeHonest ℓ Pt C Dh encPt encT lam) hS
    (atomicSig_ioCapSound ℓ Pt) (atomicFig8Ops_noTbl ℓ Pt C Dh encPt encT lam) hIO
  · exact (compilePureAuxRed_totalCost_le B A R opC sampC qC (hOpC hℓ) hSampC (hQC hℓ) q).trans
      (ProgBoundsDefs.compiled_le_ratchetCostBudget hparts.1 hparts.2 hAdC.1 hU hAdC.2)
  · exact ProgBoundsDefs.dummy_le_ratchetCostBudget hDfltC.1 hDfltC.2
  · exact (Bundles.compilePureAuxRed_size_le B A R opS sampS qS hOpS hSampS hQS).trans (by omega)
  · exact hDfltS
  · exact (compilePureAuxRed_totalQueries_le B A R _ _ _ _ hSampQ hQQ q).trans hQ

local macro "df_ad_cost" : tactic =>
  `(tactic| exact ⟨by
      have := Bundles.fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      simp only [Expr.cost]
      omega,
    by
      have := Bundles.fig8AdaptQDF_cost ℓ Pt C Dh encPt encT lam
      have := Bundles.fig8AdaptRDF_cost ℓ Pt C Dh encPt encT lam
      simp
      omega⟩)

local macro "df_ad_size" : tactic =>
  `(tactic| (
      have := Bundles.fig8SplitIn_size ℓ Pt C Dh encPt encT idOf lam
      have := Bundles.fig8AdaptQDF_size ℓ Pt C Dh encPt encT lam
      have := Bundles.fig8AdaptRDF_size ℓ Pt C Dh encPt encT lam
      simp only [Expr.size]
      omega))

set_option maxRecDepth 100000 in
theorem compileSmDFAtomic_gRedBounded
    (R : CostedReduction (Bundles.fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIfaceDF Unit (Fig8St Pt) Unit Fig8Msg (BitVec 256) Unit (Fig8C Pt))
      Fig8SpecDF
      (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit Fig8Msg (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW smOpC smSampC smQueryC R.init +
        compCostW smOpC smSampC smQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : compSizeW smOpS smSampS smQueryS R.init + compSizeW smOpS smSampS smQueryS R.handle +
      compSizeW smOpS smSampS smQueryS R.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  unfold Bundles.compileSmDFAtomic
  refine compileDFAtomic_gRedBounded_core ℓ Pt C Dh encPt encT lam _ _ R _ _ _
    smOpC smSampC smQueryC smOpS smSampS smQueryS q qep qOut hparts hSize hQ
    (fun _ o => by
      have := Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr_cost ℓ Pt C Dh encPt encT lam
      have := Computational.Proofs.ReductionDsl.Fig8Atomic.smEqCtExpr_cost ℓ Pt C Dh encPt encT lam
      have := Computational.Proofs.ReductionDsl.Fig8Atomic.smBlankExpr_cost ℓ Pt C Dh encPt encT lam
      cases o <;> simp only [Bundles.smDFPureAuxBundle, Bundles.smOpMacro, smOpC, Expr.cost] <;> omega)
    (fun s => by
      cases s <;> simp [Bundles.smDFPureAuxBundle, Bundles.smDFSampMacro, smSampC, Comp.cost, Expr.cost])
    (fun hℓ g => by cases g <;> simp [smQueryC, Comp.cost, Expr.cost] <;> omega)
    (Bundles.smOpMacro_size_le ℓ Pt C Dh encPt encT lam)
    (fun s => by
      cases s <;> simp [Bundles.smDFPureAuxBundle, Bundles.smDFSampMacro, smSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [smQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.smDFPureAuxBundle, Bundles.smDFSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries])
    (by df_ad_cost) (by df_ad_size) (by simp) ⟨by simp [Expr.cost], by simp [Expr.cost]⟩
    (by simp [Expr.size, reductionSizeBudget]) (atomicSamplers_sizeHonest ℓ Pt) (by session_io)

set_option maxRecDepth 100000 in
theorem compileCkaDFAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.CKA.ckaIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))) Fig8SpecDF Fig8CkaCodecDF .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC ckaQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC ckaQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC ckaQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.init +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.handle +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  unfold Bundles.compileCkaDFAtomic
  exact compileDFAtomic_gRedBounded_core ℓ Pt C Dh encPt encT lam _ _ R _ _ _
    (ckaOpC B0) ckaSampC ckaQueryC (ckaOpS B0) ckaSampS ckaQueryS q qep qOut hparts hSize hQ
    (fun hℓ => ProgBoundsDefs.ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0)
    (fun s => by
      cases s <;>
        simp [Bundles.ckaPureAuxBundle, Bundles.ckaSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun _ g => by cases g <;> simp [ckaQueryC, Comp.cost, Expr.cost])
    (Bundles.ckaOpMacro_size_le ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s => by
      cases s <;> simp [Bundles.ckaPureAuxBundle, Bundles.ckaSampMacro, ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.ckaPureAuxBundle, Bundles.ckaSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) (by df_ad_cost) (by df_ad_size)
    (by simp) ⟨by simp [Expr.cost], by simp [Expr.cost]⟩
    (by simp [Expr.size, reductionSizeBudget]) (atomicSamplers_sizeHonest ℓ Pt) (by session_io)

set_option maxRecDepth 100000 in
theorem compilePrngDFAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.prngIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))) Fig8SpecDF Fig8PrngCodecDF .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC prngQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC prngQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC prngQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.init +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.handle +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  unfold Bundles.compilePrngDFAtomic
  exact compileDFAtomic_gRedBounded_core ℓ Pt C Dh encPt encT lam _ _ R _ _ _
    (ckaOpC B0) ckaSampC prngQueryC (ckaOpS B0) ckaSampS ckaQueryS q qep qOut hparts hSize hQ
    (fun hℓ => ProgBoundsDefs.ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0)
    (fun s => by
      cases s <;>
        simp [Bundles.prngPureAuxBundle, Bundles.prngSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun _ g => by cases g <;> simp [prngQueryC, Comp.cost, Expr.cost])
    (Bundles.ckaOpMacro_size_le ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s => by
      cases s <;> simp [Bundles.prngPureAuxBundle, Bundles.prngSampMacro, ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.prngPureAuxBundle, Bundles.prngSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) (by df_ad_cost) (by df_ad_size)
    (by simp) ⟨by simp [Expr.cost], by simp [Expr.cost]⟩
    (by simp [Expr.size, reductionSizeBudget]) (atomicSamplers_sizeHonest ℓ Pt) (by session_io)

set_option maxRecDepth 100000 in
theorem compileFsDFAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))) Fig8SpecDF Fig8PrngCodecDF .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC fsQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC fsQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC fsQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.init +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.handle +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  unfold Bundles.compileFsDFAtomic
  exact compileDFAtomic_gRedBounded_core ℓ Pt C Dh encPt encT lam _ _ R _ _ _
    (ckaOpC B0) ckaSampC fsQueryC (ckaOpS B0) ckaSampS ckaQueryS q qep qOut hparts hSize hQ
    (fun hℓ => ProgBoundsDefs.ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0)
    (fun s => by
      cases s <;>
        simp [Bundles.fsPureAuxBundle, Bundles.fsSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun hℓ g => by cases g <;> simp [fsQueryC, Comp.cost, Expr.cost] <;> omega)
    (Bundles.ckaOpMacro_size_le ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s => by
      cases s <;> simp [Bundles.fsPureAuxBundle, Bundles.fsSampMacro, ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.fsPureAuxBundle, Bundles.fsSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) (by df_ad_cost) (by df_ad_size)
    (by simp) ⟨by simp [Expr.cost], by simp [Expr.cost]⟩
    (by simp [Expr.size, reductionSizeBudget]) (atomicSamplers_sizeHonest ℓ Pt) (by session_io)

end DFWrappers

section DFSMParts

open Computational.Proofs.ReductionDsl.Fig8SourceCosts (v1_cost bits_succ_le)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (compExcessUB)

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local notation "simInitCDF'" => CryptoGames.SM.simInitCDF (init := init) (send := send)
  (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK)
  (stOK := stOK) (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
  (sampRCoins := sampRCoins)
local notation "simHandleCDF'" => CryptoGames.SM.simHandleCDF (init := init) (send := send)
  (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK)
  (stOK := stOK) (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
  (sampRCoins := sampRCoins)
local notation "challSimDFProg'" => CryptoGames.SM.challSimDFProg (init := init) (send := send)
  (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK)
  (stOK := stOK) (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
  (sampRCoins := sampRCoins)

private theorem simHandleCDF_cost_le (K qep : ℕ) :
    (simHandleCDF' K 3 qep).cost ≤ 20 * bits qep + 1800 * K + 17000 := by
  rdsl_ub!

set_option maxRecDepth 200000 in
private theorem simHandleCDF_excessUB_le (K qep : ℕ) :
    compExcessUB smOpC smSampC smQueryC (simHandleCDF' K 3 qep) ≤ 200 * K + 800000 := by
  rdsl_ub!

private theorem challSimDFProg_parts_le (q qep : ℕ) :
    let P := challSimDFProg' q 3 qep
    compCostW smOpC smSampC smQueryC P.init + compCostW smOpC smSampC smQueryC P.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro P
  have hi : compCostW smOpC smSampC smQueryC P.init ≤ 700 :=
    compCostW_le_of_parts (a := 200) (b := 500)
      (by dsimp only [P, CryptoGames.SM.challSimDFProg]; rdsl_ub!)
      (by dsimp only [P, CryptoGames.SM.challSimDFProg]; rdsl_ub!) (by omega)
  have hf : compCostW smOpC smSampC smQueryC P.finish ≤ 20 :=
    compCostW_le_of_parts (a := 10) (b := 0)
      (by simp only [P, CryptoGames.SM.challSimDFProg, Comp.cost, v1_cost]; decide)
      (by simp only [P, CryptoGames.SM.challSimDFProg, rdsl_excess]; decide) (by omega)
  have hh : compCostW smOpC smSampC smQueryC P.handle ≤ 20 * bits qep + 2000 * q + 1017030 :=
    compCostW_le_of_parts (simHandleCDF_cost_le q qep) (simHandleCDF_excessUB_le q qep) (by omega)
  refine ⟨(Nat.add_le_add_right (Nat.add_le_add hi hf) 100000).trans
    (ProgBoundsDefs.const_le_fig8AtomicStepBound (by decide)),
    (Nat.add_le_add_right hh 200000).trans ?_⟩
  exact (le_of_eq (by ring)).trans (ProgBoundsDefs.linear_le_fig8AtomicStepBound (k := 20)
    (a := 2000) (b := 1215030) (q := q) (qep := qep) (by decide) (by decide) (by decide))

set_option maxRecDepth 200000 in
private theorem simHandleCDF_sizeW_le (K qep : ℕ) :
    compSizeW smOpS smSampS smQueryS (simHandleCDF' K 3 qep) ≤
      50 * bits K + 30 * bits qep + 20000 := by
  have hqep1 := bits_succ_le qep
  rdsl_ub!

set_option maxRecDepth 100000 in
private theorem challSimDFProg_size_le (q qep : ℕ) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := challSimDFProg' q 3 qep
    compSizeW smOpS smSampS smQueryS P.init + compSizeW smOpS smSampS smQueryS P.handle +
      compSizeW smOpS smSampS smQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro P
  have hi : compSizeW smOpS smSampS smQueryS P.init ≤ 1000 := by
    dsimp only [P, CryptoGames.SM.challSimDFProg]
    rdsl_ub!
  have hh : compSizeW smOpS smSampS smQueryS P.handle ≤
      50 * bits q + 30 * bits qep + 20000 := simHandleCDF_sizeW_le q qep
  have hf : compSizeW smOpS smSampS smQueryS P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.challSimDFProg]
    simp only [compSizeW_ret, exprSizeW_v1, Nat.reduceAdd]
    omega
  have hbq : bits q ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  exact size_le_ratchetSizeBudget (C₀ := 25000) (C₁ := 80) (by decide) (by decide) (by omega)

end DFSMParts

section DFEngineParts

open _root_.CryptoGames.SM.Construction (Header Mode healEpoch)
open _root_.CryptoGames.SM.Engine (HooksC esTy vpTblTy modeCfgEC deliverForgeEC implECDF authOutE)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded bits_succ_le
  bits_le_bits_qep_add cInTransitE_cost_le cCompContainsE_cost_le vRecvC_cost_le
  cTrivialE_cost_le commitEC_cost_le modeCfgEC_injectFullE_cost_le v0_cost v1_cost
  implEC_cost_le authOutE_cost_le initCKAEStateC_cost_le initPRNGEStateC_cost_le
  initFSEStateC_cost_le hooksCKAC_costBounded hooksPRNGC_costBounded
  hooksFSC_costBounded_linear)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (exprExcessUB compExcessUB
  compCostW_le_cost_add_excessUB HooksExcessBounded cInTransitE_excessUB vRecvC_excessUB_le
  commitEC_excessUB_le modeCfgEC_injectFullE_excessUB implEC_excessUB_le pureEngineExprs_excessUB
  hooksCKAC_excessBounded hooksPRNGC_excessBounded hooksFSC_excessBounded
  initCKAEStateC_excessUB_le initPRNGEStateC_excessUB_le initFSEStateC_excessUB_le
  exprExcessUB_v0 exprExcessUB_v1 exprExcessUB_bool exprExcessUB_fst exprExcessUB_pair
  exprExcessUB_unit compExcessUB_ret compExcessUB_bind)

private theorem targetsL_getD_le {Δ t : ℕ} {tL : Option ℕ}
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses Δ t) :
    tL.getD 0 ≤ t := by
  simp only [CryptoGames.SM.admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range] at htL
  rcases htL with rfl | ⟨l, hl, rfl⟩
  · simp
  · simp only [Option.getD_some]
    omega

private theorem healEpoch_le_of_getD_le {t : ℕ} {tL : Option ℕ} (h : tL.getD 0 ≤ t) :
    healEpoch tL ≤ t + 2 := by
  rcases tL with _ | l <;>
    simp only [Option.getD_none, Option.getD_some, healEpoch] at h ⊢ <;> omega

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "ckaHdrCtT" => CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation:max "vpT'" a:arg b:arg c:arg d:arg =>
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d

local syntax:max "cka!" ident : term
local syntax:max "ckas!" ident : term
local macro_rules
  | `(cka! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))
  | `(ckas! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

theorem hdrEqE_cost_le {Γ'} (c₁ c₂ : Expr OO_cka Γ' ckaHdrCtT) :
    (CryptoGames.SM.Engine.hdrEqE c₁ c₂).cost ≤ c₁.cost + c₂.cost + 40 := by
  rdsl_ub!

theorem deliverForgeEC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L qep : ℕ)
    (mo : Mode) (hhk : HooksCostBounded hk H)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    (deliverForgeEC hk L 3 qep (modeCfgEC OO_cka mo) es arg).cost ≤
      es.cost + arg.cost + 3 * H + 650 * L + bits qep + bits mo.tStar + 4200 := by
  have hqep1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.cCompContainsE,
      CryptoGames.SM.Engine.hdrEqE, CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.cTrivialE,
      CryptoGames.SM.Engine.commitEC, CryptoGames.SM.Engine.modeCfgEC]
    using [cInTransitE_cost_le (vpT := vpT' γvT svT ssvT rsvT) L,
      cCompContainsE_cost_le (O' := OO_cka) (vpT := vpT' γvT svT ssvT rsvT) L,
      cka! hdrEqE_cost_le, vRecvC_cost_le hk H hhk,
      cTrivialE_cost_le (O' := OO_cka) (vpT := vpT' γvT svT ssvT rsvT) L,
      commitEC_cost_le hk H L hhk, modeCfgEC_injectFullE_cost_le (O' := OO_cka) mo]

theorem hdrEqE_excessUB (B0 : ℕ) {Γ'} (c₁ c₂ : Expr OO_cka Γ' ckaHdrCtT) :
    exprExcessUB (ckaOpC B0) (CryptoGames.SM.Engine.hdrEqE c₁ c₂) ≤
      exprExcessUB (ckaOpC B0) c₁ + exprExcessUB (ckaOpC B0) c₂ + 20 := by
  rdsl_ub!

private theorem deliverForgeEC_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L qep : ℕ)
    (mo : Mode) (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT))) :
    compExcessUB (ckaOpC B0) sC qC (deliverForgeEC hk L 3 qep (modeCfgEC OO_cka mo) es arg) ≤
      60 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) +
        2 * Ho + Hr + 300 * L + 1000 := by
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.hdrEqE,
      CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.commitEC, CryptoGames.SM.Engine.modeCfgEC]
    using [cInTransitE_excessUB (vpT := vpT' γvT svT ssvT rsvT) B0 L, hdrEqE_excessUB B0,
      vRecvC_excessUB_le hk Ho Hs Hr hhk, commitEC_excessUB_le hk Ho Hs Hr L hhk,
      modeCfgEC_injectFullE_excessUB (O' := OO_cka) (ckaOpC B0) mo]

private theorem exprCostW_v0 {S' : Sig} {O' : Ops S'} (opC : O'.Op → ℕ) {t : Ty S'}
    {Γ' : List (Ty S')} : exprCostW opC (.v0 : Expr O' (t :: Γ') t) = 1 := rfl
private theorem exprCostW_v1 {S' : Sig} {O' : Ops S'} (opC : O'.Op → ℕ) {a t : Ty S'}
    {Γ' : List (Ty S')} : exprCostW opC (.v1 : Expr O' (a :: t :: Γ') t) = 1 := rfl

set_option maxRecDepth 100000 in
private theorem implECDF_compCostW_le_fig8AtomicStepBound {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {qC : I'.Tag → ℕ} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ)
    (mo : Mode) (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hhkC : HooksCostBounded hk (let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
      320 * L + 10 * bits qep + B + 2500))
    (hhkE : HooksExcessBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk
      (300 * (q + 1) + 250000) 2000000
      (500 * (q + 1) + 40 * ((q + 1) * (maxForwardJumps + 1)) +
        6 * bits ((q + 1) * (maxForwardJumps + 1)) + 5700000)) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (implECDF (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT,
        CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
        hk (q + 1) (2 + 1) qep maxForwardJumps (modeCfgEC OO_cka mo) mo.policy .v0 .v1) + 200000 ≤
      fig8AtomicStepBound q qep := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  let H := 320 * L + 10 * bits qep + B + 2500
  let Ho := 300 * L + 250000
  let Hs := 2000000
  let Hr := 500 * L + 40 * B + 6 * bits B + 5700000
  let esT := esTy (vpT' γvT svT ssvT rsvT) hsT
  let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  let dfqT : Ty S_cka := .prod .bool (.prod ckaHdrCtT ckaHdrCtT)
  let smqDFT := CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
  let Γ0 : List (Ty S_cka) := .prod esT smqDFT :: [esT, smqDFT]
  have hmfj : maxForwardJumps = 25000 := rfl
  have htStar_bits := bits_le_bits_qep_add (x := mo.tStar) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := mo.tL.getD 0) (qep := qep) (by omega)
  have hbB := bits_le_add_one B
  have hC_sm := implEC_cost_le hk H L qep maxForwardJumps mo hhkC (Γ' := smqT :: Γ0) (.fst .v1) .v0
  have hE_sm := implEC_excessUB_le hk Ho Hs Hr L qep maxForwardJumps mo hhkE
    (Γ' := smqT :: Γ0) (.fst .v1) .v0
  have hW_sm := compCostW_le_cost_add_excessUB (ckaOpC B) ckaSampC qC
    (CryptoGames.SM.Engine.implEC hk L 3 qep maxForwardJumps
      (modeCfgEC OO_cka mo) mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0)
  have hC_df := deliverForgeEC_cost_le hk H L qep mo hhkC (Γ' := dfqT :: Γ0) (.fst .v1) .v0
  have hE_df := deliverForgeEC_excessUB_le hk Ho Hs Hr L qep mo hhkE
    (Γ' := dfqT :: Γ0) (.fst .v1) .v0
  have hW_df := compCostW_le_cost_add_excessUB (ckaOpC B) ckaSampC qC
    (deliverForgeEC hk L 3 qep (modeCfgEC OO_cka mo) (Γ' := dfqT :: Γ0) (.fst .v1) .v0)
  simp only [Expr.cost, v0_cost, v1_cost] at hC_sm hC_df
  simp only [exprExcessUB_fst, exprExcessUB_v0, exprExcessUB_v1] at hE_sm hE_df
  have hmul : L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) ≤ L * (3 * bits qep + 60) :=
    Nat.mul_le_mul_left L (by omega)
  simp only [implECDF, compCostW, exprCostW, exprCostW_v0, exprCostW_v1, Nat.reduceAdd]
  unfold fig8AtomicStepBound
  dsimp only [L, B, H, Ho, Hs, Hr] at hC_sm hE_sm hW_sm hC_df hE_df hW_df hmul hbB ⊢
  generalize compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (CryptoGames.SM.Engine.implEC hk (q + 1) 3 qep maxForwardJumps
      (modeCfgEC OO_cka mo) mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0) = w_sm at hW_sm ⊢
  generalize compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (deliverForgeEC hk (q + 1) 3 qep (modeCfgEC OO_cka mo) (Γ' := dfqT :: Γ0) (.fst .v1) .v0) = w_df at hW_df ⊢
  generalize (CryptoGames.SM.Engine.implEC hk (q + 1) 3 qep maxForwardJumps
    (modeCfgEC OO_cka mo) mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0).cost = c_sm at hC_sm hW_sm
  generalize compExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (CryptoGames.SM.Engine.implEC hk (q + 1) 3 qep maxForwardJumps
      (modeCfgEC OO_cka mo) mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0) = e_sm at hE_sm hW_sm
  generalize (deliverForgeEC hk (q + 1) 3 qep (modeCfgEC OO_cka mo)
    (Γ' := dfqT :: Γ0) (.fst .v1) .v0).cost = c_df at hC_df hW_df
  generalize compExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (deliverForgeEC hk (q + 1) 3 qep (modeCfgEC OO_cka mo)
      (Γ' := dfqT :: Γ0) (.fst .v1) .v0) = e_df at hE_df hW_df
  generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hE_sm hE_df hbB
  generalize (q + 1) * (maxForwardJumps + 1) = Bv at hC_sm hE_sm hC_df hE_df hbB ⊢
  generalize (q + 1) * (3 * bits qep + 60) = Lbq at hmul ⊢
  generalize bits qep = bqep at htStar_bits htL_bits hC_sm hC_df ⊢
  generalize bits mo.tStar = btS at htStar_bits hC_sm hC_df hmul
  generalize bits (mo.tL.getD 0) = btL at htL_bits hC_sm hmul
  clear * - hmfj htStar_bits htL_bits hbB hC_sm hE_sm hW_sm hC_df hE_df hW_df hmul
  omega

private theorem init_finish_le_step {q qep k1 k2 a1 a2 b1 b2 x y : ℕ}
    (hx : x ≤ k1 * bits qep + a1 * (q + 1) + b1) (hy : y ≤ k2 * bits qep + a2 * (q + 1) + b2)
    (hk : k1 + k2 ≤ 200) (ha : a1 + a2 ≤ 15000) (hb : b1 + b2 + 100000 ≤ 25000000) :
    x + y + 100000 ≤ fig8AtomicStepBound q qep :=
  (Nat.add_le_add (Nat.add_le_add hx hy) le_rfl).trans
    ((le_of_eq (by ring)).trans (ProgBoundsDefs.linear_le_fig8AtomicStepBound hk ha hb))

private theorem bind_ret_pair_unit_cost_le {S' : Sig} {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {O' : Ops S'} {I' : Iface S' TSpec} {Γ' : List (Ty S')} {σ : Ty S'} {c : Comp O' I' Γ' σ}
    {K M : ℕ} (hc : c.cost ≤ K) (hK : K + 5 ≤ M) :
    (Comp.bind c (Comp.ret (.pair .unit .v0))).cost ≤ M := by
  simp only [Comp.cost, Expr.cost, v0_cost]
  omega

private theorem bind_ret_pair_unit_excess_le {S' : Sig} {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {O' : Ops S'} {I' : Iface S' TSpec} (opC : O'.Op → ℕ) (sampC : I'.smp.Samp → ℕ)
    (qC : I'.Tag → ℕ) {Γ' : List (Ty S')} {σ : Ty S'} {c : Comp O' I' Γ' σ} {K M : ℕ}
    (hc : compExcessUB opC sampC qC c ≤ K) (hK : K ≤ M) :
    compExcessUB opC sampC qC (Comp.bind c (Comp.ret (.pair .unit .v0))) ≤ M := by
  simp only [compExcessUB_bind, compExcessUB_ret, exprExcessUB_pair, exprExcessUB_unit,
    exprExcessUB_v0]
  omega

private theorem authOut_ret_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka} (B q qep t : ℕ) (tL : Option ℕ)
    (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ) (ht : t < qep + 2) (htL1 : tL.getD 0 ≤ t) :
    compCostW (ckaOpC B) sC qC
      (Comp.ret (O := OO_cka) (I := I') (Γ := [esTy vpT hsT, .bool])
        (authOutE (q + 1) (2 + 1) ({ auth := true, tL := tL, tStar := t } : Mode).policy .v0)) ≤
      2 * bits qep + 100 * (q + 1) + 500 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  let mo : Mode := ⟨true, tL, t⟩
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htL_b := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have hfC0 := authOutE_cost_le (O' := OO_cka) (vpT := vpT) (hsT := hsT) (q + 1) mo.policy
    (Γ' := [esTy vpT hsT, .bool]) .v0
  have hfE0 := (pureEngineExprs_excessUB (ckaOpC B) (q + 1) 3 0 mo.policy
    (Γ' := [esTy vpT hsT, .bool]) (Expr.v0 (O := OO_cka) (t := esTy vpT hsT))).1
  refine compCostW_le_of_parts (a := (bits (tL.getD 0) + 3) + bits t + 100 * (q + 1) + 260) (b := 0)
    ?_ ?_ (by omega)
  · simp only [Comp.cost, v0_cost] at hfC0 ⊢
    dsimp only [mo, Mode.policy] at hfC0 ⊢
    omega
  · simp only [compExcessUB_ret, exprExcessUB_v0] at hfE0 ⊢
    dsimp only [mo, Mode.policy] at hfE0 ⊢
    omega

theorem redCKAAuthDFProg_parts_le_of_getD (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL1 : tL.getD 0 ≤ t) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redCKAAuthDFProg L B 1 qep maxForwardJumps tL t
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
        compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  have htL2 := healEpoch_le_of_getD_le htL1
  let mo : Mode := ⟨true, tL, t⟩
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htH_b := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  have hhkC : HooksCostBounded (ckas! CryptoGames.SM.Construction.hooksCKAC B 1 mo)
      (320 * L + 10 * bits qep + B + 2500) :=
    (hooksCKAC_costBounded B mo).mono (by dsimp [mo, Mode.tH] at *; omega)
  have hhkE : HooksExcessBounded B ckaSampC ckaQueryC (ckas! CryptoGames.SM.Construction.hooksCKAC B 1 mo)
      (300 * L + 250000) 2000000 (500 * L + 40 * B + 6 * bits B + 5700000) :=
    (hooksCKAC_excessBounded B B mo).mono (by omega) (by decide) (by omega)
  refine ⟨?_, implECDF_compCostW_le_fig8AtomicStepBound _ q qep mo ht htL1 hhkC hhkE⟩
  have hi : compCostW (ckaOpC B) ckaSampC ckaQueryC P.init ≤ 0 * bits qep + 0 * (q + 1) + 2100 := by
    dsimp only [P, CryptoGames.SM.Construction.redCKAAuthDFProg]
    have hiC0 := ckas! initCKAEStateC_cost_le mo (Γ' := [.unit]) (.bool false)
    have hiE0 := ckas! initCKAEStateC_excessUB_le B mo (Γ' := [.unit]) (.bool false)
    exact compCostW_le_of_parts (a := 520) (b := 1510)
      (bind_ret_pair_unit_cost_le hiC0 (by simp only [Expr.cost]; decide))
      (bind_ret_pair_unit_excess_le _ _ _ hiE0 (by simp only [exprExcessUB_bool]; decide))
      (by simp)
  exact init_finish_le_step hi (authOut_ret_costW_le B q qep t tL _ _ ht htL1)
    (by decide) (by decide) (by decide)

theorem redPRNGAuthDFProg_parts_le_of_getD (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL1 : tL.getD 0 ≤ t) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFProg L B 1 qep maxForwardJumps tL t
    compCostW (ckaOpC B) ckaSampC prngQueryC P.init +
        compCostW (ckaOpC B) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  have htL2 := healEpoch_le_of_getD_le htL1
  let mo : Mode := ⟨true, tL, t⟩
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htH_b := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  have hhkC : HooksCostBounded (ckas! CryptoGames.SM.Construction.hooksPRNGC B mo)
      (320 * L + 10 * bits qep + B + 2500) :=
    (hooksPRNGC_costBounded B mo).mono (by dsimp [mo, Mode.tH] at *; omega)
  have hhkE : HooksExcessBounded B ckaSampC prngQueryC (ckas! CryptoGames.SM.Construction.hooksPRNGC B mo)
      (300 * L + 250000) 2000000 (500 * L + 40 * B + 6 * bits B + 5700000) :=
    (hooksPRNGC_excessBounded B B mo).mono (by omega) (by decide) (by omega)
  refine ⟨?_, implECDF_compCostW_le_fig8AtomicStepBound _ q qep mo ht htL1 hhkC hhkE⟩
  have hi : compCostW (ckaOpC B) ckaSampC prngQueryC P.init ≤ 5 * bits qep + 0 * (q + 1) + 5000 := by
    dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFProg]
    have hiC0 := ckas! initPRNGEStateC_cost_le mo (Γ' := [.unit]) (.bool false)
    have hiE0 := ckas! initPRNGEStateC_excessUB_le B mo (Γ' := [.unit]) (.bool false)
    exact compCostW_le_of_parts (a := 2 * bits t + 3 * bits (healEpoch tL) + 930) (b := 3300)
      (bind_ret_pair_unit_cost_le hiC0
        (by simp only [Expr.cost]; dsimp only [mo, Mode.tH]; omega))
      (bind_ret_pair_unit_excess_le _ _ _ hiE0 (by simp only [rdsl_excess]; decide))
      (by omega)
  exact init_finish_le_step hi (authOut_ret_costW_le B q qep t tL _ _ ht htL1)
    (by decide) (by decide) (by decide)

theorem redFSAuthDFProg_parts_le_of_getD (q qep j t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL1 : tL.getD 0 ≤ t) (hj : j < q) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redFSAuthDFProg L B 1 qep maxForwardJumps j tL t
    compCostW (ckaOpC B) ckaSampC fsQueryC P.init +
        compCostW (ckaOpC B) ckaSampC fsQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC fsQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  have htL2 := healEpoch_le_of_getD_le htL1
  let mo : Mode := ⟨true, tL, t⟩
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htH_b := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  have hjL : j + 1 ≤ L := by omega
  have hhkC : HooksCostBounded (ckas! CryptoGames.SM.Construction.hooksFSC L B 1 mo j)
      (320 * L + 10 * bits qep + B + 2500) :=
    (hooksFSC_costBounded_linear L B mo j).mono (by dsimp [mo, Mode.tH] at *; omega)
  have hhkE : HooksExcessBounded B ckaSampC fsQueryC
      (ckas! CryptoGames.SM.Construction.hooksFSC L B 1 mo j)
      (300 * L + 250000) 2000000 (500 * L + 40 * B + 6 * bits B + 5700000) :=
    hooksFSC_excessBounded B L B mo j
  refine ⟨?_, implECDF_compCostW_le_fig8AtomicStepBound _ q qep mo ht htL1 hhkC hhkE⟩
  have hi : compCostW (ckaOpC B) ckaSampC fsQueryC P.init ≤
      4 * bits qep + 500 * (q + 1) + 8000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSAuthDFProg]
    have hiC0 := ckas! initFSEStateC_cost_le L mo j (Γ' := [.unit]) (.bool false)
    have hiE0 := ckas! initFSEStateC_excessUB_le B L mo j (Γ' := [.unit]) (.bool false)
    exact compCostW_le_of_parts
      (a := 200 * L + 12 * (j + 1) + 2 * bits t + 2 * bits (healEpoch tL) + 2030)
      (b := 200 * L + 5100)
      (bind_ret_pair_unit_cost_le hiC0
        (by simp only [Expr.cost]; dsimp only [mo, Mode.tH]; omega))
      (bind_ret_pair_unit_excess_le _ _ _ hiE0 (by simp only [rdsl_excess]; omega))
      (by omega)
  have hf : compCostW (ckaOpC B) ckaSampC fsQueryC P.finish ≤ 0 * bits qep + 0 * (q + 1) + 300 :=
    compCostW_le_of_parts (a := 10) (b := 210)
      (by simp only [P, CryptoGames.SM.Construction.redFSAuthDFProg, Comp.cost, Expr.cost]; decide)
      (by rdsl_excess_le [P, CryptoGames.SM.Construction.redFSAuthDFProg, ckaSampC]) (by simp)
  exact init_finish_le_step hi hf (by decide) (by decide) (by decide)

set_option linter.unusedSimpArgs false in
private theorem implECDF_sizeW_le_ratchet {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ)
    (mo : Mode) (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hqep : qep ≤ 4096 * q + 100000000)
    (hhk : HooksSizeBounded ((q + 1) * (maxForwardJumps + 1)) sS qS hk
      (80 * bits (ratchetCostBudget q qep) + 15000) 2000
      (14 * bits (ratchetCostBudget q qep) + 5000)) :
    compSizeW (ckaOpS ((q + 1) * (maxForwardJumps + 1))) sS qS
      (implECDF (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT,
        CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
        hk (q + 1) (2 + 1) qep maxForwardJumps (modeCfgEC OO_cka mo) mo.policy .v0 .v1) ≤
      1000 * bits (ratchetCostBudget q qep) + 250000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  let esT := esTy (vpT' γvT svT ssvT rsvT) hsT
  let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  let smqDFT := CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
  let Γ0 : List (Ty S_cka) := .prod esT smqDFT :: [esT, smqDFT]
  have h_sm := implEC_sizeW_le hk _ 2000 _ (q + 1) qep maxForwardJumps mo hhk
    (Γ' := smqT :: Γ0) (.fst .v1) .v0
  have h_df := DFProgSizeBounds.deliverForgeEC_sizeW_le hk _ 2000 _ (q + 1) qep mo hhk
    (Γ' := .prod .bool (.prod ckaHdrCtT ckaHdrCtT) :: Γ0) (.fst .v1) .v0
  simp only [exprSizeW_fst, exprSizeW_v0, exprSizeW_v1, exprSizeW_var, Nat.reduceAdd] at h_sm h_df
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbqep := bits_qep_le_ratchetCostBudget hqep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hbtS := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := mo.tStar) (by omega)
  have hbtL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := mo.tL.getD 0) (by omega)
  simp only [implECDF, compSizeW_bind, compSizeW_ret, compSizeW_caseSum, exprSizeW_pair,
    exprSizeW_inl, exprSizeW_inr, exprSizeW_fst, exprSizeW_snd, exprSizeW_v0, exprSizeW_v1,
    exprSizeW_var, Nat.reduceAdd]
  omega

private theorem df_base_size_core {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (q qep t : ℕ) (tL : Option ℕ) {Δ : ℕ}
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses Δ t)
    (hqep : qep ≤ 4096 * q + 100000000)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (initC : Comp OO_cka I' [.unit] (.prod .unit (esTy (vpT' γvT svT ssvT rsvT) hsT)))
    (finC : Comp OO_cka I' [esTy (vpT' γvT svT ssvT rsvT) hsT, .bool] .bool)
    (hInit : let B := (q + 1) * (maxForwardJumps + 1)
      bits t ≤ bits (ratchetCostBudget q qep) → bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) →
      bits (q + 1) ≤ bits (ratchetCostBudget q qep) → bits B ≤ bits (ratchetCostBudget q qep) →
      compSizeW (ckaOpS B) sS qS initC ≤ 45 * bits (ratchetCostBudget q qep) + 15000)
    (hHooks : let B := (q + 1) * (maxForwardJumps + 1)
      bits t ≤ bits (ratchetCostBudget q qep) → bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) →
      bits (q + 1) ≤ bits (ratchetCostBudget q qep) → bits B ≤ bits (ratchetCostBudget q qep) →
      HooksSizeBounded B sS qS hk
        (80 * bits (ratchetCostBudget q qep) + 15000) 2000
        (14 * bits (ratchetCostBudget q qep) + 5000))
    (hFin : compSizeW (ckaOpS ((q + 1) * (maxForwardJumps + 1))) sS qS finC ≤
      20 * bits (ratchetCostBudget q qep) + 1000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let mo : Mode := ⟨true, tL, t⟩
    compSizeW (ckaOpS B) sS qS initC +
      compSizeW (ckaOpS B) sS qS
        (implECDF (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT,
          CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
          hk (q + 1) (2 + 1) qep maxForwardJumps (modeCfgEC OO_cka mo) mo.policy .v0 .v1) +
      compSizeW (ckaOpS B) sS qS finC + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B mo
  have htL1 := targetsL_getD_le htL
  have htL2 := healEpoch_le_of_getD_le htL1
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  have hbtH := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := healEpoch tL) (by omega)
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbB := bits_B0_le_ratchetCostBudget q qep
  have hi := hInit hbt hbtH hbL hbB
  have hh := implECDF_sizeW_le_ratchet hk q qep mo ht htL1 hqep (hHooks hbt hbtH hbL hbB)
  dsimp only [B] at *
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1150) (by decide) (by decide) (by omega)

private theorem redCKAAuthDFProg_size_le (q qep t : ℕ) (tL : Option ℕ) {Δ : ℕ}
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses Δ t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redCKAAuthDFProg (q + 1) B 1 qep maxForwardJumps tL t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  df_base_size_core q qep t tL ht htL hqep _ _ _
    (fun _ _ _ _ => DFProgSizeBounds.bind_ret_pair_unit_sizeW_le
      (initCKAEStateC_sizeW_le _ ⟨true, tL, t⟩ (.bool false)) (by simp only [exprSizeW_bool]; omega))
    (fun hbt hbtH _ hbB => (hooksCKAC_sizeBounded _ _ ⟨true, tL, t⟩).mono
      (by dsimp [Mode.tH] at *; omega) le_rfl (by omega))
    (DFProgSizeBounds.authOut_ret_gen_sizeW_le _ _ _ q qep (2 + 1) (Or.inl rfl)
      ⟨true, tL, t⟩ ht (targetsL_getD_le htL) hqep)

private theorem redPRNGAuthDFProg_size_le (q qep t : ℕ) (tL : Option ℕ) {Δ : ℕ}
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses Δ t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFProg (q + 1) B 1 qep maxForwardJumps tL t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  df_base_size_core q qep t tL ht htL hqep _ _ _
    (fun hbt hbtH _ _ => DFProgSizeBounds.bind_ret_pair_unit_sizeW_le
      (initPRNGEStateC_sizeW_le _ ⟨true, tL, t⟩ (.bool false))
      (by simp only [exprSizeW_bool]; dsimp [Mode.tH] at *; omega))
    (fun hbt hbtH _ hbB => (hooksPRNGC_sizeBounded _ _ ⟨true, tL, t⟩).mono
      (by dsimp [Mode.tH] at *; omega) le_rfl (by omega))
    (DFProgSizeBounds.authOut_ret_gen_sizeW_le _ _ _ q qep (2 + 1) (Or.inl rfl)
      ⟨true, tL, t⟩ ht (targetsL_getD_le htL) hqep)

private theorem redFSAuthDFProg_size_le (q qep j t : ℕ) (tL : Option ℕ) {Δ : ℕ}
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses Δ t) (hj : j < q)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redFSAuthDFProg (q + 1) B 1 qep maxForwardJumps j tL t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 520 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  let hbj := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := j) (by omega)
  df_base_size_core q qep t tL ht htL hqep _ _ _
    (fun hbt hbtH hbL hbB => DFProgSizeBounds.bind_ret_pair_unit_sizeW_le
      (initFSEStateC_sizeW_le _ (q + 1) ⟨true, tL, t⟩ j (.bool false))
      (by simp only [exprSizeW_bool]; dsimp [Mode.tH] at *; omega))
    (fun hbt hbtH hbL hbB => (hooksFSC_sizeBounded _ (q + 1) _ ⟨true, tL, t⟩ j).mono
      (by dsimp [Mode.tH] at *; omega) le_rfl (by omega))
    (by
      dsimp only [CryptoGames.SM.Construction.redFSAuthDFProg]
      simp only [ckaSampS, compSizeW_sample, exprSizeW_unit, Nat.reduceAdd]
      omega)

end DFEngineParts

section DFConcreteBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

theorem challSimDFAtomicProg_gRedBounded (qep q : ℕ)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (Bundles.challSimDFAtomicProg Dh encPt C ℓ encT idOf lam qep q)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q qep) := by
  dsimp only [Bundles.challSimDFAtomicProg]
  exact compileSmDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ q qep q
    (challSimDFProg_parts_le q qep) (challSimDFProg_size_le q qep hqep)
    (by rw [CryptoGames.SM.challSimDFProg_totalQueries])

theorem redCKAAuthDFAtomicProg_gRedBounded (qep q t : ℕ) (ht : t < qep + 2) (tL : Option ℕ)
    {Δ : ℕ} (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses Δ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (Bundles.redCKAAuthDFAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.redCKAAuthDFAtomicProg]
  exact compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redCKAAuthDFProg_parts_le_of_getD q qep t tL ht (targetsL_getD_le htL))
    (redCKAAuthDFProg_size_le q qep t tL ht htL hqep)
    (by rw [CryptoGames.SM.Construction.redCKAAuthDFProg_totalQueries]; omega)

theorem redPRNGAuthDFAtomicProg_gRedBounded (qep q t : ℕ) (ht : t < qep + 2) (tL : Option ℕ)
    {Δ : ℕ} (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses Δ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (Bundles.redPRNGAuthDFAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.redPRNGAuthDFAtomicProg]
  exact compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redPRNGAuthDFProg_parts_le_of_getD q qep t tL ht (targetsL_getD_le htL))
    (redPRNGAuthDFProg_size_le q qep t tL ht htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGAuthDFProg_totalQueries]; omega)

theorem redFSAuthDFAtomicProg_gRedBounded (qep q t : ℕ) (ht : t < qep + 2) (tL : Option ℕ)
    {Δ : ℕ} (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses Δ t) (j : ℕ) (hj : j < q)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (Bundles.redFSAuthDFAtomicProg Dh encPt C ℓ encT idOf lam qep q j tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.redFSAuthDFAtomicProg]
  exact compileFsDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 * q)
    (redFSAuthDFProg_parts_le_of_getD q qep j t tL ht (targetsL_getD_le htL) hj)
    (redFSAuthDFProg_size_le q qep j t tL ht htL hj hqep)
    (by rw [CryptoGames.SM.Construction.redFSAuthDFProg_totalQueries]; omega)

/-- Discharges the `DeliverForge` boundedness conjuncts of `sessionCostedReductionsBounded` at budget `ratchetCostBudget q (qep + 1)`. -/
theorem sessionCostedDFBaseBounds (qep q : ℕ)
    (hqep : qep + 1 ≤ 4096 * q + 100000000 := by omega) :
    let B := ratchetCostBudget q (qep + 1)
    GRedBounded (Bundles.challSimDFAtomicProg Dh encPt C ℓ encT idOf lam (qep + 1) q)
      (fun _ => 1) (fun _ => 0) q q B ∧
    (∀ t < (qep + 1) + 2, ∀ tL ∈ CryptoGames.SM.admissibleLastLeakGuesses 2 t,
      GRedBounded (Bundles.redCKAAuthDFAtomicProg Dh encPt C ℓ encT idOf lam (qep + 1) q tL t)
        (fun _ => 1) (fun _ => 0) q (2 + 2 * q) B) ∧
    (∀ t < (qep + 1) + 2, ∀ tL ∈ CryptoGames.SM.admissibleLastLeakGuesses 2 t,
      GRedBounded (Bundles.redPRNGAuthDFAtomicProg Dh encPt C ℓ encT idOf lam (qep + 1) q tL t)
        (fun _ => 1) (fun _ => 0) q (2 + 2 * q) B) ∧
    (∀ t < (qep + 1) + 2, ∀ tL ∈ CryptoGames.SM.admissibleLastLeakGuesses 2 t, ∀ j < q,
      GRedBounded (Bundles.redFSAuthDFAtomicProg Dh encPt C ℓ encT idOf lam (qep + 1) q j tL t)
        (fun _ => 1) (fun _ => 0) q (2 * q) B) :=
  ⟨challSimDFAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam (qep + 1) q (by omega),
    fun t ht tL htL =>
      redCKAAuthDFAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam (qep + 1) q t ht tL htL (by omega),
    fun t ht tL htL =>
      redPRNGAuthDFAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam (qep + 1) q t ht tL htL (by omega),
    fun t ht tL htL j hj =>
      redFSAuthDFAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam (qep + 1) q t ht tL htL j hj (by omega)⟩

end DFConcreteBounds

end Computational.Proofs.SessionCostedFig8.DFProgBoundsBase

-- AUTO-BRIDGE BEGIN
namespace Computational.Proofs.SessionCostedFig8
export Computational.Proofs.SessionCostedFig8.DFProgBoundsBase (
  compileSmDFAtomic_gRedBounded
  compileCkaDFAtomic_gRedBounded
  compilePrngDFAtomic_gRedBounded
  compileFsDFAtomic_gRedBounded
  challSimDFAtomicProg_gRedBounded
  redCKAAuthDFAtomicProg_gRedBounded
  redPRNGAuthDFAtomicProg_gRedBounded
  redFSAuthDFAtomicProg_gRedBounded
  sessionCostedDFBaseBounds
)
end Computational.Proofs.SessionCostedFig8
-- AUTO-BRIDGE END
