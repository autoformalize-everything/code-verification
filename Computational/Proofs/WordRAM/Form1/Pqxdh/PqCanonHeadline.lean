/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.PqxdhLinksClosed  -- proof-setup: allow-public-import
import ProofLib.Solvers

/-!
# Canonical Macro-Free PQXDH Lemma 1 Word-RAM Headline Assembly (`PqCanonHeadline`, L5)

Untrusted, proofs only (`Computational/Proofs/`). Exports:
1. Unconditional `SplitOK` closure (`canonKeyIndSplitNums`/`OK`, `canonAuthSplitNums`/`OK`) and
   canonical headline fuel/reduction witnesses (`canonKeyIndHeadlineFuels`/`Reds`,
   `canonAuthHeadlineFuels`/`Reds`);
2. Per-kind `35 * costAtS` bound for `canonKiShcrHR2`;
3. Orthogonal leaf parameter bundles (`Arm1ChainHonest`, `Arm2ChainHonest`, `Arm1QueryCap`,
   `Arm2QueryCap`, `KeyInd{ChainHonest,QueryCap,SimHole}Hyps`, `AuthShcr{CH,QC}`, `Auth{Mk,Int}QC`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRAMTransducer RAMMacros
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec)
open _root_.ReductionDsl (CostedReduction GameCodec Iface TwoStageCostedReduction Ty
  pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv KeyIndAdversary KeyIndQuery QueryBudget Setup gdhPrimQueryBudget
  gdhQueryBudget primQueryBudget primSpec)
open _root_.SignalPqxdh.Security (authKindCounts keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame gdhWire intWire keyIndGame mkWire shcrWire sigWire)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  IntAnsHonest MkAnsHonest PrimAnsHonest RAMHandleChainHaltsByKind RAMHandleChainHonestResp
  RAMStage1ChainHaltsByKind RAMStage1ChainHonestResp ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest
  SigInHonest UnboundedAuthSide UnboundedSide UnitInHonest authNIO gdhChalPreds intChalPreds
  keyIndNIO liftChalPred mkChalPreds pqChalAnsBudget pqPrimAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels CanonKeyIndKernelSimH
  KeyIndNatFuels authPqMFRedsOf keyIndAnsCap keyIndPqMFRedsOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped authPqMFReds
  authPqMFReds_of_ge64 keyIndPqMFReds keyIndPqMFReds_of_ge64 pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplit1OK ArmSplit2OK ArmSplitNums
  AuthSplitNums AuthSplitOK KeyIndSplitNums KeyIndSplitOK canonAuthNatFuels
  canonKiAuthPrimC_costAtS_le canonKeyIndNatFuels costAtS_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (SplitCost1Cert SplitCost2Cert
  a1g2KindProgH_splitCert a1s2KindProgH_splitCert aeadCpa1KeyKindProgH_splitCert
  fgKeyInd1KeyGapDhKindAtomicProgH_splitCert prfCk1KeyKindProgH_splitCert
  prfHmac1KeyKindProgH_splitCert prfMsgKeys1KeyKindProgH_splitCert shcrAuth1KeyKindProgH_splitCert
  shcrKeyInd1KeyKindAtomicProgH_splitCert sigKeyInd1KeyKindAtomicProgH_splitCert)

/-! ## 1. Unconditional `SplitOK` Closure & Canonical Headline Fuel / Reduction Witnesses -/

/-- Extracts `ArmSplitNums` from a 1-stage `SplitCost1Cert`. -/
@[expose] def armSplitNumsOf1 {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {kind : G.Domain → Fin 2} {counts : Fin 2 → ℕ} {cSplit : ℕ}
    (c : SplitCost1Cert R kind counts cSplit) : ArmSplitNums :=
  ⟨c.cFix, c.cOn, c.cOff⟩

/-- Extracts `ArmSplitNums` from a 2-stage `SplitCost2Cert`. -/
@[expose] def armSplitNumsOf2 {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {kind : G.Domain → Fin 2} {counts : Fin 2 → ℕ} {cSplit : ℕ}
    (c : SplitCost2Cert R kind counts cSplit) : ArmSplitNums :=
  ⟨c.cFix, c.cOn, c.cOff⟩

private theorem armSplit1OK_of_cert {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {kind : G.Domain → Fin 2} {counts : Fin 2 → ℕ} {cSplit : ℕ}
    (c : SplitCost1Cert R kind counts cSplit) :
    ArmSplit1OK R counts cSplit (armSplitNumsOf1 c) :=
  ⟨c.fix_le, c.split_le⟩

private theorem armSplit2OK_of_cert {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {kind : G.Domain → Fin 2} {counts : Fin 2 → ℕ} {cSplit : ℕ}
    (c : SplitCost2Cert R kind counts cSplit) :
    ArmSplit2OK R counts cSplit (armSplitNumsOf2 c) :=
  ⟨c.fix_le, c.split_le⟩

/-- Concrete nominal split-cost triples for all 3 hoisted `KeyInd` arms. -/
@[expose] def canonKeyIndSplitNums (S : Setup) (b : QueryBudget) : KeyIndSplitNums where
  sig := armSplitNumsOf1 (sigKeyInd1KeyKindAtomicProgH_splitCert S b)
  gdh := armSplitNumsOf1 (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert S b)
  shcr := armSplitNumsOf2 (shcrKeyInd1KeyKindAtomicProgH_splitCert S b)

/-- **Unconditional `KeyIndSplitOK`** for all `S` and `b`. -/
theorem canonKeyIndSplitOK (S : Setup) (b : QueryBudget) :
    KeyIndSplitOK S b (canonKeyIndSplitNums S b) where
  sig := armSplit1OK_of_cert (sigKeyInd1KeyKindAtomicProgH_splitCert S b)
  gdh := armSplit1OK_of_cert (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert S b)
  shcr := armSplit2OK_of_cert (shcrKeyInd1KeyKindAtomicProgH_splitCert S b)

/-- Concrete nominal split-cost triples for all 7 hoisted `Auth` arms. -/
@[expose] def canonAuthSplitNums (S : Setup) (b : QueryBudget) : AuthSplitNums where
  sig := armSplitNumsOf1 (a1s2KindProgH_splitCert S b)
  shcr := armSplitNumsOf2 (shcrAuth1KeyKindProgH_splitCert S b)
  gdh := armSplitNumsOf1 (a1g2KindProgH_splitCert S b)
  ck := armSplitNumsOf1 (prfCk1KeyKindProgH_splitCert S b)
  msgk := armSplitNumsOf1 (prfMsgKeys1KeyKindProgH_splitCert S b)
  cpa := armSplitNumsOf2 (aeadCpa1KeyKindProgH_splitCert S b)
  int := armSplitNumsOf1 (prfHmac1KeyKindProgH_splitCert S b)

/-- **Unconditional `AuthSplitOK`** for all `S` and `b`. -/
theorem canonAuthSplitOK (S : Setup) (b : QueryBudget) :
    AuthSplitOK S b (canonAuthSplitNums S b) where
  sig := armSplit1OK_of_cert (a1s2KindProgH_splitCert S b)
  shcr := armSplit2OK_of_cert (shcrAuth1KeyKindProgH_splitCert S b)
  gdh := armSplit1OK_of_cert (a1g2KindProgH_splitCert S b)
  ck := armSplit1OK_of_cert (prfCk1KeyKindProgH_splitCert S b)
  msgk := armSplit1OK_of_cert (prfMsgKeys1KeyKindProgH_splitCert S b)
  cpa := armSplit2OK_of_cert (aeadCpa1KeyKindProgH_splitCert S b)
  int := armSplit1OK_of_cert (prfHmac1KeyKindProgH_splitCert S b)

/-- Canonical `KeyIndNatFuels` with `canonKeyIndSplitNums` wired in. -/
@[expose] def canonKeyIndHeadlineFuels (S : Setup) (b : QueryBudget) (n : ℕ) : KeyIndNatFuels :=
  canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)

/-- Canonical `AuthNatFuels` with `canonAuthSplitNums` wired in. -/
@[expose] def canonAuthHeadlineFuels (S : Setup) (b : QueryBudget) (n : ℕ) : AuthNatFuels :=
  canonAuthNatFuels b n (canonAuthSplitNums S b)

/-- Canonical hoisted macro-free `KeyIndPqMFReds` at `canonKeyIndHeadlineFuels`. -/
def canonKeyIndHeadlineReds (S : Setup) (b : QueryBudget) (w n : ℕ) : KeyIndReds :=
  keyIndPqMFReds S (fun b' _ n' => canonKeyIndHeadlineFuels S b' n') b w n

theorem canonKeyIndHeadlineReds_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    canonKeyIndHeadlineReds S b w n =
      keyIndPqMFRedsOf S b hw n (canonKeyIndHeadlineFuels S b n) :=
  keyIndPqMFReds_of_ge64 S (fun b' _ n' => canonKeyIndHeadlineFuels S b' n') b hw n

/-- Canonical hoisted macro-free `AuthPqMFReds` at `canonAuthHeadlineFuels`. -/
def canonAuthHeadlineReds (S : Setup) (b : QueryBudget) (w n : ℕ) : AuthReds :=
  authPqMFReds S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b w n

theorem canonAuthHeadlineReds_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    canonAuthHeadlineReds S b w n =
      authPqMFRedsOf S b hw n (canonAuthHeadlineFuels S b n) :=
  authPqMFReds_of_ge64 S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b hw n

/-! ## 2. Per-Kind `35 * costAtS` Bound on `canonKiShcrHR2` -/

/-- `KeyInd.shcr` (`canonKiShcrHR2`) per-kind `35 * costAtS` bounds matching `pqCanonKindList 1925`. -/
theorem canonKiShcrHR2_costAtS_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonKiShcrHR2 S b w hw).σ.denote) (t : KeyIndQuery S) :
    (keyIndQueryKind t = 0 →
      35 * costAtS (canonKiShcrHR2 S b w hw).handlePre
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).shcr.cOn ∧
      35 * costAtS (canonKiShcrHR2 S b w hw).handlePost
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).shcr.cOn) ∧
    (keyIndQueryKind t = 1 →
      35 * costAtS (canonKiShcrHR2 S b w hw).handlePre
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).shcr.cOff ∧
      35 * costAtS (canonKiShcrHR2 S b w hw).handlePost
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      1925 * (canonKeyIndSplitNums S b).shcr.cOff) := by
  have hT := shcrKH_toAuth_inRange S b
  let cert := shcrKeyInd1KeyKindAtomicProgH_splitCert S b
  have hmPre : costAtS (canonKiShcrHR2 S b w hw).handlePre
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      55 * costAtS (shcrKeyInd1KeyKindAtomicProgH S b).handlePre
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiShcrHR2, Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2]
    rw [costAtS_reSampC]; exact canonKiAuthPrimC_costAtS_le _ hT.handlePre _
  have hmPost : costAtS (canonKiShcrHR2 S b w hw).handlePost
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      55 * costAtS (shcrKeyInd1KeyKindAtomicProgH S b).handlePost
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiShcrHR2, Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2]
    rw [costAtS_reSampC]; exact canonKiAuthPrimC_costAtS_le _ hT.handlePost _
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun h1 => ⟨?_, ?_⟩⟩
  · have hc := cert.pre_on_le st t h0
    dsimp only [canonKeyIndSplitNums, armSplitNumsOf2, cert] at *; bound_solve
  · have hc := cert.post_on_le st t h0
    dsimp only [canonKeyIndSplitNums, armSplitNumsOf2, cert] at *; bound_solve
  · have hc := cert.pre_off_le st t h1
    dsimp only [canonKeyIndSplitNums, armSplitNumsOf2, cert] at *; bound_solve
  · have hc := cert.post_off_le st t h1
    dsimp only [canonKeyIndSplitNums, armSplitNumsOf2, cert] at *; bound_solve

/-! ## 3. Orthogonal Leaf Parameter Bundles (`ChainHonest`, `QueryCap`, `SimHole`) -/

/-- 1-stage `chain_halts` + `honestResp` pair on a canonical transducer `R`. -/
structure Arm1ChainHonest {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (ansW : W.Domain → ℕ) (honestIn : In → Prop)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    (wire : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer) : Prop where
  chain_halts :
    RAMHandleChainHaltsByKind wire R w RAMMacros.none 2 b.q_total counts
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off) n nIO
      (min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) + nIO + 2) ansW
  honestResp :
    RAMHandleChainHonestResp wire R w RAMMacros.none 2 b.q_total counts n honestIn honestW

/-- 2-stage `chain_halts` + `honestResp` pair on a canonical transducer `R`. -/
structure Arm2ChainHonest {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [∀ t : G.Domain, BitCodec (G.Range t)]
    (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (chOK : Ch → Prop := fun _ => True) : Prop where
  chain_halts :
    RAMStage1ChainHaltsByKind wire R w RAMMacros.none 2 b.q_total b.q_total counts
      (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQKind S b q_off) n nIO
      (min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) + nIO + 2)
      pqPrimAnsBudget pqPrimAnsBudget chOK
  honestResp :
    RAMStage1ChainHonestResp wire R w RAMMacros.none 2 b.q_total b.q_total counts n
      honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK

/-- 1-stage `queryCaps` obligation on a canonical transducer `R`. -/
structure Arm1QueryCap {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (b : QueryBudget) (w n nIO : ℕ) (counts : Fin 2 → ℕ)
    (ansW : W.Domain → ℕ) (honestIn : In → Prop) {numClasses : ℕ}
    (ps : Fin numClasses → W.Domain → Bool)
    (caps : Fin numClasses → ℕ) (wire : TransducerWireSpec G W T In Unit Bool Out)
    (R : OracleRAMTransducer)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  queryCaps :
    ∀ (x : In), honestIn x → (wire.cIn.encode x).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      ∀ j : Fin numClasses,
        IsQueryBoundP
          (simulateQ (MainSecurity.restrictAnsAt (spec := W) ansW)
            (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
          (fun q => liftChalPred (W := MainSecurity.specAnsAt W ansW) (ps j) q = true)
          (caps j)

/-- 2-stage `queryCaps` obligation on a canonical transducer `R`. -/
structure Arm2QueryCap {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    (b : QueryBudget) (w n nIO : ℕ) (counts : Fin 2 → ℕ) (q_prim : ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  queryCaps :
    ∀ (x₁ : In₁) (x₂ : In₂),
      (wire.cIn₁.encode x₁).length ≤ nIO → (wire.cIn₂.encode x₂).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      IsQueryBoundP
        (simulateQ (MainSecurity.restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ b.q_total
          R.eval2Kernel w RAMMacros.none wire mid x₂ b.q_total)
        (fun q => q.isRight = true)
        q_prim

/-- **`KeyInd` `chain_halts` + `honestResp` leaf bundle**. -/
structure KeyIndChainHonestHyps (S : Setup) : Prop where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest (sigWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).sig
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest (gdhWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).gdh
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr

/-- **`KeyInd` `queryCaps` leaf bundle**. -/
structure KeyIndQueryCapHyps (S : Setup) : Prop where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) pqChalAnsBudget SigInHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).sig
      (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) pqChalAnsBudget GdhInHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).gdh
      (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr
      (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))

/-- **`KeyInd` compiled simulation leaf bundle**. -/
structure KeyIndSimHoleHyps (S : Setup) where
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimH S b w keyIndAnsCap (by have := hs.1.1; omega)
      (canonKeyIndHeadlineReds S b w n) A

structure AuthShcrCH (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr

structure AuthShcrQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2QueryCap b w n (authNIO n) (authKindCounts b) (primQueryBudget S b)
      (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthMkQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqChalAnsBudget UnitInHonest mkChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S))
      (canonAuthHeadlineReds S b w n).msgk
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthIntQC (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqChalAnsBudget UnitInHonest intChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (intWire (authGame S))
      (canonAuthHeadlineReds S b w n).int
      (UnboundedAssembly.AuthAdvOK S b)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
