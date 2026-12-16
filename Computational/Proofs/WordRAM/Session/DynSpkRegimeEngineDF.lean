/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2  -- proof-setup: allow-public-import redFSAuthDFShiftedPaperMultiGenProg appears in exported signature
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import redFSAuthDFPaperMulti* appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed appears in exported signature
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine  -- proof-setup: allow-public-import MultiFsSrcBoundsSharp appears in exported signatures

/-!
# Zero-Heartbeat `MultiFsSrcBoundsSharp` Bounds for `OuterDF` Stage-2 Multi-FS Programs

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Consolidates the 5 `TightAdviceOuterDFFs{Engine,Paper,Shifted,BucketT,BucketF}` modules into one
compact module with **zero heartbeat overrides** by decomposing each program into per-metric
and per-branch `auto_ast` sub-lemmas.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompQF macroLenSpec tightLenSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine (MultiFsDFRed MultiFsSrcBoundsSharp
  ckaCoinBranchDFRed_multiFsSharp)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (ckaOpL ckaOpW ckaQOp ckaTOpL
  ckaTOpL_le_ckaOpL6 ckaVarC compLoopCtrlNodes compLoopCtrlNodes_eq_ast compOpW_eq_ast
  compQWeight_eq_ast compSQWeight_eq_ast compSmallCtrlNodes compSmallCtrlNodes_eq_ast
  compVarOpQ_eq_ast qfCompLen qfCompLen_eq_ast)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compQWeight compSQWeight compVarCount)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (routerQLenCapSharpVal
  routerQOpWCap)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeEngineDF

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

/-! ## §1. Hoisted Zero-HB Sub-Lemmas for `hooksFSMultiC` Receive Branches -/

private abbrev DFMultiI (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

set_option maxRecDepth 4096 in
private theorem fsMulti_deliver_qf (L B Δcka maxSkip : ℕ) (mo moCfg : CryptoGames.SM.Construction.Mode)
    (la : Bool) ⦃t1 t2 u Γ'⦄ :
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B
    let I := DFMultiI ℓ Pt
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverEC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L maxSkip
        (CryptoGames.SM.Engine.modeCfgEC O moCfg)
        (Γ' := _ :: t1 :: t2 :: .prod _ u :: Γ') (.fst .v3) .v0) ≤ 90000 := by
  intro O I spT spM; auto_ast [ckaTOpL_le_ckaOpL6]

set_option maxRecDepth 4096 in
private theorem fsMulti_inject_qf (L B Δcka qep : ℕ) (mo moCfg : CryptoGames.SM.Construction.Mode)
    (la : Bool) ⦃t1 u Γ'⦄ :
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B
    let I := DFMultiI ℓ Pt
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.injectEC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L (2 + Δcka) qep
        (CryptoGames.SM.Engine.modeCfgEC O moCfg)
        (Γ' := _ :: t1 :: .prod _ u :: Γ') (.fst .v2) .v0) ≤ 94000 := by
  intro O I spT spM; auto_ast [ckaTOpL_le_ckaOpL6]

set_option maxRecDepth 4096 in
private theorem fsMulti_deliverForge_qf (L B Δcka qep : ℕ) (mo moCfg : CryptoGames.SM.Construction.Mode)
    (la : Bool) ⦃u Γ'⦄ :
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B
    let I := DFMultiI ℓ Pt
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverForgeEC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L (2 + Δcka) qep
        (CryptoGames.SM.Engine.modeCfgEC O moCfg)
        (Γ' := _ :: .prod _ u :: Γ') (.fst .v1) .v0) ≤ 100000 := by
  intro O I spT spM; auto_ast [ckaTOpL_le_ckaOpL6]

set_option maxRecDepth 4096 in
private theorem fsMulti_injectGen_qf (b1 : Bool) (L B Δcka qep tStar : ℕ)
    (mo moCfg : CryptoGames.SM.Construction.Mode) (la : Bool) ⦃t1 u Γ'⦄ :
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B
    let I := DFMultiI ℓ Pt
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.injectECGen b1
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L (2 + Δcka) qep tStar
        (CryptoGames.SM.Engine.modeCfgEC O moCfg)
        (Γ' := _ :: t1 :: .prod _ u :: Γ') (.fst .v2) .v0) ≤ 96000 := by
  intro O I spT spM; auto_ast [ckaTOpL_le_ckaOpL6]

set_option maxRecDepth 4096 in
private theorem fsMulti_deliverForgeGen_qf (b1 : Bool) (L B Δcka qep tStar : ℕ)
    (mo moCfg : CryptoGames.SM.Construction.Mode) (la : Bool) ⦃u Γ'⦄ :
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B
    let I := DFMultiI ℓ Pt
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverForgeECGen b1
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L (2 + Δcka) qep tStar
        (CryptoGames.SM.Engine.modeCfgEC O moCfg)
        (Γ' := _ :: .prod _ u :: Γ') (.fst .v1) .v0) ≤ 102000 := by
  intro O I spT spM; auto_ast [ckaTOpL_le_ckaOpL6]

/-! ## §2. Parametric Zero-HB `MultiFsSrcBoundsSharp` Generator -/

/-- Emit 9 per-metric zero-HB `auto_ast` lemmas and combine into `MultiFsSrcBoundsSharp`. -/
local macro "mk_df_multi_bounds" nm:ident params:bracketedBinder* " | " args:ident* " => "
    prog:term "," b0:term "," lIf:num "," lH:num "," w:num "," ql:num "," qw:num "," v:num ","
    sc:num "," sq:num "," lc:num : command => do
  let nQfIf := Lean.mkIdent (nm.getId.appendAfter "_qfIf")
  let nQfH := Lean.mkIdent (nm.getId.appendAfter "_qfH")
  let nOp := Lean.mkIdent (nm.getId.appendAfter "_opW")
  let nQl := Lean.mkIdent (nm.getId.appendAfter "_qLen")
  let nQw := Lean.mkIdent (nm.getId.appendAfter "_qOpW")
  let nVr := Lean.mkIdent (nm.getId.appendAfter "_varC")
  let nSc := Lean.mkIdent (nm.getId.appendAfter "_sc")
  let nSq := Lean.mkIdent (nm.getId.appendAfter "_sq")
  let nLc := Lean.mkIdent (nm.getId.appendAfter "_lc")
  let lSum := Lean.Syntax.mkNumLit (toString (lIf.getNat + lH.getNat))
  let c1a ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQfIf $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
            R₀.finish ≤ $lIf := by
      intro R₀; simp only [qfCompLen_eq_ast]; auto_ast [ckaTOpL_le_ckaOpL6])
  let c1b ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQfH $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
          R₀.handle ≤ $lH := by
      intro R₀
      have hDel := fsMulti_deliver_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)
      have hInj := fsMulti_inject_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)
      have hDf := fsMulti_deliverForge_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)
      have hInjG := fsMulti_injectGen_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)
      have hDfG := fsMulti_deliverForgeGen_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
      dsimp only [DFMultiI] at hDel hInj hDf hInjG hDfG
      simp only [qfCompLen_eq_ast]; auto_ast [ckaTOpL_le_ckaOpL6])
  let c2 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nOp $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ $w := by
      intro R₀; simp only [compOpW_eq_ast]; auto_ast)
  let c3 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQl $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        compQWeight routerQLenCapSharpVal R₀.init + compQWeight routerQLenCapSharpVal R₀.handle +
          compQWeight routerQLenCapSharpVal R₀.finish ≤ $ql := by
      intro R₀; simp only [compQWeight_eq_ast]; auto_ast)
  let c4 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQw $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
          compQWeight routerQOpWCap R₀.finish ≤ $qw := by
      intro R₀; simp only [compQWeight_eq_ast]; auto_ast)
  let c5 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nVr $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        (compVarCount R₀.init + compOpW ckaVarC R₀.init +
            compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
          (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
            compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
          (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
            compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ $v := by
      intro R₀; simp only [compVarOpQ_eq_ast]; auto_ast)
  let c6 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nSc $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle +
          compSmallCtrlNodes R₀.finish ≤ $sc := by
      intro R₀; simp only [compSmallCtrlNodes_eq_ast]; auto_ast)
  let c7 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nSq $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
          compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
          compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ $sq := by
      intro R₀; simp only [compSQWeight_eq_ast]; auto_ast)
  let c8 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nLc $params:bracketedBinder* :
        let R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam $b0 := $prog
        compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle +
          compLoopCtrlNodes R₀.finish ≤ $lc := by
      intro R₀; simp only [compLoopCtrlNodes_eq_ast]; auto_ast)
  let cMain ← `(command|
    theorem $nm $params:bracketedBinder* :
        MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam) $b0 $lSum $w $ql $qw $v $sc $sq $lc ($prog) := by
      have h1 := $nQfIf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) $args*
      have h2 := $nQfH (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) $args*
      exact ⟨by omega,
        $nOp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) $args*,
        $nQl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) $args*,
        $nQw (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) $args*,
        $nVr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) $args*,
        $nSc (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) $args*,
        $nSq (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) $args*,
        $nLc (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) $args*⟩)
  return ⟨Lean.mkNullNode
    #[c1a.raw, c1b.raw, c2.raw, c3.raw, c4.raw, c5.raw, c6.raw, c7.raw, c8.raw, cMain.raw]⟩

mk_df_multi_bounds redFSAuthDFPaperMultiProg_multiFsSharp
    (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) |
    L B Δcka qep maxSkip la tL t =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t,
    B, 51100, 598900, 325000, 1215000, 4680000, 8400, 660, 50, 1

mk_df_multi_bounds redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp
    (L B Δcka qep maxSkip l tStar : ℕ) (authH la : Bool) |
    L B Δcka qep maxSkip l tStar authH la =>
    Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
      L B Δcka qep maxSkip l tStar authH la,
    B, 51100, 613900, 325000, 1215000, 4680000, 8700, 660, 50, 1

mk_df_multi_bounds redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) |
    L B Δcka Δbucket qep maxSkip la tL par =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip true la tL par,
    B, 57000, 372000, 253800, 1012000, 3720000, 5680, 500, 33, 1

mk_df_multi_bounds redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) |
    L B Δcka Δbucket qep maxSkip la tL par =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip false la tL par,
    B, 57000, 452000, 253800, 1012000, 3720000, 6230, 540, 36, 1

/-- Concrete `MultiFsSrcBoundsSharp` for the coin-branched `B_fs_u` shallow program. -/
theorem redFSAuthDFPaperMultiBucketCoin_multiFsSharp [Zero Pt] (L B Δcka Δbucket qep maxSkip : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B 938900 507600 2024000 7440000 11930 1060 71 2
      (Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
        ℓ Pt C Dh encPt encT defaultIdOf lam B
        (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
          maxSkip true la tL par)
        (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
          maxSkip false la tL par)) :=
  ckaCoinBranchDFRed_multiFsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) B _ _
    (redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp L B Δcka Δbucket qep maxSkip la tL par)
    (redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp L B Δcka Δbucket qep maxSkip la tL par)

end Computational.Proofs.WordRAM.Session.DynSpkRegimeEngineDF
