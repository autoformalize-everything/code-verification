/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean
import ProofLib.IPM
import ProofLib.VDec.V2
meta import Lean
meta import ProofLib.IPM
meta import ProofLib.VDec.V2

/-!
# Performance & Regression Tests for IPM Splitting/Framing and VDec V2 Side-Goal Solving

Covers:
1. 30-leaf interleaved `ipm goal split left` / `right` confirming linear-time splitting and zero
   `Env.mkNode` terms emitted by `splitEnvCtxBy` (avoiding exponential `Env.mkNode` reduction).
2. 40-leaf `ptsToU64` `ipm frame` benchmark confirming single-pass normalization, zero
   `ctxOfEnv`/`inferType` churn, and atomic-leaf fast paths under tight heartbeats.
3. 150-hypothesis `VDec.V2.Tactics.solvePureSideGoal` failure and success benchmarks confirming
   pruned context handling, cached `SimpTheorems`, and bounded default-transparency `assumption`.
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmSplitAndSideGoalPerf

open Lean Meta Elab Tactic
open Arm64 AtomSep AtomSep.IPM AtomSep.IPM.Engine AsmCore VDec.V2

/-! ## 1. 30-Leaf Interleaved `ipm goal split` Benchmark & Zero-`Env.mkNode` Structural Check -/

private def atomChain30 (p : Nat → SepProp) : SepProp :=
  p 0 ∗ p 1 ∗ p 2 ∗ p 3 ∗ p 4 ∗ p 5 ∗ p 6 ∗ p 7 ∗ p 8 ∗ p 9 ∗
  p 10 ∗ p 11 ∗ p 12 ∗ p 13 ∗ p 14 ∗ p 15 ∗ p 16 ∗ p 17 ∗ p 18 ∗ p 19 ∗
  p 20 ∗ p 21 ∗ p 22 ∗ p 23 ∗ p 24 ∗ p 25 ∗ p 26 ∗ p 27 ∗ p 28 ∗ p 29

private def atomEven15 (p : Nat → SepProp) : SepProp :=
  p 0 ∗ p 2 ∗ p 4 ∗ p 6 ∗ p 8 ∗ p 10 ∗ p 12 ∗ p 14 ∗
  p 16 ∗ p 18 ∗ p 20 ∗ p 22 ∗ p 24 ∗ p 26 ∗ p 28

private def atomOdd15 (p : Nat → SepProp) : SepProp :=
  p 1 ∗ p 3 ∗ p 5 ∗ p 7 ∗ p 9 ∗ p 11 ∗ p 13 ∗ p 15 ∗
  p 17 ∗ p 19 ∗ p 21 ∗ p 23 ∗ p 25 ∗ p 27 ∗ p 29

set_option maxHeartbeats 100000 in
theorem bench_ipm_split_left_30 (p : Nat → SepProp) :
    atomChain30 p ⊢ (atomEven15 p ∗ atomOdd15 p) := by
  dsimp only [atomChain30, atomEven15, atomOdd15]
  ipm enter as [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
                h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
                h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]
  ipm goal split left [h0, h2, h4, h6, h8, h10, h12, h14,
                       h16, h18, h20, h22, h24, h26, h28]
  · ipm frame
  · ipm frame

set_option maxHeartbeats 100000 in
theorem bench_ipm_split_right_30 (p : Nat → SepProp) :
    atomChain30 p ⊢ (atomEven15 p ∗ atomOdd15 p) := by
  dsimp only [atomChain30, atomEven15, atomOdd15]
  ipm enter as [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
                h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
                h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]
  ipm goal split right [h1, h3, h5, h7, h9, h11, h13, h15,
                        h17, h19, h21, h23, h25, h27, h29]
  · ipm frame
  · ipm frame

/-- Verify structurally that `splitEnvCtxBy` emits zero `Env.mkNode` constants on a 30-leaf tree
    and produces a well-typed split proof. -/
meta def checkSplitZeroMkNode : MetaM Unit := do
  let some ops ← findIpmOpsForProp? (mkConst ``SepProp)
    | throwError "checkSplitZeroMkNode: SepProp IpmOps not registered"
  let ctx := IpmCtx.ofOps ops
  let pTy ← mkArrow (mkConst ``Nat) (mkConst ``SepProp)
  withLocalDeclD `p pTy fun pFVar => do
    let mut env := ctx.mkEnvLeaf (mkStrLit "h0") (mkApp pFVar (mkNatLit 0))
    for i in [1:30] do
      let leaf := ctx.mkEnvLeaf (mkStrLit s!"h{i}") (mkApp pFVar (mkNatLit i))
      env := ctx.mkEnvNode env leaf
    let (lEnv, rEnv, prf) ← splitEnvCtxBy ctx env (fun nm =>
      match (nm.drop 1).toString.toNat? with
      | some k => k % 2 == 0
      | none => false)
    let hasMkNode (e : Expr) : Bool :=
      (e.find? fun s => s.isConstOf ``Env.mkNode).isSome
    if hasMkNode lEnv || hasMkNode rEnv || hasMkNode prf then
      throwError "splitEnvCtxBy emitted Env.mkNode in output or proof"
    let _ ← inferType prf

run_meta checkSplitZeroMkNode

/-! ## 2. 40-Leaf `ptsToU64` `ipm frame` Benchmark -/

private def ptsToU64Chain (base : BitVec 64) (v : Nat → BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => ptsToU64 (base + BitVec.ofNat 64 (8 * n)) .full (v n) ∗ ptsToU64Chain base v n

private def ptsToU64ChainRev (base : BitVec 64) (v : Nat → BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => ptsToU64ChainRev base v n ∗ ptsToU64 (base + BitVec.ofNat 64 (8 * n)) .full (v n)

set_option maxHeartbeats 150000 in
theorem bench_ipm_frame_40_ptsToU64 (base : BitVec 64) (v : Nat → BitVec 64) :
    ptsToU64Chain base v 40 ⊢ ptsToU64ChainRev base v 40 := by
  dsimp only [ptsToU64Chain, ptsToU64ChainRev]
  ipm enter
  ipm frame

/-! ## 3. 150-Hypothesis `solvePureSideGoal` Failure & Success Benchmark -/

private def myLenPred (bs : List (BitVec 8)) : Prop := bs.length = 64

private def globalTableBytes : List (BitVec 8) := List.replicate 200 0#8

private abbrev pairBytes (i : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (48 + i / 10), BitVec.ofNat 8 (48 + i % 10)]

private def heavyOpaquePred (x : BitVec 64) (n : Nat) : Prop :=
  (x.toNat + n) % 7 = 3 ∧ (x + 1#64).toNat + n < 2 ^ 65

private meta def withManyRegs (i : Nat) (bv64 base : Expr) (k : MetaM Unit) : MetaM Unit :=
  match i with
  | 0 => k
  | n + 1 =>
    withLocalDeclD (Name.mkSimple s!"r{n}") bv64 fun rFVar => do
      let rhs ← mkAppM ``HAdd.hAdd #[base, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit (8 * n)]]
      let eqTy ← mkEq rFVar rhs
      withLocalDeclD (Name.mkSimple s!"hr{n}") eqTy fun _ =>
        withManyRegs n bv64 base k

private meta def withManyLists (i : Nat) (bytesTy : Expr) (k : MetaM Unit) : MetaM Unit :=
  match i with
  | 0 => k
  | n + 1 =>
    withLocalDeclD (Name.mkSimple s!"buf{n}") bytesTy fun bFVar => do
      let lenE ← mkAppM ``List.length #[bFVar]
      let eqTy ← mkEq lenE (mkNatLit (16 + n))
      withLocalDeclD (Name.mkSimple s!"hbuf{n}") eqTy fun _ =>
        withManyLists n bytesTy k

private meta def withManyOpaque (i : Nat) (base : Expr) (k : MetaM Unit) : MetaM Unit :=
  match i with
  | 0 => k
  | n + 1 =>
    let predTy := mkApp2 (mkConst ``heavyOpaquePred) base (mkNatLit n)
    withLocalDeclD (Name.mkSimple s!"hopq{n}") predTy fun _ =>
      withManyOpaque n base k

private meta def withManySpatial (i : Nat) (base : Expr) (k : MetaM Unit) : MetaM Unit :=
  match i with
  | 0 => k
  | n + 1 => do
    let pExpr ← mkAppM ``AtomSep.ptsToU64 #[base, mkConst ``Dfrac.full, base]
    let entTy ← mkAppM ``AtomSep.Entails #[pExpr, pExpr]
    withLocalDeclD (Name.mkSimple s!"hsep{n}") entTy fun _ =>
      withManySpatial n base k

/-- Build a 150+ local-hypothesis context mimicking large VDec V2 proofs (spatial/program
    hypotheses, 50 unrelated register equalities, 50 unrelated byte-list length facts, opaque
    predicates, and target-relevant hypotheses) and exercise both failing and succeeding
    `solvePureSideGoal` queries under a tight heartbeat cap. -/
meta def runBench150Hyps : MetaM Unit := do
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let bv32 := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bytesTy := mkApp (mkConst ``List [Level.zero]) bv8
  let natTy := mkConst ``Nat
  withLocalDeclD `base bv64 fun base =>
  withLocalDeclD `sPtr bv64 fun sPtr =>
  withLocalDeclD `addr bv64 fun addr =>
  withLocalDeclD `v64 bv64 fun v64 =>
  withLocalDeclD `w64 bv64 fun w64 =>
  withLocalDeclD `x32 bv32 fun x32 =>
  withLocalDeclD `b0 bv8 fun b0 =>
  withLocalDeclD `b1 bv8 fun b1 =>
  withLocalDeclD `off natTy fun off =>
  withLocalDeclD `bsTgt bytesTy fun bsTgt =>
  withLocalDeclD `bsAlias bytesTy fun bsAlias =>
  withLocalDeclD `bsNz bytesTy fun bsNz =>
  withLocalDeclD `bsUnk bytesTy fun bsUnk =>
  withLocalDeclD `tableBs bytesTy fun tableBs =>
  withManyRegs 50 bv64 base <|
  withManyLists 50 bytesTy <|
  withManyOpaque 20 base <|
  withManySpatial 20 base <| do
    let hTgtTy := mkApp (mkConst ``myLenPred) bsTgt
    let hOffTy ← mkAppM ``LE.le #[off, mkNatLit 32]
    let hAliasTy ← mkEq bsAlias (mkApp (mkConst ``AsmCore.leBytes64) v64)
    let alignLhs ← mkAppM ``HAnd.hAnd #[addr, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 7]]
    let hAlignTy ← mkEq alignLhs (← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 0])
    let bsNzLen ← mkAppM ``List.length #[bsNz]
    let sPtrPlus ← mkAppM ``HAdd.hAdd #[sPtr, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, bsNzLen]]
    let hNzTy ← mkEq (← mkAppM ``BEq.beq #[sPtrPlus, sPtr]) (mkConst ``Bool.false)
    let hTblTy ← mkEq (← mkAppM ``List.length #[tableBs]) (mkNatLit 200)
    let hGlobalTblTy ← mkEq (← mkAppM ``List.length #[mkConst ``globalTableBytes]) (mkNatLit 200)
    let hGeTy ← mkAppM ``GE.ge #[mkNatLit 32, off]
    let nilBytes := mkApp (mkConst ``List.nil [Level.zero]) bv8
    let hNotNilTy := mkApp (mkConst ``Not) (← mkEq bsUnk nilBytes)
    withLocalDeclD `hTgt hTgtTy fun _ =>
    withLocalDeclD `hOff hOffTy fun _ =>
    withLocalDeclD `hAlias hAliasTy fun _ =>
    withLocalDeclD `hAlign hAlignTy fun _ =>
    withLocalDeclD `hNz hNzTy fun _ =>
    withLocalDeclD `hTbl hTblTy fun _ =>
    withLocalDeclD `hGlobalTbl hGlobalTblTy fun _ =>
    withLocalDeclD `hGe hGeTy fun _ =>
    withLocalDeclD `hNotNil hNotNilTy fun _ => do
      let lctx ← getLCtx
      if lctx.numIndices < 150 then
        throwError "expected ≥150 local decls, got {lctx.numIndices}"
      let runCheck (label : String) (goalTy : Expr) (expectOk : Bool) : MetaM Unit := do
        let m ← mkFreshExprMVar (mkConst ``True)
        let res? ← Term.TermElabM.run'
          ((VDec.V2.Tactics.solvePureSideGoal goalTy).run
            { elaborator := `bench150 } |>.run' { goals := [m.mvarId!] })
        match expectOk, res? with
        | true, some prf =>
          let ty ← inferType prf
          if !(← isDefEq ty goalTy) then
            throwError "{label}: ill-typed proof"
        | true, none => throwError "{label}: unexpectedly failed"
        | false, none => Pure.pure ()
        | false, some _ => throwError "{label}: unexpectedly succeeded"
      -- Failure queries (must fast-reject without 150-hyp `assumption`/`simp_all` blowup).
      let fail1 ← mkEq (← mkAppM ``List.length #[bsUnk]) (mkNatLit 16)
      let fail2 ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, mkNatLit 16], ← mkAppM ``List.length #[bsUnk]]
      let fail3 ← mkEq (mkApp2 (mkConst ``AsmCore.MemWidth.isAligned) (mkConst ``AsmCore.MemWidth.X64) base)
        (mkConst ``Bool.true)
      let fail4 ← mkEq (← mkAppM ``List.length #[bsTgt]) (mkNatLit 128)
      runCheck "fail_unk_len" fail1 false
      runCheck "fail_unk_bound" fail2 false
      runCheck "fail_unaligned" fail3 false
      runCheck "fail_wrong_len" fail4 false
      -- Success queries covering every stage of `solvePureSideGoal`.
      -- (1) Pruned default-transparency `assumption` (`myLenPred bsTgt` -> `bsTgt.length = 64`).
      let ok1 ← mkEq (← mkAppM ``List.length #[bsTgt]) (mkNatLit 64)
      runCheck "ok_default_assumption" ok1 true
      -- (2) Cached target length simp (`(leBytes64 v ++ leBytes64 w).length = 16`).
      let catBytes ← mkAppM ``HAppend.hAppend
        #[mkApp (mkConst ``AsmCore.leBytes64) v64, mkApp (mkConst ``AsmCore.leBytes64) w64]
      let ok2 ← mkEq (← mkAppM ``List.length #[catBytes]) (mkNatLit 16)
      runCheck "ok_len_simp" ok2 true
      -- (3) Cached `List.cons`/`List.nil` length simp (both literal `[b0, b1]` and `@[reducible]` `abbrev`).
      let consList ← mkAppM ``List.cons #[b0, ← mkAppM ``List.cons #[b1, mkApp (mkConst ``List.nil [Level.zero]) bv8]]
      let ok3 ← mkEq (← mkAppM ``List.length #[consList]) (mkNatLit 2)
      runCheck "ok_cons_simp" ok3 true
      let ok3b ← mkEq (← mkAppM ``List.length #[mkApp (mkConst ``pairBytes) off]) (mkNatLit 2)
      runCheck "ok_reducible_abbrev_cons_simp" ok3b true
      -- (4) Cached pruned `simpAll` (`bsAlias.length = 8` from `bsAlias = leBytes64 v64`).
      let ok4 ← mkEq (← mkAppM ``List.length #[bsAlias]) (mkNatLit 8)
      runCheck "ok_simp_all_pruned" ok4 true
      -- (5) Alignment fast path (`isAligned .X64 addr = true` from `(addr &&& 7#64) = 0#64`,
      --     plus closed ground `isAligned .X64 0x1000#64 = true`).
      let ok5a ← mkEq (mkApp2 (mkConst ``AsmCore.MemWidth.isAligned) (mkConst ``AsmCore.MemWidth.X64) addr)
        (mkConst ``Bool.true)
      runCheck "ok_align_hyp" ok5a true
      let ok5b ← mkEq
        (mkApp2 (mkConst ``AsmCore.MemWidth.isAligned) (mkConst ``AsmCore.MemWidth.X64)
          (← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 0x1000]))
        (mkConst ``Bool.true)
      runCheck "ok_align_ground" ok5b true
      -- (6) Bounded pruned `bv_omega` (`0 + 1 ≤ bsNz.length`).
      let ok6 ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit 0, mkNatLit 1], bsNzLen]
      runCheck "ok_bv_omega" ok6 true
      -- (7) `divMod` table-index bound path (`((zeroExtend 64 ((x32 % 10000#32) / 100#32)) <<< 1).toNat + 2 ≤ tableBs.length`).
      let xMod ← mkAppM ``HMod.hMod #[x32, ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 10000]]
      let xDiv ← mkAppM ``HDiv.hDiv #[xMod, ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 100]]
      let xExt ← mkAppM ``BitVec.zeroExtend #[mkNatLit 64, xDiv]
      let xShl ← mkAppM ``HShiftLeft.hShiftLeft #[xExt, mkNatLit 1]
      let xNat ← mkAppM ``BitVec.toNat #[xShl]
      let ok7 ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[xNat, mkNatLit 2], ← mkAppM ``List.length #[tableBs]]
      runCheck "ok_div_mod_shift" ok7 true
      -- (8) 0-FVar global-constant length hypothesis (`globalTableBytes.length = 200`).
      let ok8 ← mkAppM ``LE.le
        #[← mkAppM ``HAdd.hAdd #[xNat, mkNatLit 2], ← mkAppM ``List.length #[mkConst ``globalTableBytes]]
      runCheck "ok_zero_fvar_global_tbl" ok8 true
      -- (9) Definitionally equal head families (`GE.ge` vs `LE.le`, `Not` vs `Ne`).
      let ok9a ← mkAppM ``LE.le #[off, mkNatLit 32]
      runCheck "ok_head_family_ge_le" ok9a true
      let ok9b ← mkAppM ``Ne #[bsUnk, nilBytes]
      runCheck "ok_head_family_not_ne" ok9b true

set_option maxHeartbeats 150000 in
run_meta runBench150Hyps

end AtomSep.Testing.IpmSplitAndSideGoalPerf
