/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import Lean.Meta.Sym.Grind
public import ProofLib.Core.V5.MidProg.Tactics
public import ProofLib.Core.V5.MidProg.IpmBridge
public import ProofLib.Core.V5.SymGrind

/-!
# Tier-0 (`MidProg`) `Sym.Grind`-Backed VC Generator (`ProofLib.Core.V5.MidProg.VCGen`)

- **Layer / Role**: ISA-agnostic V5 tactic engine (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Capabilities**:
  1. Carries a persistent Lean `v4.36.0` `Lean.Meta.Grind.Goal` E-graph across basic-block symbolic
     execution on Tier-0 `MidProg` (`wpFnTerm`, `wpBlockTerm`, `MidBlockCtx.wpBlk`, `wpOps`,
     `wpTerm`) and IPM (`EnvsEntails`) goals.
  2. Automatically unpacks `∃ₛ` and `⌜φ⌝` preconditions from the LHS and internalizes them into
     the E-graph so pure facts immediately feed branch pruning and offset discharge.
  3. **Dead-branch pruning & auto-splitting**: discharges `Term.condBr` conditions modulo the live
     E-graph (`v5GrindDecideBool?`) so infeasible branches disappear silently; splits live branches
     and internalizes each branch guard into its child `Grind.Goal`.
  4. **E-graph pointer & slice resolution**: steps `Op.load` and `Op.store` (exact `ptsTo`/`ptsToU*`,
     `ptsToUninit`, byte-0 `ldrb`, general-width slice loads, and `.w8` slice stores) even when
     addresses are rewritten modulo `BitVec` identities (`h.ctrl + (posRaw &&& mask)`, aliases,
     associativity).
  5. **Speculative `Term.ret` reclamation & framing**: automatically closes finished return goals
     (via `prog_reclaim` + `v5_ipm_frame`) and closes pure VCs via `Goal.grind`.
  6. Exports `prog_branch_grind` (a `Sym.Grind`-powered branch resolver).
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

open AtomSep AtomSep.IPM
open ProofLib.V4
open ProofLib.V4.Tactics

public section

syntax "prog_branch_grind" : tactic

end

public meta section

open Lean Meta Elab Tactic
open Lean.Meta.Grind (GrindM)

/-- Run a `TacticM α` action on a single `mvarId` inside `MetaM` (and `GrindM`), returning
    `(result, remainingGoals)`. -/
def runSingleGoalTacticVal {α : Type} [Inhabited α] (mvarId : MVarId) (tac : TacticM α) :
    MetaM (α × List MVarId) := do
  let ref ← IO.mkRef (default : α)
  let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run mvarId do
    ref.set (← tac)
  return (← ref.get, gs)

/-- Lift a `TacticM Bool` step operating on a single `mvarId` into `MetaM`, returning the list of
    resulting goals if the tactic returned `true`, or `none` on failure (restoring state). -/
def runSingleGoalTactic? (mvarId : MVarId) (tac : TacticM Bool) :
    MetaM (Option (List MVarId)) := do
  let st ← saveState
  try
    let (ok, gs) ← runSingleGoalTacticVal mvarId tac
    if ok then
      return some gs
    restoreState st
    return none
  catch _ =>
    restoreState st
    return none

/-- Lift a `TacticM Unit` step on a single `mvarId` into `MetaM`, returning `some gs` on success
    or `none` on failure. -/
def runSingleGoalTacticUnit? (mvarId : MVarId) (tac : TacticM Unit) :
    MetaM (Option (List MVarId)) := do
  let st ← saveState
  try
    let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run mvarId tac
    return some gs
  catch _ =>
    restoreState st
    return none

/-- E-graph-backed `.load` stepper on `mvarId`: handles exact `ptsTo` / `ptsToU*` loads modulo
    E-graph address equality, byte-0 `.w8` loads from `ptsToU*`, and `.w8`/`.w16`/`.w32`/`.w64`
    slice loads at E-graph-resolved offsets (`base + (posRaw &&& mask)`, aliases, etc.). -/
def stepProgLoadGrind (goal : Grind.Goal) : GrindM (Option MVarId) := do
  let mvarId := goal.mvarId
  -- Fast path: reuse Tier-0 syntactic byte-0 and slice loaders first.
  if let some [g1] ← runSingleGoalTactic? mvarId runProgLoadScalarByte0 then
    return some g1
  if let some [g1] ← runSingleGoalTactic? mvarId runProgLoadSlice then
    return some g1
  -- Extract load site directly from `mvarId`.
  let site? ← mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    let some (ops, pre, rhs) ← extractProgEntails? target | return none
    let some wa := matchApp? (← whnfR rhs) ``wpOps 10 | return none
    if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
    let some (opHead, rest) ← matchOpCons? wa[7]! | return none
    let some la := matchApp? (← whnfR opHead) ``Op.load 2 | return none
    let (memW, addrVar, env) := (la[0]!, la[1]!, wa[8]!)
    let some addrIdx ← evalNatLit? addrVar | return none
    let (elems, tail?) ← unpackListPrefix env
    if tail?.isSome && addrIdx ≥ elems.length then return none
    let (_, hGet) ← evalEnvGetPf env addrVar
    let rawVal := (elems[addrIdx]?).getD
      (mkApp2 (mkConst ``Val.int) (mkConst ``W.w64) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)))
    let rawW ← whnfR rawVal
    let (addrExpr, hGetAs64) ←
      if rawW.isAppOfArity ``Val.int 2 then
        if ← withTransparency .reducible <| isDefEq (rawW.getArg! 0) (mkConst ``W.w64) then
          let a := rawW.getArg! 1
          let h ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.as64, hGet])
            (mkApp (mkConst ``val_as64_int) a)
          pure (a, h)
        else
          pure (mkApp (mkConst ``Val.as64) rawVal, ← mkAppM ``congrArg #[mkConst ``Val.as64, hGet])
      else
        pure (mkApp (mkConst ``Val.as64) rawVal, ← mkAppM ``congrArg #[mkConst ``Val.as64, hGet])
    return some (target, ops, pre, wa, memW, addrVar, rest, env, addrExpr, hGetAs64)
  let some (target, ops, pre, wa, memW, addrVar, rest, env, addrExpr, hGetAs64) := site?
    | return none
  let (arch, envCtx, cfg, ab, onExit, k) := (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[9]!)
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bsListTy := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let getInst := mkApp (mkConst ``List.instGetElemNatLtLength [Level.zero]) bv8Ty
  let wBytes := mkApp (mkConst ``MemW.bytes) memW
  let isW8 : Bool ← mvarId.withContext do pure ((← whnfR memW).isConstOf ``MemW.w8)
  mvarId.withContext do
    for atom in flattenSepConj ops pre do
      if let some (pBase, dq, bs, wasUnfolded) ← matchPtsTo? ops atom then
        -- Attempt 1: Exact `ptsTo pBase dq bs` (including unfolded `ptsToU*`) modulo E-graph equality.
        let addrEqTy ← mkEq addrExpr pBase
        if let some hAddrEq ← v5GrindDischarge? goal addrEqTy 25000 then
          let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) wBytes
          if let some hLen ← v5GrindDischarge? goal lenTy 25000 then
            if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
              let hAddrFull ← mkEqTrans hGetAs64 hAddrEq
              let decoded := mkApp2 (mkConst ``Val.decodeLE) memW bs
              let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) decoded env
              let rhs' := mkApp10 (mkConst ``wpOps) ops.propTy arch (mkConst ``LeakModel.erased)
                envCtx cfg ab onExit rest env' k
              let contGoal ← mkConcreteEntailsMVar ops pre rhs' `grind_load
              let pf ← mkAppOptM ``wpOps_load_ptsTo_pulled_erased
                #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                  some rest, some env, some k, some pre, some frame, some pBase, some dq, some bs,
                  some hPull, some hAddrFull, some hLen, some contGoal]
              if ← isDefEq (← inferType pf) target then
                mvarId.assign pf
                return some contGoal.mvarId!
        -- Attempt 2: Slice load from whole-buffer `ptsTo pBase dq bs` via E-graph offset resolution.
        if !wasUnfolded then
          let cands ← v5ResolveAddrCandidates goal addrExpr pBase
          for (offExpr, hOffEq) in cands do
            if isW8 then
              let ltTy ← mkAppM ``LT.lt #[offExpr, mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs]
              if let some hLt ← v5GrindDischarge? goal ltTy 35000 then
                if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
                  let hAddrFull ← mkEqTrans hGetAs64 hOffEq
                  let byteExpr ← mkAppOptM ``GetElem.getElem
                    #[some bsListTy, some (mkConst ``Nat), some bv8Ty, none, some getInst,
                      some bs, some offExpr, some hLt]
                  let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val)
                    (mkApp2 (mkConst ``Val.int) (mkConst ``W.w8) byteExpr) env
                  let rhs' := mkApp10 (mkConst ``wpOps) ops.propTy arch (mkConst ``LeakModel.erased)
                    envCtx cfg ab onExit rest env' k
                  let contGoal ← mkConcreteEntailsMVar ops pre rhs' `grind_slice_load
                  let pf ← mkAppOptM ``wpOps_load_slice_u8_pulled_erased
                    #[none, some arch, some envCtx, some cfg, some ab, some onExit, some addrVar,
                      some rest, some env, some k, some pre, some frame, some pBase, some dq, some bs,
                      some offExpr, some hPull, some hAddrFull, some hLt, some contGoal]
                  if ← isDefEq (← inferType pf) target then
                    mvarId.assign pf
                    return some contGoal.mvarId!
            else
              let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offExpr, wBytes],
                mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs]
              if let some hBound ← v5GrindDischarge? goal boundTy 35000 then
                if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
                  let hAddrFull ← mkEqTrans hGetAs64 hOffEq
                  let dropBs := mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty offExpr bs
                  let sliceBs := mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes dropBs
                  let decoded := mkApp2 (mkConst ``Val.decodeLE) memW sliceBs
                  let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) decoded env
                  let rhs' := mkApp10 (mkConst ``wpOps) ops.propTy arch (mkConst ``LeakModel.erased)
                    envCtx cfg ab onExit rest env' k
                  let contGoal ← mkConcreteEntailsMVar ops pre rhs' `grind_slice_load
                  let pf ← mkAppOptM ``wpOps_load_slice_pulled_erased
                    #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                      some rest, some env, some k, some pre, some frame, some pBase, some dq, some bs,
                      some offExpr, some hPull, some hAddrFull, some hBound, some contGoal]
                  if ← isDefEq (← inferType pf) target then
                    mvarId.assign pf
                    return some contGoal.mvarId!
    return none

/-- E-graph-backed `.store` stepper on `mvarId`: handles exact `ptsToUninit`/`ptsTo .full` stores
    modulo E-graph address equality and single-byte `.w8` slice stores into `ptsTo base .full bs`. -/
def stepProgStoreGrind (goal : Grind.Goal) : GrindM (Option MVarId) := do
  let mvarId := goal.mvarId
  -- Fast path: reuse Tier-0 syntactic exact store first.
  if let some [g1] ← runSingleGoalTactic? mvarId runProgStoreExact then
    return some g1
  let site? ← mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    let some (ops, pre, rhs) ← extractProgEntails? target | return none
    let some wa := matchApp? (← whnfR rhs) ``wpOps 10 | return none
    if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
    let some (opHead, rest) ← matchOpCons? wa[7]! | return none
    let some sa := matchApp? (← whnfR opHead) ``Op.store 3 | return none
    let (memW, addrVar, valVar, env) := (sa[0]!, sa[1]!, sa[2]!, wa[8]!)
    let some addrIdx ← evalNatLit? addrVar | return none
    let some valIdx ← evalNatLit? valVar | return none
    let (elems, tail?) ← unpackListPrefix env
    if tail?.isSome && (addrIdx ≥ elems.length || valIdx ≥ elems.length) then return none
    let (_, hGetA) ← evalEnvGetPf env addrVar
    let rawA := (elems[addrIdx]?).getD
      (mkApp2 (mkConst ``Val.int) (mkConst ``W.w64) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)))
    let rawAW ← whnfR rawA
    let (addrExpr, hGetAs64) ←
      if rawAW.isAppOfArity ``Val.int 2 then
        if ← withTransparency .reducible <| isDefEq (rawAW.getArg! 0) (mkConst ``W.w64) then
          let a := rawAW.getArg! 1
          let h ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.as64, hGetA])
            (mkApp (mkConst ``val_as64_int) a)
          pure (a, h)
        else
          pure (mkApp (mkConst ``Val.as64) rawA, ← mkAppM ``congrArg #[mkConst ``Val.as64, hGetA])
      else
        pure (mkApp (mkConst ``Val.as64) rawA, ← mkAppM ``congrArg #[mkConst ``Val.as64, hGetA])
    let (valExpr, hVal) ← evalEnvGetPf env valVar
    return some (target, ops, pre, wa, memW, addrVar, valVar, rest, env, addrExpr, hGetAs64, valExpr, hVal)
  let some (target, ops, pre, wa, memW, addrVar, valVar, rest, env, addrExpr, hGetAs64, valExpr, hVal) := site?
    | return none
  let (arch, envCtx, cfg, ab, onExit, k) := (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[9]!)
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let wBytes := mkApp (mkConst ``MemW.bytes) memW
  let encVal := mkApp2 (mkConst ``Val.encodeLE) memW valExpr
  let mkPtsFull (a bs : Expr) := match ops.ptsToFn? with
    | some fn => mkApp3 fn a (mkConst ``Dfrac.full) bs
    | none => mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic a (mkConst ``Dfrac.full) bs
  let rhs' := mkApp10 (mkConst ``wpOps) ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit rest env k
  let isW8 : Bool ← mvarId.withContext do pure ((← whnfR memW).isConstOf ``MemW.w8)
  mvarId.withContext do
    for atom in flattenSepConj ops pre do
      -- 1. Exact `ptsToUninit uAddr uLen` modulo E-graph equality.
      if let some (uAddr, uLen) := matchPtsToUninit? ops atom then
        if let some hAddrEq ← v5GrindDischarge? goal (← mkEq addrExpr uAddr) 25000 then
          if ← withTransparency .default <| isDefEq uLen wBytes then
            if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
              let hAddrFull ← mkEqTrans hGetAs64 hAddrEq
              let frameClean ← denormalizeIpmExpr ops frame
              let contGoal ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull uAddr encVal) frameClean) rhs' `grind_store_uninit
              let pf ← mkAppOptM ``wpOps_store_uninit_exact_pulled_erased
                #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                  some valVar, some rest, some env, some k, some pre, some frame, some uAddr, some valExpr,
                  some hPull, some hAddrFull, some hVal, some contGoal]
              if ← isDefEq (← inferType pf) target then
                mvarId.assign pf
                return some contGoal.mvarId!
      -- 2. Exact `ptsTo pAddr .full oldBs` OR `.w8` slice store into `ptsTo pBase .full bs`.
      if let some (pBase, dq, oldBs, wasUnfolded) ← matchPtsTo? ops atom then
        if ← withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.full) then
          -- 2a. Exact store modulo E-graph equality `addr = pBase`.
          if let some hAddrEq ← v5GrindDischarge? goal (← mkEq addrExpr pBase) 25000 then
            let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty oldBs) wBytes
            if let some hLen ← v5GrindDischarge? goal lenTy 25000 then
              if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
                let hAddrFull ← mkEqTrans hGetAs64 hAddrEq
                let frameClean ← denormalizeIpmExpr ops frame
                let contGoal ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull pBase encVal) frameClean) rhs' `grind_store_full
                let pf ← mkAppOptM ``wpOps_store_full_pulled_erased
                  #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                    some valVar, some rest, some env, some k, some pre, some frame, some pBase, some oldBs, some valExpr,
                    some hPull, some hAddrFull, some hVal, some hLen, some contGoal]
                if ← isDefEq (← inferType pf) target then
                  mvarId.assign pf
                  return some contGoal.mvarId!
          -- 2b. Single-byte `.w8` slice store into `ptsTo pBase .full bs`.
          if isW8 && !wasUnfolded then
            let byteVal := mkApp2 (mkConst ``Val.asInt) (mkConst ``W.w8) valExpr
            let byteExpr ← do
              let vW ← whnfR valExpr
              if vW.isAppOfArity ``Val.int 2 then
                if ← withTransparency .reducible <| isDefEq (vW.getArg! 0) (mkConst ``W.w8) then
                  pure (vW.getArg! 1)
                else pure byteVal
              else pure byteVal
            let singletonByte := mkApp3 (mkConst ``List.cons [Level.zero]) bv8Ty byteExpr
              (mkApp (mkConst ``List.nil [Level.zero]) bv8Ty)
            let hEncTy ← mkEq (mkApp2 (mkConst ``Val.encodeLE) (mkConst ``MemW.w8)
              (mkApp2 (mkConst ``envGet) env valVar)) singletonByte
            if let some hEnc ← v5GrindDischarge? goal hEncTy 20000 then
              let cands ← v5ResolveAddrCandidates goal addrExpr pBase
              for (offExpr, hOffEq) in cands do
                let ltTy ← mkAppM ``LT.lt #[offExpr, mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty oldBs]
                if let some hLt ← v5GrindDischarge? goal ltTy 35000 then
                  if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
                    let hAddrFull ← mkEqTrans hGetAs64 hOffEq
                    let frameClean ← denormalizeIpmExpr ops frame
                    let updatedBs := mkApp4 (mkConst ``List.set [Level.zero]) bv8Ty oldBs offExpr byteExpr
                    let contGoal ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull pBase updatedBs) frameClean) rhs' `grind_store_slice
                    let pf ← mkAppOptM ``wpOps_store_slice_u8_pulled_erased
                      #[none, some arch, some envCtx, some cfg, some ab, some onExit, some addrVar,
                        some valVar, some rest, some env, some k, some pre, some frame, some pBase,
                        some oldBs, some offExpr, some byteExpr, some hPull, some hAddrFull,
                        some hEnc, some hLt, some contGoal]
                    if ← isDefEq (← inferType pf) target then
                      mvarId.assign pf
                      return some contGoal.mvarId!
    return none

/-- Resolve or split either an outer `if c = true then T else F` goal OR an entailment
    `P ⊢ (if c = true then T else F)` (produced by `Term.condBr`) using the persistent `Grind.Goal`:
    - If `c = true` is proved → prunes the false branch silently and returns `[gTrue]`.
    - If `c = false` is proved → prunes the true branch silently and returns `[gFalse]`.
    - Otherwise (when `allowSplit = true`) → splits into `[gTrue, gFalse]` introducing `hCond` in
      each branch so the next worklist iteration internalizes it into the child `Grind.Goal`. -/
def stepIteBranchGrind (goal : Grind.Goal) (allowSplit : Bool := true) :
    GrindM (Option (List MVarId × Bool)) := do
  let mvarId := goal.mvarId
  let target := (← mvarId.withContext do instantiateMVars (← mvarId.getType)).consumeMData
  -- Case A: Outer `if c = true then T else F` (`Prop` / `BufReaches`).
  if target.isAppOfArity ``ite 5 then
    let args := target.getAppArgs
    if let some (_, condExpr, rhs) := args[1]!.eq? then
      if rhs.isConstOf ``Bool.true then
        let (tBranch, eBranch) := (args[3]!, args[4]!)
        if let some (branchTrue, hCond) ← mvarId.withContext (v5GrindDecideBool? goal condExpr 40000) then
          let nextTy := if branchTrue then tBranch else eBranch
          let mv ← mvarId.withContext (mkFreshExprSyntheticOpaqueMVar nextTy (if branchTrue then `then_br else `else_br))
          let pf ← mvarId.withContext do
            let lemName := if branchTrue then ``ite_true_branch else ``ite_false_branch
            let eqPf ← mkAppOptM lemName #[none, some condExpr, some tBranch, some eBranch, some hCond]
            mkEqMPR eqPf mv
          if ← mvarId.withContext (isDefEq (← inferType pf) target) then
            mvarId.assign pf
            return some ([mv.mvarId!], false)
          return none
        if !allowSplit then return none
        let (gT, gF) ← mvarId.withContext do
          let eqTrue ← mkEq condExpr (mkConst ``Bool.true)
          let eqFalse ← mkEq condExpr (mkConst ``Bool.false)
          let tMv ← mkFreshExprSyntheticOpaqueMVar (← mkArrow eqTrue tBranch) `br_true
          let fMv ← mkFreshExprSyntheticOpaqueMVar (← mkArrow eqFalse eBranch) `br_false
          let pf ← mkAppOptM ``ite_bool_split_prop #[some condExpr, some tBranch, some eBranch, some tMv, some fMv]
          mvarId.assign pf
          let (_, gT) ← tMv.mvarId!.intro `hCond
          let (_, gF) ← fMv.mvarId!.intro `hCond
          return (gT, gF)
        return some ([gT, gF], true)
  -- Case B: Tier-0 entailment `P ⊢ (if c = true then T else F)` (from `wpTerm_condBr_erased_eq`).
  let entIte? ← mvarId.withContext do
    let some (ops, pre, rhs) ← extractProgEntails? target | return none
    let rhsC := rhs.consumeMData
    if rhsC.isAppOfArity ``ite 5 then
      let args := rhsC.getAppArgs
      if let some (_, condExpr, eqRhs) := args[1]!.eq? then
        if eqRhs.isConstOf ``Bool.true then
          return some (ops, pre, condExpr, args[3]!, args[4]!)
    return none
  let some (ops, pre, condExpr, tBranch, eBranch) := entIte? | return none
  if let some (branchTrue, hCond) ← mvarId.withContext (v5GrindDecideBool? goal condExpr 40000) then
    let nextRhs := if branchTrue then tBranch else eBranch
    let mv ← mvarId.withContext (mkConcreteEntailsMVar ops pre nextRhs (if branchTrue then `then_br else `else_br))
    let pf ← mvarId.withContext do
      let lemName := if branchTrue then ``ite_true_branch else ``ite_false_branch
      let eqRhs ← mkAppOptM lemName #[some ops.propTy, some condExpr, some tBranch, some eBranch, some hCond]
      let entFn := ops.entailsFn?.elim
        (mkApp3 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic pre)
        (mkApp · pre)
      let eqGoal ← mkCongrArg entFn eqRhs
      mkEqMPR eqGoal mv
    if ← mvarId.withContext (isDefEq (← inferType pf) target) then
      mvarId.assign pf
      return some ([mv.mvarId!], false)
    return none
  if !allowSplit then return none
  let (gT, gF) ← mvarId.withContext do
    let eqTrue ← mkEq condExpr (mkConst ``Bool.true)
    let eqFalse ← mkEq condExpr (mkConst ``Bool.false)
    let tMv ← mkFreshExprSyntheticOpaqueMVar (← mkArrow eqTrue (mkEntailsExpr ops pre tBranch)) `br_true
    let fMv ← mkFreshExprSyntheticOpaqueMVar (← mkArrow eqFalse (mkEntailsExpr ops pre eBranch)) `br_false
    let pf ← mkAppOptM ``entails_ite_bool_split
      #[some ops.propTy, some ops.logic, some pre, some tBranch, some eBranch, some condExpr, some tMv, some fMv]
    mvarId.assign pf
    let (_, gT) ← tMv.mvarId!.intro `hCond
    let (_, gF) ← fMv.mvarId!.intro `hCond
    return (gT, gF)
  return some ([gT, gF], true)

/-- Worklist item for Tier-0 `MidProg` `v5_vcgen`. -/
private structure MidVCWorkItem where
  goal : Grind.Goal
  enteredBlock : Bool
  visitedBlocks : Array Nat
  splitsUsed : Nat

/-- Try to close a finished non-WP Tier-0 entailment goal (e.g. after `Term.ret`!) via
    `prog_reclaim` (if `midAllocaRes` appears) + `v5_ipm_frame`, committing ONLY if the goal
    closes completely (0 remaining subgoals). -/
private def tryFinishMidRetGoal (mvarId : MVarId) : MetaM Bool := do
  let st ← saveState
  try
    let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run mvarId do
      let g0 ← getMainGoal
      let target ← g0.withContext do instantiateMVars (← g0.getType)
      if target.find? (fun e => e.isConstOf ``midAllocaRes || e.isConstOf ``midAllocaResAux) |>.isSome then
        let stR ← saveState
        try runProgReclaim catch _ => restoreState stR
      if !(← getGoals).isEmpty then
        runV5IpmFrame
    if gs.isEmpty && (← mvarId.isAssigned) then
      return true
    restoreState st
    return false
  catch _ =>
    restoreState st
    return false

/-- Try to dispatch a `wpBlockTerm` / `MidBlockCtx.wpBlk` jump goal against a CFG-table `hJump`
    in the local context (or user hint `extraHints`), committing ONLY if it cleanly closes all
    obligations (using `m' := m - 1` or `v5_ipm_frame` + `Sym.Grind`), avoiding unassigned mvars. -/
private def tryDispatchMidCfgJump (goal : Grind.Goal) (extraHints : Array Expr) :
    GrindM Bool := do
  let mvarId := goal.mvarId
  let isBlkGoal ← mvarId.withContext do
    let ty ← instantiateMVars (← mvarId.getType)
    let some (_, _, rhs) ← extractProgEntails? ty | return false
    return (matchApp? (← whnfR rhs) ``wpBlockTerm 12).isSome
  if !isBlkGoal then return false
  -- Collect candidate `hJump` hypotheses from local context + user hints.
  let cands ← mvarId.withContext do
    let mut arr : Array Expr := extraHints
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      let ty := decl.type
      if ty.isForall && (ty.find? (·.isConstOf ``wpBlockTerm)).isSome then
        arr := arr.push decl.toExpr
    return arr
  if cands.isEmpty then return false
  -- Collect local `Nat` variables `m` as candidate measure parents (`m - 1 < m`).
  let natVars ← mvarId.withContext do
    let mut arr : Array Expr := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      if (← whnfR decl.type).isConstOf ``Nat then
        arr := arr.push decl.toExpr
    return arr
  for cand in cands do
    let st ← saveState
    try
      let (mvars, _, candBody) ← mvarId.withContext (forallMetaTelescopeReducing (← inferType cand))
      let target ← mvarId.withContext do instantiateMVars (← mvarId.getType)
      let some (_, _, tgtRhs) ← mvarId.withContext (extractProgEntails? target) | restoreState st; continue
      let some (_, _, candRhs) ← mvarId.withContext (extractProgEntails? candBody) | restoreState st; continue
      if !(← mvarId.withContext (withTransparency .reducible <| isDefEq candRhs tgtRhs)) then
        restoreState st
        continue
      -- Find any unassigned `Nat` measure metavariables (`m'`).
      let mut natMvs : Array Expr := #[]
      for mv in mvars do
        if ← mv.mvarId!.isAssigned then continue
        let mvTy ← mvarId.withContext do instantiateMVars (← mv.mvarId!.getType)
        if (← mvarId.withContext (whnfR mvTy)).isConstOf ``Nat then
          natMvs := natMvs.push mv
      -- Candidate measure assignments: `none` when no `Nat` metavar is needed, else `v - 1`
      -- backtracking across `natVars.reverse` (most recently introduced `Nat` measure first).
      let measureChoices : Array (Option Expr) :=
        if natMvs.isEmpty then #[none]
        else natVars.reverse.map some
      let some (ops, tgtLhs, _) ← mvarId.withContext (extractProgEntails? target) | restoreState st; continue
      for mChoice? in measureChoices do
        let stM ← saveState
        try
          if let some v := mChoice? then
            let pred ← mvarId.withContext (mkAppM ``HSub.hSub #[v, mkNatLit 1])
            for nmv in natMvs do
              let _ ← mvarId.withContext (isDefEq nmv pred)
          -- Discharge propositional side conditions (`b' ∈ blocks`, `m' < m`) via `Sym.Grind`.
          let mut allOk := true
          for mv in mvars do
            if ← mv.mvarId!.isAssigned then continue
            let mvTy ← mvarId.withContext do instantiateMVars (← mv.mvarId!.getType)
            if ← mvarId.withContext (isProp mvTy) then
              if let some pf ← mvarId.withContext (v5GrindDischarge? goal mvTy 30000) then
                mv.mvarId!.assign pf
              else
                allOk := false
                break
            else
              allOk := false
              break
          if !allOk then
            restoreState stM
            continue
          let pf ← mvarId.withContext (instantiateMVars (mkAppN cand mvars))
          let pfTy ← mvarId.withContext (inferType pf)
          let some (_, candLhs, _) ← mvarId.withContext (extractProgEntails? pfTy) | restoreState stM; continue
          let bridgeTy := mkEntailsExpr ops tgtLhs candLhs
          let bridgeMv ← mvarId.withContext (mkFreshExprSyntheticOpaqueMVar bridgeTy `cfg_jump)
          let fullPf ← mvarId.withContext do
            mkAppOptM ``IpmLogic.entails_trans
              #[some ops.propTy, some ops.logic, some tgtLhs, some candLhs, some tgtRhs, some bridgeMv, some pf]
          if !(← mvarId.withContext (isDefEq (← inferType fullPf) target)) then
            restoreState stM
            continue
          -- Only commit if `v5_ipm_frame` closes the invariant bridge completely!
          if ← tryFinishMidRetGoal bridgeMv.mvarId! then
            mvarId.assign fullPf
            return true
          restoreState stM
        catch _ =>
          restoreState stM
      restoreState st
    catch _ =>
      restoreState st
  return false

/-- Main Tier-0 (`MidProg`) `Sym.Grind`-backed basic-block VC generator.
    - `stopAtBr = true` (`v5_vcgen_block`): stops at block exits / CFG jumps after entering one block.
    - `stopAtBr = false` (`v5_vcgen`): steps across non-cyclic straight-line blocks and splits live
      `condBr` branches (up to `maxSplits`), pruning dead branches via the persistent `Grind.Goal`. -/
def runMidVCGen (stopAtBr : Bool) (extraHints : Array Expr := #[])
    (maxSteps : Nat := 128) (maxSplits : Nat := 16) : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
  let g0 ← getMainGoal
  let wasIpm ← isIpmGoal g0
  let gStart ← if wasIpm then v5ExitIpmClean g0 else pure g0
  let remaining ← withV5Grind do
    let gPureInit ← clearHeavySepHyps (← gStart.withContext (mkFreshExprSyntheticOpaqueMVar (mkConst ``True))).mvarId!
    let initGrind ← v5GrindSync none gPureInit
    let mut worklist : Array MidVCWorkItem :=
      #[{ goal := { initGrind with mvarId := gStart }, enteredBlock := false, visitedBlocks := #[], splitsUsed := 0 }]
    let mut outGoals : Array MVarId := #[]
    let mut totalSteps := 0
    while totalSteps < maxSteps do
      let some item := worklist.back? | break
      worklist := worklist.pop
      totalSteps := totalSteps + 1
      let mv0 := item.goal.mvarId
      if ← mv0.isAssigned then continue
      -- 1. Check inconsistency on a lightweight pure-context clone so `Grind` never unfolds `V4Arch`/`SepProp`!
      let mvCheck ← clearHeavySepHyps (← mv0.withContext (mkFreshExprSyntheticOpaqueMVar (mkConst ``False))).mvarId!
      let gSync ← v5GrindSync (some item.goal) mvCheck
      if gSync.inconsistent then
        if ← mvCheck.isAssigned then
          let falsePf ← instantiateMVars (mkMVar mvCheck)
          let elimPf ← mv0.withContext (mkAppOptM ``False.elim #[none, some falsePf])
          mv0.assign elimPf
          continue
      let gForChild := { gSync with mvarId := mv0 }
      -- 2. Check if goal is already a plain pure `Prop` (not an entailment / `ite`).
      let target ← mv0.withContext do instantiateMVars (← mv0.getType)
      let entInfo? ← mv0.withContext (extractProgEntails? target)
      let isEnt := entInfo?.isSome
      let isOuterIte := target.consumeMData.isAppOfArity ``ite 5
      let isRhsIte := match entInfo? with
        | some (_, _, rhs) => rhs.consumeMData.isAppOfArity ``ite 5
        | none => false
      if !isEnt && !isOuterIte then
        if ← v5GrindClosePure? gForChild 40000 then continue
        outGoals := outGoals.push mv0
        continue
      -- 3. Unpack top-level `∃ₛ` and `⌜φ⌝` from the LHS into Lean hypotheses FIRST so they feed `Grind.Goal`!
      if isEnt then
        let (didUnpack, mvUnpacked) ← unpackProgPreMVar mv0
        if didUnpack then
          worklist := worklist.push { item with goal := { gSync with mvarId := mvUnpacked } }
          continue
      -- 4. Resolve or split `if c = true then T else F` (outer OR RHS of `⊢`) via `Sym.Grind`!
      if isOuterIte || isRhsIte then
        let allowSplit := item.splitsUsed < maxSplits
        if let some (brGoals, didSplit) ← stepIteBranchGrind gForChild allowSplit then
          let nextSplits := if didSplit then item.splitsUsed + 1 else item.splitsUsed
          -- Push in reverse so true branch is processed first.
          for bg in brGoals.reverse do
            worklist := worklist.push { item with goal := { gSync with mvarId := bg }, splitsUsed := nextSplits }
          continue
        outGoals := outGoals.push mv0
        continue
      -- 5. Inspect WP head.
      let (goalKind, blkId?, isErasedWp) ←
        try
          let (res, _) ← runSingleGoalTacticVal mv0 inspectProgGoal
          pure res
        catch _ => pure (0, none, false)
      -- 5a. If we reached a non-WP postcondition (e.g. after `Term.ret`), try reclaiming & closing!
      if !isErasedWp then
        if ← tryFinishMidRetGoal mv0 then continue
        outGoals := outGoals.push mv0
        continue
      -- 5b. If we reached a `wpBlockTerm` after entering a block, try CFG-table `hJump` dispatch!
      if goalKind == 2 && item.enteredBlock then
        if ← tryDispatchMidCfgJump gForChild extraHints then continue
        if stopAtBr then
          outGoals := outGoals.push mv0
          continue
        if let some b := blkId? then
          if item.visitedBlocks.contains b then
            outGoals := outGoals.push mv0
            continue
      -- 6. Normalize `remapOp`/`remapTerm`, batch `Op.pure`, step fast block/term transitions.
      if let some gs ← runSingleGoalTactic? mv0 normalizeRemapInGoal then
        for ng in gs.reverse do
          worklist := worklist.push { item with goal := { gSync with mvarId := ng } }
        continue
      if let some gs ← runSingleGoalTactic? mv0 (runProgPurePrefix 512) then
        for ng in gs.reverse do
          worklist := worklist.push { item with goal := { gSync with mvarId := ng } }
        continue
      let canEnter := if stopAtBr then !item.enteredBlock else true
      if let some gs ← runSingleGoalTactic? mv0 (runProgFastStep canEnter) then
        let entered' := item.enteredBlock || goalKind == 2 || goalKind == 4
        let visited' := match blkId? with
          | some b => if goalKind == 2 then item.visitedBlocks.push b else item.visitedBlocks
          | none => item.visitedBlocks
        for ng in gs.reverse do
          worklist := worklist.push
            { item with goal := { gSync with mvarId := ng }, enteredBlock := entered', visitedBlocks := visited' }
        continue
      -- 7. Registered deterministic `Op.isaRaw`.
      if let some gs ← runSingleGoalTactic? mv0 runProgIsaRaw then
        for ng in gs.reverse do
          worklist := worklist.push { item with goal := { gSync with mvarId := ng } }
        continue
      -- 8. E-graph-backed `Op.load` and `Op.store`!
      if let some gLoad ← stepProgLoadGrind gForChild then
        worklist := worklist.push { item with goal := { gSync with mvarId := gLoad } }
        continue
      if let some gStore ← stepProgStoreGrind gForChild then
        worklist := worklist.push { item with goal := { gSync with mvarId := gStore } }
        continue
      -- 9. Fallback to `wp_erased_step` on remaining steppable heads (e.g. `Op.undef`, `Op.assert`).
      let nonStep ←
        try
          let (b, _) ← runSingleGoalTacticVal mv0 isNonSteppableHead
          pure b
        catch _ => pure true
      if !nonStep && goalKind != 0 then
        let stFb ← saveState
        let preTy ← mv0.withContext do instantiateMVars (← mv0.getType)
        let fb? ← runSingleGoalTacticUnit? mv0 do
          ensureIpmEntailsGoal
          evalTactic (← `(tactic| wp_erased_step))
          restoreConcreteEntailsGoal
        match fb? with
        | some gs =>
          let unchanged ← match gs with
            | [g1] => pure ((← g1.withContext (instantiateMVars (← g1.getType))) == preTy)
            | _ => pure false
          if !unchanged then
            for ng in gs.reverse do
              worklist := worklist.push { item with goal := { gSync with mvarId := ng } }
            continue
          restoreState stFb
        | none => restoreState stFb
      -- 10. No further step applies — emit clean VC!
      outGoals := outGoals.push mv0
    -- Flush any remaining worklist items if fuel was hit.
    for item in worklist.reverse do
      if !(← item.goal.mvarId.isAssigned) then
        outGoals := outGoals.push item.goal.mvarId
    return outGoals.toList
  -- Restore IPM mode if we started in IPM mode, or concrete `⊢` otherwise.
  if wasIpm then
    let mut ipmOut : List MVarId := []
    for g in remaining do
      let isEnt ← g.withContext do
        let ty ← instantiateMVars (← g.getType)
        return (← extractProgEntails? ty).isSome && (← AtomSep.IPM.Engine.parseEnvsEntailsCtx? ty).isNone
      if isEnt then
        ipmOut := ipmOut ++ (← AtomSep.IPM.CoreOps.startCore g none)
      else
        ipmOut := ipmOut ++ [g]
    replaceMainGoal ipmOut
  else
    replaceMainGoal remaining
    restoreConcreteEntailsGoal

elab_rules : tactic
  | `(tactic| prog_branch_grind) => do
      let g0 ← getMainGoal
      let wasIpm ← isIpmGoal g0
      let gStart ← if wasIpm then v5ExitIpmClean g0 else pure g0
      let res? ← withV5Grind do
        let gSync ← v5GrindSync none gStart
        stepIteBranchGrind gSync true
      match res? with
      | some (gs, _) =>
        if wasIpm then
          let mut out : List MVarId := []
          for g in gs do
            let isEnt ← g.withContext do
              let ty ← instantiateMVars (← g.getType)
              return (← extractProgEntails? ty).isSome
            if isEnt then out := out ++ (← AtomSep.IPM.CoreOps.startCore g none)
            else out := out ++ [g]
          replaceMainGoal out
        else
          replaceMainGoal gs
          restoreConcreteEntailsGoal
      | none => throwError "prog_branch_grind: goal is not an `if c = true then ... else ...` branch"

end

end ProofLib.Core.V5
