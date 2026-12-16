/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import Lean.Meta.Sym.Grind
public import ProofLib.Core.V5.Tier1.Tactics
public import ProofLib.Core.V5.MidProg.VCGen
public import ProofLib.Core.V5.SymGrind

/-!
# Tier-1 (`BufReaches`) `Sym.Grind`-Backed VC Generator (`ProofLib.Core.V5.Tier1.VCGen`)

- **Layer / Role**: ISA-agnostic V5 Tier-1 tactic engine (`prooflib-core`, `Role::Proof`, zero
  target-ISA imports, zero extra axioms).
- **Capabilities**:
  1. **Auto-indexed `BufCell` load & store** (`buf_load_auto`, `buf_store_auto`, and inside
     `v5_vcgen`): automatically discovers which cell index in `m : BufMem` owns `addr` and
     discharges all `BufCell.read` / `BufCell.write` offset, length, and `≤ 2^64` obligations via
     the persistent `Sym.Grind.Goal` E-graph (zero manual cell indices or raw side goals).
  2. **Dead-branch pruning & auto-splitting**: resolves or splits `condBr` branches via
     `stepIteBranchGrind`, pruning infeasible branches silently.
  3. **Pure VC & CFG jump discharge**: closes trivial postconditions at `Term.ret` and matching
     CFG-table `hJump` transitions via `Goal.grind`.
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

open ProofLib.V4
open AtomSep (Dfrac)

public section

/-! ## 1. Address-Equality Transport Helpers for `BufCell.read` / `BufCell.write` -/

theorem bufCell_read_of_addr_eq {c : BufCell} {addr addr' : BitVec 64} {w : MemW} {v : Val}
    (hAddr : addr = addr') (hRead : c.read addr' w = some v) :
    c.read addr w = some v := by
  rwa [hAddr]

theorem bufCell_write_of_addr_eq {c : BufCell} {addr addr' : BitVec 64} {w : MemW} {v : Val}
    {cs' : List BufCell} (hAddr : addr = addr') (hWrite : c.write addr' w v = some cs') :
    c.write addr w v = some cs' := by
  rwa [hAddr]

theorem bufCell_write_uninit_zero_eq_of {base addr : BitVec 64} {len : Nat} {w : MemW} {v : Val}
    (hAddr : addr = base) (hLen : len = w.bytes) :
    (BufCell.uninit base len).write addr w v = some [.init base .full (Val.encodeLE w v)] := by
  rw [hAddr, hLen]
  exact BufCell.write_uninit_zero_eq base w v

theorem bufCell_write_uninit_zero_gt_of {base addr : BitVec 64} {len : Nat} {w : MemW} {v : Val}
    (hAddr : addr = base) (hBound : len ≤ 2 ^ 64) (hGt : w.bytes < len) :
    (BufCell.uninit base len).write addr w v =
      some [.init base .full (Val.encodeLE w v),
            .uninit (base + BitVec.ofNat 64 w.bytes) (len - w.bytes)] := by
  rw [hAddr]
  exact BufCell.write_uninit_zero_gt base len w v hBound hGt

theorem bufCell_write_uninit_at_tail_of {base addr : BitVec 64} {len off : Nat} {w : MemW} {v : Val}
    (hAddr : addr = base + BitVec.ofNat 64 off) (hLen : len = off + w.bytes)
    (hPos : 0 < off) (hBound : off + w.bytes ≤ 2 ^ 64) :
    (BufCell.uninit base len).write addr w v =
      some [.uninit base off, .init (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v)] := by
  rw [hAddr, hLen]
  exact BufCell.write_uninit_at_tail base off w v hPos hBound

syntax "buf_load_auto" : tactic
syntax "buf_store_auto" : tactic

end

/-! ## 2. Tier-1 `Sym.Grind`-Backed Auto Load, Auto Store, & VCGen Engine -/

public meta section

open Lean Meta Elab Tactic
open Lean.Meta.Grind (GrindM)

/-- Auto-indexed `BufFuncMReaches` `.load` stepper powered by the persistent `Grind.Goal`:
    scans `m : BufMem`, resolves `addr` against each `.init base dq bs`, discharges `BufCell.read`
    side conditions automatically, and steps `buf_step_load_at` in one shot. -/
def stepBufLoadGrind (goal : Grind.Goal) : GrindM (Option MVarId) := do
  let mvarId := goal.mvarId
  let headInfo? ← mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
    if !ty.isAppOfArity ``BufFuncMReaches 4 then return none
    let a := ty.getAppArgs
    let prog ← whnfR a[2]!
    if !prog.isAppOfArity ``evalPromotedOps 8 then return none
    let e := prog.getAppArgs
    let ops ← whnfR e[4]!
    if !ops.isAppOfArity ``List.cons 3 then return none
    let hd ← whnfR ops.getAppArgs[1]!
    if !hd.isAppOfArity ``PromotedOp.orig 1 then return none
    let inner ← whnfR hd.getAppArgs[0]!
    if !inner.isAppOfArity ``ProofLib.V4.Op.load 2 then return none
    return some (a, e, inner, ops.getAppArgs[2]!)
  let some (a, e, inner, opTl) := headInfo? | return none
  let (w, addrVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!)
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bsListTy := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let getInst := mkApp (mkConst ``List.instGetElemNatLtLength [Level.zero]) bv8Ty
  let valTy := mkConst ``ProofLib.V4.Val
  let wBytes := mkApp (mkConst ``ProofLib.V4.MemW.bytes) w
  let boundCap ← mvarId.withContext (mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
  mvarId.withContext do
    let (addr, hAddr) ← evalEnvAs64Pf e[5]! addrVar
    let (cells, _) ← unpackListPrefix a[1]!
    let isW8 := (← whnfR w).isConstOf ``ProofLib.V4.MemW.w8
    for idx in [:cells.length] do
      let c := cells[idx]!
      let cW ← whnfR c
      if cW.isAppOfArity ``BufCell.init 3 then
        let (base, dq, bs) := (cW.getArg! 0, cW.getArg! 1, cW.getArg! 2)
        let bsLen := mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs
        let boundTy ← mkAppM ``LE.le #[bsLen, boundCap]
        let some hBound ← v5GrindDischarge? goal boundTy 25000 | continue
        let idxExpr := mkNatLit idx
        let hAtTy ← mkAppM ``Eq #[← mkAppM ``GetElem?.getElem? #[a[1]!, idxExpr],
          mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``BufCell) c]
        let some hAt ← v5GrindDischarge? goal hAtTy 15000 | continue
        -- Try offset-0 fast path (`addr = base`) for non-w8 widths first so result is `bs.take w.bytes`.
        if !isW8 then
          if let some hAddrBase ← v5GrindDischarge? goal (← mkEq addr base) 25000 then
            let rangeTy ← mkAppM ``LE.le #[wBytes, bsLen]
            if let some hRange ← v5GrindDischarge? goal rangeTy 30000 then
              let valExpr := mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) w
                (mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes bs)
              let hRead0 := mkApp6 (mkConst ``BufCell.read_init_zero) base dq bs w hBound hRange
              let hRead ← mkAppOptM ``bufCell_read_of_addr_eq
                #[some c, some addr, some base, some w, some valExpr, some hAddrBase, some hRead0]
              let contTy := mkApp4 (mkConst ``BufFuncMReaches) a[0]! a[1]!
                (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl
                  (mkApp3 (mkConst ``List.cons [Level.zero]) valTy valExpr e[5]!) e[6]! e[7]!) a[3]!
              let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_load
              let pf := mkAppN (mkConst ``buf_step_load_at)
                #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!,
                  w, addrVar, idxExpr, c, addr, valExpr, hAddr, hAt, hRead, contMv]
              if ← isDefEq (← inferType pf) (← mvarId.getType) then
                mvarId.assign pf
                return some contMv.mvarId!
        -- General offset resolution via E-graph!
        let cands ← v5ResolveAddrCandidates goal addr base
        for (offExpr, hOffEq) in cands do
          let addr' ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offExpr]
          if isW8 then
            let ltTy ← mkAppM ``LT.lt #[offExpr, bsLen]
            if let some hLt ← v5GrindDischarge? goal ltTy 35000 then
              let byteExpr ← mkAppOptM ``GetElem.getElem
                #[some bsListTy, some (mkConst ``Nat), some bv8Ty, none, some getInst,
                  some bs, some offExpr, some hLt]
              let valExpr := mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w8) byteExpr
              let hRead0 := mkApp6 (mkConst ``BufCell.read_init_w8) base dq bs offExpr hBound hLt
              let hRead ← mkAppOptM ``bufCell_read_of_addr_eq
                #[some c, some addr, some addr', some w, some valExpr, some hOffEq, some hRead0]
              let contTy := mkApp4 (mkConst ``BufFuncMReaches) a[0]! a[1]!
                (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl
                  (mkApp3 (mkConst ``List.cons [Level.zero]) valTy valExpr e[5]!) e[6]! e[7]!) a[3]!
              let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_load_w8
              let pf := mkAppN (mkConst ``buf_step_load_at)
                #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!,
                  w, addrVar, idxExpr, c, addr, valExpr, hAddr, hAt, hRead, contMv]
              if ← isDefEq (← inferType pf) (← mvarId.getType) then
                mvarId.assign pf
                return some contMv.mvarId!
          else
            let rangeTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offExpr, wBytes], bsLen]
            if let some hRange ← v5GrindDischarge? goal rangeTy 35000 then
              let dropBs := mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty offExpr bs
              let sliceBs := mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes dropBs
              let valExpr := mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) w sliceBs
              let hRead0 := mkApp7 (mkConst ``BufCell.read_init_at) base dq bs offExpr w hBound hRange
              let hRead ← mkAppOptM ``bufCell_read_of_addr_eq
                #[some c, some addr, some addr', some w, some valExpr, some hOffEq, some hRead0]
              let contTy := mkApp4 (mkConst ``BufFuncMReaches) a[0]! a[1]!
                (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl
                  (mkApp3 (mkConst ``List.cons [Level.zero]) valTy valExpr e[5]!) e[6]! e[7]!) a[3]!
              let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_load
              let pf := mkAppN (mkConst ``buf_step_load_at)
                #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!,
                  w, addrVar, idxExpr, c, addr, valExpr, hAddr, hAt, hRead, contMv]
              if ← isDefEq (← inferType pf) (← mvarId.getType) then
                mvarId.assign pf
                return some contMv.mvarId!
    return none

/-- Auto-indexed `BufFuncMReaches` `.store` stepper powered by the persistent `Grind.Goal`:
    scans `m : BufMem`, matches either `.init base .full bs` or `.uninit base len`, discharges
    `BufCell.write` side conditions automatically, reduces `BufMem.replaceAt`, and steps
    `buf_step_store_at_eq` in one shot. -/
def stepBufStoreGrind (goal : Grind.Goal) : GrindM (Option MVarId) := do
  let mvarId := goal.mvarId
  let headInfo? ← mvarId.withContext do
    let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
    if !ty.isAppOfArity ``BufFuncMReaches 4 then return none
    let a := ty.getAppArgs
    let prog ← whnfR a[2]!
    if !prog.isAppOfArity ``evalPromotedOps 8 then return none
    let e := prog.getAppArgs
    let ops ← whnfR e[4]!
    if !ops.isAppOfArity ``List.cons 3 then return none
    let hd ← whnfR ops.getAppArgs[1]!
    if !hd.isAppOfArity ``PromotedOp.orig 1 then return none
    let inner ← whnfR hd.getAppArgs[0]!
    if !inner.isAppOfArity ``ProofLib.V4.Op.store 3 then return none
    return some (a, e, inner, ops.getAppArgs[2]!)
  let some (a, e, inner, opTl) := headInfo? | return none
  let (w, addrVar, valVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!, inner.getAppArgs[2]!)
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bufCellTy := mkConst ``BufCell
  let wBytes := mkApp (mkConst ``ProofLib.V4.MemW.bytes) w
  let boundCap ← mvarId.withContext (mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
  mvarId.withContext do
    let (addr, hAddr) ← evalEnvAs64Pf e[5]! addrVar
    let (val, hVal) ← evalEnvGetPf e[5]! valVar
    let (cells, _) ← unpackListPrefix a[1]!
    let isW8 := (← whnfR w).isConstOf ``ProofLib.V4.MemW.w8
    let finishStore (idxExpr c cs' hAt hWrite : Expr) : MetaM (Option MVarId) := do
      let (mNext, hRep) ← reduceBufReplaceAt a[1]! idxExpr cs'
      let contTy := mkApp4 (mkConst ``BufFuncMReaches) a[0]! mNext
        (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl e[5]! e[6]! e[7]!) a[3]!
      let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `buf_store
      let pf := mkAppN (mkConst ``buf_step_store_at_eq)
        #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!,
          w, addrVar, valVar, idxExpr, c, addr, val, cs', mNext, hAddr, hVal, hAt, hWrite, hRep, contMv]
      if ← isDefEq (← inferType pf) (← mvarId.getType) then
        mvarId.assign pf
        return some contMv.mvarId!
      return none
    for idx in [:cells.length] do
      let c := cells[idx]!
      let cW ← whnfR c
      let idxExpr := mkNatLit idx
      let hAtTy ← mkAppM ``Eq #[← mkAppM ``GetElem?.getElem? #[a[1]!, idxExpr],
        mkApp2 (mkConst ``Option.some [Level.zero]) bufCellTy c]
      let some hAt ← v5GrindDischarge? goal hAtTy 15000 | continue
      -- Case 1: `.init base .full bs`
      if cW.isAppOfArity ``BufCell.init 3 then
        let (base, dq, bs) := (cW.getArg! 0, cW.getArg! 1, cW.getArg! 2)
        if !(← withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.full)) then continue
        let bsLen := mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs
        let boundTy ← mkAppM ``LE.le #[bsLen, boundCap]
        let some hBound ← v5GrindDischarge? goal boundTy 25000 | continue
        let cands ← v5ResolveAddrCandidates goal addr base
        for (offExpr, hOffEq) in cands do
          let addr' ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offExpr]
          if isW8 then
            let vW ← whnfR val
            if vW.isAppOfArity ``ProofLib.V4.Val.int 2 then
              if ← withTransparency .reducible <| isDefEq (vW.getArg! 0) (mkConst ``ProofLib.V4.W.w8) then
                let b := vW.getArg! 1
                let ltTy ← mkAppM ``LT.lt #[offExpr, bsLen]
                if let some hLt ← v5GrindDischarge? goal ltTy 35000 then
                  let newCell := mkApp3 (mkConst ``BufCell.init) base (mkConst ``Dfrac.full)
                    (mkApp4 (mkConst ``List.set [Level.zero]) bv8Ty bs offExpr b)
                  let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy newCell
                    (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy)
                  let hWrite0 := mkApp6 (mkConst ``BufCell.write_init_w8) base bs offExpr b hBound hLt
                  let hWrite ← mkAppOptM ``bufCell_write_of_addr_eq
                    #[some c, some addr, some addr', some w, some val, some cs', some hOffEq, some hWrite0]
                  if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
          let rangeTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offExpr, wBytes], bsLen]
          if let some hRange ← v5GrindDischarge? goal rangeTy 35000 then
            let newBs := mkApp3 (mkConst ``updateBytes) bs offExpr (mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) w val)
            let newCell := mkApp3 (mkConst ``BufCell.init) base (mkConst ``Dfrac.full) newBs
            let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy newCell
              (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy)
            let hWrite0 := mkApp7 (mkConst ``BufCell.write_init_at) base bs offExpr w val hBound hRange
            let hWrite ← mkAppOptM ``bufCell_write_of_addr_eq
              #[some c, some addr, some addr', some w, some val, some cs', some hOffEq, some hWrite0]
            if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
      -- Case 2: `.uninit base len`
      else if cW.isAppOfArity ``BufCell.uninit 2 then
        let (base, len) := (cW.getArg! 0, cW.getArg! 1)
        let encVal := mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) w val
        -- 2a. Offset 0 (`addr = base`)
        if let some hAddrBase ← v5GrindDischarge? goal (← mkEq addr base) 25000 then
          if let some hLenEq ← v5GrindDischarge? goal (← mkEq len wBytes) 25000 then
            let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
              (mkApp3 (mkConst ``BufCell.init) base (mkConst ``Dfrac.full) encVal)
              (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy)
            let hWrite ← mkAppOptM ``bufCell_write_uninit_zero_eq_of
              #[some base, some addr, some len, some w, some val, some hAddrBase, some hLenEq]
            if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
          let boundTy ← mkAppM ``LE.le #[len, boundCap]
          let gtTy ← mkAppM ``LT.lt #[wBytes, len]
          if let some hBound ← v5GrindDischarge? goal boundTy 25000 then
            if let some hGt ← v5GrindDischarge? goal gtTy 25000 then
              let tailBase ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) wBytes]
              let tailLen ← mkAppM ``HSub.hSub #[len, wBytes]
              let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
                (mkApp3 (mkConst ``BufCell.init) base (mkConst ``Dfrac.full) encVal)
                (mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
                  (mkApp2 (mkConst ``BufCell.uninit) tailBase tailLen)
                  (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy))
              let hWrite ← mkAppOptM ``bufCell_write_uninit_zero_gt_of
                #[some base, some addr, some len, some w, some val, some hAddrBase, some hBound, some hGt]
              if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
        -- 2b. Exact tail (`addr = base + off`, `len = off + w.bytes`, `0 < off`)
        let cands ← v5ResolveAddrCandidates goal addr base
        for (offExpr, hOffEq) in cands do
          let sumExpr ← mkAppM ``HAdd.hAdd #[offExpr, wBytes]
          if let some hLenEq ← v5GrindDischarge? goal (← mkEq len sumExpr) 25000 then
            if let some hPos ← v5GrindDischarge? goal (← mkAppM ``LT.lt #[mkNatLit 0, offExpr]) 25000 then
              if let some hBound ← v5GrindDischarge? goal (← mkAppM ``LE.le #[sumExpr, boundCap]) 25000 then
                let addr' ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offExpr]
                let cs' := mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
                  (mkApp2 (mkConst ``BufCell.uninit) base offExpr)
                  (mkApp3 (mkConst ``List.cons [Level.zero]) bufCellTy
                    (mkApp3 (mkConst ``BufCell.init) addr' (mkConst ``Dfrac.full) encVal)
                    (mkApp (mkConst ``List.nil [Level.zero]) bufCellTy))
                let hWrite ← mkAppOptM ``bufCell_write_uninit_at_tail_of
                  #[some base, some addr, some len, some offExpr, some w, some val,
                    some hOffEq, some hLenEq, some hPos, some hBound]
                if let some ng ← finishStore idxExpr c cs' hAt hWrite then return some ng
    return none

private structure BufVCWorkItem where
  goal : Grind.Goal
  enteredBlock : Bool
  visitedBlocks : Array Nat
  splitsUsed : Nat

/-- Inspect whether `mvarId` is a `BufReaches` goal, returning `some blkId?`. -/
private def inspectBufReaches? (mvarId : MVarId) : MetaM (Option (Option Nat)) := mvarId.withContext do
  let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
  if ty.isAppOfArity ``BufReaches 9 then
    return some (← evalNatLit? (ty.getArg! 5))
  return none

/-- Try dispatching a `BufReaches` jump goal against a CFG-table / loop `hJump` in local context,
    committing ONLY if `Sym.Grind` discharges all side conditions (`b' ∈ blocks`, `k' < k`, `Inv`). -/
private def tryDispatchBufCfgJump (goal : Grind.Goal) (extraHints : Array Expr) : GrindM Bool := do
  let mvarId := goal.mvarId
  let some _ ← inspectBufReaches? mvarId | return false
  let cands ← mvarId.withContext do
    let mut arr : Array Expr := extraHints
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      let ty := decl.type
      if ty.isForall && (ty.find? (·.isConstOf ``BufReaches)).isSome then
        arr := arr.push decl.toExpr
    return arr
  if cands.isEmpty then return false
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
      if !(← mvarId.withContext (isDefEq candBody target)) then
        restoreState st
        continue
      -- Backtrack `k' := v - 1` across `natVars.reverse` (most recent `Nat` measure first)
      -- together with propositional side-condition discharge (`b' ∈ blocks`, `k' < k`, `Inv`).
      let mut natMvs : Array Expr := #[]
      for mv in mvars do
        if ← mv.mvarId!.isAssigned then continue
        let mvTy ← mvarId.withContext do instantiateMVars (← mv.mvarId!.getType)
        if (← mvarId.withContext (whnfR mvTy)).isConstOf ``Nat then
          natMvs := natMvs.push mv
      let measureChoices : Array (Option Expr) :=
        if natMvs.isEmpty then #[none]
        else natVars.reverse.map some
      for mChoice? in measureChoices do
        let stM ← saveState
        try
          if let some v := mChoice? then
            let pred ← mvarId.withContext (mkAppM ``HSub.hSub #[v, mkNatLit 1])
            for nmv in natMvs do
              let _ ← mvarId.withContext (isDefEq nmv pred)
          let mut allOk := true
          for mv in mvars do
            if ← mv.mvarId!.isAssigned then continue
            let mvTy ← mvarId.withContext do instantiateMVars (← mv.mvarId!.getType)
            if ← mvarId.withContext (isProp mvTy) then
              if let some pf ← mvarId.withContext (v5GrindDischarge? goal mvTy 35000) then
                mv.mvarId!.assign pf
              else
                allOk := false
                break
            else
              allOk := false
              break
          if allOk then
            let pf ← mvarId.withContext (instantiateMVars (mkAppN cand mvars))
            if ← mvarId.withContext (isDefEq (← inferType pf) target) then
              mvarId.assign pf
              return true
          restoreState stM
        catch _ =>
          restoreState stM
      restoreState st
    catch _ =>
      restoreState st
  return false

/-- Main Tier-1 (`BufReaches` / `BufFuncMReaches`) `Sym.Grind`-backed basic-block VC generator. -/
def runBufVCGen (stopAtBr : Bool) (extraHints : Array Expr := #[])
    (maxSteps : Nat := 128) (maxSplits : Nat := 16) : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
  let g0 ← getMainGoal
  let remaining ← withV5Grind do
    let initGrind ← v5GrindSync none g0
    let mut worklist : Array BufVCWorkItem :=
      #[{ goal := initGrind, enteredBlock := false, visitedBlocks := #[], splitsUsed := 0 }]
    let mut outGoals : Array MVarId := #[]
    let mut totalSteps := 0
    while totalSteps < maxSteps do
      let some item := worklist.back? | break
      worklist := worklist.pop
      totalSteps := totalSteps + 1
      let mv0 := item.goal.mvarId
      if ← mv0.isAssigned then continue
      -- 1. Sync E-graph & prune inconsistent branches silently!
      let gSync ← v5GrindSync (some item.goal) mv0
      if ← v5GrindCheckInconsistent gSync then continue
      let target := (← mv0.withContext do instantiateMVars (← mv0.getType)).consumeMData
      -- 2. Resolve or split `if c = true then ... else ...` branches!
      if target.isAppOfArity ``ite 5 then
        let allowSplit := item.splitsUsed < maxSplits
        if let some (brGoals, didSplit) ← stepIteBranchGrind gSync allowSplit then
          let nextSplits := if didSplit then item.splitsUsed + 1 else item.splitsUsed
          for bg in brGoals.reverse do
            worklist := worklist.push { item with goal := { gSync with mvarId := bg }, splitsUsed := nextSplits }
          continue
        outGoals := outGoals.push mv0
        continue
      -- 3. Check `BufReaches` block entry / CFG-table `hJump` dispatch.
      if let some blkId? ← inspectBufReaches? mv0 then
        if item.enteredBlock then
          if ← tryDispatchBufCfgJump gSync extraHints then continue
          if stopAtBr then
            outGoals := outGoals.push mv0
            continue
          if let some b := blkId? then
            if item.visitedBlocks.contains b then
              outGoals := outGoals.push mv0
              continue
        if let some gs ← runSingleGoalTactic? mv0 runBufEnter then
          let visited' := match blkId? with
            | some b => item.visitedBlocks.push b
            | none => item.visitedBlocks
          for ng in gs.reverse do
            worklist := worklist.push
              { item with goal := { gSync with mvarId := ng }, enteredBlock := true, visitedBlocks := visited' }
          continue
        outGoals := outGoals.push mv0
        continue
      -- 4. Inside `BufFuncMReaches`: step pure ops, auto-indexed loads/stores, and terminators!
      if target.isAppOfArity ``BufFuncMReaches 4 then
        if let some gs ← runSingleGoalTactic? mv0 (runBufPure none) then
          for ng in gs.reverse do
            worklist := worklist.push { item with goal := { gSync with mvarId := ng } }
          continue
        if let some gLoad ← stepBufLoadGrind gSync then
          worklist := worklist.push { item with goal := { gSync with mvarId := gLoad } }
          continue
        if let some gStore ← stepBufStoreGrind gSync then
          worklist := worklist.push { item with goal := { gSync with mvarId := gStore } }
          continue
        outGoals := outGoals.push mv0
        continue
      -- 5. Pure postcondition VC (e.g. after `Term.ret`): try closing with `Goal.grind`!
      if ← v5GrindClosePure? gSync 45000 then continue
      outGoals := outGoals.push mv0
    for item in worklist.reverse do
      if !(← item.goal.mvarId.isAssigned) then
        outGoals := outGoals.push item.goal.mvarId
    return outGoals.toList
  replaceMainGoal remaining

elab_rules : tactic
  | `(tactic| buf_load_auto) => do
      let g0 ← getMainGoal
      let res? ← withV5Grind do
        let gSync ← v5GrindSync none g0
        stepBufLoadGrind gSync
      match res? with
      | some ng => replaceMainGoal [ng]
      | none => throwError "buf_load_auto: could not auto-resolve owning `BufCell` and discharge `BufCell.read`"
  | `(tactic| buf_store_auto) => do
      let g0 ← getMainGoal
      let res? ← withV5Grind do
        let gSync ← v5GrindSync none g0
        stepBufStoreGrind gSync
      match res? with
      | some ng => replaceMainGoal [ng]
      | none => throwError "buf_store_auto: could not auto-resolve owning `BufCell` and discharge `BufCell.write`"

end

end ProofLib.Core.V5
