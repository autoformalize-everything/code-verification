/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Spatial `|==>` Matcher & `rHat` AdvSIMD `cbd2` Block (`Decaps768ReencNoiseCbd`)

Provides the `O(N)` `bupd_match_state` spatial/`ptsToUninit`-reclamation tactic, shared stack slot
decompositions, and the Hoare contract `step_rhat_cbd2` (`+0x746c .. +0x7a44`) for `rHat` in
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches SimdRegs regsOwn ptsTo ptsToUninit subPState)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot regsOwn_entails_of_eq ptsTo_leBytes128_eq drop_discarded_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom vec32ToBytes vec32SlotsFrom
  ptsTo_vec32ToBytes_eq_slots16 uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (decaps_bytes_len cbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec hwCbd2Full_eq_polyVec128
)

/-! ## 1. `O(N)` `bupd_match_state` Spatial & `ptsToUninit`-Reclamation Tactic -/

theorem bupd_of_entails {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans h (AtomSep.bupd_intro Q)

theorem ptsTo_le128_to_uninit (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (leBytes128 v) ⊢ |==> ptsToUninit addr 16 := by
  rw [← AtomSep.length_leBytes128 v]; exact AtomSep.ptsTo_uninit_of_full addr (leBytes128 v)

theorem ptsTo_pair128_to_uninit (addr : BitVec 64) (v1 v2 : BitVec 128) :
    ptsTo addr .full (leBytes128 v1 ++ leBytes128 v2) ⊢ |==> ptsToUninit addr 32 := by
  have h32 : (leBytes128 v1 ++ leBytes128 v2).length = 32 := by
    rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]
  rw [← h32]; exact AtomSep.ptsTo_uninit_of_full addr (leBytes128 v1 ++ leBytes128 v2)

theorem ptsTo_le64_to_uninit (addr : BitVec 64) (v : BitVec 64) :
    ptsTo addr .full (leBytes64 v) ⊢ |==> ptsToUninit addr 8 := by
  rw [← AtomSep.length_leBytes64 v]; exact AtomSep.ptsTo_uninit_of_full addr (leBytes64 v)

theorem ptsTo_pair128_eq (addr : BitVec 64) {v1 v2 tv1 tv2 : BitVec 128}
    (h1 : v1 = tv1) (h2 : v2 = tv2) :
    ptsTo addr .full (leBytes128 v1 ++ leBytes128 v2) ⊢
      ptsTo addr .full (leBytes128 tv1 ++ leBytes128 tv2) := by subst h1 h2; exact Entails.refl _
theorem bv64_add_def (a b : BitVec 64) : Add.add a b = a + b := rfl

/-- Abstract sub-atom lifter that keeps `parentAtom` opaque to `sep_perm`. -/
theorem step_subAtom_lift_regs
    {onExit : ProcessOutcome → Prop} {parentAtom : CodeAtom} {pl0 : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)}
    {Pre R : SepProp} {ExitPre : MachineRegs → SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded parentAtom pl0 ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hExitPc : (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len =
      pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
    (hSubProof : ∀ (R' : SepProp),
      (∀ rbS' : MachineRegs,
        Reaches onExit
          ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
            (subAtom idx bs).id + BitVec.ofNat 64 len)
          (CodeAtomLoaded (subAtom idx bs)
            (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
            ExitPre rbS' ∗ R') post) →
      Reaches onExit
        ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗ Pre ∗ R') post)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
        (CodeAtomLoaded parentAtom pl0 ∗ ExitPre rbS' ∗ R) post) :
    Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl0 ∗ Pre ∗ R) post := by
  have hdup : (CodeAtomLoaded parentAtom pl0 ∗ Pre ∗ R) ⊢
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
        Pre ∗ (R ∗ CodeAtomLoaded parentAtom pl0)) := by
    conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded parentAtom pl0)]
    rw [AtomSep.sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono hSub (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hdup (hSubProof (R ∗ CodeAtomLoaded parentAtom pl0) fun rbS' => ?_)
  change Reaches onExit
    ((pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len) _ post
  rw [hExitPc]
  refine Reaches.mono_pre ?_ (hNext rbS')
  sep_perm

section MetaTactics
open Lean Meta Elab Tactic

private meta partial def collectAtomsBupd (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    collectAtomsBupd (ec.getArg! 1) (collectAtomsBupd (ec.getArg! 0) acc)
  else acc.push ec

private meta partial def findRegsRb? (e : Expr) : Option Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    (findRegsRb? (ec.getArg! 0)).orElse fun _ => findRegsRb? (ec.getArg! 1)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then some (ec.getArg! 0)
  else none

private meta partial def expandStackDefs (names : Array Name) (s : Expr) : MetaM Expr := do
  let sc := s.cleanupAnnotations
  if sc.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``AtomSep.sepConj)
      (← expandStackDefs names (sc.getArg! 0))
      (← expandStackDefs names (sc.getArg! 1))
  else
    let fn := sc.getAppFn
    if names.any (fun nm => fn.isConstOf nm) then
      match ← withTransparency .all (unfoldDefinition? sc) with
      | some u => expandStackDefs names u
      | none => return s
    else return s

private meta def addrEqBupd (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withTransparency .instances (isDefEq a b)

private meta partial def rewriteTreeBupd
    (e : Expr) (rbTarget : Expr)
    (scratchAddrs : Array Expr)
    (uninitTargets : Array (Expr × Nat))
    (laneTargets : Array (Expr × Expr))
    (pairTargets : Array (Expr × Expr × Expr)) :
    MetaM (Expr × Expr × Array MVarId) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0
    let q := ec.getArg! 1
    let (p', hp, gs1) ← rewriteTreeBupd p rbTarget scratchAddrs uninitTargets laneTargets pairTargets
    let (q', hq, gs2) ← rewriteTreeBupd q rbTarget scratchAddrs uninitTargets laneTargets pairTargets
    let outE := mkApp2 (mkConst ``AtomSep.sepConj) p' q'
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono)
      #[p, mkApp (mkConst ``AtomSep.bupd) p', q, mkApp (mkConst ``AtomSep.bupd) q', hp, hq]
    let hJoin := mkApp2 (mkConst ``AtomSep.bupd_sepConj) p' q'
    let outPrf := mkAppN (mkConst ``AtomSep.Entails.trans)
      #[mkApp2 (mkConst ``AtomSep.sepConj) p q,
        mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.bupd) p') (mkApp (mkConst ``AtomSep.bupd) q'),
        mkApp (mkConst ``AtomSep.bupd) outE, hMono, hJoin]
    return (outE, outPrf, gs1 ++ gs2)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    let rbAct := (ec.getArg! 0).cleanupAnnotations
    let rbTgt := rbTarget.cleanupAnnotations
    let outE := mkApp (mkConst ``AtomSep.regsOwn) rbTarget
    if rbAct.isAppOfArity ``AtomSep.MachineRegs.mk 35 && rbTgt.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
      let argsA := rbAct.getAppArgs
      let argsB := rbTgt.getAppArgs
      let fn := rbAct.getAppFn
      let mut prf ← mkEqRefl fn
      let mut lhsCur := fn
      let mut allRefl := true
      let mut gs : Array MVarId := #[]
      for i in [:35] do
        let a := argsA[i]!.cleanupAnnotations
        let bRaw := argsB[i]!.cleanupAnnotations
        let isSelfProj :=
          (bRaw.isAppOfArity ``AtomSep.MachineRegs.simd 1 ||
           bRaw.isAppOfArity ``AtomSep.MachineRegs.fpsr 1 ||
           bRaw.isAppOfArity ``AtomSep.MachineRegs.pstate 1) &&
          (bRaw.getArg! 0).cleanupAnnotations == rbAct
        let b := if isSelfProj then argsA[i]! else argsB[i]!
        lhsCur := mkApp lhsCur argsA[i]!
        if a == b.cleanupAnnotations then
          if allRefl then
            prf ← mkEqRefl lhsCur
          else
            prf ← mkCongrFun prf argsA[i]!
        else
          allRefl := false
          let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq argsA[i]! b)
          prf ← mkCongr prf mEq
          gs := gs.push mEq.mvarId!
      let hEnt := mkAppN (mkConst ``regsOwn_entails_of_eq) #[ec.getArg! 0, rbTarget, prf]
      return (outE, mkAppN (mkConst ``bupd_of_entails) #[e, outE, hEnt], gs)
    else
      let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq (ec.getArg! 0) rbTarget)
      let hEnt := mkAppN (mkConst ``regsOwn_entails_of_eq) #[ec.getArg! 0, rbTarget, mEq]
      return (outE, mkAppN (mkConst ``bupd_of_entails) #[e, outE, hEnt], #[mEq.mvarId!])
  else if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let addr := ec.getArg! 0
    let dq := (ec.getArg! 1).cleanupAnnotations
    let bs := (ec.getArg! 2).cleanupAnnotations
    if dq.isConstOf ``AtomSep.Dfrac.discarded then
      let outE := mkConst ``AtomSep.emp
      let hEnt := mkApp2 (mkConst ``drop_discarded_ptsTo) addr (ec.getArg! 2)
      return (outE, mkAppN (mkConst ``bupd_of_entails) #[e, outE, hEnt], #[])
    if dq.isConstOf ``AtomSep.Dfrac.full then
      if bs.isAppOfArity ``Arm64.leBytes128 1 then
        let actVal := bs.getArg! 0
        for sAddr in scratchAddrs do
          if (← addrEqBupd addr sAddr) then
            let outE := mkApp (mkConst ``scratchSlot) sAddr
            let hEnt := mkApp2 (mkConst ``ptsTo_to_scratchSlot) sAddr actVal
            return (outE, mkAppN (mkConst ``bupd_of_entails) #[e, outE, hEnt], #[])
        for (uAddr, uLen) in uninitTargets do
          if uLen == 16 && (← addrEqBupd addr uAddr) then
            let outE := mkApp2 (mkConst ``AtomSep.ptsToUninit) uAddr (mkNatLit 16)
            return (outE, mkApp2 (mkConst ``ptsTo_le128_to_uninit) uAddr actVal, #[])
        for (lAddr, tgtVal) in laneTargets do
          if (← addrEqBupd addr lAddr) then
            let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq actVal tgtVal)
            let outE := mkApp3 (mkConst ``AtomSep.ptsTo) lAddr
              (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) tgtVal)
            let hEnt := mkAppN (mkConst ``ptsTo_leBytes128_eq) #[lAddr, actVal, tgtVal, mEq]
            return (outE, mkAppN (mkConst ``bupd_of_entails) #[e, outE, hEnt], #[mEq.mvarId!])
      if bs.isAppOfArity ``Arm64.leBytes64 1 then
        let actVal64 := bs.getArg! 0
        for (uAddr, uLen) in uninitTargets do
          if uLen == 8 && (← addrEqBupd addr uAddr) then
            let outE := mkApp2 (mkConst ``AtomSep.ptsToUninit) uAddr (mkNatLit 8)
            return (outE, mkApp2 (mkConst ``ptsTo_le64_to_uninit) uAddr actVal64, #[])
      if bs.isAppOfArity ``HAppend.hAppend 6 then
        let b1 := (bs.getArg! 4).cleanupAnnotations
        let b2 := (bs.getArg! 5).cleanupAnnotations
        if b1.isAppOfArity ``Arm64.leBytes128 1 && b2.isAppOfArity ``Arm64.leBytes128 1 then
          let v1 := b1.getArg! 0
          let v2 := b2.getArg! 0
          for (uAddr, uLen) in uninitTargets do
            if uLen == 32 && (← addrEqBupd addr uAddr) then
              let outE := mkApp2 (mkConst ``AtomSep.ptsToUninit) uAddr (mkNatLit 32)
              return (outE, mkApp3 (mkConst ``ptsTo_pair128_to_uninit) uAddr v1 v2, #[])
          for (pAddr, tv1, tv2) in pairTargets do
            if (← addrEqBupd addr pAddr) then
              let tgtBs ← mkAppM ``HAppend.hAppend
                #[mkApp (mkConst ``Arm64.leBytes128) tv1, mkApp (mkConst ``Arm64.leBytes128) tv2]
              let outE := mkApp3 (mkConst ``AtomSep.ptsTo) pAddr (mkConst ``AtomSep.Dfrac.full) tgtBs
              let mEq1 ← mkFreshExprSyntheticOpaqueMVar (← mkEq v1 tv1)
              let mEq2 ← mkFreshExprSyntheticOpaqueMVar (← mkEq v2 tv2)
              let hEnt := mkAppN (mkConst ``ptsTo_pair128_eq) #[pAddr, v1, v2, tv1, tv2, mEq1, mEq2]
              return (outE, mkAppN (mkConst ``bupd_of_entails) #[e, outE, hEnt], #[mEq1.mvarId!, mEq2.mvarId!])
    return (e, mkApp (mkConst ``AtomSep.bupd_intro) e, #[])
  else if ec.isAppOfArity ``AtomSep.ptsToUninit 2 then
    let addr := ec.getArg! 0
    let lenArg := (ec.getArg! 1).cleanupAnnotations
    if let some n := lenArg.nat?.orElse (fun _ => lenArg.rawNatLit?) then
      for (uAddr, uLen) in uninitTargets do
        if uLen == n && (← addrEqBupd addr uAddr) then
          let outE := mkApp2 (mkConst ``AtomSep.ptsToUninit) uAddr (mkNatLit n)
          return (outE, mkApp (mkConst ``AtomSep.bupd_intro) outE, #[])
    return (e, mkApp (mkConst ``AtomSep.bupd_intro) e, #[])
  else
    return (e, mkApp (mkConst ``AtomSep.bupd_intro) e, #[])

private meta partial def collectDistinctLeaves (e : Expr) (acc : Array Expr) : Array Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    collectDistinctLeaves (ec.getArg! 1) (collectDistinctLeaves (ec.getArg! 0) acc)
  else if ec.isConstOf ``AtomSep.emp then acc
  else if acc.any (fun x => x == ec) then acc
  else acc.push ec

private meta partial def substLeaves (e : Expr) (leaves fvars : Array Expr) : Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    mkApp2 (mkConst ``AtomSep.sepConj)
      (substLeaves (ec.getArg! 0) leaves fvars)
      (substLeaves (ec.getArg! 1) leaves fvars)
  else if ec.isConstOf ``AtomSep.emp then ec
  else match leaves.idxOf? ec with
    | some idx => fvars[idx]!
    | none => e

/-- `O(N)` leaf-level `|==>` spatial matcher & `ptsToUninit` reclaimer. -/
elab "bupd_match_state" " [" ids:ident,* "]" ppSpace targetFnStx:term : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      unless tgt.isAppOfArity ``AtomSep.Reaches 4 do
        throwError "bupd_match_state: expected `Reaches` goal"
      let onExit := tgt.getArg! 0
      let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2
      let post := tgt.getArg! 3
      let some rbActual := findRegsRb? preActual
        | throwError "bupd_match_state: no `regsOwn` found in precondition"
      let fnTy ← mkArrow (mkConst ``AtomSep.MachineRegs) (mkConst ``AtomSep.SepProp)
      let targetFn ← elabTermEnsuringType targetFnStx (some fnTy)
      let targetPre := (mkApp targetFn rbActual).headBeta
      let mut names : Array Name := #[]
      for id in ids.getElems do
        names := names.push (← resolveGlobalConstNoOverload id)
      let targetUnfolded ← expandStackDefs names targetPre
      let some rbTarget := findRegsRb? targetUnfolded
        | throwError "bupd_match_state: no `regsOwn` found in target precondition"
      let tgtAtoms := collectAtomsBupd targetUnfolded
      let mut scratchAddrs : Array Expr := #[]
      let mut uninitTargets : Array (Expr × Nat) := #[]
      let mut laneTargets : Array (Expr × Expr) := #[]
      let mut pairTargets : Array (Expr × Expr × Expr) := #[]
      for a in tgtAtoms do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``scratchSlot 1 then
          scratchAddrs := scratchAddrs.push (ac.getArg! 0)
        else if ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
          let lenArg := (ac.getArg! 1).cleanupAnnotations
          if let some n := lenArg.nat?.orElse (fun _ => lenArg.rawNatLit?) then
            uninitTargets := uninitTargets.push (ac.getArg! 0, n)
        else if ac.isAppOfArity ``AtomSep.ptsTo 3 then
          let dq := (ac.getArg! 1).cleanupAnnotations
          let bs := (ac.getArg! 2).cleanupAnnotations
          if dq.isConstOf ``AtomSep.Dfrac.full then
            if bs.isAppOfArity ``Arm64.leBytes128 1 then
              laneTargets := laneTargets.push (ac.getArg! 0, bs.getArg! 0)
            else if bs.isAppOfArity ``HAppend.hAppend 6 then
              let b1 := (bs.getArg! 4).cleanupAnnotations
              let b2 := (bs.getArg! 5).cleanupAnnotations
              if b1.isAppOfArity ``Arm64.leBytes128 1 && b2.isAppOfArity ``Arm64.leBytes128 1 then
                pairTargets := pairTargets.push (ac.getArg! 0, b1.getArg! 0, b2.getArg! 0)
      let (preNorm, hNorm, eqGoals) ←
        rewriteTreeBupd preActual rbTarget scratchAddrs uninitTargets laneTargets pairTargets
      let leaves := collectDistinctLeaves targetUnfolded (collectDistinctLeaves preNorm #[])
      let sepPropTy := mkConst ``AtomSep.SepProp
      let declInfos := (List.range leaves.size).toArray.map fun k =>
        (Name.mkSimple s!"_bm{k}", fun (_ : Array Expr) => Pure.pure sepPropTy)
      let hPerm ← withLocalDeclsD declInfos fun fvars => do
        let preAbs := substLeaves preNorm leaves fvars
        let tgtAbs := substLeaves targetUnfolded leaves fvars
        let permAbsTy := mkApp2 (mkConst ``AtomSep.Entails) preAbs tgtAbs
        let mPerm ← mkFreshExprSyntheticOpaqueMVar permAbsTy
        AtomSep.sepPermCore mPerm.mvarId!
        let prfAbs ← instantiateMVars mPerm
        let lam ← mkLambdaFVars fvars prfAbs
        return mkAppN lam leaves
      let hBupdMono := mkAppN (mkConst ``AtomSep.bupd_mono) #[preNorm, targetPre, hPerm]
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans)
        #[preActual, mkApp (mkConst ``AtomSep.bupd) preNorm,
          mkApp (mkConst ``AtomSep.bupd) targetPre, hNorm, hBupdMono]
      let contTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc targetPre post
      let mCont ← mkFreshExprSyntheticOpaqueMVar contTy
      let prf := mkAppN (mkConst ``AtomSep.Reaches.bupd_left)
        #[onExit, pc, preActual, targetPre, post, hFull, mCont]
      g.assign prf
      replaceMainGoal (eqGoals.toList ++ [mCont.mvarId!])

private meta def normRegProj (e : Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if let some nm := ec.getAppFn.constName? then
    if nm.getPrefix == ``AtomSep.MachineRegs then
      if let some u ← withTransparency .all (unfoldDefinition? ec) then
        return u.cleanupAnnotations
  return ec

elab "close_bupd_eqs" : tactic => do
  let gs ← getGoals
  let mut rem : Array MVarId := #[]
  for g in gs do
    setGoals [g]
    g.withContext do
      let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let eqTy := (ty.getArg! 0).cleanupAnnotations
      let is128 := ty.isAppOfArity ``Eq 3 && eqTy.isAppOfArity ``BitVec 1 &&
        (eqTy.getArg! 0).cleanupAnnotations.nat? == some 128
      if ty.isAppOfArity ``Eq 3 && !is128 then
        let lhs ← normRegProj (ty.getArg! 1)
        let rhs ← normRegProj (ty.getArg! 2)
        let mut closed := false
        for ldecl in ← getLCtx do
          if !ldecl.isImplementationDetail then
            let lty := (← instantiateMVars ldecl.type).cleanupAnnotations
            if lty.isAppOfArity ``Eq 3 then
              let hl ← normRegProj (lty.getArg! 1)
              let hr ← normRegProj (lty.getArg! 2)
              if (hl == lhs && hr == rhs) || (← withReducible (isDefEq hl lhs <&&> isDefEq hr rhs)) then
                g.assign ldecl.toExpr; setGoals []; closed := true; break
              if (hl == rhs && hr == lhs) || (← withReducible (isDefEq hl rhs <&&> isDefEq hr lhs)) then
                g.assign (← mkEqSymm ldecl.toExpr); setGoals []; closed := true; break
        if !closed then
          evalTactic (← `(tactic|
            (try simp only [Decaps768ReencNoiseCbd.bv64_add_def,
               AtomSep.Pure.word64OfBytesLE_leBytes64, BitVec.add_zero, BitVec.add_assoc]
             try rfl)))
      else
        evalTactic (← `(tactic| rfl))
    rem := rem ++ (← getGoals).toArray
  setGoals rem.toList

end MetaTactics

/-! ## 2. Shared Byte-Slice & Stack Slot Decompositions -/

theorem ptsTo_split128_64 (base : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 128) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take 64) ∗ ptsTo (base + 0x40#64) dq (bs.drop 64)) := by
  have h1 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have h2 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop 64 bs]
  rw [AtomSep.ptsTo_append (by rw [h1, h2]; decide), h1]

theorem ptsTo_four_q128_eq_bs64 (base : BitVec 64) (dq : Dfrac) {bs64 : List (BitVec 8)}
    (hbs : bs64.length = 64) :
    (ptsTo base dq (leBytes128 (word128OfBytesLE bs64 0)) ∗
      ptsTo (base + 0x10#64) dq (leBytes128 (word128OfBytesLE bs64 16)) ∗
      ptsTo (base + 0x20#64) dq (leBytes128 (word128OfBytesLE bs64 32)) ∗
      ptsTo (base + 0x30#64) dq (leBytes128 (word128OfBytesLE bs64 48))) =
      ptsTo base dq bs64 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have hl0 : ((bs64.drop 0).take 16).length = 16 := by simp [hbs]
  have hl1 : ((bs64.drop 16).take 16).length = 16 := by rw [List.length_take, List.length_drop]; omega
  have hl2 : ((bs64.drop 32).take 16).length = 16 := by rw [List.length_take, List.length_drop]; omega
  have hl3 : ((bs64.drop 48).take 16).length = 16 := by rw [List.length_take, List.length_drop]; omega
  have ha23 : base + 0x30#64 = (base + 0x20#64) + BitVec.ofNat 64 (((bs64.drop 32).take 16).length) := by
    rw [hl2, BitVec.add_assoc]; rfl
  rw [ha23, ← AtomSep.ptsTo_append (by rw [hl2, hl3]; decide)]
  have ha12 : base + 0x20#64 = (base + 0x10#64) + BitVec.ofNat 64 (((bs64.drop 16).take 16).length) := by
    rw [hl1, BitVec.add_assoc]; rfl
  rw [ha12, ← AtomSep.ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; decide)]
  have ha01 : base + 0x10#64 = base + BitVec.ofNat 64 (((bs64.drop 0).take 16).length) := by rw [hl0]
  rw [ha01, ← AtomSep.ptsTo_append (by rw [hl0, List.length_append, hl1, List.length_append, hl2, hl3]; decide)]
  congr 1; simp only [List.drop_zero]
  have hp3 : (bs64.drop 48).take 16 = bs64.drop 48 := List.take_of_length_le (by rw [List.length_drop]; omega)
  have hp2 : (bs64.drop 32).take 16 ++ bs64.drop 48 = bs64.drop 32 := by
    have h := List.take_append_drop 16 (bs64.drop 32); rwa [List.drop_drop] at h
  have hp1 : (bs64.drop 16).take 16 ++ bs64.drop 32 = bs64.drop 16 := by
    have h := List.take_append_drop 16 (bs64.drop 16); rwa [List.drop_drop] at h
  rw [hp3, hp2, hp1, List.take_append_drop]

@[expose] def rhatScratchUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x660#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x680#64) 16 ∗ ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x6d0#64) 16 ∗
  ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗
  ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x7c0#64) 16 ∗ ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x7e0#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 32

@[expose] def cbdHalf0Slots (sp : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x2ed0#64) .full (leBytes128 (f ⟨0, by decide⟩)) ∗ ptsTo (sp + 0x2ee0#64) .full (leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (sp + 0x2ef0#64) .full (leBytes128 (f ⟨2, by decide⟩)) ∗ ptsTo (sp + 0x2f00#64) .full (leBytes128 (f ⟨3, by decide⟩)) ∗ ptsTo (sp + 0x2f10#64) .full (leBytes128 (f ⟨4, by decide⟩)) ∗ ptsTo (sp + 0x2f20#64) .full (leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (sp + 0x2f30#64) .full (leBytes128 (f ⟨6, by decide⟩)) ∗ ptsTo (sp + 0x2f40#64) .full (leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x2f50#64) .full (leBytes128 (f ⟨8, by decide⟩)) ∗ ptsTo (sp + 0x2f60#64) .full (leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (sp + 0x2f70#64) .full (leBytes128 (f ⟨10, by decide⟩)) ∗ ptsTo (sp + 0x2f80#64) .full (leBytes128 (f ⟨11, by decide⟩)) ∗ ptsTo (sp + 0x2f90#64) .full (leBytes128 (f ⟨12, by decide⟩)) ∗ ptsTo (sp + 0x2fa0#64) .full (leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (sp + 0x2fb0#64) .full (leBytes128 (f ⟨14, by decide⟩)) ∗ ptsTo (sp + 0x2fc0#64) .full (leBytes128 (f ⟨15, by decide⟩))

@[expose] def cbdHalf1Slots (sp : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x2fd0#64) .full (leBytes128 (f ⟨0, by decide⟩)) ∗ ptsTo (sp + 0x2fe0#64) .full (leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (sp + 0x2ff0#64) .full (leBytes128 (f ⟨2, by decide⟩)) ∗ ptsTo (sp + 0x3000#64) .full (leBytes128 (f ⟨3, by decide⟩)) ∗ ptsTo (sp + 0x3010#64) .full (leBytes128 (f ⟨4, by decide⟩)) ∗ ptsTo (sp + 0x3020#64) .full (leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (sp + 0x3030#64) .full (leBytes128 (f ⟨6, by decide⟩)) ∗ ptsTo (sp + 0x3040#64) .full (leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x3050#64) .full (leBytes128 (f ⟨8, by decide⟩)) ∗ ptsTo (sp + 0x3060#64) .full (leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (sp + 0x3070#64) .full (leBytes128 (f ⟨10, by decide⟩)) ∗ ptsTo (sp + 0x3080#64) .full (leBytes128 (f ⟨11, by decide⟩)) ∗ ptsTo (sp + 0x3090#64) .full (leBytes128 (f ⟨12, by decide⟩)) ∗ ptsTo (sp + 0x30a0#64) .full (leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (sp + 0x30b0#64) .full (leBytes128 (f ⟨14, by decide⟩)) ∗ ptsTo (sp + 0x30c0#64) .full (leBytes128 (f ⟨15, by decide⟩))

@[expose] def cbdUninit32 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x2ed0#64) 16 ∗ ptsToUninit (sp + 0x2ee0#64) 16 ∗ ptsToUninit (sp + 0x2ef0#64) 16 ∗ ptsToUninit (sp + 0x2f00#64) 16 ∗ ptsToUninit (sp + 0x2f10#64) 16 ∗ ptsToUninit (sp + 0x2f20#64) 16 ∗ ptsToUninit (sp + 0x2f30#64) 16 ∗ ptsToUninit (sp + 0x2f40#64) 16 ∗
  ptsToUninit (sp + 0x2f50#64) 16 ∗ ptsToUninit (sp + 0x2f60#64) 16 ∗ ptsToUninit (sp + 0x2f70#64) 16 ∗ ptsToUninit (sp + 0x2f80#64) 16 ∗ ptsToUninit (sp + 0x2f90#64) 16 ∗ ptsToUninit (sp + 0x2fa0#64) 16 ∗ ptsToUninit (sp + 0x2fb0#64) 16 ∗ ptsToUninit (sp + 0x2fc0#64) 16 ∗
  ptsToUninit (sp + 0x2fd0#64) 16 ∗ ptsToUninit (sp + 0x2fe0#64) 16 ∗ ptsToUninit (sp + 0x2ff0#64) 16 ∗ ptsToUninit (sp + 0x3000#64) 16 ∗ ptsToUninit (sp + 0x3010#64) 16 ∗ ptsToUninit (sp + 0x3020#64) 16 ∗ ptsToUninit (sp + 0x3030#64) 16 ∗ ptsToUninit (sp + 0x3040#64) 16 ∗
  ptsToUninit (sp + 0x3050#64) 16 ∗ ptsToUninit (sp + 0x3060#64) 16 ∗ ptsToUninit (sp + 0x3070#64) 16 ∗ ptsToUninit (sp + 0x3080#64) 16 ∗ ptsToUninit (sp + 0x3090#64) 16 ∗ ptsToUninit (sp + 0x30a0#64) 16 ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗ ptsToUninit (sp + 0x30c0#64) 16

@[expose] def spPolySlots (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs ⟨0, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x010)) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x030)) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x050)) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x070)) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x090)) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x110)) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x130)) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x150)) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x170)) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x190)) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1b0)) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1d0)) .full (leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1f0)) .full (leBytes128 (vecs ⟨31, by decide⟩))

theorem ptsToUninit_0x1a0_to_rhat (sp : BitVec 64) :
    ptsToUninit (sp + 0x650#64) 0x1a0 ⊢
      (ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
        ptsToUninit (sp + 0x790#64) 16 ∗ rhatScratchUninit sp) := by
  have h := ptsToUninit_eq_uninitSlots sp 0x650 16 26 (by decide)
  change ptsToUninit (sp + 0x650#64) 0x1a0 = uninitSlots sp 0x650 16 26 at h
  rw [h]; dsimp only [uninitSlots, rhatScratchUninit]
  have h7a0 : (ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16) =
      ptsToUninit (sp + 0x7a0#64) 32 := by
    have hm := (AtomSep.ptsToUninit_add (addr := sp + 0x7a0#64) (m := 16) (n := 16) (by decide)).symm
    have had : (sp + 0x7a0#64) + 16#64 = sp + 0x7b0#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  simp only [AtomSep.sepConj_emp]; rw [← h7a0]; sep_perm

theorem rhat_to_ptsToUninit_0x1a0 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
      ptsToUninit (sp + 0x790#64) 16 ∗ rhatScratchUninit sp) ⊢
      ptsToUninit (sp + 0x650#64) 0x1a0 := by
  have h := ptsToUninit_eq_uninitSlots sp 0x650 16 26 (by decide)
  change ptsToUninit (sp + 0x650#64) 0x1a0 = uninitSlots sp 0x650 16 26 at h
  rw [h]; dsimp only [uninitSlots, rhatScratchUninit]
  have h7a0 : (ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16) =
      ptsToUninit (sp + 0x7a0#64) 32 := by
    have hm := (AtomSep.ptsToUninit_add (addr := sp + 0x7a0#64) (m := 16) (n := 16) (by decide)).symm
    have had : (sp + 0x7a0#64) + 16#64 = sp + 0x7b0#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  simp only [AtomSep.sepConj_emp]; rw [← h7a0]; sep_perm

theorem ptsToUninit_2ed0_eq_cbdUninit32 (sp : BitVec 64) :
    ptsToUninit (sp + 0x2ed0#64) 0x200 = cbdUninit32 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x2ed0 16 32 (by decide)
  change ptsToUninit (sp + 0x2ed0#64) 0x200 = uninitSlots sp 0x2ed0 16 32 at h
  rw [h]; dsimp only [uninitSlots, cbdUninit32]
  simp only [AtomSep.sepConj_emp]

theorem spPolySlots_eq_ptsTo (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) :
    spPolySlots sp baseOff vecs =
      ptsTo (sp + BitVec.ofNat 64 baseOff) .full (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_slots16]
  dsimp only [spPolySlots, vec32SlotsFrom]
  simp only [AtomSep.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.add_zero]

theorem cbdHalves_eq_spPolySlots (sp : BitVec 64) {bs : List (BitVec 8)} :
    (cbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
      cbdHalf1Slots sp (hwCbd2OutVec (bs.drop 64))) =
      spPolySlots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 bs)) := by
  have hfull := fun k => hwCbd2Full_eq_polyVec128 bs k
  dsimp only [cbdHalf0Slots, cbdHalf1Slots, spPolySlots]
  simp only [← hfull, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, AtomSep.sepConj_assoc]

/-! ## 3. `rHat` `cbd2` Block (`+0x746c .. +0x7a44`, Sub-Atom `0x0000 .. 0x05d8`) -/

def rhatCbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x746c 0x05d8

def rhatCbdSubAtom : CodeAtom := subAtom 310 rhatCbdBytes
private #derive_code_word_tree rhatCbdSubAtom

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem rhatCbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded rhatCbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x746c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x05d8) (fast_slice_eq rfl rfl) (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide)

private def rhatPartARegs (rb0 rbS : MachineRegs) (sp nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x2 := sp + 0x7a0#64, x8 := sp + 0x7a0#64, x9 := nextPtr,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v16 := hi1, v17 := hi0, v20 := ah0, v22 := lo1, v24 := ah1, v25 := lo0 } }

private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : leBytes128 (word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (word128OfBytesLE bs 0)

private def uninit16N (sp : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ uninit16N sp (off + 16) n

private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (f 0)) ∗
             vec16N sp (off + 16) (fun k => f (k + 1)) n

private theorem reaches_uninit16N_to_vec16N {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (vec16N sp off f n ∗ P) post) :
    Reaches onExit pc (uninit16N sp off n ∗ P) post := by
  induction n generalizing off P with
  | zero => exact h (fun _ => 0#128)
  | succ m ih =>
    dsimp only [uninit16N]
    refine Reaches.mono_pre (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
      (reaches_uninit16_to_vec fun v =>
        Reaches.mono_pre (by sep_perm)
          (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ P) fun f =>
            Reaches.mono_pre (by dsimp only [vec16N]; sep_perm)
              (h (fun k => match k with | 0 => v | k' + 1 => f k'))))

private theorem cbdUninit32_eq_uninit16N (sp : BitVec 64) :
    cbdUninit32 sp = uninit16N sp 0x2ed0 32 := by
  dsimp only [cbdUninit32, uninit16N]
  simp only [AtomSep.sepConj_emp, Nat.reduceAdd]

private theorem reaches_rhatScratch_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128) (v780 : BitVec 128),
      Reaches onExit pc
        (vec16N sp 0x660 f1 17 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 v780) ∗
          vec16N sp 0x7c0 f2 3 ∗
          ptsToUninit (sp + 0x7a0#64) 32 ∗ P) post) :
    Reaches onExit pc (rhatScratchUninit sp ∗ P) post := by
  have heq : rhatScratchUninit sp =
      (uninit16N sp 0x660 17 ∗ ptsToUninit (sp + 0x780#64) 16 ∗
        uninit16N sp 0x7c0 3 ∗ ptsToUninit (sp + 0x7a0#64) 32) := by
    dsimp only [rhatScratchUninit, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.reduceAdd]
    apply Entails.antisymm <;> sep_perm
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x660) (n := 17) fun f1 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16_to_vec fun v780 =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_uninit16N_to_vec16N (off := 0x7c0) (n := 3) fun f2 =>
              Reaches.mono_pre (by sep_perm) (h f1 f2 v780))))

private def cbdHalfPairsUninit (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 32 ∗ ptsToUninit (dst + 0x20#64) 32 ∗ ptsToUninit (dst + 0x40#64) 32 ∗ ptsToUninit (dst + 0x60#64) 32 ∗
  ptsToUninit (dst + 0x80#64) 32 ∗ ptsToUninit (dst + 0xa0#64) 32 ∗ ptsToUninit (dst + 0xc0#64) 32 ∗ ptsToUninit (dst + 0xe0#64) 32

private def cbdHalfPairsPts (dst : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (f ⟨0, by decide⟩) ++ leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (f ⟨2, by decide⟩) ++ leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (f ⟨4, by decide⟩) ++ leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (dst + 0x60#64) .full (leBytes128 (f ⟨6, by decide⟩) ++ leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (f ⟨8, by decide⟩) ++ leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (dst + 0xa0#64) .full (leBytes128 (f ⟨10, by decide⟩) ++ leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (f ⟨12, by decide⟩) ++ leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (dst + 0xe0#64) .full (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))

private theorem ptsTo_pair16_eq (base : BitVec 64) (u v : BitVec 128) :
    ptsTo base .full (leBytes128 u ++ leBytes128 v) =
      (ptsTo base .full (leBytes128 u) ∗ ptsTo (base + 0x10#64) .full (leBytes128 v)) := by
  rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]

private theorem cbdHalfPairsPts_eq_half0 (sp : BitVec 64) (f : Fin 16 → BitVec 128) :
    cbdHalfPairsPts (sp + 0x2ed0#64) f = cbdHalf0Slots sp f := by
  dsimp only [cbdHalfPairsPts, cbdHalf0Slots]
  simp only [ptsTo_pair16_eq, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]

private theorem cbdHalfPairsPts_eq_half1 (sp : BitVec 64) (f : Fin 16 → BitVec 128) :
    cbdHalfPairsPts (sp + 0x2fd0#64) f = cbdHalf1Slots sp f := by
  dsimp only [cbdHalfPairsPts, cbdHalf1Slots]
  simp only [ptsTo_pair16_eq, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]

private theorem bupd_ptsTo32_cons {addr : BitVec 64} {u v : BitVec 128} {P Q : SepProp}
    (h : P ⊢ |==> Q) :
    (ptsTo addr .full (leBytes128 u ++ leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 32 ∗ Q) := by
  have h1 : ptsTo addr .full (leBytes128 u ++ leBytes128 v) ⊢ |==> ptsToUninit addr 32 := by
    simpa [List.length_append, AtomSep.length_leBytes128] using
      AtomSep.ptsTo_uninit_of_full addr (leBytes128 u ++ leBytes128 v)
  exact AtomSep.Entails.trans (AtomSep.sepConj_mono h1 h) (AtomSep.bupd_sepConj _ _)

private theorem cbdHalfPairsPts_to_uninit (dst : BitVec 64) (f : Fin 16 → BitVec 128) :
    cbdHalfPairsPts dst f ⊢ |==> cbdHalfPairsUninit dst := by
  dsimp only [cbdHalfPairsPts, cbdHalfPairsUninit]
  repeat refine bupd_ptsTo32_cons ?_
  simpa [List.length_append, AtomSep.length_leBytes128] using
    AtomSep.ptsTo_uninit_of_full (dst + 0xe0#64)
      (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))

private theorem step_rhat_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x6500#64) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded rhatCbdSubAtom plSub ∗
          regsOwn (rhatPartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗
          ptsTo (sp + 0x64b8#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded rhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlots sp ∗
        ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x6500#64, x9 := curPtr } := by
    cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01b4
  bupd_match_state [cbd2CstSlots] (fun rbS =>
    CodeAtomLoaded rhatCbdSubAtom plSub ∗
      regsOwn (rhatPartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗
      ptsTo (sp + 0x64b8#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold rhatPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_rhat_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp dstPtr x0In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x6500#64)
    (hr19 : rb0.x19 = dstPtr) (hr0 : rb0.x0 = x0In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded rhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := x0In + 0x100#64, x2 := dstPtr + x0In, x9 := nextPtr,
            pstate := subPState (x0In + 0x100#64) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlots sp ∗ rhatScratchUninit sp ∗
          cbdHalfPairsPts (dstPtr + x0In) (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded rhatCbdSubAtom plSub ∗
        regsOwn (rhatPartARegs rb0 rbSA sp nextPtr bs64) ∗
        cbd2CstSlots sp ∗ rhatScratchUninit sp ∗ cbdHalfPairsUninit (dstPtr + x0In) ∗
        ptsTo (sp + 0x64b8#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x6500#64, x19 := dstPtr, x0 := x0In } := by
    cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_rhatScratch_to_vecs (sp := sp) fun f1 f2 v780 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded rhatCbdSubAtom plSub ∗ regsOwn (rhatPartARegs rb0 rbSA sp nextPtr bs64) ∗
      cbd2CstSlots sp ∗ vec16N sp 0x660 f1 17 ∗
      ptsTo (sp + 0x780#64) .full (leBytes128 v780) ∗
      vec16N sp 0x7c0 f2 3 ∗ ptsToUninit (sp + 0x7a0#64) 32 ∗
      cbdHalfPairsUninit (dstPtr + x0In) ∗
      ptsTo (sp + 0x64b8#64) .full (leBytes64 rb0.x8) ∗ R) ?_
  unfold rhatPartARegs; rw [hrb]
  dsimp only [cbd2CstSlots, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d4
  bupd_match_state [cbd2CstSlots, rhatScratchUninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded rhatCbdSubAtom plSub ∗
      regsOwn { rb0 with
        x0 := x0In + 0x100#64, x2 := dstPtr + x0In, x9 := nextPtr,
        pstate := subPState (x0In + 0x100#64) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlots sp ∗ rhatScratchUninit sp ∗
      cbdHalfPairsPts (dstPtr + x0In) (hwCbd2OutVec bs64) ∗
      ptsToUninit (sp + 0x64b8#64) 8 ∗ R)
  rotate_right 1
  · exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem step_rhat_partB0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init0 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x6500#64)
    (hr19 : rb0.x19 = sp + 0x2ed0#64) (hr0 : rb0.x0 = 0#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded rhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := 0x100#64, x2 := sp + 0x2ed0#64, x9 := nextPtr,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlots sp ∗ rhatScratchUninit sp ∗
          cbdHalf0Slots sp (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded rhatCbdSubAtom plSub ∗
        regsOwn (rhatPartARegs rb0 rbSA sp nextPtr bs64) ∗
        cbd2CstSlots sp ∗ rhatScratchUninit sp ∗ cbdHalf0Slots sp init0 ∗
        ptsTo (sp + 0x64b8#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  rw [← cbdHalfPairsPts_eq_half0 sp init0]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfPairsPts_to_uninit (sp + 0x2ed0#64) init0) ?_
  rw [show sp + 0x2ed0#64 = (sp + 0x2ed0#64) + 0#64 from (BitVec.add_zero _).symm]
  refine Reaches.mono_pre (by sep_perm)
    (step_rhat_partB_core (nextPtr := nextPtr) (R := R) rb0 rbSA bs64 hsp hrsp hr29 hr19 hr0 fun rbSB => ?_)
  dsimp only [rhatCbdSubAtom]
  rw [BitVec.add_zero, show (0#64 : BitVec 64) + 0x100#64 = 0x100#64 from rfl,
      cbdHalfPairsPts_eq_half0 sp (hwCbd2OutVec bs64)]
  sym_branch hbr
  exact hNext rbSB

private theorem step_rhat_partB1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init1 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x6500#64)
    (hr19 : rb0.x19 = sp + 0x2ed0#64) (hr0 : rb0.x0 = 0x100#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x05d8#64)
        (CodeAtomLoaded rhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x2fd0#64, x9 := nextPtr,
            pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlots sp ∗ rhatScratchUninit sp ∗
          cbdHalf1Slots sp (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded rhatCbdSubAtom plSub ∗
        regsOwn (rhatPartARegs rb0 rbSA sp nextPtr bs64) ∗
        cbd2CstSlots sp ∗ rhatScratchUninit sp ∗ cbdHalf1Slots sp init1 ∗
        ptsTo (sp + 0x64b8#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hdst : (sp + 0x2ed0#64) + 0x100#64 = sp + 0x2fd0#64 := by rw [BitVec.add_assoc]; rfl
  rw [← cbdHalfPairsPts_eq_half1 sp init1, ← hdst]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfPairsPts_to_uninit ((sp + 0x2ed0#64) + 0x100#64) init1) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_rhat_partB_core (nextPtr := nextPtr) (R := R) rb0 rbSA bs64 hsp hrsp hr29 hr19 hr0 fun rbSB => ?_)
  dsimp only [rhatCbdSubAtom, BitVec.reduceAdd]
  rw [hdst, cbdHalfPairsPts_eq_half1 sp (hwCbd2OutVec bs64)]
  sym_branch hbr
  exact hNext rbSB

section SubCombine
attribute [local irreducible] cbd2CstSlots rhatScratchUninit cbdHalf0Slots cbdHalf1Slots spPolySlots

private theorem step_rhat_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x6500#64)
    (hr19 : rb0.x19 = sp + 0x2ed0#64) (hr1 : rb0.x1 = inPtr)
    (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id + 0x05d8#64)
        (CodeAtomLoaded rhatCbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x2fd0#64, x9 := inPtr + 0x80#64,
            x18 := rb0.x17 + 1#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlots sp ∗ rhatScratchUninit sp ∗
          spPolySlots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x64b8#64) 8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr rhatCbdSubAtom.id)
      (CodeAtomLoaded rhatCbdSubAtom plSub ∗
        (regsOwn rb0 ∗ cbd2CstSlots sp ∗ rhatScratchUninit sp ∗
          cbdUninit32 sp ∗ ptsTo inPtr .full bs ∗
          ptsToUninit (sp + 0x64b8#64) 8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x6500#64, x19 := sp + 0x2ed0#64, x1 := inPtr } := by
    cases rb0; simp_all
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  rw [AtomSep.sepConj_assoc (regsOwn rb0), ptsTo_split128_64 inPtr .full hbs,
      cbdUninit32_eq_uninit16N sp]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x2ed0) (n := 32) fun fInit => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded rhatCbdSubAtom plSub ∗ regsOwn rb0 ∗
      cbd2CstSlots sp ∗ rhatScratchUninit sp ∗ vec16N sp 0x2ed0 fInit 32 ∗
      ptsTo inPtr .full (bs.take 64) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗
      ptsToUninit (sp + 0x64b8#64) 8 ∗ R) ?_
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [cbdHalf0Slots, cbdHalf1Slots] (fun rbH =>
    CodeAtomLoaded rhatCbdSubAtom plSub ∗
      regsOwn { rb0 with
        x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbd2CstSlots sp ∗ ptsTo inPtr .full (bs.take 64) ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗
      (rhatScratchUninit sp ∗ cbdHalf0Slots sp (fun _ => 0#128) ∗
        cbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R))
  rotate_right 1
  · refine step_rhat_partA
      ({ rb0 with x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64, pstate := _, fpsr := _, simd := _ })
      hsp hrsp hr29 rfl ht64 fun rbSA0 => ?_
    refine Reaches.mono_pre ?_
      (step_rhat_partB0 (sp := sp) (nextPtr := inPtr + 0x40#64)
        (R := cbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗
          ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R)
        ({ rb0 with x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64 })
        rbSA0 (bs.take 64) (fun _ => 0#128) hsp hrsp hr29 hr19 rfl fun rbSB0 => ?_)
    · dsimp only; sep_perm
    refine Reaches.mono_pre ?_
      (step_rhat_partA (sp := sp) (curPtr := inPtr + 0x40#64) (bs64 := bs.drop 64)
        (R := rhatScratchUninit sp ∗ cbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          cbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗ R)
        ({ rb0 with
          x0 := 0x100#64, x2 := sp + 0x2ed0#64, x9 := inPtr + 0x40#64, x18 := rb0.x17 + 1#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        hsp hrsp hr29 rfl hd64 fun rbSA1 => ?_)
    · dsimp only; sep_perm
    refine Reaches.mono_pre ?_
      (step_rhat_partB1 (sp := sp) (nextPtr := (inPtr + 0x40#64) + 0x40#64)
        (R := cbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          ptsTo inPtr .full (bs.take 64) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R)
        ({ rb0 with
          x0 := 0x100#64, x2 := sp + 0x2ed0#64, x9 := inPtr + 0x40#64, x18 := rb0.x17 + 1#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        rbSA1 (bs.drop 64) (fun _ => 0#128) hsp hrsp hr29 hr19 rfl fun rbSB1 => ?_)
    · dsimp only; sep_perm
    have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    dsimp only; rw [hp80, ← cbdHalves_eq_spPolySlots sp, ptsTo_split128_64 inPtr .full hbs]
    sep_perm
  close_bupd_eqs

/-- Full `rHat` `cbd2` block (`+0x746c` -> `+0x7a44`), preserving all hoisted NTT GPRs on `rb0`. -/
theorem step_rhat_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x6500#64)
    (hr19 : rb0.x19 = sp + 0x2ed0#64) (hr1 : rb0.x1 = inPtr)
    (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 bs) →
      PolyRepresents (neonCbd2Poly16 bs) (samplePolyCbd2 bs) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x7a44#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x2fd0#64, x9 := inPtr + 0x80#64,
            x18 := rb0.x17 + 1#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlots sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗
          spPolySlots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr .full bs ∗
          ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x746c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗
        regsOwn rb0 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗
        ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsTo inPtr .full bs ∗
        ptsToUninit (sp + 0x64b8#64) 8 ∗ R) post := by
  have ⟨hbnd2, hrep2⟩ := neonCbd2Poly16_spec hbs
  rw [ptsToUninit_2ed0_eq_cbdUninit32 sp]
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono (Entails.refl _)
      (AtomSep.sepConj_mono (Entails.refl _)
        (AtomSep.sepConj_mono (Entails.refl _)
          (AtomSep.sepConj_mono (ptsToUninit_0x1a0_to_rhat sp) (Entails.refl _))))) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ cbd2CstSlots sp ∗ rhatScratchUninit sp ∗
        cbdUninit32 sp ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x64b8#64) 8) ∗
      (ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
        ptsToUninit (sp + 0x790#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (rhatCbdSub_loaded pl)
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_rhat_cbd2_sub rb0 hsp hrsp hr29 hr19 hr1 hbs hDone)
    fun rbS' => ?_
  refine Reaches.mono_pre ?_ (hNext rbS' hbnd2 hrep2)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
      ptsToUninit (sp + 0x790#64) 16 ∗ rhatScratchUninit sp) ∗
    (CodeAtomLoaded decapsulateNeonAtom pl ∗
      regsOwn { rb0 with
        x0 := 0x200#64, x2 := sp + 0x2fd0#64, x9 := inPtr + 0x80#64, x18 := rb0.x17 + 1#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      cbd2CstSlots sp ∗ spPolySlots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x64b8#64) 8 ∗ R)) ?_
  refine Entails.trans (AtomSep.sepConj_mono (rhat_to_ptsToUninit_0x1a0 sp) (Entails.refl _)) ?_
  sep_perm

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
