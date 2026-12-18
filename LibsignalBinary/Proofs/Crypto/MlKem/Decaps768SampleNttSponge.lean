/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase

/-!
# `Decaps768` `SampleNTT` Row Sponge Loops `DEC#0..DEC#5` (`Decaps768SampleNttSponge`)

Proves the per-row 6-permutation `SHAKE-128` sponge block (`+0x42f4 .. +0x59e8`) of
`decapsulateNeonAtom`, plus shared `Decaps768` `MetaM` framing tactics (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SimdRegs SepProp Entails Reaches StackBelow
  regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off430Atom libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off450Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode decapsCtx_sampleNttSubCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768Placement Decaps768LoadedCtx decapsulateNeonAtom_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak (
  dec0Regs dec0EntryStack dec0ExitStack step_dec0_loop
  dec1Regs dec1EntryStack dec1ExitStack step_dec1_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak (
  dec2Regs dec2EntryStack dec2ExitStack step_dec2_loop
  dec3Regs dec3EntryStack dec3ExitStack step_dec3_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak (
  dec4Regs dec4EntryStack dec4ExitStack step_dec4_loop
  dec5Regs dec5EntryStack dec5ExitStack step_dec5_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (step_decaps_memset_uninit)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (seedDupVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (
  sAbs colState0 cst0Vec cst10Vec cst20Vec seedDupVec_eq_dualLane
  zero_eq_dualLane_colState0 fneg0_eq_dualLane_colState0 regs_eq_of_simd
  rawSlots16 materialize_rawSlots16 ptsTo_addr_val_eq ptsTo_addr_to_scratch
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta (
  collectAtomsI mkSepChainI proveDirectPermI parseSpAddOffExt?
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  simd_ext_eq shake128InitState_getD keccakAbsorb_shake128_seed34
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot regsOwn_entails_of_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (KeccakState keccakF1600)

/-! ## 1. Constant Stack Bundles, Context Duplication, & `Decaps768` `MetaM` Tactics -/

/-- The `4 × 16`-byte duplicated `rho` vectors stored at `[sp + 0x200 .. sp + 0x240)`. -/
@[expose] def rhoDupSlots (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x200#64) .full (leBytes128 (seedDupVec rho 3)) ∗ ptsTo (sp + 0x210#64) .full (leBytes128 (seedDupVec rho 2)) ∗
  ptsTo (sp + 0x220#64) .full (leBytes128 (seedDupVec rho 1)) ∗ ptsTo (sp + 0x230#64) .full (leBytes128 (seedDupVec rho 0))

/-- Read-only constant and pointer spill slots in `[sp + 0xb0 .. sp + 0x100) ∪ [sp + 0x1f0 .. sp + 0x240)`. -/
@[expose] def decapsSampleConstKeep (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsToUninit (sp + 0xb0#64) 8 ∗ ptsTo (sp + 0xb8#64) .full (leBytes64 (sp + 0x5d18#64)) ∗
  ptsTo (sp + 0xc0#64) .full libcrux_ml_kem_cst16_off450Atom.bytes ∗
  ptsTo (sp + 0xd0#64) .full libcrux_ml_kem_cst16_off440Atom.bytes ∗
  ptsToUninit (sp + 0xe0#64) 8 ∗ ptsTo (sp + 0xe8#64) .full (leBytes64 ((sp + 0x5800#64) + 11#64)) ∗
  ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗ ptsTo (sp + 0xf8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
  ptsTo (sp + 0x1f0#64) .full libcrux_ml_kem_cst16_off430Atom.bytes ∗ rhoDupSlots sp rho

/-- Full `[sp + 0xb0 .. sp + 0x240)` constant/spill bundle across `SampleNTT` rows. -/
@[expose] def decapsSampleConstSlots (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsToUninit (sp + 0x100#64) 0xf0 ∗ decapsSampleConstKeep sp rho

/-- Live-in outer-loop register invariant at `SampleNTT` row header `+0x42f4`. -/
@[expose] def decapsOuterRegs (rb : MachineRegs) (pl : LinkPlacement) (sp rowVal : BitVec 64) : MachineRegs :=
  { rb with
    sp := sp, x8 := rowVal, x19 := 544#64, x21 := pl.atomAddr keccakRcAtom.id,
    x22 := pl.atomAddr zetasAtom.id, x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64,
    x25 := sp + 0x5268#64, x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64, x29 := sp + 0x6500#64 }

theorem dup_decaps_ctx {pl : LinkPlacement} {P : SepProp} (h : Decaps768LoadedCtx pl ⊢ P) :
    Decaps768LoadedCtx pl ⊢ Decaps768LoadedCtx pl ∗ P := by
  conv => lhs; rw [AtomSep.pers_dup (Decaps768LoadedCtx pl)]
  exact AtomSep.sepConj_mono_right _ h

theorem decaps_ctx_rc (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl :=
  (decapsCtx_sampleNttSubCtx pl).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))

section DecapsSpongeMeta
open Lean Meta Elab Tactic

private meta partial def findRegsOwnDecaps? (e : Expr) : Option Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    (findRegsOwnDecaps? (ec.getArg! 0)).orElse fun _ => findRegsOwnDecaps? (ec.getArg! 1)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then some (ec.getArg! 0) else none

private meta def parsePtsTo128Decaps? (e : Expr) : Option (Expr × Expr) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.ptsTo 3 && (ec.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full &&
     (ec.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
    some (ec.getArg! 0, (ec.getArg! 2).cleanupAnnotations.getArg! 0)
  else none

private meta partial def rewriteTreeDecaps (sp e rbTarget : Expr)
    (scratchOffs : Array (Nat × Expr)) (laneOffs : Array (Nat × Expr × Expr)) :
    MetaM (Expr × Expr × Array MVarId) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp, gs1) ← rewriteTreeDecaps sp p rbTarget scratchOffs laneOffs
    let (q', hq, gs2) ← rewriteTreeDecaps sp q rbTarget scratchOffs laneOffs
    return (mkApp2 (mkConst ``AtomSep.sepConj) p' q',
      mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq], gs1 ++ gs2)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    let rbAct := ec.getArg! 0; let rbActC := rbAct.cleanupAnnotations
    let rbTgtUnf := ((← unfoldDefinition? rbTarget).getD rbTarget).headBeta.cleanupAnnotations
    if rbActC.isAppOfArity ``AtomSep.MachineRegs.mk 35 && rbTgtUnf.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
      let sAct := (rbActC.getArg! 34).cleanupAnnotations; let sTgt := (rbTgtUnf.getArg! 34).cleanupAnnotations
      if sAct.isAppOfArity ``AtomSep.SimdRegs.mk 32 && sTgt.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
        let asArgs := sAct.getAppArgs; let bsArgs := sTgt.getAppArgs
        let mut hPrfs : Array Expr := #[]; let mut sGoals : Array MVarId := #[]
        for k in [:32] do
          if asArgs[k]!.cleanupAnnotations == bsArgs[k]!.cleanupAnnotations ||
             (← withReducible (isDefEq asArgs[k]! bsArgs[k]!)) then
            hPrfs := hPrfs.push (← mkEqRefl bsArgs[k]!)
          else
            let mSimd ← mkFreshExprSyntheticOpaqueMVar (← mkEq asArgs[k]! bsArgs[k]!)
            hPrfs := hPrfs.push mSimd; sGoals := sGoals.push mSimd.mvarId!
        let mut abArgs : Array Expr := #[]
        for k in [:32] do abArgs := (abArgs.push asArgs[k]!).push bsArgs[k]!
        let hFullEq := mkAppN (mkConst ``regs_eq_of_simd)
          #[rbAct, rbTarget, ← mkEqRefl rbTarget, mkAppN (mkConst ``simd_ext_eq) (abArgs ++ hPrfs)]
        return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
          mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, hFullEq], sGoals)
    let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq rbAct rbTarget)
    return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
      mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, mEq], #[mEq.mvarId!])
  else if let some (addr, actVal) := parsePtsTo128Decaps? ec then
    if let some offNat ← parseSpAddOffExt? sp addr then
      for (sOff, sAddr) in scratchOffs do
        if offNat == sOff then
          return (mkApp (mkConst ``SampleNttLoopKeccakBase.scratchSlot) sAddr,
            mkAppN (mkConst ``ptsTo_addr_to_scratch) #[addr, sAddr, actVal, ← mkEqRefl sAddr], #[])
      for (lOff, lAddr, tgtVal) in laneOffs do
        if offNat == lOff then
          let ha ← mkEqRefl lAddr
          let outE := mkApp3 (mkConst ``AtomSep.ptsTo) lAddr (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) tgtVal)
          if actVal == tgtVal then
            return (outE, mkAppN (mkConst ``ptsTo_addr_val_eq) #[addr, lAddr, actVal, tgtVal, ha, ← mkEqRefl tgtVal], #[])
          else
            let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq actVal tgtVal)
            return (outE, mkAppN (mkConst ``ptsTo_addr_val_eq) #[addr, lAddr, actVal, tgtVal, ha, mEq], #[mEq.mvarId!])
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])
  else return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])

elab "decaps_sponge_step_loop" ppSpace loopId:ident ppSpace regsId:ident ppSpace stackId:ident
    ppSpace plStx:term:max ppSpace spStx:term:max ppSpace s0Stx:term:max ppSpace s1Stx:term:max ppSpace hspStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let some rbAct := findRegsOwnDecaps? preActual | throwError "decaps_sponge_step_loop: no regsOwn"
      let pl ← elabTerm plStx (some (mkConst ``LinkPlacement))
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let s0 ← elabTerm s0Stx (some (mkConst ``KeccakState)); let s1 ← elabTerm s1Stx (some (mkConst ``KeccakState))
      let hsp ← elabTerm hspStx none
      let regsName ← resolveGlobalConstNoOverload regsId; let stackName ← resolveGlobalConstNoOverload stackId
      let loopName ← resolveGlobalConstNoOverload loopId
      let rcAddr := mkApp2 (mkConst ``LinkPlacement.atomAddr) pl (mkApp (mkConst ``AtomSep.ObjLink.ObjDataAtom.id) (mkConst ``keccakRcAtom))
      let rbTarget := mkAppN (mkConst regsName) #[rbAct, rbAct, sp, rcAddr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0), s0, s1]
      let stackExpr := mkApp3 (mkConst stackName) sp s0 s1
      let stackUnf := (← unfoldDefinition? stackExpr).getD stackExpr
      let stackAtoms := collectAtomsI stackUnf
      let mut scratchOffs : Array (Nat × Expr) := #[]; let mut laneOffs : Array (Nat × Expr × Expr) := #[]
      for a in stackAtoms do
        if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
          let some offN ← parseSpAddOffExt? sp (a.getArg! 0) | throwError m!"bad scratch {a}"
          scratchOffs := scratchOffs.push (offN, a.getArg! 0)
        else if let some (la, tv) := parsePtsTo128Decaps? a then
          let some offN ← parseSpAddOffExt? sp la | throwError m!"bad lane {la}"
          laneOffs := laneOffs.push (offN, la, tv)
      let (preNorm, hNorm, eqGoals) ← rewriteTreeDecaps sp preActual rbTarget scratchOffs laneOffs
      let calDec := mkApp2 (mkConst ``CodeAtomLoaded) (mkConst ``decapsulateNeonAtom) pl
      let roRc := mkApp2 (mkConst ``RODataAtomLoaded) (mkConst ``keccakRcAtom) pl
      let regsTargetAtom := mkApp (mkConst ``AtomSep.regsOwn) rbTarget
      let fixedAtoms := #[calDec, roRc, regsTargetAtom] ++ stackAtoms
      let mut restAtoms : Array Expr := #[]; let mut usedFixed := Array.replicate fixedAtoms.size false
      for na in collectAtomsI preNorm do
        let mut matched := false
        for fi in [:fixedAtoms.size] do
          if !usedFixed[fi]! && (na == fixedAtoms[fi]! ||
              (na.getAppFn == fixedAtoms[fi]!.getAppFn && (← withReducible (isDefEq na fixedAtoms[fi]!)))) then
            usedFixed := usedFixed.set! fi true; matched := true; break
        if !matched then restAtoms := restAtoms.push na
      let rChain := mkSepChainI restAtoms
      let targetPre := mkSepChainI #[calDec, roRc, regsTargetAtom, stackExpr, rChain]
      let hPerm ← proveDirectPermI preNorm (mkSepChainI #[calDec, roRc, regsTargetAtom, stackUnf, rChain])
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, preNorm, targetPre, hNorm, hPerm]
      let pPartial := mkAppN (mkConst loopName) #[onExit, pl, rbAct, rbAct, sp, s0, s1, rChain, post, hsp]
      let .forallE _ hNextTy _ _ ← inferType pPartial | throwError "decaps_sponge_step_loop: expected hNext"
      let mNext ← mkFreshExprSyntheticOpaqueMVar hNextTy
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, mkApp pPartial mNext])
      replaceMainGoal (mNext.mvarId! :: eqGoals.toList)

elab "decaps_with_sub" ppSpace hCalStx:term:max : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let hCal ← elabTerm hCalStx none; let calTy ← whnf (← inferType hCal)
    let ctxExpr := calTy.getArg! 0; let subLoaded := calTy.getArg! 1
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let mut ctxAtom? : Option Expr := none; let mut others : Array Expr := #[]
    for a in collectAtomsI preActual do
      if ctxAtom?.isNone && a.cleanupAnnotations.isAppOfArity ``Decaps768LoadedCtx 1 then ctxAtom? := some a; continue
      others := others.push a
    let some cAtom := ctxAtom? | throwError "decaps_with_sub: missing Decaps768LoadedCtx"
    let restChain := mkSepChainI others; let pulled := mkApp2 (mkConst ``AtomSep.sepConj) cAtom restChain
    let hPerm ← proveDirectPermI preActual pulled; let dupPair := mkApp2 (mkConst ``AtomSep.sepConj) cAtom subLoaded
    let hDup ← mkAppM ``dup_decaps_ctx #[hCal]; let midPre := mkApp2 (mkConst ``AtomSep.sepConj) dupPair restChain
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_left) #[ctxExpr, dupPair, restChain, hDup]
    let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, pulled, midPre, hPerm, hMono]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc midPre post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, midPre, post, hFull, mCont])
    replaceMainGoal [mCont.mvarId!]

end DecapsSpongeMeta

/-! ## 2. Post-Sponge (`+0x59e8`) Register & Stack Invariant -/

/-- Register file at `+0x59e8` after all 6 sponge loops `DEC#0..DEC#5`. -/
@[expose] def sponge6ExitRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (_sA1 _sB1 _sC1 _sA2 _sB2 _sC2 _sA3 _sB3 sC3 : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x8 := 0xc0#64, x19 := 544#64, x20 := BitVec.ofNat 64 r,
    x21 := pl.atomAddr keccakRcAtom.id, x22 := pl.atomAddr zetasAtom.id,
    x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64, x25 := sp + 0x5268#64,
    x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64, x29 := sp + 0x6500#64,
    simd := SimdRegs.mk
      rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3
      rb.simd.v4 rb.simd.v5 (dualLane sC3 sC3 15) rb.simd.v7
      rb.simd.v8 (dualLane sC3 sC3 0) rb.simd.v10 (dualLane sC3 sC3 12)
      (dualLane sC3 sC3 24) (dualLane sC3 sC3 22) (dualLane sC3 sC3 13) (dualLane sC3 sC3 17)
      rb.simd.v16 (dualLane sC3 sC3 16) (dualLane sC3 sC3 18) (dualLane sC3 sC3 14)
      rb.simd.v20 (dualLane sC3 sC3 10) (dualLane sC3 sC3 3) (dualLane sC3 sC3 11)
      rb.simd.v24 (dualLane sC3 sC3 20) rb.simd.v26 rb.simd.v27
      rb.simd.v28 (dualLane sC3 sC3 21) (dualLane sC3 sC3 19) (dualLane sC3 sC3 23) }

/-- All `126 × 16`-byte stack slots in `[sp + 0x100 .. sp + 0x1f0) ∪ [sp + 0x260 .. sp + 0x950)` at `+0x59e8`. -/
@[expose] def sponge6ExitStack (sp : BitVec 64)
    (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState) : SepProp :=
  ptsTo (sp + 0x100#64) .full (leBytes128 (dualLane sC2 sC2 20)) ∗ ptsTo (sp + 0x110#64) .full (leBytes128 (dualLane sC2 sC2 0)) ∗
  ptsTo (sp + 0x120#64) .full (leBytes128 (dualLane sC2 sC2 10)) ∗ ptsTo (sp + 0x130#64) .full (leBytes128 (dualLane sC2 sC2 15)) ∗
  ptsTo (sp + 0x140#64) .full (leBytes128 (dualLane sC2 sC2 5)) ∗ ptsTo (sp + 0x150#64) .full (leBytes128 (dualLane sC2 sC2 1)) ∗
  ptsTo (sp + 0x160#64) .full (leBytes128 (dualLane sC2 sC2 16)) ∗ ptsTo (sp + 0x170#64) .full (leBytes128 (dualLane sC2 sC2 6)) ∗
  ptsTo (sp + 0x180#64) .full (leBytes128 (dualLane sC2 sC2 11)) ∗ ptsTo (sp + 0x190#64) .full (leBytes128 (dualLane sC2 sC2 12)) ∗
  ptsTo (sp + 0x1a0#64) .full (leBytes128 (dualLane sC2 sC2 2)) ∗ ptsTo (sp + 0x1b0#64) .full (leBytes128 (dualLane sC2 sC2 7)) ∗
  ptsTo (sp + 0x1c0#64) .full (leBytes128 (dualLane sC2 sC2 18)) ∗ ptsTo (sp + 0x1d0#64) .full (leBytes128 (dualLane sC2 sC2 13)) ∗
  ptsTo (sp + 0x1e0#64) .full (leBytes128 (dualLane sA2 sB2 20)) ∗ ptsTo (sp + 0x260#64) .full (leBytes128 (dualLane sA2 sB2 0)) ∗
  ptsTo (sp + 0x270#64) .full (leBytes128 (dualLane sA2 sB2 10)) ∗ ptsTo (sp + 0x280#64) .full (leBytes128 (dualLane sA2 sB2 5)) ∗
  ptsTo (sp + 0x290#64) .full (leBytes128 (dualLane sA2 sB2 15)) ∗ ptsTo (sp + 0x2a0#64) .full (leBytes128 (dualLane sA2 sB2 6)) ∗
  ptsTo (sp + 0x2b0#64) .full (leBytes128 (dualLane sA2 sB2 16)) ∗ ptsTo (sp + 0x2c0#64) .full (leBytes128 (dualLane sA2 sB2 11)) ∗
  ptsTo (sp + 0x2d0#64) .full (leBytes128 (dualLane sA2 sB2 2)) ∗ ptsTo (sp + 0x2e0#64) .full (leBytes128 (dualLane sA2 sB2 12)) ∗
  ptsTo (sp + 0x2f0#64) .full (leBytes128 (dualLane sA2 sB2 18)) ∗ ptsTo (sp + 0x300#64) .full (leBytes128 (dualLane sA2 sB2 8)) ∗
  ptsTo (sp + 0x310#64) .full (leBytes128 (dualLane sA2 sB2 13)) ∗ ptsTo (sp + 0x320#64) .full (leBytes128 (dualLane sC1 sC1 20)) ∗
  ptsTo (sp + 0x330#64) .full (leBytes128 (dualLane sC1 sC1 0)) ∗ ptsTo (sp + 0x340#64) .full (leBytes128 (dualLane sC1 sC1 15)) ∗
  ptsTo (sp + 0x350#64) .full (leBytes128 (dualLane sC1 sC1 10)) ∗ ptsTo (sp + 0x360#64) .full (leBytes128 (dualLane sC1 sC1 16)) ∗
  ptsTo (sp + 0x370#64) .full (leBytes128 (dualLane sC1 sC1 17)) ∗ ptsTo (sp + 0x380#64) .full (leBytes128 (dualLane sC1 sC1 11)) ∗
  ptsTo (sp + 0x390#64) .full (leBytes128 (dualLane sC1 sC1 12)) ∗ ptsTo (sp + 0x3a0#64) .full (leBytes128 (dualLane sC1 sC1 6)) ∗
  ptsTo (sp + 0x3b0#64) .full (leBytes128 (dualLane sC1 sC1 7)) ∗ ptsTo (sp + 0x3c0#64) .full (leBytes128 (dualLane sC1 sC1 3)) ∗
  ptsTo (sp + 0x3d0#64) .full (leBytes128 (dualLane sC1 sC1 9)) ∗ ptsTo (sp + 0x3e0#64) .full (leBytes128 (dualLane sA1 sB1 0)) ∗
  ptsTo (sp + 0x3f0#64) .full (leBytes128 (dualLane sA1 sB1 15)) ∗ ptsTo (sp + 0x400#64) .full (leBytes128 (dualLane sA1 sB1 20)) ∗
  ptsTo (sp + 0x410#64) .full (leBytes128 (dualLane sA1 sB1 10)) ∗ ptsTo (sp + 0x420#64) .full (leBytes128 (dualLane sA1 sB1 16)) ∗
  ptsTo (sp + 0x430#64) .full (leBytes128 (dualLane sA1 sB1 17)) ∗ ptsTo (sp + 0x440#64) .full (leBytes128 (dualLane sA1 sB1 12)) ∗
  ptsTo (sp + 0x450#64) .full (leBytes128 (dualLane sA1 sB1 13)) ∗ ptsTo (sp + 0x460#64) .full (leBytes128 (dualLane sA1 sB1 1)) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 (dualLane sA1 sB1 5)) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 (dualLane sA1 sB1 11)) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 (dualLane sA1 sB1 6)) ∗ ptsTo (sp + 0x4a0#64) .full (leBytes128 (dualLane sA1 sB1 2)) ∗
  ptsTo (sp + 0x4b0#64) .full (leBytes128 (dualLane sA1 sB1 18)) ∗ ptsTo (sp + 0x4c0#64) .full (leBytes128 (dualLane sA1 sB1 3)) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane sA3 sB3 20)) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane sA3 sB3 0)) ∗
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane sA3 sB3 10)) ∗ ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane sA3 sB3 5)) ∗
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane sA3 sB3 16)) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane sA3 sB3 17)) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane sA3 sB3 11)) ∗ ptsTo (sp + 0x540#64) .full (leBytes128 (dualLane sA3 sB3 12)) ∗
  ptsTo (sp + 0x550#64) .full (leBytes128 (dualLane sA3 sB3 13)) ∗ ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane sA3 sB3 15)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane sA3 sB3 6)) ∗ ptsTo (sp + 0x580#64) .full (leBytes128 (dualLane sA3 sB3 21)) ∗
  scratchSlot (sp + 0x590#64) ∗ scratchSlot (sp + 0x5a0#64) ∗
  ptsTo (sp + 0x5b0#64) .full (leBytes128 (dualLane sC2 sC2 17)) ∗ ptsTo (sp + 0x5c0#64) .full (leBytes128 (dualLane sC2 sC2 8)) ∗
  ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane sC2 sC2 19)) ∗ ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane sC2 sC2 9)) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane sC2 sC2 14)) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane sA2 sB2 1)) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane sC1 sC1 5)) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane sC1 sC1 1)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC1 sC1 2)) ∗ ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane sC2 sC2 3)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane sA2 sB2 17)) ∗ ptsTo (sp + 0x660#64) .full (leBytes128 (dualLane sA2 sB2 19)) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane sA2 sB2 9)) ∗ ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane sA2 sB2 14)) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane sC1 sC1 18)) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sC1 sC1 19)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane sC1 sC1 13)) ∗ ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane sC1 sC1 8)) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC1 sC1 14)) ∗ ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane sA1 sB1 8)) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane sA1 sB1 14)) ∗ ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane sA2 sB2 7)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane sA2 sB2 3)) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane sA1 sB1 7)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane sA1 sB1 19)) ∗ scratchSlot (sp + 0x740#64) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane sC3 sC3 1)) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sC3 sC3 6)) ∗
  scratchSlot (sp + 0x770#64) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane sC3 sC3 7)) ∗
  scratchSlot (sp + 0x790#64) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sA3 sB3 1)) ∗
  scratchSlot (sp + 0x7b0#64) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane sA1 sB1 9)) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane sA2 sB2 4)) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sA3 sB3 22)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane sA3 sB3 7)) ∗ ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane sA3 sB3 3)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane sC3 sC3 4)) ∗ ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane sC2 sC2 4)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA3 sB3 8)) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sA3 sB3 9)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sC3 sC3 2)) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sA3 sB3 2)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sC3 sC3 5)) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane sC3 sC3 8)) ∗
  scratchSlot (sp + 0x890#64) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane sA3 sB3 18)) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane sA3 sB3 19)) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane sA3 sB3 14)) ∗
  scratchSlot (sp + 0x8d0#64) ∗ ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane sC3 sC3 9)) ∗
  scratchSlot (sp + 0x8f0#64) ∗ ptsTo (sp + 0x900#64) .full (leBytes128 (dualLane sA3 sB3 23)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (dualLane sA3 sB3 24)) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane sA1 sB1 4)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane sC1 sC1 4)) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane sA3 sB3 4))

/-! ## 3. Relocation-Free Straight-Line Sub-Atoms (`+0x42f4 .. +0x56a8`) -/

private def winSponge : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x42f4 0x13b4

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

private theorem winSponge_eq :
    winSponge = (decapsulateNeonAtom.bytes.drop 0x42f4).take 0x13b4 :=
  fast_slice_eq rfl rfl

private theorem sponge_slice_eq (sub : List (BitVec 8)) {off len : Nat}
    (hbnd : off + len ≤ 0x13b4)
    (h : sub = (winSponge.drop off).take len) :
    sub = (decapsulateNeonAtom.bytes.drop (0x42f4 + off)).take len := by
  rw [h, winSponge_eq, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

private theorem sponge_word32_eq {off : Nat} {w : BitVec 32}
    (hbnd : off + 4 ≤ 0x13b4)
    (h : Arm64.word32OfBytesLE winSponge off = w) :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes (0x42f4 + off) = w := by
  have hget : ∀ k, k < 4 → decapsulateNeonAtom.bytes[0x42f4 + off + k]? = winSponge[off + k]? := by
    intro k hk
    rw [winSponge_eq, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]
  have h0 := by simpa only [Nat.add_zero] using hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  rw [← h]; unfold Arm64.word32OfBytesLE; simp only [List.getD_eq_getElem?_getD, h0, h1, h2, h3]

private theorem sponge_memset_hw :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0x4314 = 0x94000000#32 :=
  sponge_word32_eq (off := 0x20) (by decide) (by decide)

private def sheadBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x42f4 0x20
private def b0Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4318 0x8c
private def b1Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x46bc 0xc8
private def b2Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4a9c 0xd0
private def b3Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4e94 0x78
private def b4Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5230 0xb0
private def b5Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5608 0xa0

private theorem cal_shead (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 343 sheadBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)) :=
  (decapsCtx_neonCode pl).trans
    (codeAtomLoaded_subslice_noRelocs (idx := 343) (start := 0x42f4) (len := 0x20)
      (sponge_slice_eq sheadBytes (off := 0) (len := 0x20) (by decide) (fast_slice_eq rfl rfl))
      (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_b0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded (subAtom 344 b0Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 344) (start := 0x4318) (len := 0x8c)
    (sponge_slice_eq b0Bytes (off := 0x24) (len := 0x8c) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem cal_b1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded (subAtom 345 b1Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 345) (start := 0x46bc) (len := 0xc8)
    (sponge_slice_eq b1Bytes (off := 0x3c8) (len := 0xc8) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem cal_b2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded (subAtom 346 b2Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 346) (start := 0x4a9c) (len := 0xd0)
    (sponge_slice_eq b2Bytes (off := 0x7a8) (len := 0xd0) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem cal_b3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded (subAtom 347 b3Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 347) (start := 0x4e94) (len := 0x78)
    (sponge_slice_eq b3Bytes (off := 0xba0) (len := 0x78) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem cal_b4 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded (subAtom 348 b4Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5230#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 348) (start := 0x5230) (len := 0xb0)
    (sponge_slice_eq b4Bytes (off := 0xf3c) (len := 0xb0) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
private theorem cal_b5 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢
    CodeAtomLoaded (subAtom 349 b5Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5608#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 349) (start := 0x5608) (len := 0xa0)
    (sponge_slice_eq b5Bytes (off := 0x1314) (len := 0xa0) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

/-! ## 4. Stepping `DEC#0..DEC#5` (`+0x4318 -> +0x59e8`) and Row Header (`+0x42f4 -> +0x59e8`) -/

private theorem split_5d18 (sp : BitVec 64) :
    ptsToUninit (sp + 0x5d18#64) 0xd0 =
      (ptsToUninit (sp + 0x5d18#64) 16 ∗ ptsToUninit ((sp + 0x5d18#64) + 0x10#64) 32 ∗
       ptsToUninit ((sp + 0x5d18#64) + 0x30#64) 32 ∗ ptsToUninit ((sp + 0x5d18#64) + 0x50#64) 32 ∗
       ptsToUninit ((sp + 0x5d18#64) + 0x70#64) 32 ∗ ptsToUninit ((sp + 0x5d18#64) + 0x90#64) 32 ∗
       ptsToUninit ((sp + 0x5d18#64) + 0xb0#64) 32) := by
  let a := sp + 0x5d18#64
  have ao : ∀ (m k : Nat), (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (m + k) := by
    intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change ptsToUninit a 0xd0 = _
  rw [show (0xd0 : Nat) = 16 + 192 from rfl, ptsToUninit_add (by decide),
      show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide), ao 0x10 32,
      show (160 : Nat) = 32 + 128 from rfl, ptsToUninit_add (by decide), ao 0x30 32,
      show (128 : Nat) = 32 + 96 from rfl, ptsToUninit_add (by decide), ao 0x50 32,
      show (96 : Nat) = 32 + 64 from rfl, ptsToUninit_add (by decide), ao 0x70 32]
  conv => lhs; rhs; rhs; rhs; rhs; rhs; arg 2; rw [show (64 : Nat) = 32 + 32 from rfl]
  rw [ptsToUninit_add (by decide), ao 0x90 32]

private theorem readReg64_20 (rb : MachineRegs) :
    rb.readReg64 (Arm64.Reg.fromZRBits 20#5) = rb.x20 := rfl

private theorem pad_b0_4 (rho : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.simdZip1_2d
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        160963658725094870944756432904323103#128) &&& cst0Vec) ^^^
        160963658725094870944756432904323103#128)
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst10Vec) &&& cst0Vec) ^^^ cst10Vec) =
      dualLane (colState0 rho r 0) (colState0 rho r 1) 4 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst10Vec,
      shake128InitState_getD rho _ _ (by decide : 4 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

private theorem pad_b1_4 (rho : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst20Vec) &&& cst0Vec) ^^^ cst20Vec) ⟨0, by decide⟩) =
      dualLane (colState0 rho r 2) (colState0 rho r 2) 4 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst20Vec,
      shake128InitState_getD rho _ _ (by decide : 4 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

private theorem pad_b1_5 (rho : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst20Vec) &&& cst0Vec) ^^^ cst20Vec) ⟨1, by decide⟩) =
      dualLane (colState0 rho r 2) (colState0 rho r 2) 5 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst20Vec,
      shake128InitState_getD rho _ _ (by decide : 5 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

attribute [local irreducible] seedDupVec dualLane Ntt768SimdBase.simdFneg2d Ntt768SimdBase.dup2x64

private theorem step_sponge_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {r : Nat} {rho : List (BitVec 8)}
    (f0 f1 : Nat → BitVec 128) {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 3)
    (hrb : rb.sp = sp ∧ rb.x19 = 544#64 ∧ rb.x20 = BitVec.ofNat 64 r ∧
      rb.x21 = pl.atomAddr keccakRcAtom.id ∧ rb.x22 = pl.atomAddr zetasAtom.id ∧
      rb.x23 = (sp + 0x5160#64) + 11#64 ∧ rb.x24 = sp + 0x16b0#64 ∧
      rb.x25 = sp + 0x5268#64 ∧ rb.x26 = 256#64 ∧ rb.x27 = sp + 0x4b60#64 ∧
      rb.x28 = sp + 0x5160#64 ∧ rb.x29 = sp + 0x6500#64)
    (hcont : ∀ (rbEnd : MachineRegs),
      let sA1 := keccakF1600 (colState0 rho r 0)
      let sB1 := keccakF1600 (colState0 rho r 1)
      let sC1 := keccakF1600 (colState0 rho r 2)
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
          decapsSampleConstKeep sp rho ∗ sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ decapsSampleConstKeep sp rho ∗
        rawSlots16 sp 16 f0 15 ∗ rawSlots16 sp 38 f1 111 ∗
        ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ Q) post := by
  rcases hrb with ⟨hsp_r, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29⟩
  rw [show rb = { rb with
      sp := sp, x19 := 544#64, x20 := BitVec.ofNat 64 r, x21 := pl.atomAddr keccakRcAtom.id,
      x22 := pl.atomAddr zetasAtom.id, x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64,
      x25 := sp + 0x5268#64, x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64,
      x29 := sp + 0x6500#64 }
    by cases rb; simp_all]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_decaps_ctx (decaps_ctx_rc pl))) ?_
  rw [AtomSep.sepConj_assoc]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_decaps_ctx (decapsCtx_neonCode pl))) ?_
  rw [AtomSep.sepConj_comm (Decaps768LoadedCtx pl) (CodeAtomLoaded decapsulateNeonAtom pl), AtomSep.sepConj_assoc]
  unfold decapsSampleConstKeep rhoDupSlots
  rw [show libcrux_ml_kem_cst16_off450Atom.bytes = leBytes128 cst20Vec by decide,
      show libcrux_ml_kem_cst16_off440Atom.bytes = leBytes128 cst10Vec by decide,
      show libcrux_ml_kem_cst16_off430Atom.bytes = leBytes128 cst0Vec by decide]
  dsimp only [rawSlots16, Nat.reduceMul, Nat.reduceAdd]; simp only [AtomSep.sepConj_emp]
  -- 1. B0 + DEC#0
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
    conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
    exact AtomSep.sepConj_mono_right _ (cal_b0 pl))) ?_
  rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x4318#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64)).atomAddr (subAtom 344 b0Bytes).id from rfl]
  sponge_focus_offs sp [0xd0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x720, 0x7c0, 0x8f0, 0x920]
  intro R_bg0 hR_bg0; ntt768_chunk_steps (latch := false) to 0x8c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; subst hR_bg0
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64)).atomAddr (subAtom 344 b0Bytes).id + 0x8c#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x43a4#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x4318#64) + 0x8c#64 = _; rw [BitVec.add_assoc]; rfl]
  decaps_sponge_step_loop step_dec0_loop dec0Regs dec0EntryStack pl sp (colState0 rho r 0) (colState0 rho r 1) hsp
  · intro rbS0
    generalize hsA1 : keccakF1600 (colState0 rho r 0) = sA1
    generalize hsB1 : keccakF1600 (colState0 rho r 1) = sB1
    dsimp only [dec0Regs, dec0ExitStack]; keccak_open_scratches
    -- 2. B1 + DEC#1
    refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
      conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
      exact AtomSep.sepConj_mono_right _ (cal_b1 pl))) ?_
    rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64)).atomAddr (subAtom 345 b1Bytes).id from rfl]
    sponge_focus_offs sp [0xc0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x580, 0x6e0, 0x6f0, 0x730, 0x7e0, 0x8f0, 0x900, 0x910, 0x930]
    intro R_bg1 hR_bg1; ntt768_chunk_steps (latch := false) to 0xc8
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_split_stps sp; subst hR_bg1
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64)).atomAddr (subAtom 345 b1Bytes).id + 0xc8#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x4784#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x46bc#64) + 0xc8#64 = _; rw [BitVec.add_assoc]; rfl]
    decaps_sponge_step_loop step_dec1_loop dec1Regs dec1EntryStack pl sp (colState0 rho r 2) (colState0 rho r 2) hsp
    · intro rbS1
      generalize hsC1 : keccakF1600 (colState0 rho r 2) = sC1
      dsimp only [dec1Regs, dec1ExitStack]; keccak_open_scratches
      -- 3. B2 + DEC#2
      rw [split_5d18 sp]
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
        conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
        exact AtomSep.sepConj_mono_right _ (cal_b2 pl))) ?_
      rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64)).atomAddr (subAtom 346 b2Bytes).id from rfl]
      sponge_focus_offs sp [0xb8, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x580, 0x590, 0x5a0, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x7c0, 0x7d0, 0x7e0, 0x8d0, 0x8f0, 0x900, 0x910, 0x920, 0x5d18]
      intro R_bg2 hR_bg2; ntt768_chunk_steps (latch := false) to 0xd0
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64)).atomAddr (subAtom 346 b2Bytes).id + 0xd0#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x4b6c#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x4a9c#64) + 0xd0#64 = _; rw [BitVec.add_assoc]; rfl]
      have hz16 : (leBytes128 0#128).length = 16 := AtomSep.length_leBytes128 _
      have hz32 : (leBytes128 0#128 ++ leBytes128 0#128).length = 32 := by simp
      sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x5d18#64) hz16)
      sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x10#64) hz32)
      sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x30#64) hz32)
      sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x50#64) hz32)
      sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x70#64) hz32)
      sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0x90#64) hz32)
      sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0x5d18#64) + 0xb0#64) hz32)
      sep_rw [← split_5d18 sp]; sponge_split_stps sp; subst hR_bg2
      decaps_sponge_step_loop step_dec2_loop dec2Regs dec2EntryStack pl sp sA1 sB1 hsp
      intro rbS2
      generalize hsA2 : keccakF1600 sA1 = sA2; generalize hsB2 : keccakF1600 sB1 = sB2
      dsimp only [dec2Regs, dec2ExitStack]; keccak_open_scratches
      -- 4. B3 + DEC#3
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
        conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
        exact AtomSep.sepConj_mono_right _ (cal_b3 pl))) ?_
      rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64)).atomAddr (subAtom 347 b3Bytes).id from rfl]
      sponge_focus_offs sp [0x1e0, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x650, 0x660, 0x670, 0x680, 0x700, 0x710, 0x7a0, 0x7d0, 0x7f0, 0x860]
      intro R_bg3 hR_bg3; ntt768_chunk_steps (latch := false) to 0x78
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_split_stps sp; subst hR_bg3
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64)).atomAddr (subAtom 347 b3Bytes).id + 0x78#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x4f0c#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x4e94#64) + 0x78#64 = _; rw [BitVec.add_assoc]; rfl]
      decaps_sponge_step_loop step_dec3_loop dec3Regs dec3EntryStack pl sp sA2 sB2 hsp
      intro rbS3
      generalize hsA3 : keccakF1600 sA2 = sA3; generalize hsB3 : keccakF1600 sB2 = sB3
      dsimp only [dec3Regs, dec3ExitStack]; keccak_open_scratches
      -- 5. B4 + DEC#4
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
        conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
        exact AtomSep.sepConj_mono_right _ (cal_b4 pl))) ?_
      rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x5230#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5230#64)).atomAddr (subAtom 348 b4Bytes).id from rfl]
      sponge_focus_offs sp [0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x610, 0x620, 0x630, 0x640, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x7e0, 0x820, 0x830, 0x840, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8f0, 0x900, 0x910, 0x930, 0x940]
      intro R_bg4 hR_bg4; ntt768_chunk_steps (latch := false) to 0xb0
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_split_stps sp; subst hR_bg4
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5230#64)).atomAddr (subAtom 348 b4Bytes).id + 0xb0#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x52e0#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x5230#64) + 0xb0#64 = _; rw [BitVec.add_assoc]; rfl]
      decaps_sponge_step_loop step_dec4_loop dec4Regs dec4EntryStack pl sp sC1 sC1 hsp
      intro rbS4
      generalize hsC2 : keccakF1600 sC1 = sC2
      dsimp only [dec4Regs, dec4ExitStack]; keccak_open_scratches
      -- 6. B5 + DEC#5
      refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (by
        conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl)]
        exact AtomSep.sepConj_mono_right _ (cal_b5 pl))) ?_
      rw [AtomSep.sepConj_assoc, show pl.atomAddr decapsulateNeonAtom.id + 0x5608#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5608#64)).atomAddr (subAtom 349 b5Bytes).id from rfl]
      sponge_focus_offs sp [0x100, 0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x640, 0x750, 0x760, 0x780, 0x810, 0x820, 0x850, 0x870, 0x880, 0x8e0]
      intro R_bg5 hR_bg5; ntt768_chunk_steps (latch := false) to 0xa0
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_split_stps sp; subst hR_bg5
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5608#64)).atomAddr (subAtom 349 b5Bytes).id + 0xa0#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x56a8#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x5608#64) + 0xa0#64 = _; rw [BitVec.add_assoc]; rfl]
      decaps_sponge_step_loop step_dec5_loop dec5Regs dec5EntryStack pl sp sC2 sC2 hsp
      intro rbS5
      generalize hsC3 : keccakF1600 sC2 = sC3
      dsimp only [dec5Regs, dec5ExitStack]
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      sponge_match_exit sp sponge6ExitStack (fun rbAct =>
        Decaps768LoadedCtx pl ∗
        regsOwn (sponge6ExitRegs rbAct pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        (ptsToUninit (sp + 0xb0#64) 8 ∗ ptsTo (sp + 0xb8#64) .full (leBytes64 (sp + 0x5d18#64)) ∗
         ptsTo (sp + 0xc0#64) .full (leBytes128 cst20Vec) ∗ ptsTo (sp + 0xd0#64) .full (leBytes128 cst10Vec) ∗
         ptsToUninit (sp + 0xe0#64) 8 ∗ ptsTo (sp + 0xe8#64) .full (leBytes64 ((sp + 0x5800#64) + 11#64)) ∗
         ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗ ptsTo (sp + 0xf8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
         ptsTo (sp + 0x1f0#64) .full (leBytes128 cst0Vec) ∗
         (ptsTo (sp + 0x200#64) .full (leBytes128 (seedDupVec rho 3)) ∗ ptsTo (sp + 0x210#64) .full (leBytes128 (seedDupVec rho 2)) ∗
          ptsTo (sp + 0x220#64) .full (leBytes128 (seedDupVec rho 1)) ∗ ptsTo (sp + 0x230#64) .full (leBytes128 (seedDupVec rho 0)))) ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ Q)
      grab_regs_own rbFinal
      have hid : sponge6ExitRegs (sponge6ExitRegs rbFinal pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3)
          pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 =
          sponge6ExitRegs rbFinal pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 := rfl
      have hfin := hcont (sponge6ExitRegs rbFinal pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3)
      dsimp only at hfin
      rw [hsA1] at hfin; rw [hsB1] at hfin; rw [hsC1] at hfin
      rw [hsA2] at hfin; rw [hsB2] at hfin; rw [hsC2] at hfin
      rw [hsA3] at hfin; rw [hsB3] at hfin; rw [hsC3] at hfin; rw [hid] at hfin
      unfold decapsSampleConstKeep rhoDupSlots at hfin
      rw [show libcrux_ml_kem_cst16_off450Atom.bytes = leBytes128 cst20Vec by decide,
          show libcrux_ml_kem_cst16_off440Atom.bytes = leBytes128 cst10Vec by decide,
          show libcrux_ml_kem_cst16_off430Atom.bytes = leBytes128 cst0Vec by decide] at hfin
      exact hfin
    all_goals first
      | exact seedDupVec_eq_dualLane rho r 2 2 _ (by decide)
      | exact zero_eq_dualLane_colState0 rho r 2 2 _ (by decide) (by decide) (by decide)
      | exact fneg0_eq_dualLane_colState0 rho r 2 2
      | (repeat rw [readReg64_20]; dsimp only []
         first | exact pad_b1_4 rho hr | exact pad_b1_5 rho hr)
  all_goals first
    | exact seedDupVec_eq_dualLane rho r 0 1 _ (by decide)
    | exact zero_eq_dualLane_colState0 rho r 0 1 _ (by decide) (by decide) (by decide)
    | exact fneg0_eq_dualLane_colState0 rho r 0 1
    | (repeat rw [readReg64_20]; dsimp only []; exact pad_b0_4 rho hr)

private theorem packHalfwordsLE_replicate_zero :
    ∀ n : Nat, packHalfwordsLE (List.replicate n 0#16) = List.replicate (2 * n) 0#8
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, packHalfwordsLE, List.map_cons, List.flatten_cons,
      List.cons_append, List.nil_append, Nat.mul_add, Nat.mul_one]
    exact congrArg (0#8 :: 0#8 :: ·) (packHalfwordsLE_replicate_zero n)

private theorem zero1632_split (sp : BitVec 64) :
    ptsTo (sp + 0x16b0#64) .full (List.replicate 1632 ((0#64).truncate 8)) =
      (ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16))) := by
  have hz544 : List.replicate 544 (0#8 : BitVec 8) = packHalfwordsLE (List.replicate 272 0#16) :=
    (packHalfwordsLE_replicate_zero 272).symm
  change ptsTo (sp + 0x16b0#64) .full (List.replicate 1632 0#8) = _
  rw [show List.replicate 1632 0#8 =
        List.replicate 544 0#8 ++ (List.replicate 544 0#8 ++ List.replicate 544 0#8) by
        rw [List.replicate_append_replicate, List.replicate_append_replicate],
      ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_replicate]; rw [hz544]
  rw [show (sp + 0x16b0#64) + BitVec.ofNat 64 544 = sp + 0x18d0#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x18d0#64) + BitVec.ofNat 64 544 = sp + 0x1af0#64 by rw [BitVec.add_assoc]; rfl]

/-- Full row-sponge theorem (`+0x42f4 -> +0x59e8`) for row `r < 3`. -/
theorem step_sample_sponge6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rbP : MachineRegs) {sp : BitVec 64} {r : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hr : r < 3) (hrho : rho.length = 32)
    (hcont : ∀ (rbEnd : MachineRegs),
      let sA1 := sAbs rho r 0; let sB1 := sAbs rho r 1; let sC1 := sAbs rho r 2
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
          decapsSampleConstKeep sp rho ∗ sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
          ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗
          ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗
        ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗
        ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post := by
  have hu_5800 : ptsToUninit (sp + 0x5800#64) 0x5e8 =
      (ptsToUninit (sp + 0x5800#64) 0x518 ∗ ptsToUninit (sp + 0x5d18#64) 0xd0) := by
    rw [show (0x5e8 : Nat) = 0x518 + 0xd0 from rfl, ptsToUninit_add (by decide),
        show (sp + 0x5800#64) + BitVec.ofNat 64 0x518 = sp + 0x5d18#64 by rw [BitVec.add_assoc]; rfl]
  have hu_4b60 : ptsToUninit (sp + 0x4b60#64) 0x18 =
      (ptsToUninit (sp + 0x4b60#64) 16 ∗ ptsToUninit (sp + 0x4b70#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
        show (sp + 0x4b60#64) + BitVec.ofNat 64 16 = sp + 0x4b70#64 by rw [BitVec.add_assoc]; rfl]
  rw [hu_5800, hu_4b60]; dsimp only [decapsOuterRegs]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_decaps_ctx (cal_shead pl))) ?_
  rw [AtomSep.sepConj_comm (Decaps768LoadedCtx pl) (CodeAtomLoaded _ _), AtomSep.sepConj_assoc,
      show pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)).atomAddr (subAtom 343 sheadBytes).id from rfl]
  ntt768_chunk_steps to 0x20
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)).atomAddr (subAtom 343 sheadBytes).id + 0x20#64 =
    pl.atomAddr decapsulateNeonAtom.id + 0x4314#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64) + 0x20#64 = _; rw [BitVec.add_assoc]; rfl]
  have hx0_16b0 : Add.add (sp + 4096#64) 1712#64 = sp + 0x16b0#64 := by
    change (sp + 4096#64) + 1712#64 = sp + 0x16b0#64; rw [BitVec.add_assoc]; rfl
  have hx1_z : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 := rfl
  have hx2_1632 : BitVec.zeroExtend 64 (BitVec.truncate 32 1632#64) = 1632#64 := rfl
  have hb_16b0 : (sp + 0x16b0#64).toNat + 1632 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x16b0#64 : BitVec 64).toNat = 5808 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hx0_16b0, hx1_z, hx2_1632]
  grab_regs_own rbPreMs
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗ regsOwn rbPreMs ∗ StackBelow rbPreMs.sp 0 ∗
      ptsToUninit rbPreMs.x0 rbPreMs.x2.toNat ∗
      (decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗
       ptsTo (sp + 0x4b60#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 0x5800#64) 0x518 ∗ ptsToUninit (sp + 0x5d18#64) 0xd0 ∗ Q))
    (by
      rw [AtomSep.stackBelow_zero]
      change _ ⊢ Decaps768LoadedCtx pl ∗ regsOwn rbPreMs ∗ AtomSep.emp ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗ _
      sep_perm)
    (step_decaps_memset_uninit (off := 0x4314) (nextOff := 0x4318) (cap := 0) hpl
      (hw := sponge_memset_hw) (hrel := rfl)
      (hsp := hsp) (hdst_bnd := hb_16b0)
      (hcont := fun rbPostMs hcs _ => ?_))
  rw [AtomSep.stackBelow_zero, AtomSep.emp_sepConj]
  dsimp +zetaDelta only [] at hcs ⊢
  change Reaches onExit _ (Decaps768LoadedCtx pl ∗ regsOwn rbPostMs ∗
    ptsTo (sp + 0x16b0#64) .full (List.replicate 1632 ((0#64).truncate 8)) ∗ _) post
  have hz4b60 : ptsTo (sp + 0x4b60#64) .full (leBytes128 0#128) =
      (ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64)) := by
    rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 by decide,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        show (sp + 0x4b60#64) + BitVec.ofNat 64 8 = sp + 0x4b68#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [zero1632_split sp, hz4b60]; unfold decapsSampleConstSlots
  refine Reaches.mono_pre ((by sep_perm) : _ ⊢
    ptsToUninit (sp + BitVec.ofNat 64 (16 * 16)) (16 * 15) ∗
      (ptsToUninit (sp + BitVec.ofNat 64 (16 * 38)) (16 * 111) ∗
       (Decaps768LoadedCtx pl ∗ regsOwn rbPostMs ∗ decapsSampleConstKeep sp rho ∗
        ptsToUninit (sp + 0x5d18#64) 0xd0 ∗
        (ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x5800#64) 0x518 ∗ Q)))) ?_
  refine materialize_rawSlots16 sp 16 15 (by decide) fun f0 => ?_
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (rawSlots16 _ _ _ _) _, AtomSep.sepConj_assoc]
  refine materialize_rawSlots16 sp 38 111 (by decide) fun f1 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_sponge_body (rho := rho)
      (Q := ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x5800#64) 0x518 ∗ Q)
      rbPostMs f0 f1 hsp hr
      ⟨hcs.sp_eq, hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq,
       hcs.x23_eq, hcs.x24_eq, hcs.x25_eq, hcs.x26_eq, hcs.x27_eq,
       hcs.x28_eq, hcs.x29_eq⟩
      fun rbEnd => ?_)
  dsimp only
  have heqA : keccakF1600 (colState0 rho r 0) = sAbs rho r 0 := (keccakAbsorb_shake128_seed34 hrho (BitVec.ofNat 8 r) 0#8).symm
  have heqB : keccakF1600 (colState0 rho r 1) = sAbs rho r 1 := (keccakAbsorb_shake128_seed34 hrho (BitVec.ofNat 8 r) 1#8).symm
  have heqC : keccakF1600 (colState0 rho r 2) = sAbs rho r 2 := (keccakAbsorb_shake128_seed34 hrho (BitVec.ofNat 8 r) 2#8).symm
  rw [heqA, heqB, heqC]
  refine Reaches.mono_pre ?_ (hcont rbEnd)
  sep_rw [← hu_5800]; sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge
