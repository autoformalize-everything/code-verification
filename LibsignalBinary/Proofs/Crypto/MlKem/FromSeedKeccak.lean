/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine

/-!
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `KP#0..7` (`FromSeedKeccak`)

Proves all 8 inlined 24-round `SHAKE-128` permutation loops `KP#0..7` for
Incremental ML-KEM-768 via `AutoKeccakEngine` (`LibsignalBinary`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches SimdRegs subPState regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane ld1r_2d_pack)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (bv64_eight_mul_succ bne_0xc0_true_of_lt)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot keccak_branch_back keccak_branch_exit step_with_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine (codeAtomLoaded_subslice_any)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine (
  step_keccak24_inlined_loop bv64_8_mul_23_add_8
)

public abbrev generateKeypairAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom

private theorem parent_len : generateKeypairAtom.bytes.length = 30864 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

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

private theorem swap_code_ro_regs (C RO R1 Rest : SepProp) :
    C ∗ RO ∗ R1 ∗ Rest ⊢ C ∗ R1 ∗ RO ∗ Rest := by
  sep_perm

private theorem step_seg_keccakRc_ld1r_pl0 {onExit : ProcessOutcome → Prop} {Rest : SepProp}
    {atom : CodeAtom} {plSub pl0 : LinkPlacement} {len off off4 : Nat}
    {rnBits rm vt : BitVec 5} {r : Nat}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    [hro : KyberSampleKeccak0.FindKeccakRc pl0 Rest]
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) =
      some (.simdLd1r true 3#2 (.gpr rnBits) false rm vt))
    (hr : r < 24)
    (hrn : rb.readReg64 (.gpr rnBits) = pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r))
    (hcont : Reaches onExit (plSub.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom plSub ∗
        regsOwn (rb.writeVReg128 vt (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 fun _ => keccakRoundConstants.getD r 0#64)) ∗
        Rest) post) :
    Reaches onExit (plSub.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom plSub ∗ regsOwn rb ∗ Rest) post := by
  let rc := keccakRoundConstants.getD r 0#64
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hpre : (CodeAtomLoaded atom plSub ∗ regsOwn rb ∗ Rest) ⊢
      (CodeAtomLoaded atom plSub ∗ regsOwn rb ∗ ptsTo (rb.readReg64 (.gpr rnBits)) .discarded (Arm64.leBytes64 rc) ∗ Rest) := by
    rw [hrn]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (hro.prf.trans (AtomSep.sepConj_mono_left Rest (KyberSampleKeccak0.keccakRc_subslice pl0 hr))))
  have hfin : AtomSep.evalMemReadFinish? (plSub.atomAddr atom.id + BitVec.ofNat 64 off)
      (.simdLd1r true 3#2 (.gpr rnBits) false rm vt) rb (Arm64.leBytes64 rc) =
      some ((plSub.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
        rb.writeVReg128 vt (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 fun _ => rc)) := by
    have hmsz : Arm64.MemWidth.ofBits 3#2 = .X64 := rfl
    dsimp only [AtomSep.evalMemReadFinish?]
    rw [hmsz]
    dsimp only [AtomSep.decodeMemSizedPure, Arm64.MemWidth.bytes]
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, ld1r_2d_pack]
    rfl
  refine AtomSep.Reaches.mono_pre hpre ?_
  refine AtomSep.step_atom_memRead_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec rfl rfl (AtomSep.length_leBytes64 rc) hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]
  refine AtomSep.Reaches.mono_pre ?_ hcont
  exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_elim_right (ptsTo (rb.readReg64 (.gpr rnBits)) .discarded (Arm64.leBytes64 rc)) Rest))

section MetaFastKeccak

open Lean Meta Elab Tactic

private meta partial def evalNatLit? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  match c with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ =>
    if c.isAppOfArity ``OfNat.ofNat 3 then evalNatLit? (c.getArg! 1)
    else if c.isAppOfArity ``Nat.succ 1 then (evalNatLit? (c.getArg! 0)).map (· + 1)
    else none

private meta def evalBv32Lit? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 then
    match evalNatLit? (c.getArg! 0), evalNatLit? (c.getArg! 1) with
    | some 32, some v => some (v % (1 <<< 32))
    | _, _ => none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && evalNatLit? (ty.getArg! 0) == some 32 then
      (evalNatLit? (c.getArg! 1)).map (· % (1 <<< 32))
    else none
  else none

private meta def mkWord32FromTreeProof (atomExpr treeConst treeOkConst : Expr)
    (nWords : Nat) (offExpr wExpr : Expr) : MetaM Expr := do
  let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let optBv32 := mkApp (mkConst ``Option [Level.zero]) bv32Ty
  let modExpr ← mkAppM ``HMod.hMod #[offExpr, mkNatLit 4]
  let hAlign ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
    (← mkEq modExpr (mkNatLit 0))
  let divExpr ← mkAppM ``HDiv.hDiv #[offExpr, mkNatLit 4]
  let lkpExpr := mkApp2 (mkConst ``AtomSep.ObjLink.CodeWordTree.lookupRaw) treeConst divExpr
  let someW := mkApp2 (mkConst ``Option.some [Level.zero]) bv32Ty wExpr
  let hLookup ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) optBv32 someW)
    (← mkEq lkpExpr someW)
  return mkAppN (mkConst ``AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw)
    #[atomExpr, treeConst, mkNatLit nWords, offExpr, wExpr, treeOkConst, hAlign, hLookup]

private meta partial def rewriteWord32WithTree (atomNm : Name) (atomExpr treeConst treeOkConst : Expr)
    (nWords : Nat) (e : Expr) : MonadCacheT ExprStructEq Expr MetaM Expr :=
  checkCache (⟨e⟩ : ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (_, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.word32OfBytesLE 2 then
          let bsArg := (lhsC.getArg! 0).cleanupAnnotations
          let offExpr := lhsC.getArg! 1
          if bsArg.isAppOfArity ``AtomSep.ObjLink.CodeAtom.bytes 1 &&
             (bsArg.getArg! 0).cleanupAnnotations.isConstOf atomNm then
            if let some offVal := evalNatLit? offExpr then
              if offVal % 4 == 0 && offVal / 4 < nWords then
                return ← mkWord32FromTreeProof atomExpr treeConst treeOkConst nWords offExpr rhs
        else if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalBv32Lit? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              let instExpr := rhsC.getArg! 1
              let wU32 := wNat.toUInt32
              let mkBv32 (v : UInt32) : Expr :=
                mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit v.toNat)
              if (wU32 &&& 0x3f000000) == 0x3d000000 then
                return mkAppN (mkConst ``AutoKyberKeccakEngine.keccak_decode_simdLdstUnsigned_eq)
                  #[wArg, instExpr, ← mkEqRefl (mkBv32 0x3d000000), ← mkEqRefl rhs]
              else if (wU32 &&& 0x9f800400) == 0x0f000400 then
                return mkAppN (mkConst ``AutoKyberKeccakEngine.keccak_decode_simdImmShift_eq)
                  #[wArg, instExpr, ← mkEqRefl (mkBv32 0x0f000400), ← mkEqRefl rhs]
              else if (wU32 &&& 0x9f200400) == 0x0e200400 then
                return mkAppN (mkConst ``AutoKyberKeccakEngine.keccak_decode_simdThreeSame_eq)
                  #[wArg, instExpr, ← mkEqRefl (mkBv32 0x0e200400), ← mkEqRefl rhs]
    match e with
    | .app f a =>
      let f' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords f
      let a' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords a
      return e.updateApp! f' a'
    | .lam _ t b _ =>
      let b' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords b
      return e.updateLambdaE! t b'
    | .letE _ t v b _ =>
      let v' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords v
      let b' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords b
      return e.updateLetE! t v' b'
    | .mdata _ b =>
      let b' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords b
      return e.updateMData! b'
    | _ => return e

private meta def mkDecodeFromTreeProof (atomExpr treeConst treeOkConst : Expr)
    (nWords off : Nat) (wBv : BitVec 32) (expectedRhs : Expr) : MetaM Expr := do
  let offExpr := mkNatLit off
  let wExpr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat)
  let hWord ← mkWord32FromTreeProof atomExpr treeConst treeOkConst nWords offExpr wExpr
  let decW := mkApp (mkConst ``Arm64.decode) wExpr
  let optInstr := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
  let hDec ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstr expectedRhs)
    (← mkEq decW expectedRhs)
  let hCongr ← mkCongrArg (mkConst ``Arm64.decode) hWord
  mkEqTrans hCongr hDec

private meta def isHwHelper (n : Name) : Bool :=
  n == ``KyberSampleKeccak0a.hwRot ||
  n == ``KyberSampleKeccak0a.hwRot1 ||
  n == ``KyberSampleKeccak0a.hwC0 ||
  n == ``KyberSampleKeccak0a.hwC1 ||
  n == ``KyberSampleKeccak0a.hwC2 ||
  n == ``KyberSampleKeccak0a.hwC3 ||
  n == ``KyberSampleKeccak0a.hwC4

private meta def extractDualRound? (e : Expr) : Option (Expr × Expr × Expr × Nat) :=
  let eC := e.cleanupAnnotations
  if eC.isAppOfArity ``dualLane 3 then
    let r0 := (eC.getArg! 0).cleanupAnnotations
    let r1 := (eC.getArg! 1).cleanupAnnotations
    if r0.isAppOfArity ``keccakF1600Round 2 && r1.isAppOfArity ``keccakF1600Round 2 then
      match evalNatLit? (eC.getArg! 2) with
      | some k => some (r0.getArg! 0, r1.getArg! 0, r0.getArg! 1, k)
      | none => none
    else none
  else none

end MetaFastKeccak

open Lean Meta Elab Tactic in
local elab "close_hw_keccak_lane" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := tgt.cleanupAnnotations.eq?
    | evalTactic (← `(tactic| close_keccak_lane_z)); return
  let (info?, flipped) :=
    match extractDualRound? rhs with
    | some info => (some info, false)
    | none =>
      match extractDualRound? lhs with
      | some info => (some info, true)
      | none => (none, false)
  if let some (s0, s1, rc, k) := info? then
    let hwNm := Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr
      `LibsignalBinary "Proofs") "Crypto") "MlKem") "KyberSampleKeccak0a") s!"hwRoundLane_{k}"
    let prf0 := mkApp3 (mkConst hwNm) s0 s1 rc
    let prfTy ← inferType prf0
    if let some (_, thmLhs, _) := prfTy.cleanupAnnotations.eq? then
      let hwSide := if flipped then rhs else lhs
      let hwSideZ ← zetaReduce hwSide
      let thmLhsE ← Meta.deltaExpand thmLhs isHwHelper
      if ← withTransparency .reducible (isDefEq hwSideZ thmLhsE) then
        let prf ← if flipped then mkEqSymm prf0 else pure prf0
        g.assign prf
        return
  evalTactic (← `(tactic| close_keccak_lane_z))

open Lean Meta Elab Tactic in
local elab "solve_keccak_round_fast"
    ppSpace subAtomId:ident ppSpace lenId:ident ppSpace norelId:ident ppSpace alignId:ident
    ppSpace hspId:ident ppSpace regsId:ident ppSpace entryStackId:ident ppSpace exitStackId:ident
    ppSpace rb0:ident ppSpace sp:ident ppSpace pl0:ident ppSpace plSubId:ident ppSpace rId:ident ppSpace hrId:ident
    ppSpace a0:ident ppSpace a1:ident ppSpace RId:ident ppSpace hcont:ident
    ppSpace ld1rOff:num ppSpace bodyEndNum:num ppSpace rnBits:num ppSpace vt:num : tactic =>
  withMainContext do
    let gRound ← getMainGoal
    let atomNm ← resolveGlobalConstNoOverload subAtomId
    let atomExpr := mkConst atomNm
    let wtInfo? ← Lean.withExporting (isExporting := false) do
      if let some (wtAtomNm, words, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomExpr then
        let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl wtAtomNm atomExpr tExpr nWords
        pure (some (mkConst defNm, mkConst okNm, words, nWords))
      else
        pure none
    let mRound ← gRound.withContext do
      mkFreshExprSyntheticOpaqueMVar (← gRound.getType) (← gRound.getTag)
    setGoals [mRound.mvarId!]
    evalTactic (← `(tactic| (
      refine Reaches.mono_pre (swap_code_ro_regs _ _ _ _) ?_
      unfold $entryStackId
      keccak_open_scratches
      unfold $regsId
      rw [← BitVec.add_zero (($plSubId).atomAddr ($subAtomId).id)]
      sym_keccak_seg $subAtomId $lenId $norelId $alignId $hspId to $ld1rOff
      refine step_seg_keccakRc_ld1r_pl0 $lenId $norelId $alignId (by decide) (by decide) rfl
        (rnBits := BitVec.ofNat 5 $rnBits) (rm := 0#5) (vt := BitVec.ofNat 5 $vt)
        ?_ $hrId (by first | rfl | exact BitVec.add_comm _ _) ?_)))
    let [gLd1rDec, gPostLd1r] ← getGoals
      | throwError "solve_keccak_round_fast: expected 2 subgoals from step_seg_keccakRc_ld1r_pl0"
    setGoals [gLd1rDec]
    let ld1rOffNat := ld1rOff.getNat
    match wtInfo? with
    | some (treeConst, treeOkConst, words, nWords) =>
      if let some (some wBv) := words[ld1rOffNat / 4]? then
        gLd1rDec.withContext do
          let tgt ← instantiateMVars (← gLd1rDec.getType)
          let some (_, _, rhs) := tgt.cleanupAnnotations.eq?
            | throwError "solve_keccak_round_fast: unexpected ld1r decode goal {tgt}"
          let prf ← mkDecodeFromTreeProof atomExpr treeConst treeOkConst nWords ld1rOffNat wBv rhs
          gLd1rDec.assign prf
      else
        evalTactic (← `(tactic| decide +kernel))
    | none =>
      evalTactic (← `(tactic| decide +kernel))
    setGoals [gPostLd1r]
    evalTactic (← `(tactic| (
      sym_keccak_seg $subAtomId $lenId $norelId $alignId $hspId to $bodyEndNum
      keccak_match_state $exitStackId (fun rbS' =>
        CodeAtomLoaded $subAtomId $plSubId ∗
          RODataAtomLoaded keccakRcAtom $pl0 ∗
          regsOwn ({ $regsId $rb0 rbS' $sp (($pl0).atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * $rId) + 8#64)
            (keccakF1600Round $a0 (keccakRoundConstants.getD $rId 0#64))
            (keccakF1600Round $a1 (keccakRoundConstants.getD $rId 0#64)) with
            pstate := subPState (BitVec.ofNat 64 (8 * $rId) + 8#64) 0xc0#64 }) ∗
          $exitStackId $sp
            (keccakF1600Round $a0 (keccakRoundConstants.getD $rId 0#64))
            (keccakF1600Round $a1 (keccakRoundConstants.getD $rId 0#64)) ∗ $RId)
      · dsimp only [$regsId:term]
        keccak_auto_close_regs
        all_goals close_hw_keccak_lane
      rotate_right 1
      · exact $hcont _
      all_goals close_hw_keccak_lane)))
    gRound.withContext do
      let prf ← instantiateMVars mRound
      let prfFast ← match wtInfo? with
        | some (treeConst, treeOkConst, _, nWords) =>
          (rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords prf).run
        | none => pure prf
      gRound.assign prfFast

local macro "keccak_inlined_loop_fast" rb0:ident rbS:ident sp:ident pl0:ident s0:ident s1:ident hsp:ident hNext:ident
    subAtomId:ident lenId:ident norelId:ident alignId:ident parentLenId:ident
    regsId:ident entryStackId:ident exitStackId:ident
    startNum:num ld1rOff:num bodyEndNum:num loopLenNum:num rnBits:num vt:num : tactic =>
  `(tactic| (
    refine step_keccak24_inlined_loop $subAtomId (start := $startNum) (bodyEnd := $bodyEndNum) (loopLen := $loopLenNum)
      (fun rbI off a0 a1 => $regsId $rb0 rbI $sp (($pl0).atomAddr keccakRcAtom.id) off a0 a1)
      (fun a0 a1 => $entryStackId $sp a0 a1)
      (fun a0 a1 => $exitStackId $sp a0 a1)
      (codeAtomLoaded_subslice_any (sub := $subAtomId) (start := $startNum) (len := $loopLenNum)
        (fast_slice_eq rfl rfl) rfl rfl (by decide) (by decide) (by decide)
        (by rw [$parentLenId:term]; omega) (by decide))
      (by rw [BitVec.add_assoc]; rfl)
      (fun plSub r hr rbI a0 a1 R' hcont => ?_)
      (fun plSub r hr rbS' a0' a1' R' hRec => ?_)
      (fun plSub rbS' a0' a1' R' hDone => ?_)
      $rbS $s0 $s1 $hNext
    · solve_keccak_round_fast $subAtomId $lenId $norelId $alignId $hsp $regsId $entryStackId $exitStackId
        $rb0 $sp $pl0 plSub r hr a0 a1 R' hcont $ld1rOff $bodyEndNum $rnBits $vt
    · unfold $regsId
      sym_branch hbr
      · rw [BitVec.add_zero]
        refine Reaches.mono_pre ?_ hRec
        exact keccak_branch_back
          (by dsimp only [$regsId:term]; rw [bv64_eight_mul_succ])
          (by try unfold $exitStackId
              try unfold $entryStackId
              keccak_exit_to_entry)
      · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
    · unfold $regsId
      sym_branch hbr
      refine Reaches.mono_pre ?_ hDone
      exact keccak_branch_exit
        (by dsimp only [$regsId:term]; rw [bv64_8_mul_23_add_8])))

/-! ### Loop `kp0` (`0x384`, len `0x30c`) -/

public section

private def kp0SubAtom : CodeAtom := subAtom 200
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x384 0x30c)
private theorem kp0SubAtom_len : kp0SubAtom.bytes.length = 0x30c := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kp0SubAtom_norel : kp0SubAtom.relocs = [] := rfl
private theorem kp0SubAtom_align : Nat.max kp0SubAtom.align 4 % 4 = 0 := rfl

@[expose] def kp0Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 18) rbS.simd.v6 (dualLane s0 s1 19)
      (dualLane s0 s1 2) (dualLane s0 s1 7) (dualLane s0 s1 8) (dualLane s0 s1 11)
      (dualLane s0 s1 15) (dualLane s0 s1 0) (dualLane s0 s1 5) (dualLane s0 s1 10)
      rbS.simd.v16 (dualLane s0 s1 23) rbS.simd.v18 rbS.simd.v19
      (dualLane s0 s1 22) (dualLane s0 s1 24) (dualLane s0 s1 12) (dualLane s0 s1 1)
      (dualLane s0 s1 21) (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 16)
      (dualLane s0 s1 6) (dualLane s0 s1 9) (dualLane s0 s1 14) (dualLane s0 s1 13) }

@[expose] def kp0EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x640#64) ∗ scratchSlot (sp + 0x650#64) ∗ scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ scratchSlot (sp + 0x680#64) ∗
  scratchSlot (sp + 0x690#64) ∗ scratchSlot (sp + 0x890#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x8c0#64)

@[expose] def kp0ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x650#64) ∗
  scratchSlot (sp + 0x660#64) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  scratchSlot (sp + 0x680#64) ∗ scratchSlot (sp + 0x690#64) ∗ scratchSlot (sp + 0x890#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x8c0#64)

set_option maxHeartbeats 400000 in
theorem step_kp0_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x690#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp0Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp0ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x384#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp0Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp0EntryStack sp s0 s1 ∗ R) post := by
  keccak_inlined_loop_fast rb0 rbS sp pl0 s0 s1 hsp hNext kp0SubAtom kp0SubAtom_len kp0SubAtom_norel kp0SubAtom_align parent_len kp0Regs kp0EntryStack kp0ExitStack 0x384 0x2a8 0x308 0x30c 9 4

/-! ### Loop `kp1` (`0x750`, len `0x320`) -/

private def kp1SubAtom : CodeAtom := subAtom 201
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x750 0x320)
private theorem kp1SubAtom_len : kp1SubAtom.bytes.length = 0x320 := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kp1SubAtom_norel : kp1SubAtom.relocs = [] := rfl
private theorem kp1SubAtom_align : Nat.max kp1SubAtom.align 4 % 4 = 0 := rfl

@[expose] def kp1Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 (dualLane s0 s1 1) rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) (dualLane s0 s1 5)
      (dualLane s0 s1 8) rbS.simd.v9 (dualLane s0 s1 22) (dualLane s0 s1 10)
      (dualLane s0 s1 16) (dualLane s0 s1 11) (dualLane s0 s1 9) (dualLane s0 s1 14)
      (dualLane s0 s1 18) (dualLane s0 s1 0) rbS.simd.v18 (dualLane s0 s1 23)
      (dualLane s0 s1 24) rbS.simd.v21 rbS.simd.v22 (dualLane s0 s1 6)
      (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 21)
      (dualLane s0 s1 2) rbS.simd.v29 (dualLane s0 s1 13) (dualLane s0 s1 15) }

@[expose] def kp1EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x580#64) ∗ scratchSlot (sp + 0x590#64) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x600#64) ∗
  scratchSlot (sp + 0x610#64) ∗ scratchSlot (sp + 0x620#64) ∗ scratchSlot (sp + 0x630#64) ∗
  scratchSlot (sp + 0x790#64) ∗ scratchSlot (sp + 0x840#64) ∗ scratchSlot (sp + 0x870#64) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x8c0#64)

@[expose] def kp1ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x580#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x590#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x600#64) ∗
  scratchSlot (sp + 0x610#64) ∗ scratchSlot (sp + 0x620#64) ∗ scratchSlot (sp + 0x630#64) ∗
  scratchSlot (sp + 0x790#64) ∗ scratchSlot (sp + 0x840#64) ∗ scratchSlot (sp + 0x870#64) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x8c0#64)

set_option maxHeartbeats 400000 in
theorem step_kp1_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0xa70#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp1Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp1ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x750#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp1Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp1EntryStack sp s0 s1 ∗ R) post := by
  keccak_inlined_loop_fast rb0 rbS sp pl0 s0 s1 hsp hNext kp1SubAtom kp1SubAtom_len kp1SubAtom_norel kp1SubAtom_align parent_len kp1Regs kp1EntryStack kp1ExitStack 0x750 0x2bc 0x31c 0x320 9 6

/-! ### Loop `kp2` (`0xb2c`, len `0x32c`) -/

private def kp2SubAtom : CodeAtom := subAtom 202
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0xb2c 0x32c)
private theorem kp2SubAtom_len : kp2SubAtom.bytes.length = 0x32c := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kp2SubAtom_norel : kp2SubAtom.relocs = [] := rfl
private theorem kp2SubAtom_align : Nat.max kp2SubAtom.align 4 % 4 = 0 := rfl

@[expose] def kp2Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 (dualLane s0 s1 1) (dualLane s0 s1 2) rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) (dualLane s0 s1 10)
      (dualLane s0 s1 13) (dualLane s0 s1 18) (dualLane s0 s1 11) (dualLane s0 s1 6)
      (dualLane s0 s1 14) (dualLane s0 s1 7) rbS.simd.v14 (dualLane s0 s1 9)
      (dualLane s0 s1 23) (dualLane s0 s1 20) (dualLane s0 s1 5) (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 24) rbS.simd.v22 (dualLane s0 s1 21)
      rbS.simd.v24 (dualLane s0 s1 16) (dualLane s0 s1 17) rbS.simd.v27
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 12) (dualLane s0 s1 15) }

@[expose] def kp2EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗ scratchSlot (sp + 0x5b0#64) ∗
  scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗ scratchSlot (sp + 0x5e0#64) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

@[expose] def kp2ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x5b0#64) ∗
  scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗ scratchSlot (sp + 0x5e0#64) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

set_option maxHeartbeats 400000 in
theorem step_kp2_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0xe58#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp2Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp2ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0xb2c#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp2Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp2EntryStack sp s0 s1 ∗ R) post := by
  keccak_inlined_loop_fast rb0 rbS sp pl0 s0 s1 hsp hNext kp2SubAtom kp2SubAtom_len kp2SubAtom_norel kp2SubAtom_align parent_len kp2Regs kp2EntryStack kp2ExitStack 0xb2c 0x2d4 0x328 0x32c 9 6

/-! ### Loop `kp3` (`0xecc`, len `0x328`) -/

private def kp3SubAtom : CodeAtom := subAtom 203
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0xecc 0x328)
private theorem kp3SubAtom_len : kp3SubAtom.bytes.length = 0x328 := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kp3SubAtom_norel : kp3SubAtom.relocs = [] := rfl
private theorem kp3SubAtom_align : Nat.max kp3SubAtom.align 4 % 4 = 0 := rfl

@[expose] def kp3Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) rbS.simd.v7
      (dualLane s0 s1 10) rbS.simd.v9 (dualLane s0 s1 8) (dualLane s0 s1 13)
      (dualLane s0 s1 15) rbS.simd.v13 (dualLane s0 s1 20) (dualLane s0 s1 14)
      (dualLane s0 s1 23) (dualLane s0 s1 4) (dualLane s0 s1 5) (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 24) (dualLane s0 s1 9) (dualLane s0 s1 21)
      rbS.simd.v24 (dualLane s0 s1 16) (dualLane s0 s1 11) (dualLane s0 s1 18)
      rbS.simd.v28 (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 6) }

@[expose] def kp3EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x6a0#64) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  scratchSlot (sp + 0x750#64) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x850#64) ∗ scratchSlot (sp + 0x880#64) ∗
  scratchSlot (sp + 0x890#64) ∗ scratchSlot (sp + 0x8c0#64)

@[expose] def kp3ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x750#64) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x850#64) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

set_option maxHeartbeats 400000 in
theorem step_kp3_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x11f4#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp3Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp3ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0xecc#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp3Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp3EntryStack sp s0 s1 ∗ R) post := by
  keccak_inlined_loop_fast rb0 rbS sp pl0 s0 s1 hsp hNext kp3SubAtom kp3SubAtom_len kp3SubAtom_norel kp3SubAtom_align parent_len kp3Regs kp3EntryStack kp3ExitStack 0xecc 0x2d4 0x324 0x328 9 6

/-! ### Loop `kp4` (`0x12a0`, len `0x330`) -/

private def kp4SubAtom : CodeAtom := subAtom 204
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x12a0 0x330)
private theorem kp4SubAtom_len : kp4SubAtom.bytes.length = 0x330 := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kp4SubAtom_norel : kp4SubAtom.relocs = [] := rfl
private theorem kp4SubAtom_align : Nat.max kp4SubAtom.align 4 % 4 = 0 := rfl

@[expose] def kp4Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 17) (dualLane s0 s1 2) rbS.simd.v6 (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 10) (dualLane s0 s1 18) rbS.simd.v11
      (dualLane s0 s1 24) (dualLane s0 s1 8) (dualLane s0 s1 4) (dualLane s0 s1 13)
      (dualLane s0 s1 6) (dualLane s0 s1 19) rbS.simd.v18 rbS.simd.v19
      (dualLane s0 s1 16) (dualLane s0 s1 11) (dualLane s0 s1 5) (dualLane s0 s1 12)
      (dualLane s0 s1 20) (dualLane s0 s1 1) rbS.simd.v26 (dualLane s0 s1 21)
      (dualLane s0 s1 9) (dualLane s0 s1 15) (dualLane s0 s1 14) (dualLane s0 s1 23) }

@[expose] def kp4EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4f0#64) ∗ scratchSlot (sp + 0x500#64) ∗ scratchSlot (sp + 0x510#64) ∗
  scratchSlot (sp + 0x520#64) ∗ scratchSlot (sp + 0x530#64) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x840#64) ∗
  scratchSlot (sp + 0x860#64) ∗ scratchSlot (sp + 0x870#64)

@[expose] def kp4ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x500#64) ∗
  scratchSlot (sp + 0x510#64) ∗ scratchSlot (sp + 0x520#64) ∗ scratchSlot (sp + 0x530#64) ∗
  scratchSlot (sp + 0x540#64) ∗ scratchSlot (sp + 0x550#64) ∗
  ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x840#64) ∗
  scratchSlot (sp + 0x860#64) ∗ scratchSlot (sp + 0x870#64)

set_option maxHeartbeats 400000 in
theorem step_kp4_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x15d0#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp4Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp4ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x12a0#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp4Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp4EntryStack sp s0 s1 ∗ R) post := by
  keccak_inlined_loop_fast rb0 rbS sp pl0 s0 s1 hsp hNext kp4SubAtom kp4SubAtom_len kp4SubAtom_norel kp4SubAtom_align parent_len kp4Regs kp4EntryStack kp4ExitStack 0x12a0 0x29c 0x32c 0x330 9 1

/-! ### Loop `kp5` (`0x1664`, len `0x328`) -/

private def kp5SubAtom : CodeAtom := subAtom 205
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x1664 0x328)
private theorem kp5SubAtom_len : kp5SubAtom.bytes.length = 0x328 := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kp5SubAtom_norel : kp5SubAtom.relocs = [] := rfl
private theorem kp5SubAtom_align : Nat.max kp5SubAtom.align 4 % 4 = 0 := rfl

@[expose] def kp5Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 17) rbS.simd.v7
      (dualLane s0 s1 22) rbS.simd.v9 (dualLane s0 s1 15) (dualLane s0 s1 8)
      (dualLane s0 s1 24) (dualLane s0 s1 9) (dualLane s0 s1 0) (dualLane s0 s1 12)
      rbS.simd.v16 (dualLane s0 s1 16) (dualLane s0 s1 18) (dualLane s0 s1 14)
      rbS.simd.v20 (dualLane s0 s1 21) (dualLane s0 s1 3) (dualLane s0 s1 11)
      (dualLane s0 s1 20) rbS.simd.v25 rbS.simd.v26 rbS.simd.v27
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 19) (dualLane s0 s1 23) }

@[expose] def kp5EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ scratchSlot (sp + 0x6d0#64) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane s0 s1 13)) ∗ scratchSlot (sp + 0x7e0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x870#64)

@[expose] def kp5ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ scratchSlot (sp + 0x6d0#64) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane s0 s1 13)) ∗ scratchSlot (sp + 0x7e0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x870#64)

set_option maxHeartbeats 400000 in
theorem step_kp5_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x198c#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp5Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp5ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x1664#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp5Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp5EntryStack sp s0 s1 ∗ R) post := by
  keccak_inlined_loop_fast rb0 rbS sp pl0 s0 s1 hsp hNext kp5SubAtom kp5SubAtom_len kp5SubAtom_norel kp5SubAtom_align parent_len kp5Regs kp5EntryStack kp5ExitStack 0x1664 0x2b0 0x324 0x328 9 16

/-! ### Loop `kp6` (`0x237c`, len `0x31c`) -/

private def kp6SubAtom : CodeAtom := subAtom 206
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x237c 0x31c)
private theorem kp6SubAtom_len : kp6SubAtom.bytes.length = 0x31c := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kp6SubAtom_norel : kp6SubAtom.relocs = [] := rfl
private theorem kp6SubAtom_align : Nat.max kp6SubAtom.align 4 % 4 = 0 := rfl

@[expose] def kp6Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 19) rbS.simd.v6 (dualLane s0 s1 21)
      (dualLane s0 s1 9) (dualLane s0 s1 12) (dualLane s0 s1 17) (dualLane s0 s1 8)
      (dualLane s0 s1 20) (dualLane s0 s1 15) (dualLane s0 s1 11) (dualLane s0 s1 1)
      (dualLane s0 s1 6) (dualLane s0 s1 23) rbS.simd.v18 (dualLane s0 s1 0)
      (dualLane s0 s1 24) rbS.simd.v21 (dualLane s0 s1 14) (dualLane s0 s1 16)
      (dualLane s0 s1 10) (dualLane s0 s1 13) rbS.simd.v26 (dualLane s0 s1 18)
      rbS.simd.v28 (dualLane s0 s1 22) (dualLane s0 s1 7) (dualLane s0 s1 5) }

@[expose] def kp6EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x7b0#64) ∗ scratchSlot (sp + 0x7c0#64) ∗ scratchSlot (sp + 0x7d0#64) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x850#64) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane s0 s1 4))

@[expose] def kp6ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x7b0#64) ∗ scratchSlot (sp + 0x7c0#64) ∗ scratchSlot (sp + 0x7d0#64) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x850#64) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane s0 s1 4))

set_option maxHeartbeats 400000 in
theorem step_kp6_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x2698#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp6Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp6ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x237c#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp6Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp6EntryStack sp s0 s1 ∗ R) post := by
  keccak_inlined_loop_fast rb0 rbS sp pl0 s0 s1 hsp hNext kp6SubAtom kp6SubAtom_len kp6SubAtom_norel kp6SubAtom_align parent_len kp6Regs kp6EntryStack kp6ExitStack 0x237c 0x2d0 0x318 0x31c 9 4

/-! ### Loop `kp7` (`0x2804`, len `0x324`) -/

private def kp7SubAtom : CodeAtom := subAtom 207
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x2804 0x324)
private theorem kp7SubAtom_len : kp7SubAtom.bytes.length = 0x324 := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kp7SubAtom_norel : kp7SubAtom.relocs = [] := rfl
private theorem kp7SubAtom_align : Nat.max kp7SubAtom.align 4 % 4 = 0 := rfl

@[expose] def kp7Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x10 := off, x11 := rbS.x11, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 19) rbS.simd.v6 (dualLane s0 s1 1)
      (dualLane s0 s1 20) (dualLane s0 s1 11) rbS.simd.v10 (dualLane s0 s1 10)
      (dualLane s0 s1 15) (dualLane s0 s1 5) (dualLane s0 s1 9) (dualLane s0 s1 8)
      (dualLane s0 s1 2) (dualLane s0 s1 22) (dualLane s0 s1 23) (dualLane s0 s1 0)
      (dualLane s0 s1 24) (dualLane s0 s1 12) (dualLane s0 s1 14) (dualLane s0 s1 18)
      (dualLane s0 s1 16) (dualLane s0 s1 17) (dualLane s0 s1 6) (dualLane s0 s1 7)
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 13) (dualLane s0 s1 21) }

@[expose] def kp7EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x770#64) ∗ scratchSlot (sp + 0x780#64) ∗ scratchSlot (sp + 0x790#64) ∗
  scratchSlot (sp + 0x7a0#64) ∗ scratchSlot (sp + 0x7e0#64) ∗ scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x870#64) ∗
  scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 3))

@[expose] def kp7ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x770#64) ∗ scratchSlot (sp + 0x780#64) ∗ scratchSlot (sp + 0x790#64) ∗
  scratchSlot (sp + 0x7a0#64) ∗ scratchSlot (sp + 0x7e0#64) ∗ scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x870#64) ∗
  scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 3))

set_option maxHeartbeats 400000 in
theorem step_kp7_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x2b28#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp7Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp7ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x2804#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp7Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp7EntryStack sp s0 s1 ∗ R) post := by
  keccak_inlined_loop_fast rb0 rbS sp pl0 s0 s1 hsp hNext kp7SubAtom kp7SubAtom_len kp7SubAtom_norel kp7SubAtom_align parent_len kp7Regs kp7EntryStack kp7ExitStack 0x2804 0x2d8 0x320 0x324 11 4

end

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak
