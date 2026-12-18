/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta

/-!
# Unified Zero-`SepTacImpl` Fast NTT / InvNTT Direct Stepper (`AutoFastNttStepper`)

Shared pre-decoded `WordTree` direct stepper with pluggable DAG folding (`foldGoalInvNtt` for
unrolled Stages 3–7 `InvNTT`, `foldGoalBinomNtt` for unrolled Layer-7 + Stages `8h` binomial
`NTT`, or raw stepping) and automatic context bubbling for `with_sub_front` / `drop_sub_front`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

open Lean Meta Elab Tactic
open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open AtomSep.SymExecImpl (
  parseAtomPc? evalClosedBitVecNat? mkCheckedDecideProof? proveCheckMemSPAligned
  proveSpMod16Zero? mkBv64OfNat applyStepLemma normGoalRegsInPlace bv64Type
  withStepperRecDepth withDeepSliceMode fmtHexOff
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl sqdmulhSatFlags
  evalPure_simdAdd8h evalPure_simdSub8h evalPure_simdMla8h evalPure_simdMul8h
  evalPure_simdSqdmulh8h evalPure_simdMov16b evalPure_simdOrr16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (
  isModImmConstOpc modImmConst128 evalPure_simdModImm_const
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  step_atom_ldpQ128_two16 step_atom_stpQ128_two16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front parseClosedNat37? foldGoalInvNtt
  FastNttAtomFacts buildFastNttAtomFacts? mkHa2Proof? pc_step4
  evalPure_simdSshr8h_1 evalPure_simdSshr8h_11 evalPure_movz32_0 evalPure_mov64_xzr
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (
  foldGoalBinomNtt evalPure_addImm64_sh0 evalPure_addImm64_sh12 evalPure_addShift64_lsl9
)

/-! ## 1. Shared Structural Helpers -/

theorem swap_raw_front {raw ctx regs rest : SepProp} :
    (raw ∗ ctx ∗ regs ∗ rest) = (ctx ∗ regs ∗ raw ∗ rest) := by
  rw [← AtomSep.sepConj_assoc raw ctx (regs ∗ rest), AtomSep.sepConj_comm raw ctx,
      AtomSep.sepConj_assoc ctx raw (regs ∗ rest),
      ← AtomSep.sepConj_assoc raw regs rest, AtomSep.sepConj_comm raw regs,
      AtomSep.sepConj_assoc regs raw rest]

theorem sub_pc_adv_gen (atom : CodeAtom) (pl : LinkPlacement) (idx : Nat) (bs : List (BitVec 8))
    (s len e : BitVec 64) (h : s + len = e) :
    (shiftPl pl (pl.atomAddr atom.id + s)).atomAddr (subAtom idx bs).id + len =
      pl.atomAddr atom.id + e := by
  change (pl.atomAddr atom.id + s) + len = _
  rw [BitVec.add_assoc, h]

theorem sub_pc_enter_gen (atom : CodeAtom) (pl : LinkPlacement) (idx : Nat) (bs : List (BitVec 8))
    (s : BitVec 64) :
    pl.atomAddr atom.id + s =
      (shiftPl pl (pl.atomAddr atom.id + s)).atomAddr (subAtom idx bs).id := rfl

theorem step_bal_ldpQ128_two16 {onExit : ProcessOutcome → Prop} {ctx M : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : Arm64.VReg} {base : Arm64.Reg}
    {imm addr1 addr2 : BitVec 64} {rb : MachineRegs} {dq : AtomSep.Dfrac} {v1 v2 : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hnorel : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rfl)
    (hsp : AtomSep.checkMemSPAligned (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hhas : Ntt768Step.HasSep2 (ptsTo addr1 dq (leBytes128 v1)) (ptsTo addr2 dq (leBytes128 v2)) M)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn ((rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) ∗ M) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ M) post := by
  rcases hhas with ⟨Rest, hM⟩; rw [hM]
  refine step_atom_ldpQ128_two16 hctx hoff_align hoff_bound halign_atom hdec hnorel hsp ha1 ha2 ?_
  rw [← hM]; exact hcont

theorem step_bal_stpQ128_two16 {onExit : ProcessOutcome → Prop} {ctx M M' : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : Arm64.VReg} {base : Arm64.Reg}
    {imm addr1 addr2 : BitVec 64} {rb : MachineRegs} {old1 old2 v1 v2 : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some (.stpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hnorel : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rfl)
    (hsp : AtomSep.checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hv1 : rb.readVReg128 vt1 = v1) (hv2 : rb.readVReg128 vt2 = v2)
    (hset : Ntt768Step.SetSep2
      (ptsTo addr1 .full (leBytes128 old1)) (ptsTo addr1 .full (leBytes128 v1))
      (ptsTo addr2 .full (leBytes128 old2)) (ptsTo addr2 .full (leBytes128 v2)) M M')
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ M') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ M) post := by
  rcases hset with ⟨Rest, hM, hM'⟩; rw [hM]
  refine step_atom_stpQ128_two16 hctx hoff_align hoff_bound halign_atom hdec hnorel hsp ha1 ha2 hv1 hv2 ?_
  rw [← hM']; exact hcont

/-! ### Projection-based `readVReg128` lemmas

Proving `rb.readVReg128 k#5 = val` by `rfl` triggers a kernel `lazy_delta_reduction` height
inversion whenever `val` mentions high-height definitions (e.g. `Encaps2InvNttPure.st1..stOut`),
causing `con-ron` to unfold `val` down to `BitVec` before unfolding `readVReg128`. Applying these
projection lemmas reduces `rb.simd.vk` via `Expr.proj` before any delta reduction. -/

theorem readVReg128_eq_0 (rb : MachineRegs) : rb.readVReg128 0#5 = rb.simd.v0 := rfl
theorem readVReg128_eq_1 (rb : MachineRegs) : rb.readVReg128 1#5 = rb.simd.v1 := rfl
theorem readVReg128_eq_2 (rb : MachineRegs) : rb.readVReg128 2#5 = rb.simd.v2 := rfl
theorem readVReg128_eq_3 (rb : MachineRegs) : rb.readVReg128 3#5 = rb.simd.v3 := rfl
theorem readVReg128_eq_4 (rb : MachineRegs) : rb.readVReg128 4#5 = rb.simd.v4 := rfl
theorem readVReg128_eq_5 (rb : MachineRegs) : rb.readVReg128 5#5 = rb.simd.v5 := rfl
theorem readVReg128_eq_6 (rb : MachineRegs) : rb.readVReg128 6#5 = rb.simd.v6 := rfl
theorem readVReg128_eq_7 (rb : MachineRegs) : rb.readVReg128 7#5 = rb.simd.v7 := rfl
theorem readVReg128_eq_8 (rb : MachineRegs) : rb.readVReg128 8#5 = rb.simd.v8 := rfl
theorem readVReg128_eq_9 (rb : MachineRegs) : rb.readVReg128 9#5 = rb.simd.v9 := rfl
theorem readVReg128_eq_10 (rb : MachineRegs) : rb.readVReg128 10#5 = rb.simd.v10 := rfl
theorem readVReg128_eq_11 (rb : MachineRegs) : rb.readVReg128 11#5 = rb.simd.v11 := rfl
theorem readVReg128_eq_12 (rb : MachineRegs) : rb.readVReg128 12#5 = rb.simd.v12 := rfl
theorem readVReg128_eq_13 (rb : MachineRegs) : rb.readVReg128 13#5 = rb.simd.v13 := rfl
theorem readVReg128_eq_14 (rb : MachineRegs) : rb.readVReg128 14#5 = rb.simd.v14 := rfl
theorem readVReg128_eq_15 (rb : MachineRegs) : rb.readVReg128 15#5 = rb.simd.v15 := rfl
theorem readVReg128_eq_16 (rb : MachineRegs) : rb.readVReg128 16#5 = rb.simd.v16 := rfl
theorem readVReg128_eq_17 (rb : MachineRegs) : rb.readVReg128 17#5 = rb.simd.v17 := rfl
theorem readVReg128_eq_18 (rb : MachineRegs) : rb.readVReg128 18#5 = rb.simd.v18 := rfl
theorem readVReg128_eq_19 (rb : MachineRegs) : rb.readVReg128 19#5 = rb.simd.v19 := rfl
theorem readVReg128_eq_20 (rb : MachineRegs) : rb.readVReg128 20#5 = rb.simd.v20 := rfl
theorem readVReg128_eq_21 (rb : MachineRegs) : rb.readVReg128 21#5 = rb.simd.v21 := rfl
theorem readVReg128_eq_22 (rb : MachineRegs) : rb.readVReg128 22#5 = rb.simd.v22 := rfl
theorem readVReg128_eq_23 (rb : MachineRegs) : rb.readVReg128 23#5 = rb.simd.v23 := rfl
theorem readVReg128_eq_24 (rb : MachineRegs) : rb.readVReg128 24#5 = rb.simd.v24 := rfl
theorem readVReg128_eq_25 (rb : MachineRegs) : rb.readVReg128 25#5 = rb.simd.v25 := rfl
theorem readVReg128_eq_26 (rb : MachineRegs) : rb.readVReg128 26#5 = rb.simd.v26 := rfl
theorem readVReg128_eq_27 (rb : MachineRegs) : rb.readVReg128 27#5 = rb.simd.v27 := rfl
theorem readVReg128_eq_28 (rb : MachineRegs) : rb.readVReg128 28#5 = rb.simd.v28 := rfl
theorem readVReg128_eq_29 (rb : MachineRegs) : rb.readVReg128 29#5 = rb.simd.v29 := rfl
theorem readVReg128_eq_30 (rb : MachineRegs) : rb.readVReg128 30#5 = rb.simd.v30 := rfl
theorem readVReg128_eq_31 (rb : MachineRegs) : rb.readVReg128 31#5 = rb.simd.v31 := rfl

theorem evalPure_simdAdd8h_val (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs)
    (vn vm : BitVec 128) (hn : rb.readVReg128 rn = vn) (hm : rb.readVReg128 rm = vm) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdAdd8h vn vm)) := by
  rw [evalPure_simdAdd8h, hn, hm]

theorem evalPure_simdSub8h_val (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs)
    (vn vm : BitVec 128) (hn : rb.readVReg128 rn = vn) (hm : rb.readVReg128 rm = vm) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSub8h vn vm)) := by
  rw [evalPure_simdSub8h, hn, hm]

theorem evalPure_simdMla8h_val (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs)
    (vd vn vm : BitVec 128) (hd : rb.readVReg128 rd = vd) (hn : rb.readVReg128 rn = vn)
    (hm : rb.readVReg128 rm = vm) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 18#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdMla8h vd vn vm)) := by
  rw [evalPure_simdMla8h, hd, hn, hm]

theorem evalPure_simdMul8h_val (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs)
    (vn vm : BitVec 128) (hn : rb.readVReg128 rn = vn) (hm : rb.readVReg128 rm = vm) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 19#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdMul8h vn vm)) := by
  rw [evalPure_simdMul8h, hn, hm]

theorem evalPure_simdSqdmulh8h_val (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs)
    (vn vm : BitVec 128) (hn : rb.readVReg128 rn = vn) (hm : rb.readVReg128 rm = vm) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 22#5 rn rd) rb =
      some (pc + 4#64, (rb.writeVReg128 rd (simdSqdmulh8h vn vm)).orFpsr (sqdmulhSatFlags 1#2 vn vm)) := by
  rw [evalPure_simdSqdmulh8h, hn, hm]

theorem evalPure_simdMov16b_val (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs)
    (vn : BitVec 128) (hn : rb.readVReg128 rn = vn) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 2#2 rn 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd vn) := by
  rw [evalPure_simdMov16b, hn]

theorem evalPure_simdOrr16b_val (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs)
    (vn vm : BitVec 128) (hn : rb.readVReg128 rn = vn) (hm : rb.readVReg128 rm = vm) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 2#2 rm 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (vn ||| vm)) := by
  rw [evalPure_simdOrr16b, hn, hm]

theorem evalPure_simdSshr8h_1_val (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs)
    (vn : BitVec 128) (hn : rb.readVReg128 rn = vn) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 3#4 7#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h vn 1)) := by
  rw [evalPure_simdSshr8h_1, hn]

theorem evalPure_simdSshr8h_11_val (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs)
    (vn : BitVec 128) (hn : rb.readVReg128 rn = vn) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 2#4 5#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h vn 11)) := by
  rw [evalPure_simdSshr8h_11, hn]

private meta def readVReg128EqNames : Array Name := #[
  ``readVReg128_eq_0, ``readVReg128_eq_1, ``readVReg128_eq_2, ``readVReg128_eq_3,
  ``readVReg128_eq_4, ``readVReg128_eq_5, ``readVReg128_eq_6, ``readVReg128_eq_7,
  ``readVReg128_eq_8, ``readVReg128_eq_9, ``readVReg128_eq_10, ``readVReg128_eq_11,
  ``readVReg128_eq_12, ``readVReg128_eq_13, ``readVReg128_eq_14, ``readVReg128_eq_15,
  ``readVReg128_eq_16, ``readVReg128_eq_17, ``readVReg128_eq_18, ``readVReg128_eq_19,
  ``readVReg128_eq_20, ``readVReg128_eq_21, ``readVReg128_eq_22, ``readVReg128_eq_23,
  ``readVReg128_eq_24, ``readVReg128_eq_25, ``readVReg128_eq_26, ``readVReg128_eq_27,
  ``readVReg128_eq_28, ``readVReg128_eq_29, ``readVReg128_eq_30, ``readVReg128_eq_31
]

private meta def mkReadVReg128Eq (rbExpr : Expr) (idx : Nat) : Expr :=
  mkApp (mkConst readVReg128EqNames[idx]!) rbExpr

/-! ## 2. Zero-`SepTacImpl` Direct Stepper -/

private meta def bv128Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)

private meta def parseSlotBaseOff? (e : Expr) : Option (Expr × Nat) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``HAdd.hAdd 6 then
    let (b, rhs) := ((ec.getArg! 4).cleanupAnnotations, (ec.getArg! 5).cleanupAnnotations)
    let off? :=
      if rhs.isAppOfArity ``BitVec.ofNat 2 && parseClosedNat37? (rhs.getArg! 0) == some 64 then
        parseClosedNat37? (rhs.getArg! 1)
      else if rhs.isAppOfArity ``OfNat.ofNat 3 then parseClosedNat37? (rhs.getArg! 1) else none
    off?.map ((b, ·))
  else none

private meta def slotMatchesBaseOff (pAddr baseVal : Expr) (immNat : Nat) : Bool :=
  match parseSlotBaseOff? pAddr with
  | some (pb, po) => pb == baseVal && po == immNat
  | none => immNat == 0 && pAddr.cleanupAnnotations == baseVal

private meta def fastSpAligned (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool)
        (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint (mkApp2 (mkConst ``AtomSep.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

private meta def regToExpr : Arm64.Reg → Expr
  | .gpr r => mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit r.toNat))
  | .sp => mkConst ``Arm64.Reg.sp
  | .xzr => mkConst ``Arm64.Reg.xzr

private meta def gprIdx? : Arm64.Reg → Option Nat
  | .gpr r => if r.toNat < 31 then some r.toNat else none
  | .sp => some 31
  | .xzr => none

private meta def mkClosedDecide (dCache : IO.Ref (ExprMap Expr)) (prop : Expr) : MetaM Expr := do
  if let some h := (← dCache.get)[prop]? then return h
  let some h ← mkCheckedDecideProof? prop | throwError "fast_ntt: decide failed on {prop}"
  dCache.modify (·.insert prop h); return h

private meta partial def pullOneRight (xs : Array Expr) (origChain : Expr) (idx : Nat) :
    Expr × Expr × Array Expr :=
  if idx == 0 || xs.size <= 1 then
    (origChain, mkApp (mkConst ``AtomSep.Entails.refl) origChain, xs)
  else if idx == 1 && xs.size == 2 then
    let (a, b) := (xs[0]!, xs[1]!)
    (mkApp2 (mkConst ``AtomSep.sepConj) b a,
     mkApp2 (mkConst ``Encaps1SampleBase.sep_swap_pair) a b, #[b, a])
  else if idx == 1 then
    let (a, b, rXs) := (xs[0]!, xs[1]!, xs.extract 2 xs.size)
    let r := Encaps1SampleMeta.mkSepChainI rXs
    (mkApp2 (mkConst ``AtomSep.sepConj) b (mkApp2 (mkConst ``AtomSep.sepConj) a r),
     mkApp3 (mkConst ``Encaps1SampleBase.sep_swap_head) a b r, #[b, a] ++ rXs)
  else
    let head := xs[0]!; let tail := xs.extract 1 xs.size
    let tailChain := origChain.cleanupAnnotations.getArg! 1
    let (pulledTail, hTail, newTail) := pullOneRight tail tailChain (idx - 1)
    let b := pulledTail.getArg! 0; let remTail := pulledTail.getArg! 1
    let mid := mkApp2 (mkConst ``AtomSep.sepConj) head pulledTail
    let out := mkApp2 (mkConst ``AtomSep.sepConj) b (mkApp2 (mkConst ``AtomSep.sepConj) head remTail)
    let h1 := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[head, tailChain, pulledTail, hTail]
    let h2 := mkApp3 (mkConst ``Encaps1SampleBase.sep_swap_head) head b remTail
    (out, mkAppN (mkConst ``AtomSep.Entails.trans) #[origChain, mid, out, h1, h2],
     #[b, head] ++ newTail.extract 1 newTail.size)

private meta def fastFinishRb (contGoal : MVarId) (baseExpr : Expr) (curOff : Nat)
    (rbNorm : Expr) : MetaM MVarId :=
  contGoal.withContext do
    let gTy := (← instantiateMVars (← contGoal.getType)).cleanupAnnotations
    let (onExit, pcRaw, preR, post) := (gTy.getArg! 0, gTy.getArg! 1, (gTy.getArg! 2).cleanupAnnotations, gTy.getArg! 3)
    let (ctx, rest1) := (preR.getArg! 0, (preR.getArg! 1).cleanupAnnotations)
    let (rbRaw, rTail) := ((rest1.getArg! 0).cleanupAnnotations.getArg! 0, rest1.getArg! 1)
    let (curE, nextE) := (mkBv64OfNat curOff, mkBv64OfNat (curOff + 4))
    let pcNorm ← mkAppM ``HAdd.hAdd #[baseExpr, nextE]
    let hPc ← mkExpectedTypeHint (mkAppN (mkConst ``pc_step4)
      #[baseExpr, curE, nextE, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type nextE]) (← mkEq pcRaw pcNorm)
    let hRb ← match ← Ntt768Step.mkFastWriteRbEq? rbRaw rbNorm with
      | some h => Pure.pure h
      | none =>
        mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.MachineRegs) rbNorm)
          (← mkEq rbRaw rbNorm)
    let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctx
      (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.regsOwn) rbNorm) rTail)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcNorm newPre post)
    contGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc_regs_ctx)
      #[onExit, pcRaw, pcNorm, ctx, rTail, rbRaw, rbNorm, post, hPc, hRb, mNext])
    return mNext.mvarId!

private theorem bv64_add_zero_right (a : BitVec 64) : a + 0#64 = a := BitVec.add_zero a

private meta def mkReadAddrEq (rbExpr baseReg immE pAddr : Expr) (immNat : Nat) : MetaM Expr := do
  let lhs ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg, immE]
  if immNat == 0 && !(pAddr.cleanupAnnotations.isAppOfArity ``HAdd.hAdd 6) then
    mkExpectedTypeHint (mkApp (mkConst ``bv64_add_zero_right) pAddr) (← mkEq lhs pAddr)
  else
    mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr) (← mkEq lhs pAddr)

private meta def mkHa2ProofFlex? (a1 a2 : Expr) : MetaM (Option Expr) := do
  if let some h ← mkHa2Proof? a1 a2 then return some h
  let a2c := a2.cleanupAnnotations
  if a2c.isAppOfArity ``HAdd.hAdd 6 then
    let b2 := a2c.getArg! 4; let d2 := a2c.getArg! 5
    if b2.cleanupAnnotations == a1.cleanupAnnotations then
      if let some v2 ← evalClosedBitVecNat? 64 d2 then
        if v2.toNat == 16 then
          return some (← mkExpectedTypeHint
            (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type a2)
            (← mkEq (← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]) a2))
  return none

meta def stepDirectFast (dCache : IO.Ref (ExprMap Expr)) (mvarId : MVarId)
    (c : FastNttAtomFacts) : MetaM MVarId :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do throwError "fast_ntt: expected Reaches"
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let pC := P.cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do throwError "fast_ntt: expected sepConj head"
    let ctx0 := pC.getArg! 0; let p1 := (pC.getArg! 1).cleanupAnnotations
    unless p1.isAppOfArity ``AtomSep.sepConj 2 do throwError "fast_ntt: expected regsOwn second"
    let regsAtom := p1.getArg! 0; let restChain := p1.getArg! 1
    let (ctxC, regsC) := (ctx0.cleanupAnnotations, regsAtom.cleanupAnnotations)
    unless ctxC.isAppOfArity ``CodeAtomLoaded 2 && regsC.isAppOfArity ``AtomSep.regsOwn 1 do
      throwError "fast_ntt: expected `CodeAtomLoaded ∗ regsOwn ∗ R`"
    let (atomExpr, plExpr, rbExpr) := (ctxC.getArg! 0, ctxC.getArg! 1, regsC.getArg! 0)
    let rbC := rbExpr.cleanupAnnotations
    unless rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 do throwError "fast_ntt: non-mk MachineRegs"
    let f34 := rbC.getAppArgs.extract 0 34
    let srC := (rbC.getArg! 34).cleanupAnnotations
    unless srC.isAppOfArity ``AtomSep.SimdRegs.mk 32 do throwError "fast_ntt: non-mk SimdRegs"
    let svArgs := srC.getAppArgs
    let some (_, _, curOff, hPcEq?) ← parseAtomPc? pcOrig | throwError "fast_ntt: bad PC"
    let kWord := curOff / 4
    unless c.base.atomExpr == atomExpr && curOff + 4 ≤ c.base.atomLen && kWord < c.decoded.size do
      throwError "fast_ntt: offset out of WordTree bounds"
    let some (inst, instExpr, hDecLitOrig) := c.decoded[kWord]!
      | throwError "fast_ntt: undecoded instruction at {fmtHexOff curOff}"
    let wLit := c.wordLits[kWord]!
    let wU32 := (parseClosedNat37? (wLit.cleanupAnnotations.getArg! 1)).getD 0 |>.toUInt32
    let hDecLit ← match ← Ntt768Step.mkFastDecodeProof wU32 wLit instExpr with
      | some h => Pure.pure h
      | none => Pure.pure hDecLitOrig
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let hCode0 := mkApp (mkConst ``AtomSep.Entails.refl) ctx0
    let hLeLit ← mkClosedDecide dCache (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.base.atomLen])
    let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.base.hAtomLenSymm, hLeLit]
    let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
      (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
    let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
      (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
    let hLookup ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
      (← mkEq (mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.lookup) c.treeE (mkNatLit kWord)) wLit)
    let hDec := mkAppN (mkConst ``Ntt768SimdMoves.decode_of_checkWordTree)
      #[c.base.bytesExpr, c.treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, c.hChk, hMul4, hBnd, hLookup, hDecLit]
    let baseArgs : Array (Name × Expr) := #[(`hctx, hCode0), (`hoff_align, hOffAlign),
      (`hoff_bound, hBnd), (`halign_atom, c.base.hAlignAtom), (`hdec, hDec)]
    let mkBv := fun (w n : Nat) => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
    let mkRb := fun (f : Array Expr) (s : Array Expr) =>
      mkAppN (mkConst ``AtomSep.MachineRegs.mk) (f.push (mkAppN (mkConst ``AtomSep.SimdRegs.mk) s))
    let prepPcOnly : MetaM MVarId := do
      if let some hPc := hPcEq? then
        let mPc ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit targetPc P post)
        mvarId.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc) #[onExit, pcOrig, targetPc, P, post, hPc, mPc])
        return mPc.mvarId!
      return mvarId
    let mut pureHit? : Option (Expr × Expr) := none
    match inst with
    | .simdThreeSame true false 1#2 rm 16#5 rn rd =>
      let (vn, vm) := (svArgs[rn.toNat]!, svArgs[rm.toNat]!)
      pureHit? := some (mkAppN (mkConst ``evalPure_simdAdd8h_val)
          #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vn, vm,
            mkReadVReg128Eq rbExpr rn.toNat, mkReadVReg128Eq rbExpr rm.toNat],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdAdd8h) vn vm)))
    | .simdThreeSame true true 1#2 rm 16#5 rn rd =>
      let (vn, vm) := (svArgs[rn.toNat]!, svArgs[rm.toNat]!)
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSub8h_val)
          #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vn, vm,
            mkReadVReg128Eq rbExpr rn.toNat, mkReadVReg128Eq rbExpr rm.toNat],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSub8h) vn vm)))
    | .simdThreeSame true false 1#2 rm 18#5 rn rd =>
      let (vd, vn, vm) := (svArgs[rd.toNat]!, svArgs[rn.toNat]!, svArgs[rm.toNat]!)
      pureHit? := some (mkAppN (mkConst ``evalPure_simdMla8h_val)
          #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vd, vn, vm,
            mkReadVReg128Eq rbExpr rd.toNat, mkReadVReg128Eq rbExpr rn.toNat, mkReadVReg128Eq rbExpr rm.toNat],
        mkRb f34 (svArgs.set! rd.toNat (mkApp3 (mkConst ``simdMla8h) vd vn vm)))
    | .simdThreeSame true false 1#2 rm 19#5 rn rd =>
      let (vn, vm) := (svArgs[rn.toNat]!, svArgs[rm.toNat]!)
      pureHit? := some (mkAppN (mkConst ``evalPure_simdMul8h_val)
          #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vn, vm,
            mkReadVReg128Eq rbExpr rn.toNat, mkReadVReg128Eq rbExpr rm.toNat],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdMul8h) vn vm)))
    | .simdThreeSame true false 1#2 rm 22#5 rn rd =>
      let (vn, vm) := (svArgs[rn.toNat]!, svArgs[rm.toNat]!)
      let newFpsr ← mkAppM ``HOr.hOr #[f34[33]!, mkApp3 (mkConst ``sqdmulhSatFlags) (mkBv 2 1) vn vm]
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSqdmulh8h_val)
          #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vn, vm,
            mkReadVReg128Eq rbExpr rn.toNat, mkReadVReg128Eq rbExpr rm.toNat],
        mkRb (f34.set! 33 newFpsr) (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSqdmulh8h) vn vm)))
    | .simdThreeSame true false 2#2 rm 3#5 rn rd =>
      if rm == rn then
        let vn := svArgs[rn.toNat]!
        pureHit? := some (mkAppN (mkConst ``evalPure_simdMov16b_val)
            #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vn, mkReadVReg128Eq rbExpr rn.toNat],
          mkRb f34 (svArgs.set! rd.toNat vn))
      else
        let (vn, vm) := (svArgs[rn.toNat]!, svArgs[rm.toNat]!)
        pureHit? := some (mkAppN (mkConst ``evalPure_simdOrr16b_val)
            #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vn, vm,
              mkReadVReg128Eq rbExpr rn.toNat, mkReadVReg128Eq rbExpr rm.toNat],
          mkRb f34 (svArgs.set! rd.toNat (← mkAppM ``HOr.hOr #[vn, vm])))
    | .simdImmShift true false 3#4 7#3 0#5 rn rd =>
      let vn := svArgs[rn.toNat]!
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSshr8h_1_val)
          #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vn, mkReadVReg128Eq rbExpr rn.toNat],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSshr8h) vn (mkNatLit 1))))
    | .simdImmShift true false 2#4 5#3 0#5 rn rd =>
      let vn := svArgs[rn.toNat]!
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSshr8h_11_val)
          #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, vn, mkReadVReg128Eq rbExpr rn.toNat],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSshr8h) vn (mkNatLit 11))))
    | .simdImmShift true op 0#4 immb opc rn rd =>
      if isModImmConstOpc op opc then
        let cLit := mkApp (mkConst ``dup8x16) (mkBv 16 ((modImmConst128 op immb opc rn).toNat % 65536))
        let opE := if op then mkConst ``Bool.true else mkConst ``Bool.false
        let hOpc ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          (← mkEq (mkApp2 (mkConst ``isModImmConstOpc) opE (mkBv 5 opc.toNat)) (mkConst ``Bool.true))
        let hC ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty cLit)
          (← mkEq (mkApp4 (mkConst ``modImmConst128) opE (mkBv 3 immb.toNat) (mkBv 5 opc.toNat) (mkBv 5 rn.toNat)) cLit)
        pureHit? := some (mkAppN (mkConst ``evalPure_simdModImm_const)
          #[targetPc, opE, mkBv 3 immb.toNat, mkBv 5 opc.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, cLit, hOpc, hC],
          mkRb f34 (svArgs.set! rd.toNat cLit))
    | .simdInsDup true false 2#5 1#4 rn rd =>
      if rn.toNat < 31 then
        let laneE ← match ← evalClosedBitVecNat? 64 f34[rn.toNat]! with
          | some xBv => Pure.pure (mkBv 16 (xBv.toNat % 65536))
          | none => Pure.pure (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) f34[rn.toNat]!)
        pureHit? := some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup8h) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
          mkRb f34 (svArgs.set! rd.toNat (mkApp (mkConst ``dup8x16) laneE)))
    | .moveWide .W32 .MOVZ rd imm16 0 =>
      if let some dstIdx := gprIdx? rd then if rd != .sp then
        pureHit? := some (mkAppN (mkConst ``evalPure_movz32_0) #[targetPc, regToExpr rd, mkBv 16 imm16.toNat, rbExpr],
          mkRb (f34.set! dstIdx (mkBv64OfNat imm16.toNat)) svArgs)
    | .logicalShift .W64 .ORR rd .xzr rm .LSL 0 =>
      if let some dstIdx := gprIdx? rd then if rd != .sp then
        if let some srcVal := (if rm == .xzr then some (mkBv64OfNat 0) else (gprIdx? rm).map (f34[·]!)) then
          pureHit? := some (mkAppN (mkConst ``evalPure_mov64_xzr) #[targetPc, regToExpr rd, regToExpr rm, rbExpr],
            mkRb (f34.set! dstIdx srcVal) svArgs)
    | .addSubImm .W64 .ADD rd rn imm12 sh =>
      if let (some dstIdx, some srcIdx) := (gprIdx? rd, gprIdx? rn) then if rd != .sp then
        let immVal := if sh then imm12.toNat <<< 12 else imm12.toNat
        let imm64E := mkBv64OfNat immVal
        let rdE := regToExpr rd; let rnE := regToExpr rn
        let hrd ← mkClosedDecide dCache (← mkAppM ``Ne #[rdE, mkConst ``Arm64.Reg.sp])
        let zextE := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 12) (mkNatLit 64) (mkBv 12 imm12.toNat)
        let lhsE ← if sh then mkAppM ``HShiftLeft.hShiftLeft #[zextE, mkNatLit 12] else Pure.pure zextE
        let himmEq ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type imm64E) (← mkEq lhsE imm64E)
        let lem := if sh then ``evalPure_addImm64_sh12 else ``evalPure_addImm64_sh0
        let sumE ← mkAppM ``HAdd.hAdd #[f34[srcIdx]!, imm64E]
        pureHit? := some (mkAppN (mkConst lem) #[targetPc, rdE, rnE, mkBv 12 imm12.toNat, imm64E, rbExpr, hrd, himmEq],
          mkRb (f34.set! dstIdx sumE) svArgs)
    | .addSubShift .W64 .ADD rd rn rm .LSL 9 =>
      if let (some dstIdx, some nIdx, some mIdx) := (gprIdx? rd, gprIdx? rn, gprIdx? rm) then
        if rd != .sp && rn != .sp && rm != .sp then
          let (rdE, rnE, rmE) := (regToExpr rd, regToExpr rn, regToExpr rm)
          let hrd ← mkClosedDecide dCache (← mkAppM ``Ne #[rdE, mkConst ``Arm64.Reg.sp])
          let hrn ← mkClosedDecide dCache (← mkAppM ``Ne #[rnE, mkConst ``Arm64.Reg.sp])
          let hrm ← mkClosedDecide dCache (← mkAppM ``Ne #[rmE, mkConst ``Arm64.Reg.sp])
          let shM ← mkAppM ``HShiftLeft.hShiftLeft #[f34[mIdx]!, mkNatLit 9]
          let sumE ← mkAppM ``HAdd.hAdd #[f34[nIdx]!, shM]
          pureHit? := some (mkAppN (mkConst ``evalPure_addShift64_lsl9) #[targetPc, rdE, rnE, rmE, rbExpr, hrd, hrn, hrm],
            mkRb (f34.set! dstIdx sumE) svArgs)
    | _ => Pure.pure ()
    if let some (hEval, rbN) := pureHit? then
      let arrGoal ← prepPcOnly
      let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
      return (← fastFinishRb contGoal baseExpr curOff rbN)
    -- Balanced-tree O(log N) memory steppers (zero `pullOneRight` / `Entails.trans` linear walks!)
    match inst with
    | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) | .stpSimd .Q128 vt1 vt2 (.Offset base imm) =>
      let isStp := match inst with | .stpSimd .. => true | _ => false
      let some bIdx := gprIdx? base | throwError "fast_ntt: bad base reg"
      let (baseReg, immE, immNat) := (regToExpr base, mkBv64OfNat imm.toNat, imm.toNat)
      let baseVal := f34[bIdx]!.cleanupAnnotations
      let hSp ← fastSpAligned instExpr baseReg rbExpr
      let matchOff (targetOff : Nat) (a : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``AtomSep.ptsTo 3 then
          let (pAddr, pDq, pBs) := (ac.getArg! 0, ac.getArg! 1, (ac.getArg! 2).cleanupAnnotations)
          if pBs.isAppOfArity ``Arm64.leBytes128 1 &&
             (!isStp || pDq.cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full) &&
             slotMatchesBaseOff pAddr baseVal targetOff then
            return some (pAddr, pDq, pBs.getArg! 0)
        return none
      if !isStp then
        let .both (pAddr1, dq1, old1) (pAddr2, dq2, old2) _ _ hHas2 ←
            Ntt768Step.findHasSep2InTree restChain (matchOff immNat) (matchOff (immNat + 16))
          | throwError "fast_ntt: missing two16 slots at {baseVal} + {immNat}"
        if dq1 != dq2 then throwError "fast_ntt: mismatched dfrac on two16 slot pair"
        let hA1 ← mkReadAddrEq rbExpr baseReg immE pAddr1 immNat
        let some hA2 ← mkHa2ProofFlex? pAddr1 pAddr2
          | throwError "fast_ntt: bad pair addr {pAddr1} vs {pAddr2}"
        let arrGoal ← prepPcOnly
        let contGoal ← applyStepLemma arrGoal ``step_bal_ldpQ128_two16
          (baseArgs ++ #[(`hsp, hSp), (`ha1, hA1), (`ha2, hA2), (`hhas, hHas2)])
        return (← fastFinishRb contGoal baseExpr curOff (mkRb f34 ((svArgs.set! vt1.toNat old1).set! vt2.toNat old2)))
      else
        let (vtVal1, vtVal2) := (svArgs[vt1.toNat]!, svArgs[vt2.toNat]!)
        let (nBs1, nBs2) := (mkApp (mkConst ``Arm64.leBytes128) vtVal1, mkApp (mkConst ``Arm64.leBytes128) vtVal2)
        let predSet (targetOff : Nat) (nBs : Expr) (a : Expr) : MetaM (Option ((Expr × Expr) × Expr)) := do
          if let some (pAddr, pDq, oldV) ← matchOff targetOff a then
            return some ((pAddr, oldV), mkApp3 (mkConst ``AtomSep.ptsTo) pAddr pDq nBs)
          return none
        let .both (pAddr1, _) (pAddr2, _) _ _ _ _ _ hSet2 ←
            Ntt768Step.findSetSep2InTree restChain (predSet immNat nBs1) (predSet (immNat + 16) nBs2)
          | throwError "fast_ntt: missing two16 stp slots at {baseVal} + {immNat}"
        let hA1 ← mkReadAddrEq rbExpr baseReg immE pAddr1 immNat
        let some hA2 ← mkHa2ProofFlex? pAddr1 pAddr2
          | throwError "fast_ntt: bad pair addr {pAddr1} vs {pAddr2}"
        let hV1 := mkReadVReg128Eq rbExpr vt1.toNat
        let hV2 := mkReadVReg128Eq rbExpr vt2.toNat
        let arrGoal ← prepPcOnly
        let contGoal ← applyStepLemma arrGoal ``step_bal_stpQ128_two16
          (baseArgs ++ #[(`v1, vtVal1), (`v2, vtVal2), (`hsp, hSp), (`ha1, hA1), (`ha2, hA2), (`hv1, hV1), (`hv2, hV2), (`hset, hSet2)])
        return (← fastFinishRb contGoal baseExpr curOff rbExpr)
    | .ldrSimd .Q128 vt (.Offset base imm) | .strSimd .Q128 vt (.Offset base imm) =>
      let isStr := match inst with | .strSimd .. => true | _ => false
      let some bIdx := gprIdx? base | throwError "fast_ntt: bad base reg"
      let (baseReg, immE, immNat) := (regToExpr base, mkBv64OfNat imm.toNat, imm.toNat)
      let baseVal := f34[bIdx]!.cleanupAnnotations
      let hSp ← fastSpAligned instExpr baseReg rbExpr
      let matchSlot (a : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``AtomSep.ptsTo 3 then
          let (pAddr, pDq, pBs) := (ac.getArg! 0, ac.getArg! 1, (ac.getArg! 2).cleanupAnnotations)
          if pBs.isAppOfArity ``Arm64.leBytes128 1 &&
             (!isStr || pDq.cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full) &&
             slotMatchesBaseOff pAddr baseVal immNat then
            return some (pAddr, pDq, pBs.getArg! 0)
        return none
      if !isStr then
        let some ((pAddr, _, oldVal), _, hHas) ← Ntt768Step.findHasSepInTree restChain matchSlot
          | throwError "fast_ntt: missing q128 slot at {baseVal} + {immNat}"
        let hAddr ← mkReadAddrEq rbExpr baseReg immE pAddr immNat
        let arrGoal ← prepPcOnly
        let hAd := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, pAddr, rbExpr, hAddr]
        let hFin := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, rbExpr, oldVal]
        let contGoal ← applyStepLemma arrGoal ``Ntt768Step.step_bal_atom_memRead_noReloc
          (baseArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``AtomSep.length_leBytes128) oldVal), (`hfin, hFin), (`hhas, hHas)])
        return (← fastFinishRb contGoal baseExpr curOff (mkRb f34 (svArgs.set! vt.toNat oldVal)))
      else
        let vtVal := svArgs[vt.toNat]!
        let nBs := mkApp (mkConst ``Arm64.leBytes128) vtVal
        let predSet (a : Expr) : MetaM (Option ((Expr × Expr) × Expr)) := do
          if let some (pAddr, pDq, oldVal) ← matchSlot a then
            return some ((pAddr, oldVal), mkApp3 (mkConst ``AtomSep.ptsTo) pAddr pDq nBs)
          return none
        let some ((pAddr, oldVal), _, _, _, hSet) ← Ntt768Step.findSetSepInTree restChain predSet
          | throwError "fast_ntt: missing q128 str slot at {baseVal} + {immNat}"
        let hAddr ← mkReadAddrEq rbExpr baseReg immE pAddr immNat
        let hVal := mkReadVReg128Eq rbExpr vt.toNat
        let arrGoal ← prepPcOnly
        let hEval := mkAppN (mkConst ``Ntt768SimdMoves.evalMemWrite_strQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, pAddr, rbExpr, vtVal, hAddr, hVal]
        let contGoal ← applyStepLemma arrGoal ``Ntt768Step.step_bal_atom_memWrite_noReloc
          (baseArgs ++ #[(`hsp, hSp), (`heval, hEval), (`hlen, mkApp2 (mkConst ``Ntt768SimdMoves.leBytes128_len_eq) oldVal vtVal), (`hset, hSet)])
        return (← fastFinishRb contGoal baseExpr curOff rbExpr)
    | _ => throwError "fast_ntt: unsupported instruction {instExpr} at {fmtHexOff curOff}"

private meta def latchFpsr (mvarId0 : MVarId) : MetaM MVarId := do
  let fpsrCand? ← mvarId0.withContext do
    let gTy := (← instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let P := gTy.getArg! 2
    let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return none
    let (f34, _) := AtomSep.SymExecImpl.extractMachineRegsFields rbExpr
    let fp := f34[33]!
    if !fp.hasMVar && !fp.cleanupAnnotations.isFVar then return some fp
    return none
  let some fpVal := fpsrCand? | return mvarId0
  let (gIntro, fid) ← mvarId0.withContext do
    let freshNm ← AtomSep.InvFrameImpl.freshUserName `fpsr_c
    let gDef ← mvarId0.define freshNm (mkApp (mkConst ``BitVec) (mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  gIntro.withContext do
    let gTy := (← instantiateMVars (← gIntro.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return gIntro
    let (f34Init, sv32Init) := AtomSep.SymExecImpl.extractMachineRegsFields oldRb
    let rbNew := AtomSep.SymExecImpl.mkMachineRegsMk (f34Init.set! 33 (mkFVar fid))
      (AtomSep.SymExecImpl.mkSimdRegsMk sv32Init)
    let (PNew, _) := (AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    gIntro.replaceTargetDefEq (mkApp4 (mkConst ``AtomSep.Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

private meta def atStopOff (goal : MVarId) (stopOff : Nat) : MetaM Bool :=
  goal.withContext do
    let gTy := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def runFastChunkCut (dCache : IO.Ref (ExprMap Expr)) (mvarId0 : MVarId)
    (stopOff? : Option Nat) (maxSteps : Nat) (c : FastNttAtomFacts)
    (foldFn? : Option (IO.Ref (ExprMap Expr) → MVarId → MetaM MVarId)) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  if let some stopOff := stopOff? then
    if (← atStopOff mvarId0 stopOff) then return (mvarId0, 0, true, none)
  mvarId0.withContext do
    let goalTy := (← instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let (mPcNext, mPNext) := (← mkFreshExprMVar bv64Type, ← mkFreshExprMVar (mkConst ``AtomSep.SepProp))
    let midPost := Expr.lam `pc' bv64Type (mkApp2 (mkConst ``AtomSep.sepConj)
      (mkApp (mkConst ``AtomSep.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext)) mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
    let savedBefore ← saveState; let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!; let mut stepsDone := 0; let mut reachedStop := false; let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← atStopOff subGoal stopOff) then reachedStop := true; break
      let savedStep ← saveState
      try
        subGoal ← stepDirectFast dCache subGoal c
        stepsDone := stepsDone + 1
        if stepsDone % 8 == 0 then
          if let some foldFn := foldFn? then subGoal ← foldFn dCache subGoal
      catch err => restoreState savedStep; lastErr? := some err; break
    if stepsDone == 0 then restoreState savedBefore; return (mvarId0, 0, false, lastErr?)
    if let some foldFn := foldFn? then subGoal ← foldFn dCache subGoal
    if let some stopOff := stopOff? then
      if (← atStopOff subGoal stopOff) then reachedStop := true
    let (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do throwError "fast_ntt: chunk unify failed"
      subGoal.assign (mkApp3 (mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let (chunkPrf, chunkTy) := (← instantiateMVars mChunk, ← instantiateMVars rawChunkTy)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    mvarId0.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchFpsr mNext.mvarId!, stepsDone, reachedStop, lastErr?)

private meta def isCtxAtom (a : Expr) : Bool :=
  let ac := a.cleanupAnnotations
  let fn := ac.getAppFn
  fn.isConstOf ``CodeAtomLoaded ||
  match fn.constName? with
  | some nm => nm.toString.endsWith "LoadedCtx"
  | none => false

meta def fastNttChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 48) (maxChunks : Nat := 64)
    (stopOff? : Option Nat := none)
    (foldFn? : Option (IO.Ref (ExprMap Expr) → MVarId → MetaM MVarId) := none) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let dCache ← IO.mkRef ({} : ExprMap Expr)
    let some c ← buildFastNttAtomFacts? dCache curGoal
      | throwError "fast_ntt_steps: failed to build FastNttAtomFacts"
    let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
    curGoal := packedGoal
    let mut chunksDone := 0; let mut totalSteps := 0; let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← atStopOff curGoal stopOff) then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runFastChunkCut dCache curGoal stopOff? chunkSize c foldFn?
      curGoal ← match foldFn? with
        | some foldFn => foldFn dCache nextGoal
        | none => Pure.pure nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then
          if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk; chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < chunkSize then break
    curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
    if let some stopOff := stopOff? then
      unless (← atStopOff curGoal stopOff) do
        curGoal.withContext do
          let endPc := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations.getArg! 1
          let atMsg ← match ← parseAtomPc? endPc with
            | some (_, _, curOff, _) => Pure.pure m!"offset {fmtHexOff curOff}"
            | none => Pure.pure m!"PC `{endPc}`"
          match lastErr? with
          | some err => throwError "fast_ntt_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none => throwError "fast_ntt_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    curGoal ← curGoal.withContext do
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let (onExit, pcE, pE, post) := (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3)
      let pC := pE.cleanupAnnotations
      if pC.isAppOfArity ``AtomSep.sepConj 2 && (pC.getArg! 1).cleanupAnnotations.isAppOfArity ``AtomSep.sepConj 2 then
        let (subE, regsE, restE) := (pC.getArg! 0, (pC.getArg! 1).cleanupAnnotations.getArg! 0, (pC.getArg! 1).cleanupAnnotations.getArg! 1)
        let rAtoms := Encaps1SampleMeta.collectAtomsI restE
        if let some ctxIdx := rAtoms.findIdx? isCtxAtom then
          if ctxIdx > 0 && restE.cleanupAnnotations == Encaps1SampleMeta.mkSepChainI rAtoms then
            let (outR, hR, _) := pullOneRight rAtoms restE ctxIdx
            let pMid := mkApp2 (mkConst ``AtomSep.sepConj) regsE outR
            let hRegs := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[regsE, restE, outR, hR]
            let hPerm := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[subE, mkApp2 (mkConst ``AtomSep.sepConj) regsE restE, pMid, hRegs]
            let tgtP := mkApp2 (mkConst ``AtomSep.sepConj) subE pMid
            let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcE tgtP post)
            curGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pcE, pE, tgtP, post, hPerm, mNext])
            return mNext.mvarId!
      return curGoal
    return curGoal

elab "fast_invntt_steps" "to" off:num : tactic => withMainContext do
  replaceMainGoal [← fastNttChunkStepsCore (← getMainGoal) 48 64 (some off.getNat)
    (some fun _ g => foldGoalInvNtt g)]

elab "fast_binom_steps" "to" off:num : tactic => withMainContext do
  replaceMainGoal [← fastNttChunkStepsCore (← getMainGoal) 48 32 (some off.getNat)
    (some fun dCache g => foldGoalBinomNtt dCache g)]

elab "fast_raw_steps" "to" off:num : tactic => withMainContext do
  replaceMainGoal [← fastNttChunkStepsCore (← getMainGoal) 48 32 (some off.getNat) none]

end LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
