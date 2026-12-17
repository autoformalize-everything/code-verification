/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.V2
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs

/-!
# Pure Computational Reflection V2 Engine for 24-Round NEON `Keccak-f[1600]` Loops (`KeccakNeonPermute`)

Provides a self-contained, `0-sorry`, `0-maxHeartbeats`, kernel-verified computational reflection
checker `checkKeccakLoop` and 24-round loop theorem `wpBlock_keccak24_of_check` over ProofLib V2
`LowIR` (`VDec.V2.wpBlock`) covering all 5 standalone dual-lane NEON `Keccak-f[1600]` loops across
`keccak2<72, 0x06>`, `keccak2<136, 0x06>`, and `keccak2<136, 0x1f>` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsToUninit subPState)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VDec.V2 (CallCfg)
open VDec.IR (BlockId AllocaId PureOp Op BasicBlock IRFn Val envGet envGetList evalPureOp evalCond)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakRhoOffset laneGet keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdAdd2d simdShl2d simdUsra2d ext_lane64
  lane64_xor lane64_and lane64_not lane64_simdAdd2d lane64_simdShl2d lane64_simdUsra2d
  zipSimdLanes_add_2d mapSimdLanes_shl_2d
  shl_add_ushr_eq_rotateLeft add_self_add_ushr63_eq_rotateLeft1
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux (
  zipSimdLanes_true_64 lane64_lo_mask lane64_hi_mask uint64_ushr_eq
  zeroExtend128_add_mask64 or_lo_hi_eq_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane lane64_dualLane
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  keccakRoundFrom keccakRoundFrom_zero keccakRoundFrom_24 keccakRoundFrom_step
  roData_keccakRc_ptsTo bv64_eight_mul_succ bne_0xc0_true_of_lt bne_0xc0_false_23
)

/-! ## 1. V2 AdvSIMD Evaluator Bridges (`ADD.2D`, `SHL.2D`, `USRA.2D`, `LD1R.2D`) -/

private theorem evalSimdThreeSameVal_add2d (vn vm vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true false 3#2 16#5 vn vm vd = simdAdd2d vn vm := by
  unfold VDec.IR.evalSimdThreeSameVal
  simp

private theorem evalSimdImmShiftVal_shl2d (immh : BitVec 4) (immb : BitVec 3)
    (vn vd : BitVec 128) (hge : 64 ≤ (immh ++ immb).toNat) :
    VDec.IR.evalSimdImmShiftVal true false immh immb 10#5 vn vd =
      simdShl2d vn ((immh ++ immb).toNat - 64) := by
  unfold VDec.IR.evalSimdImmShiftVal
  have hge' : (immh ++ immb).toNat ≥ 64 := hge
  simp only [hge', ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false, Bool.true_and,
    beq_self_eq_true]
  exact mapSimdLanes_shl_2d vn ((immh ++ immb).toNat - 64)

private theorem evalSimdImmShiftVal_usra2d (immh : BitVec 4) (immb : BitVec 3)
    (vn vd : BitVec 128) (hge : 64 ≤ (immh ++ immb).toNat) :
    VDec.IR.evalSimdImmShiftVal true true immh immb 2#5 vn vd =
      simdUsra2d vd vn (128 - (immh ++ immb).toNat) := by
  have hsh_le : 128 - (immh ++ immb).toNat ≤ 64 := by have := (immh ++ immb).isLt; omega
  have h1 : VDec.IR.evalSimdImmShiftVal true true immh immb 2#5 vn vd =
      Arm64.zipSimdLanes true 64 vn vd (fun lane acc =>
        acc + Arm64.intToSimdLane 64
          (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) (128 - (immh ++ immb).toNat) false)) := by
    unfold VDec.IR.evalSimdImmShiftVal
    have hge' : (immh ++ immb).toNat ≥ 64 := hge
    simp only [hge', ↓reduceIte, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.or_true,
      show (2#5 == 10#5) = false by decide, show (2#5 == 20#5) = false by decide,
      show (2#5 == 0#5) = false by decide, show (2#5 == 8#5) = false by decide,
      show (2#5 == 2#5) = true by decide]; rfl
  rw [h1, zipSimdLanes_true_64, lane64_lo_mask vn, lane64_lo_mask vd,
    lane64_hi_mask vn, lane64_hi_mask vd, uint64_ushr_eq _ hsh_le, uint64_ushr_eq _ hsh_le,
    zeroExtend128_add_mask64, zeroExtend128_add_mask64, or_lo_hi_eq_pack2x64]
  apply ext_lane64 <;> simp [simdUsra2d]

private theorem replicateSimdElem_2d (w : BitVec 64) :
    Arm64.replicateSimdElem true .X64 w = pack2x64 (fun _ => w) := by
  apply ext_lane64
  · rw [lane64_pack2x64]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    dsimp only [Arm64.replicateSimdElem, lane64]
    rw [BitVec.getLsbD_extractLsb']; simp only [↓reduceIte, BitVec.getLsbD_append, hk]; simp [hk]
  · rw [lane64_pack2x64]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    dsimp only [Arm64.replicateSimdElem, lane64]
    rw [BitVec.getLsbD_extractLsb']; simp only [↓reduceIte, BitVec.getLsbD_append, hk]
    simp [hk, show ¬ (64 + k < 64) by omega]

/-! ## 2. Canonical Dual-Lane `KExpr` AST, AC-XOR Normalization, & FIPS 202 Spec -/

/-- Canonical AST for 128-bit dual-lane values inside a `Keccak-f[1600]` round. -/
inductive KExpr where
  | var (k : Nat)
  | rc
  | scratch (id : Nat)
  | xor (a b : KExpr)
  | bic (a b : KExpr)
  | or (a b : KExpr)
  | add2d (a b : KExpr)
  | shl2d (sh : Nat) (a : KExpr)
  | usra2d (sh : Nat) (vd vn : KExpr)
  | rot2d (k : Nat) (a : KExpr)

/-- Structural boolean equality on `KExpr` (explicitly `@[expose]`d for fast kernel reduction). -/
@[expose] def KExpr.beq : KExpr → KExpr → Bool
  | .var k1, .var k2 | .scratch k1, .scratch k2 => k1 == k2
  | .rc, .rc => true
  | .xor a1 b1, .xor a2 b2 | .bic a1 b1, .bic a2 b2
  | .or a1 b1, .or a2 b2 | .add2d a1 b1, .add2d a2 b2 => a1.beq a2 && b1.beq b2
  | .shl2d s1 a1, .shl2d s2 a2 | .rot2d s1 a1, .rot2d s2 a2 => s1 == s2 && a1.beq a2
  | .usra2d s1 d1 n1, .usra2d s2 d2 n2 => s1 == s2 && d1.beq d2 && n1.beq n2
  | _, _ => false

@[expose] def KExpr.tag : KExpr → Nat
  | .var _ => 0 | .rc => 1 | .scratch _ => 2 | .xor _ _ => 3 | .bic _ _ => 4
  | .or _ _ => 5 | .add2d _ _ => 6 | .shl2d _ _ => 7 | .usra2d _ _ _ => 8 | .rot2d _ _ => 9

/-- Structural ordering on `KExpr` for AC-XOR canonicalization (explicitly `@[expose]`d). -/
@[expose] def KExpr.cmp : KExpr → KExpr → Ordering
  | .var k1, .var k2 | .scratch k1, .scratch k2 => compare k1 k2
  | .rc, .rc => .eq
  | .xor a1 b1, .xor a2 b2 | .bic a1 b1, .bic a2 b2
  | .or a1 b1, .or a2 b2 | .add2d a1 b1, .add2d a2 b2 =>
    match a1.cmp a2 with | .eq => b1.cmp b2 | o => o
  | .shl2d s1 a1, .shl2d s2 a2 | .rot2d s1 a1, .rot2d s2 a2 =>
    match compare s1 s2 with | .eq => a1.cmp a2 | o => o
  | .usra2d s1 d1 n1, .usra2d s2 d2 n2 =>
    match compare s1 s2 with | .eq => (match d1.cmp d2 with | .eq => n1.cmp n2 | o => o) | o => o
  | e1, e2 => compare e1.tag e2.tag

instance : BEq KExpr := ⟨KExpr.beq⟩

private theorem KExpr.eq_of_beq {a b : KExpr} (h : a.beq b = true) : a = b := by
  induction a generalizing b with
  | var _ | rc | scratch _ => cases b <;> simp [KExpr.beq] at h ⊢; try exact h
  | xor _ _ iha ihb | bic _ _ iha ihb | or _ _ iha ihb | add2d _ _ iha ihb =>
    cases b <;> simp [KExpr.beq] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | shl2d _ _ iha | rot2d _ _ iha =>
    cases b <;> simp [KExpr.beq] at h ⊢; exact ⟨h.1, iha h.2⟩
  | usra2d _ _ _ ihd ihn =>
    cases b <;> simp [KExpr.beq] at h ⊢; exact ⟨h.1.1, ihd h.1.2, ihn h.2⟩

instance : LawfulBEq KExpr where
  eq_of_beq := KExpr.eq_of_beq
  rfl {a} := by change a.beq a = true; induction a <;> simp [KExpr.beq, *]

/-- Evaluate a `KExpr` on dual-lane state `lanes`, scratch bank `scr`, and round constant `rcVal`. -/
@[expose] def KExpr.eval (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) : KExpr → BitVec 128
  | .var k => lanes k
  | .rc => pack2x64 (fun _ => rcVal)
  | .scratch id => scr id
  | .xor a b => a.eval lanes scr rcVal ^^^ b.eval lanes scr rcVal
  | .bic a b => a.eval lanes scr rcVal &&& ~~~(b.eval lanes scr rcVal)
  | .or a b => a.eval lanes scr rcVal ||| b.eval lanes scr rcVal
  | .add2d a b => simdAdd2d (a.eval lanes scr rcVal) (b.eval lanes scr rcVal)
  | .shl2d sh a => simdShl2d (a.eval lanes scr rcVal) sh
  | .usra2d sh vd vn => simdUsra2d (vd.eval lanes scr rcVal) (vn.eval lanes scr rcVal) sh
  | .rot2d k a => pack2x64 fun i => (lane64 (a.eval lanes scr rcVal) i).rotateLeft k

@[expose] def flattenXor : KExpr → List KExpr
  | .xor a b => flattenXor a ++ flattenXor b
  | e => [e]

@[expose] def insertSorted (x : KExpr) : List KExpr → List KExpr
  | [] => [x]
  | y :: ys => match x.cmp y with | .gt => y :: insertSorted x ys | _ => x :: y :: ys

@[expose] def sortKExprs : List KExpr → List KExpr
  | [] => []
  | x :: xs => insertSorted x (sortKExprs xs)

@[expose] def rebuildXor : List KExpr → KExpr
  | [] => .var 0
  | [x] => x
  | x :: y :: rest => .xor x (rebuildXor (y :: rest))

@[expose] def mkXor (a b : KExpr) : KExpr := rebuildXor (sortKExprs (flattenXor a ++ flattenXor b))
@[expose] def mkOr (a b : KExpr) : KExpr := if a.beq b then a else .or a b
@[expose] def mkRot (k : Nat) (a : KExpr) : KExpr := if k == 0 then a else .rot2d k a

@[expose] def mkUsra (sh : Nat) (vd vn : KExpr) : KExpr :=
  match vd with
  | .add2d x y => if sh == 63 && x.beq vn && y.beq vn then .rot2d 1 vn else .usra2d sh vd vn
  | .shl2d k x =>
    if x.beq vn && Nat.blt 0 k && Nat.blt k 64 && k + sh == 64 then .rot2d k vn else .usra2d sh vd vn
  | _ => .usra2d sh vd vn

private def xorFold (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) : List KExpr → BitVec 128
  | [] => 0#128
  | x :: xs => x.eval lanes scr rcVal ^^^ xorFold lanes scr rcVal xs

private theorem xorFold_append (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (xs ys : List KExpr) :
    xorFold lanes scr rcVal (xs ++ ys) = xorFold lanes scr rcVal xs ^^^ xorFold lanes scr rcVal ys := by
  induction xs with | nil => simp [xorFold] | cons _ _ ih => simp [xorFold, ih, BitVec.xor_assoc]

private theorem xorFold_flattenXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (e : KExpr) :
    xorFold lanes scr rcVal (flattenXor e) = e.eval lanes scr rcVal := by
  induction e with
  | xor _ _ iha ihb => simp [flattenXor, xorFold_append, iha, ihb, KExpr.eval]
  | _ => simp [flattenXor, xorFold]

private theorem xorFold_insertSorted (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (x : KExpr) (xs : List KExpr) :
    xorFold lanes scr rcVal (insertSorted x xs) = x.eval lanes scr rcVal ^^^ xorFold lanes scr rcVal xs := by
  induction xs with
  | nil => simp [insertSorted, xorFold]
  | cons y ys ih =>
    unfold insertSorted; cases x.cmp y <;> simp only [xorFold, ih]
    rw [← BitVec.xor_assoc, BitVec.xor_comm (y.eval lanes scr rcVal), BitVec.xor_assoc]

private theorem xorFold_sortKExprs (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (xs : List KExpr) :
    xorFold lanes scr rcVal (sortKExprs xs) = xorFold lanes scr rcVal xs := by
  induction xs with | nil => rfl | cons _ _ ih => simp [sortKExprs, xorFold_insertSorted, xorFold, ih]

private theorem flattenXor_ne_nil (e : KExpr) : flattenXor e ≠ [] := by
  induction e with
  | xor _ _ iha _ => simp [flattenXor, iha]
  | _ => simp [flattenXor]

private theorem sortKExprs_ne_nil {xs : List KExpr} (h : xs ≠ []) : sortKExprs xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    unfold sortKExprs; cases sortKExprs xs with
    | nil => simp [insertSorted]
    | cons y ys => unfold insertSorted; cases x.cmp y <;> simp

private theorem eval_rebuildXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) :
    ∀ {xs : List KExpr}, xs ≠ [] → (rebuildXor xs).eval lanes scr rcVal = xorFold lanes scr rcVal xs
  | [], h => absurd rfl h
  | [_], _ => by simp [rebuildXor, xorFold]
  | _ :: y :: rest, _ => by
    simp only [rebuildXor, KExpr.eval, xorFold, eval_rebuildXor lanes scr rcVal (by simp : y :: rest ≠ [])]

private theorem eval_mkXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (a b : KExpr) :
    (mkXor a b).eval lanes scr rcVal = a.eval lanes scr rcVal ^^^ b.eval lanes scr rcVal := by
  rw [mkXor, eval_rebuildXor _ _ _ (sortKExprs_ne_nil (by simp [flattenXor_ne_nil a])),
    xorFold_sortKExprs, xorFold_append, xorFold_flattenXor, xorFold_flattenXor]

private theorem eval_mkOr (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (a b : KExpr) :
    (mkOr a b).eval lanes scr rcVal = a.eval lanes scr rcVal ||| b.eval lanes scr rcVal := by
  unfold mkOr; split
  · next h => rw [KExpr.eq_of_beq h]; exact BitVec.or_self.symm
  · rfl

private theorem eval_mkRot (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (k : Nat) (a : KExpr) :
    (mkRot k a).eval lanes scr rcVal = pack2x64 fun i => (lane64 (a.eval lanes scr rcVal) i).rotateLeft k := by
  unfold mkRot; split
  · next h =>
    rw [eq_of_beq h]
    apply ext_lane64 <;> (simp only [lane64_pack2x64]; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj])
  · rfl

private theorem eval_mkUsra (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (sh : Nat) (vd vn : KExpr) :
    (mkUsra sh vd vn).eval lanes scr rcVal = simdUsra2d (vd.eval lanes scr rcVal) (vn.eval lanes scr rcVal) sh := by
  cases vd with
  | add2d x y =>
    dsimp only [mkUsra]; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨⟨rfl, hx⟩, hy⟩
      rw [KExpr.eq_of_beq hx, KExpr.eq_of_beq hy]
      apply ext_lane64 <;> simp [KExpr.eval, lane64_simdUsra2d, lane64_simdAdd2d]
    · rfl
  | shl2d k x =>
    dsimp only [mkUsra]; split
    · rename_i hc; simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨hx, hk0⟩, hk64⟩, hsum⟩
      rw [KExpr.eq_of_beq hx, show sh = 64 - k by omega]
      apply ext_lane64 <;>
        simp [KExpr.eval, lane64_simdUsra2d, lane64_simdShl2d, shl_add_ushr_eq_rotateLeft _ hk0 hk64]
    · rfl
  | _ => rfl

/-- Column parity AST `C[x]`. -/
@[expose] def keccakCExpr (x : Nat) : KExpr :=
  mkXor (mkXor (mkXor (mkXor (.var x) (.var (x + 5))) (.var (x + 10))) (.var (x + 15)))
    (.var (x + 20))

/-- Theta diffusion AST `D[x]`. -/
@[expose] def keccakDExpr (x : Nat) : KExpr :=
  mkXor (keccakCExpr ((x + 4) % 5)) (mkRot 1 (keccakCExpr ((x + 1) % 5)))

/-- Post-theta lane AST `A_theta[idx]`. -/
@[expose] def keccakAThetaExpr (idx : Nat) : KExpr :=
  mkXor (.var idx) (keccakDExpr (idx % 5))

/-- Post-rho-pi lane AST `B[idx]`. -/
@[expose] def keccakBRhoPiExpr (idx : Nat) : KExpr :=
  let x' := idx % 5
  let y' := idx / 5
  let x := (x' + 3 * y') % 5
  let y := x'
  mkRot (keccakRhoOffset (5 * y + x)) (keccakAThetaExpr (5 * y + x))

/-- Canonical AST for one `Keccak-f[1600]` round on lane `idx ∈ 0..24`. -/
@[expose] def keccakSpecRound (idx : Nat) : KExpr :=
  let x := idx % 5
  let y := idx / 5
  let chi := mkXor (keccakBRhoPiExpr (5 * y + x))
    (.bic (keccakBRhoPiExpr (5 * y + (x + 2) % 5)) (keccakBRhoPiExpr (5 * y + (x + 1) % 5)))
  if idx == 0 then mkXor chi .rc else chi

private theorem lane64_dualLane_sel (s0 s1 : KeccakState) (k : Nat) (i : Fin 2) :
    lane64 (dualLane s0 s1 k) i = (if i.val = 0 then s0 else s1).getD k 0#64 := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> try omega
  · simp [lane64_dualLane]
  · simp [lane64_dualLane]

private theorem lane64_eval_keccakSpecRound (s0 s1 : KeccakState) (scr : Nat → BitVec 128)
    (rcVal : BitVec 64) (i : Fin 2) {idx : Nat} (hidx : idx < 25) :
    lane64 ((keccakSpecRound idx).eval (dualLane s0 s1) scr rcVal) i =
      lane64 (dualLane (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) idx) i := by
  let st : KeccakState := if i.val = 0 then s0 else s1
  let colC (x : Nat) : BitVec 64 :=
    laneGet st x 0 ^^^ laneGet st x 1 ^^^ laneGet st x 2 ^^^ laneGet st x 3 ^^^ laneGet st x 4
  let colD (x : Nat) : BitVec 64 := colC ((x + 4) % 5) ^^^ (colC ((x + 1) % 5)).rotateLeft 1
  have hst_c : ∀ x, lane64 ((keccakCExpr x).eval (dualLane s0 s1) scr rcVal) i = colC x := fun x => by
    simp only [keccakCExpr, eval_mkXor, lane64_xor, KExpr.eval, lane64_dualLane_sel, laneGet, st, colC,
      Nat.mul_zero, Nat.add_comm]; rfl
  have hst_d : ∀ x, lane64 ((keccakDExpr x).eval (dualLane s0 s1) scr rcVal) i = colD x := fun x => by
    simp only [keccakDExpr, eval_mkXor, eval_mkRot, lane64_xor, lane64_pack2x64, hst_c, colD]
  have hst_b : ∀ u v, u < 5 → v < 5 →
      lane64 ((keccakBRhoPiExpr (5 * v + u)).eval (dualLane s0 s1) scr rcVal) i =
      let x := (u + 3 * v) % 5
      (laneGet st x u ^^^ colD x).rotateLeft (keccakRhoOffset (5 * u + x)) := fun u v hu hv => by
    unfold keccakBRhoPiExpr keccakAThetaExpr
    rw [show (5 * v + u) % 5 = u by omega, show (5 * v + u) / 5 = v by omega, eval_mkRot,
      lane64_pack2x64, eval_mkXor, lane64_xor, KExpr.eval, lane64_dualLane_sel, hst_d,
      show (5 * u + (u + 3 * v) % 5) % 5 = (u + 3 * v) % 5 by omega]; rfl
  rw [lane64_dualLane_sel,
    show (if i.val = 0 then keccakF1600Round s0 rcVal else keccakF1600Round s1 rcVal) =
      keccakF1600Round st rcVal by dsimp only [st]; split <;> rfl]
  have hget : ∀ {n} (f : Fin n → BitVec 64) {j} (hj : j < n),
      (Array.ofFn f).getD j 0#64 = f ⟨j, hj⟩ := fun f j hj => by simp [Array.getD, hj]
  unfold keccakF1600Round; dsimp only; rw [hget _ hidx]
  have h_bRhs : ∀ u v, u < 5 → v < 5 →
      laneGet (Array.ofFn (n := 25) fun ⟨j, _⟩ =>
        let x := (j % 5 + 3 * (j / 5)) % 5; let y := j % 5
        (laneGet (Array.ofFn (n := 25) fun ⟨k, _⟩ =>
          laneGet st (k % 5) (k / 5) ^^^
          (Array.ofFn (n := 5) fun ⟨cx, _⟩ =>
            (Array.ofFn (n := 5) fun ⟨cc, _⟩ => colC cc).getD ((cx + 4) % 5) 0#64 ^^^
            ((Array.ofFn (n := 5) fun ⟨cc, _⟩ => colC cc).getD ((cx + 1) % 5) 0#64).rotateLeft 1).getD
            (k % 5) 0#64) x y).rotateLeft (keccakRhoOffset (5 * y + x))) u v =
      lane64 ((keccakBRhoPiExpr (5 * v + u)).eval (dualLane s0 s1) scr rcVal) i := fun u v hu hv => by
    rw [hst_b u v hu hv]; dsimp only [laneGet]
    have hx : (u + 3 * v) % 5 < 5 := Nat.mod_lt _ (by decide)
    rw [hget _ (show 5 * v + u < 25 by omega), show (5 * v + u) % 5 = u by omega,
      show (5 * v + u) / 5 = v by omega, hget _ (show 5 * u + (u + 3 * v) % 5 < 25 by omega),
      show (5 * u + (u + 3 * v) % 5) % 5 = (u + 3 * v) % 5 by omega,
      show (5 * u + (u + 3 * v) % 5) / 5 = u by omega,
      hget _ hx, hget _ (Nat.mod_lt _ (by decide)), hget _ (Nat.mod_lt _ (by decide))]
  have hxm : idx % 5 < 5 := Nat.mod_lt _ (by decide); have hyd : idx / 5 < 5 := by omega
  rw [h_bRhs (idx % 5) (idx / 5) hxm hyd,
    h_bRhs ((idx % 5 + 1) % 5) (idx / 5) (Nat.mod_lt _ (by decide)) hyd,
    h_bRhs ((idx % 5 + 2) % 5) (idx / 5) (Nat.mod_lt _ (by decide)) hyd]
  unfold keccakSpecRound; dsimp only
  split <;> simp only [eval_mkXor, lane64_xor, KExpr.eval, lane64_and, lane64_not, lane64_pack2x64, BitVec.and_comm]

theorem eval_keccakSpecRound (s0 s1 : KeccakState) (scr : Nat → BitVec 128)
    (rcVal : BitVec 64) {idx : Nat} (hidx : idx < 25) :
    (keccakSpecRound idx).eval (dualLane s0 s1) scr rcVal =
      dualLane (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) idx := by
  apply ext_lane64
  · exact lane64_eval_keccakSpecRound s0 s1 scr rcVal ⟨0, by decide⟩ hidx
  · exact lane64_eval_keccakSpecRound s0 s1 scr rcVal ⟨1, by decide⟩ hidx

/-! ## 3. Abstract Symbolic Value & Stack-Slot Simulation over `LowIR` Ops -/

inductive KVal where
  | const64 (v : BitVec 64)
  | ab (off : BitVec 64)
  | rcBase | rcOff | rcOffNext | rcPtr | rcVal64
  | subNext (c : BitVec 64)
  | flagsSub (c : BitVec 64)
  | v128 (e : KExpr)
  | pass (idx : Nat)

@[expose] def KVal.beq : KVal → KVal → Bool
  | .const64 a, .const64 b | .ab a, .ab b
  | .subNext a, .subNext b | .flagsSub a, .flagsSub b => a == b
  | .rcBase, .rcBase | .rcOff, .rcOff | .rcOffNext, .rcOffNext
  | .rcPtr, .rcPtr | .rcVal64, .rcVal64 => true
  | .v128 a, .v128 b => a.beq b
  | .pass a, .pass b => a == b
  | _, _ => false

instance : BEq KVal := ⟨KVal.beq⟩

instance : LawfulBEq KVal where
  eq_of_beq {a b} h := by
    change a.beq b = true at h
    cases a <;> cases b <;> simp [KVal.beq] at h ⊢ <;> first | exact h | exact KExpr.eq_of_beq h
  rfl {a} := by
    change a.beq a = true
    cases a <;> simp [KVal.beq, show ∀ e : KExpr, e.beq e = true from beq_self_eq_true]

/-- Concrete denotation of a `KVal`. -/
@[expose] def KVal.denote (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val) : KVal → Val
  | .const64 v => .i64 v
  | .ab off => .i64 (ab0 + off)
  | .rcBase => .i64 rcBaseAddr
  | .rcOff => .i64 rcOffVal
  | .rcOffNext => .i64 (rcOffVal + 8#64)
  | .rcPtr => .i64 (rcBaseAddr + rcOffVal)
  | .rcVal64 => .i64 rcVal
  | .subNext c => .i64 ((rcOffVal + 8#64) - c)
  | .flagsSub c => .flags (subPState (rcOffVal + 8#64) c)
  | .v128 e => .v128 (e.eval lanes scr rcVal)
  | .pass idx => passVals.getD idx (.i64 0#64)

/-- De Bruijn lookup on symbolic `List KVal`. -/
@[expose] def kEnvGet : List KVal → Nat → KVal
  | [], _ => .const64 0#64
  | v :: _, 0 => v
  | _ :: rest, i + 1 => kEnvGet rest i

private theorem denote_kEnvGet (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val) (env : List KVal) (i : Nat) :
    envGet (env.map (KVal.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)) i =
      (kEnvGet env i).denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals := by
  induction env generalizing i with
  | nil => rfl
  | cons v rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

/-- Pure-op symbolic transfer function for the 12 pure ops appearing in NEON `Keccak-f[1600]` loops. -/
@[expose] def simKeccakPure (op : PureOp) (args : List KVal) : Option KVal :=
  match op with
  | .allocaAddr slot n =>
    if slot == 0 && args.isEmpty then some (.ab (BitVec.ofInt 64 n)) else none
  | .const64 v =>
    if args.isEmpty then some (.const64 v) else none
  | .add64 =>
    match args with
    | [.ab off, .const64 c] => some (.ab (off + c))
    | [.rcBase, .rcOff] => some .rcPtr
    | [.rcOff, .const64 c] => if c == 8#64 then some .rcOffNext else none
    | _ => none
  | .sub64 =>
    match args with
    | [.rcOffNext, .const64 c] => some (.subNext c)
    | _ => none
  | .subFlags64 =>
    match args with
    | [.rcOffNext, .const64 c] => some (.flagsSub c)
    | _ => none
  | .simdReplicate q w =>
    match q, w, args with
    | true, .X64, [.rcVal64] => some (.v128 .rc)
    | _, _, _ => none
  | .simdThreeSame q u size opc =>
    match args with
    | [.v128 a, .v128 b] =>
      if q && u && size == 0#2 && opc == 3#5 then some (.v128 (mkXor a b))
      else if q && !u && size == 1#2 && opc == 3#5 then some (.v128 (.bic a b))
      else if q && !u && size == 2#2 && opc == 3#5 then some (.v128 (mkOr a b))
      else if q && !u && size == 3#2 && opc == 16#5 then some (.v128 (.add2d a b))
      else none
    | _ => none
  | .simdImmShift q isOp immh immb opc =>
    if !q || !Nat.ble 64 (immh ++ immb).toNat then none
    else if !isOp && opc == 10#5 then
      match args with
      | [.v128 a] => some (.v128 (.shl2d ((immh ++ immb).toNat - 64) a))
      | _ => none
    else if isOp && opc == 2#5 then
      match args with
      | [.v128 vn, .v128 vd] => some (.v128 (mkUsra (128 - (immh ++ immb).toNat) vd vn))
      | _ => none
    else none
  | _ => none

private theorem simKeccakPure_sound (cfg : CallCfg) (ab : AllocaId → BitVec 64)
    (rcBaseAddr rcOffVal rcVal : BitVec 64) (lanes scr : Nat → BitVec 128) (passVals : List Val)
    {op : PureOp} {args : List KVal} {res : KVal}
    (h : simKeccakPure op args = some res) :
    evalPureOp cfg.symAddr ab op
        (args.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)) =
      res.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals := by
  cases op with
  | allocaAddr slot n =>
    dsimp only [simKeccakPure] at h; split at h; swap; · cases h
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    rcases hc with ⟨rfl, rfl⟩; cases h; rfl
  | const64 v =>
    dsimp only [simKeccakPure] at h; split at h; swap; · cases h
    rename_i hc; simp only [List.isEmpty_iff] at hc; subst hc; cases h; rfl
  | add64 =>
    dsimp only [simKeccakPure] at h
    match args, h with
    | [.ab off, .const64 c], h' => cases h'; simp [evalPureOp, KVal.denote, BitVec.add_assoc]
    | [.rcBase, .rcOff], h' => cases h'; rfl
    | [.rcOff, .const64 c], h' =>
      dsimp only at h'; split at h'; swap; · cases h'
      rename_i hc; rw [eq_of_beq hc]; cases h'; rfl
  | sub64 | subFlags64 =>
    dsimp only [simKeccakPure] at h
    match args, h with | [.rcOffNext, .const64 _], h' => cases h'; rfl
  | simdReplicate q w =>
    dsimp only [simKeccakPure] at h
    match q, w, args, h with
    | true, .X64, [.rcVal64], h' =>
      cases h'
      simpa [evalPureOp, KVal.denote, KExpr.eval] using congrArg Val.v128 (replicateSimdElem_2d rcVal)
  | simdThreeSame q u size opc =>
    dsimp only [simKeccakPure] at h
    match args, h with
    | [.v128 a, .v128 b], h' =>
      split_ifs at h' with h1 h2 h3 h4 <;> try (cases h'; done)
      all_goals
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at *
        cases h'
      · rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        simp only [List.map, evalPureOp, KVal.denote, Val.as128]; rw [eval_mkXor]; rfl
      · rcases h2 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
      · rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        simp only [List.map, evalPureOp, KVal.denote, Val.as128]; rw [eval_mkOr]; rfl
      · rcases h4 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        simpa [evalPureOp, KVal.denote, KExpr.eval] using congrArg Val.v128 (evalSimdThreeSameVal_add2d _ _ _)
  | simdImmShift q isOp immh immb opc =>
    dsimp only [simKeccakPure] at h; split at h; · cases h
    next hqge =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Nat.ble_eq] at hqge
      rcases hqge with ⟨rfl, hge⟩
      split_ifs at h with hc1 hc2 <;> try cases h
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc1; rcases hc1 with ⟨rfl, rfl⟩
        match args, h with
        | [.v128 a], h' =>
          injection h' with h'; subst h'
          simpa [evalPureOp, KVal.denote, KExpr.eval] using
            congrArg Val.v128 (evalSimdImmShiftVal_shl2d _ _ _ _ hge)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc2; rcases hc2 with ⟨rfl, rfl⟩
        match args, h with
        | [.v128 vn, .v128 vd], h' =>
          injection h' with h'; subst h'
          simp only [List.map, evalPureOp, KVal.denote, Val.as128]; rw [eval_mkUsra]
          exact congrArg Val.v128 (evalSimdImmShiftVal_usra2d _ _ _ _ hge)
  | _ => cases h

/-- Remove the first slot matching offset `off`, returning its value and remaining slots. -/
@[expose] def slotPull {α : Type} (off : BitVec 64) :
    List (BitVec 64 × α) → Option (α × List (BitVec 64 × α))
  | [] => none
  | (k, v) :: rest =>
    if k == off then some (v, rest)
    else (slotPull off rest).map fun (v', rem) => (v', (k, v) :: rem)

/-- Separating conjunction of all 16-byte stack slots in `slots`. -/
@[expose] def slotsProp (ab0 : BitVec 64) (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) :
    List (BitVec 64 × KExpr) → SepProp
  | [] => emp
  | (off, e) :: rest =>
    ptsTo (ab0 + off) .full (leBytes128 (e.eval lanes scr rcVal)) ∗
    slotsProp ab0 lanes scr rcVal rest

private theorem slotsProp_pull (ab0 : BitVec 64) (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    {off : BitVec 64} {slots rem : List (BitVec 64 × KExpr)} {e : KExpr}
    (hpull : slotPull off slots = some (e, rem)) :
    slotsProp ab0 lanes scr rcVal slots =
      (ptsTo (ab0 + off) .full (leBytes128 (e.eval lanes scr rcVal)) ∗
       slotsProp ab0 lanes scr rcVal rem) := by
  induction slots generalizing rem with
  | nil => simp [slotPull] at hpull
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold slotPull at hpull
    split at hpull
    · next heq =>
      have hk : k = off := eq_of_beq heq
      injection hpull with hpair
      have hv : v = e := congrArg Prod.fst hpair
      have hr : tl = rem := congrArg Prod.snd hpair
      subst hk; subst hv; subst hr; rfl
    · cases htl : slotPull off tl with
      | none => simp [htl] at hpull
      | some p =>
        rcases p with ⟨e', rem'⟩
        simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpull
        rcases hpull with ⟨rfl, rfl⟩
        simp only [slotsProp, ih htl]
        rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo (ab0 + k) _ _),
          AtomSep.sepConj_assoc]

/-- Symbolic stepper for a list of `LowIR` ops inside a `Keccak-f[1600]` round block. -/
@[expose] def simKeccakOps :
    List Op → List KVal → List (BitVec 64 × KExpr) →
      Option (List KVal × List (BitVec 64 × KExpr))
  | [], env, slots => some (env, slots)
  | op :: rest, env, slots =>
    match op with
    | .pure pOp argIdxs =>
      match simKeccakPure pOp (argIdxs.map (kEnvGet env)) with
      | some v => simKeccakOps rest (v :: env) slots
      | none => none
    | .load .X64 false true addrIdx =>
      match kEnvGet env addrIdx with
      | .rcPtr => simKeccakOps rest (.rcVal64 :: env) slots
      | _ => none
    | .loadQ addrIdx =>
      match kEnvGet env addrIdx with
      | .ab off =>
        match slotPull off slots with
        | some (e, _) => simKeccakOps rest (.v128 e :: env) slots
        | none => none
      | _ => none
    | .loadPairQ addrIdx =>
      match kEnvGet env addrIdx with
      | .ab off =>
        match slotPull off slots with
        | some (e1, rem1) =>
          match slotPull (off + 16#64) rem1 with
          | some (e2, _) => simKeccakOps rest (.v128 e2 :: .v128 e1 :: env) slots
          | none => none
        | none => none
      | _ => none
    | .storeQ addrIdx valIdx =>
      match kEnvGet env addrIdx, kEnvGet env valIdx with
      | .ab off, .v128 eNew =>
        match slotPull off slots with
        | some (_, rem) => simKeccakOps rest env ((off, eNew) :: rem)
        | none => none
      | _, _ => none
    | .storePairQ addrIdx v1Idx v2Idx =>
      match kEnvGet env addrIdx, kEnvGet env v1Idx, kEnvGet env v2Idx with
      | .ab off, .v128 e1New, .v128 e2New =>
        match slotPull off slots with
        | some (_, rem1) =>
          match slotPull (off + 16#64) rem1 with
          | some (_, rem2) =>
            simKeccakOps rest env ((off, e1New) :: (off + 16#64, e2New) :: rem2)
          | none => none
        | none => none
      | _, _, _ => none
    | _ => none

private theorem map_kEnvGet_eq_envGetList (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val)
    (env : List KVal) (idxs : List Nat) :
    (idxs.map (kEnvGet env)).map (KVal.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals) =
      envGetList (env.map (KVal.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)) idxs := by
  induction idxs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, envGetList, ih, denote_kEnvGet]

private theorem wpOps_of_simKeccakOps {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBaseAddr rcOffVal rcVal : BitVec 64}
    {lanes scr : Nat → BitVec 128} {passVals : List Val}
    {ops : List Op} {env env' : List KVal} {slots slots' : List (BitVec 64 × KExpr)}
    {K : List Val → SepProp}
    (hsim : simKeccakOps ops env slots = some (env', slots')) :
    (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
     slotsProp (ab 0) lanes scr rcVal slots ∗
     (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
      slotsProp (ab 0) lanes scr rcVal slots' -∗
      K (env'.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)))) ⊢
    VDec.V2.wpOps onExit cfg ab ops
      (env.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)) K := by
  induction ops generalizing env slots with
  | nil =>
    simp only [simKeccakOps, Option.some.injEq, Prod.mk.injEq] at hsim; rcases hsim with ⟨rfl, rfl⟩
    iStart as [hrc hslots hK]; iApply (VDec.V2.wpOps_nil); iApply hK; iFrame
  | cons op rest ih =>
    match op, hsim with
    | .pure pOp argIdxs, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i v hp
      have heval := simKeccakPure_sound cfg ab rcBaseAddr rcOffVal rcVal lanes scr passVals hp
      rw [map_kEnvGet_eq_envGetList] at heval
      refine Entails.trans ?_ VDec.V2.wpOps_pure; rw [heval]; exact ih hsim
    | .load .X64 false true addrIdx, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i ha
      iStart as [hrc hslots hK]
      iApply (VDec.V2.wpOps_load (dq := .discarded) (AtomSep.Pure.leBytes64_length rcVal))
      rw [denote_kEnvGet, ha]; dsimp only [KVal.denote, Val.as64]
      iSplitL [hrc]; · iExact hrc
      iIntros hrc
      rw [show VDec.IR.decodeLoadVal .X64 false true (leBytes64 rcVal) = .i64 rcVal by
        simp [VDec.IR.decodeLoadVal, AtomSep.Pure.word64OfBytesLE_leBytes64]]
      iApply (ih hsim); iFrame
    | .loadQ addrIdx, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i off ha; split at hsim <;> try cases hsim
      rename_i e rem hp
      have hsp := slotsProp_pull (ab 0) lanes scr rcVal hp
      iStart as [hrc hslots hK]; iDestruct (Entails.of_eq hsp) with [hslots] as [hslot hrem]
      iApply (VDec.V2.wpOps_loadQ (dq := .full) (bs := leBytes128 (e.eval lanes scr rcVal))
        (AtomSep.Pure.leBytes128_length _))
      rw [denote_kEnvGet, ha]; dsimp only [KVal.denote, Val.as64]
      iSplitL [hslot]; · iExact hslot
      iIntros hslot; rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
      iDestruct (Entails.of_eq hsp.symm) with [hslot hrem] as hslots
      iApply (ih hsim); iFrame
    | .loadPairQ addrIdx, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i off ha; split at hsim <;> try cases hsim
      rename_i e1 rem1 hp1; split at hsim <;> try cases hsim
      rename_i e2 rem2 hp2
      have hsp : slotsProp (ab 0) lanes scr rcVal slots =
          (ptsTo (ab 0 + off) .full (leBytes128 (e1.eval lanes scr rcVal)) ∗
           ptsTo (ab 0 + off + 16#64) .full (leBytes128 (e2.eval lanes scr rcVal)) ∗
           slotsProp (ab 0) lanes scr rcVal rem2) := by
        rw [slotsProp_pull _ _ _ _ hp1, slotsProp_pull _ _ _ _ hp2, BitVec.add_assoc]
      iStart as [hrc hslots hK]; iDestruct (Entails.of_eq hsp) with [hslots] as [hs1 hs2 hrem2]
      iApply (VDec.V2.wpOps_loadPairQ (dq := .full)
        (bs1 := leBytes128 (e1.eval lanes scr rcVal)) (bs2 := leBytes128 (e2.eval lanes scr rcVal))
        (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _))
      rw [denote_kEnvGet, ha]; dsimp only [KVal.denote, Val.as64]
      iSplitL [hs1]; · iExact hs1
      iSplitL [hs2]; · iExact hs2
      iIntros [hs1 hs2]
      rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]
      iDestruct (Entails.of_eq hsp.symm) with [hs1 hs2 hrem2] as hslots
      iApply (ih hsim); iFrame
    | .storeQ addrIdx valIdx, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i off eNew ha hv; split at hsim <;> try cases hsim
      rename_i eOld rem hp
      have hsp := slotsProp_pull (ab 0) lanes scr rcVal hp
      iStart as [hrc hslots hK]; iDestruct (Entails.of_eq hsp) with [hslots] as [hslot hrem]
      iApply (VDec.V2.wpOps_storeQ_full (oldBs := leBytes128 (eOld.eval lanes scr rcVal))
        (AtomSep.Pure.leBytes128_length _))
      rw [denote_kEnvGet, ha, denote_kEnvGet, hv]; dsimp only [KVal.denote, Val.as64, Val.as128]
      iSplitL [hslot]; · iExact hslot
      iIntros hslot; iApply (ih hsim); dsimp only [slotsProp]; iFrame
    | .storePairQ addrIdx v1Idx v2Idx, hsim =>
      dsimp only [simKeccakOps] at hsim; split at hsim <;> try cases hsim
      rename_i off e1New e2New ha hv1 hv2; split at hsim <;> try cases hsim
      rename_i e1Old rem1 hp1; split at hsim <;> try cases hsim
      rename_i e2Old rem2 hp2
      have hsp : slotsProp (ab 0) lanes scr rcVal slots =
          (ptsTo (ab 0 + off) .full (leBytes128 (e1Old.eval lanes scr rcVal)) ∗
           ptsTo (ab 0 + off + 16#64) .full (leBytes128 (e2Old.eval lanes scr rcVal)) ∗
           slotsProp (ab 0) lanes scr rcVal rem2) := by
        rw [slotsProp_pull _ _ _ _ hp1, slotsProp_pull _ _ _ _ hp2, BitVec.add_assoc]
      iStart as [hrc hslots hK]; iDestruct (Entails.of_eq hsp) with [hslots] as [hs1 hs2 hrem2]
      iApply (VDec.V2.wpOps_storePairQ_full
        (oldBs1 := leBytes128 (e1Old.eval lanes scr rcVal))
        (oldBs2 := leBytes128 (e2Old.eval lanes scr rcVal))
        (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _))
      rw [denote_kEnvGet, ha, denote_kEnvGet, hv1, denote_kEnvGet, hv2]
      dsimp only [KVal.denote, Val.as64, Val.as128]
      iSplitL [hs1]; · iExact hs1
      iSplitL [hs2]; · iExact hs2
      iIntros [hs1 hs2]; iApply (ih hsim); dsimp only [slotsProp]; rw [← BitVec.add_assoc]; iFrame

/-! ## 4. Loop Specification, Decidable Checker, & 24-Round Master Theorem -/

/-- Existentially quantified 16-byte initialized stack scratch slot. -/
@[expose] def scratchSlot128 (addr : BitVec 64) : SepProp :=
  ∃ₛ v : BitVec 128, ptsTo addr .full (leBytes128 v)

theorem ptsTo_to_scratchSlot128 (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (leBytes128 v) ⊢ scratchSlot128 addr :=
  AtomSep.sepExists_intro (fun y => ptsTo addr .full (leBytes128 y)) v

theorem scratchSlot128_bupd_uninit (addr : BitVec 64) :
    scratchSlot128 addr ⊢ |==> ptsToUninit addr 16 := by
  unfold scratchSlot128
  exact AtomSep.sepExists_elim fun v => by
    rw [← AtomSep.Pure.leBytes128_length v]; exact AtomSep.ptsTo_uninit_of_full addr (leBytes128 v)

/-- Block-parameter descriptor for a `Keccak-f[1600]` loop header. -/
inductive KParamDesc where
  | lane (k : Nat) | rcBase | rcOff | pass (idx : Nat)

/-- Exit-argument descriptor for the exit edge of a `Keccak-f[1600]` loop. -/
inductive KExitDesc where
  | lane (k : Nat) | rcBase | pass (idx : Nat)

/-- Declarative specification of a 24-round `Keccak-f[1600]` V2 loop block. -/
structure KeccakLoopSpec where
  params : List KParamDesc
  slots : List (BitVec 64 × Option Nat)
  exitArgs : List KExitDesc

/-- Evaluate loop-header parameter list for states `(s0, s1)` and round offset `rcOffVal`. -/
@[expose] def evalLoopParams (s0 s1 : KeccakState) (rcBaseAddr rcOffVal : BitVec 64)
    (passVals : List Val) : List KParamDesc → List Val
  | [] => []
  | .lane k :: rest => .v128 (dualLane s0 s1 k) :: evalLoopParams s0 s1 rcBaseAddr rcOffVal passVals rest
  | .rcBase :: rest => .i64 rcBaseAddr :: evalLoopParams s0 s1 rcBaseAddr rcOffVal passVals rest
  | .rcOff :: rest => .i64 rcOffVal :: evalLoopParams s0 s1 rcBaseAddr rcOffVal passVals rest
  | .pass i :: rest => passVals.getD i (.i64 0#64) :: evalLoopParams s0 s1 rcBaseAddr rcOffVal passVals rest

/-- Evaluate exit-edge argument list for final states `(s0, s1)`. -/
@[expose] def evalLoopExitArgs (s0 s1 : KeccakState) (rcBaseAddr : BitVec 64)
    (passVals : List Val) : List KExitDesc → List Val
  | [] => []
  | .lane k :: rest => .v128 (dualLane s0 s1 k) :: evalLoopExitArgs s0 s1 rcBaseAddr passVals rest
  | .rcBase :: rest => .i64 rcBaseAddr :: evalLoopExitArgs s0 s1 rcBaseAddr passVals rest
  | .pass i :: rest => passVals.getD i (.i64 0#64) :: evalLoopExitArgs s0 s1 rcBaseAddr passVals rest

/-- Spatial predicate for all 16-byte loop slots (live lanes + existential scratches). -/
@[expose] def loopSlotsProp (ab0 : BitVec 64) (s0 s1 : KeccakState) :
    List (BitVec 64 × Option Nat) → SepProp
  | [] => emp
  | (off, some k) :: rest =>
    ptsTo (ab0 + off) .full (leBytes128 (dualLane s0 s1 k)) ∗ loopSlotsProp ab0 s0 s1 rest
  | (off, none) :: rest =>
    scratchSlot128 (ab0 + off) ∗ loopSlotsProp ab0 s0 s1 rest

/-- Build initial abstract `KVal` for a loop parameter. -/
@[expose] def KParamDesc.initKVal : KParamDesc → KVal
  | .lane k => .v128 (.var k)
  | .rcBase => .rcBase
  | .rcOff => .rcOff
  | .pass i => .pass i

/-- Expected post-round abstract `KVal` for a loop back-edge parameter. -/
@[expose] def KParamDesc.nextKVal : KParamDesc → KVal
  | .lane k => .v128 (keccakSpecRound k)
  | .rcBase => .rcBase
  | .rcOff => .rcOffNext
  | .pass i => .pass i

/-- Expected post-round abstract `KVal` for a loop exit-edge argument. -/
@[expose] def KExitDesc.nextKVal : KExitDesc → KVal
  | .lane k => .v128 (keccakSpecRound k)
  | .rcBase => .rcBase
  | .pass i => .pass i

/-- Build initial symbolic stack slots (assigning distinct scratch IDs `0, 1, ...`). -/
@[expose] def initSymSlots (nextId : Nat) :
    List (BitVec 64 × Option Nat) → List (BitVec 64 × KExpr)
  | [] => []
  | (off, some k) :: rest => (off, .var k) :: initSymSlots nextId rest
  | (off, none) :: rest => (off, .scratch nextId) :: initSymSlots (nextId + 1) rest

/-- Check that every lane index in `spec` is `< 25`. -/
@[expose] def checkLaneBounds (spec : KeccakLoopSpec) : Bool :=
  spec.params.all (fun | .lane k => Nat.blt k 25 | _ => true) &&
  spec.slots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) &&
  spec.exitArgs.all (fun | .lane k => Nat.blt k 25 | _ => true)

/-- Check that final symbolic slots match `spec.slots` with every live lane updated to `keccakSpecRound k`. -/
@[expose] def checkFinalSlots :
    List (BitVec 64 × Option Nat) → List (BitVec 64 × KExpr) → Bool
  | [], cur => cur.isEmpty
  | (off, optLane) :: rest, cur =>
    match slotPull off cur with
    | none => false
    | some (e, rem) =>
      (match optLane with | none => true | some k => e == keccakSpecRound k) &&
      checkFinalSlots rest rem

/-- Pure decidable checker verifying that `fn.blocks[bid]` implements 1 round of `Keccak-f[1600]`
    with `0xc0` (`24 * 8`) loop counter termination and exact live-slot / exit-arg correspondence. -/
@[expose] def checkKeccakLoop (fn : IRFn) (bid exitBid : BlockId) (spec : KeccakLoopSpec) : Bool :=
  if !checkLaneBounds spec then false
  else
    match fn.blocks[bid]? with
    | none => false
    | some blk =>
      match blk.term with
      | .condBr (.flags .NE fIdx) tBid tArgs fBid fArgs =>
        if tBid != bid || fBid != exitBid then false
        else
          let initEnv := (spec.params.map KParamDesc.initKVal).reverse
          let initSlots := initSymSlots 0 spec.slots
          match simKeccakOps blk.ops initEnv initSlots with
          | none => false
          | some (env', slots') =>
            (kEnvGet env' fIdx == .flagsSub 0xc0#64) &&
            (tArgs.map (kEnvGet env') == spec.params.map KParamDesc.nextKVal) &&
            (fArgs.map (kEnvGet env') == spec.exitArgs.map KExitDesc.nextKVal) &&
            checkFinalSlots spec.slots slots'
      | _ => false

private theorem map_denote_initKVal (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val)
    (ps : List KParamDesc) :
    (ps.map KParamDesc.initKVal).map
        (KVal.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopParams s0 s1 rcBaseAddr rcOffVal passVals ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => cases p <;> simp [KParamDesc.initKVal, KVal.denote, KExpr.eval, evalLoopParams, ih]

private theorem map_denote_nextKVal (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val)
    (ps : List KParamDesc) (hbd : ps.all (fun | .lane k => Nat.blt k 25 | _ => true) = true) :
    (ps.map KParamDesc.nextKVal).map
        (KVal.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopParams (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
        rcBaseAddr (rcOffVal + 8#64) passVals ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    cases p with
    | lane k =>
      simp only [Nat.blt_eq] at hbd
      simp only [List.map_cons, KParamDesc.nextKVal, KVal.denote, evalLoopParams,
        eval_keccakSpecRound s0 s1 scr rcVal hbd.1, ih hbd.2]
    | rcBase => simp [KParamDesc.nextKVal, KVal.denote, evalLoopParams, ih hbd.2]
    | rcOff => simp [KParamDesc.nextKVal, KVal.denote, evalLoopParams, ih hbd.2]
    | pass i => simp [KParamDesc.nextKVal, KVal.denote, evalLoopParams, ih hbd.2]

private theorem map_denote_exitKVal (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val)
    (es : List KExitDesc) (hbd : es.all (fun | .lane k => Nat.blt k 25 | _ => true) = true) :
    (es.map KExitDesc.nextKVal).map
        (KVal.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopExitArgs (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
        rcBaseAddr passVals es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    cases e with
    | lane k =>
      simp only [Nat.blt_eq] at hbd
      simp only [List.map_cons, KExitDesc.nextKVal, KVal.denote, evalLoopExitArgs,
        eval_keccakSpecRound s0 s1 scr rcVal hbd.1, ih hbd.2]
    | rcBase => simp [KExitDesc.nextKVal, KVal.denote, evalLoopExitArgs, ih hbd.2]
    | pass i => simp [KExitDesc.nextKVal, KVal.denote, evalLoopExitArgs, ih hbd.2]

private theorem slotsProp_of_checkFinalSlots (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (specSlots : List (BitVec 64 × Option Nat)) (cur : List (BitVec 64 × KExpr))
    (hbd : specSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true)
    (hchk : checkFinalSlots specSlots cur = true) :
    slotsProp ab0 (dualLane s0 s1) scr rcVal cur ⊢
      loopSlotsProp ab0 (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) specSlots := by
  induction specSlots generalizing cur with
  | nil => cases cur with | nil => exact Entails.rfl | cons _ _ => simp [checkFinalSlots] at hchk
  | cons hd tl ih =>
    rcases hd with ⟨off, optLane⟩; simp only [List.all_cons, Bool.and_eq_true] at hbd
    unfold checkFinalSlots at hchk
    cases hp : slotPull off cur with
    | none => simp [hp] at hchk
    | some p =>
      rcases p with ⟨e, rem⟩; simp only [hp, Bool.and_eq_true] at hchk
      rw [slotsProp_pull ab0 (dualLane s0 s1) scr rcVal hp]
      cases optLane with
      | none => exact AtomSep.sepConj_mono (ptsTo_to_scratchSlot128 (ab0 + off) _) (ih rem hbd.2 hchk.2)
      | some k =>
        simp only [Nat.blt_eq] at hbd; rw [eq_of_beq hchk.1]
        dsimp only [loopSlotsProp]; rw [eval_keccakSpecRound s0 s1 scr rcVal hbd.1]
        exact AtomSep.sepConj_mono Entails.rfl (ih rem hbd.2 hchk.2)

private theorem open_loopSlotsProp {P : SepProp} (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (rcVal : BitVec 64) (specSlots : List (BitVec 64 × Option Nat)) (nextId : Nat)
    (scr0 : Nat → BitVec 128)
    (hbody : ∀ scr : Nat → BitVec 128,
      (∀ id, id < nextId → scr id = scr0 id) →
      slotsProp ab0 (dualLane s0 s1) scr rcVal (initSymSlots nextId specSlots) ⊢ P) :
    loopSlotsProp ab0 s0 s1 specSlots ⊢ P := by
  induction specSlots generalizing P nextId scr0 with
  | nil => exact hbody scr0 (fun _ _ => rfl)
  | cons hd tl ih =>
    rcases hd with ⟨off, optLane⟩
    cases optLane with
    | some k =>
      dsimp only [loopSlotsProp]; iStart as [h1 hrest]
      iDestruct (ih nextId scr0 (fun scr hscr => by
        iStart as htl; iIntros hhd; iApply (hbody scr hscr)
        dsimp only [initSymSlots, slotsProp, KExpr.eval]; iFrame)
        (P := ptsTo (ab0 + off) .full (leBytes128 (dualLane s0 s1 k)) -∗ P)) with [hrest] as hrun
      iApply hrun; iExact h1
    | none =>
      dsimp only [loopSlotsProp, scratchSlot128]; iStart as [⟨v, h1⟩ hrest]
      iDestruct (ih (nextId + 1) (fun id => if id = nextId then v else scr0 id) (fun scr hscr => by
        iStart as htl; iIntros hhd
        have hspec := hbody scr (fun id hid => by
          have h1 := hscr id (Nat.lt_trans hid (Nat.lt_succ_self nextId))
          simpa [show id ≠ nextId by omega] using h1)
        dsimp only [initSymSlots, slotsProp, KExpr.eval] at hspec
        rw [show scr nextId = v by simpa using hscr nextId (Nat.lt_succ_self nextId)] at hspec
        iApply (hspec); iFrame) (P := ptsTo (ab0 + off) .full (leBytes128 v) -∗ P)) with [hrest] as hrun
      iApply hrun; iExact h1

/-- Master 24-round `Keccak-f[1600]` V2 loop theorem discharged by a single `by decide` check. -/
theorem wpBlock_keccak24_of_check {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {pl : LinkPlacement} {fn : IRFn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid exitBid : BlockId}
    (spec : KeccakLoopSpec)
    (hchk : checkKeccakLoop fn bid exitBid spec = true)
    (s0 s1 : KeccakState) (passVals : List Val) :
    (RODataAtomLoaded keccakRcAtom pl ∗
     loopSlotsProp (ab 0) s0 s1 spec.slots ∗
     ((RODataAtomLoaded keccakRcAtom pl ∗
       loopSlotsProp (ab 0) (keccakF1600 s0) (keccakF1600 s1) spec.slots) -∗
      VDec.V2.wpBlock onExit cfg fn ab post exitBid
        (evalLoopExitArgs (keccakF1600 s0) (keccakF1600 s1)
          (pl.atomAddr keccakRcAtom.id) passVals spec.exitArgs)
        tailPost)) ⊢
    VDec.V2.wpBlock onExit cfg fn ab post bid
      (evalLoopParams s0 s1 (pl.atomAddr keccakRcAtom.id) 0#64 passVals spec.params)
      tailPost := by
  unfold checkKeccakLoop at hchk
  split at hchk; · contradiction
  rename_i hbd_neg
  have hbd : checkLaneBounds spec = true := by cases hc : checkLaneBounds spec <;> simp [hc] at hbd_neg ⊢
  simp only [checkLaneBounds, Bool.and_eq_true] at hbd; rcases hbd with ⟨⟨hbdP, hbdS⟩, hbdE⟩
  split at hchk <;> try cases hchk
  rename_i blk hblk; split at hchk <;> try cases hchk
  rename_i fIdx tBid tArgs fBid fArgs hterm; split at hchk; · cases hchk
  rename_i htb_neg
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at htb_neg
  rcases htb_neg with ⟨rfl, rfl⟩
  dsimp only at hchk
  split at hchk <;> try cases hchk
  rename_i env' slots' hsim
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hflg, htargs⟩, hfargs⟩, hfinalSlots⟩
  let rcA := pl.atomAddr keccakRcAtom.id
  let contProp := (RODataAtomLoaded keccakRcAtom pl ∗
    loopSlotsProp (ab 0) (keccakF1600 s0) (keccakF1600 s1) spec.slots) -∗
    VDec.V2.wpBlock onExit cfg fn ab post fBid
      (evalLoopExitArgs (keccakF1600 s0) (keccakF1600 s1) rcA passVals spec.exitArgs) tailPost
  let Inv : Nat → BlockId → List Val → SepProp := fun n b a =>
    ∃ₛ r : Nat, ∃ₛ st0 : KeccakState, ∃ₛ st1 : KeccakState,
      ⌜r < 24 ∧ n = 24 - r ∧ b = tBid ∧
        a = evalLoopParams st0 st1 rcA (BitVec.ofNat 64 (8 * r)) passVals spec.params ∧
        keccakRoundFrom r st0 = keccakF1600 s0 ∧ keccakRoundFrom r st1 = keccakF1600 s1⌝ ∗
      RODataAtomLoaded keccakRcAtom pl ∗ loopSlotsProp (ab 0) st0 st1 spec.slots ∗ contProp
  have hloop : ∀ n b a, Inv n b a ⊢ VDec.V2.wpBlock onExit cfg fn ab post b a tailPost := by
    refine VDec.V2.wpBlock_nat_loop Inv fun n b a ih => ?_
    dsimp only [Inv]
    iStart as ⟨r, st0, st1, %hp, hrc, hslots, hcont⟩
    rcases hp with ⟨hr, hn, rfl, rfl, hfin0, hfin1⟩
    let rcVal := keccakRoundConstants.getD r 0#64
    iDestruct (roData_keccakRc_ptsTo pl hr) with [hrc] as [hrc hrcSlot]
    iDestruct (open_loopSlotsProp (ab 0) st0 st1 rcVal spec.slots 0 (fun _ => 0#128) (fun scr _ => by
      iStart as hslots'; iIntros [hrc hrcSlot hcont]
      iApply (VDec.V2.wpBlock_step hblk)
      rw [show (evalLoopParams st0 st1 rcA (BitVec.ofNat 64 (8 * r)) passVals spec.params).reverse =
          (spec.params.map KParamDesc.initKVal).reverse.map
            (KVal.denote (ab 0) rcA (BitVec.ofNat 64 (8 * r)) rcVal (dualLane st0 st1) scr passVals) by
        rw [List.map_reverse, map_denote_initKVal]]
      iApply (wpOps_of_simKeccakOps hsim)
      iSplitL [hrcSlot]; · iExact hrcSlot
      iSplitL [hslots']; · iExact hslots'
      iIntros [hrcSlot hslots']
      iDestruct (slotsProp_of_checkFinalSlots (ab 0) st0 st1 scr rcVal spec.slots slots' hbdS hfinalSlots)
        with [hslots'] as hslotsNext
      have hne_sub : ∀ a b : BitVec 64, Arm64.ConditionHolds .NE (subPState a b) = (a != b) :=
        fun a b => by simp [Arm64.ConditionHolds, AtomSep.subPState_z, bne]
      rw [hterm]; wp_branch hbr
      · rw [denote_kEnvGet, hflg] at hbr; simp only [KVal.denote, hne_sub] at hbr
        have hr1 : r + 1 < 24 := by
          by_contra hge; have hr23 : r = 23 := by omega
          subst hr23; rw [bne_0xc0_false_23] at hbr; cases hbr
        rw [← map_kEnvGet_eq_envGetList, htargs, map_denote_nextKVal _ _ _ _ _ _ _ _ _ hbdP, bv64_eight_mul_succ]
        iApply (ih (24 - (r + 1)) (by omega) b _); dsimp only [Inv]
        iExists (r + 1); iExists (keccakF1600Round st0 rcVal); iExists (keccakF1600Round st1 rcVal)
        iSplitL []; · iPureIntro; exact ⟨hr1, rfl, rfl, rfl,
          by rw [← keccakRoundFrom_step hr st0]; exact hfin0,
          by rw [← keccakRoundFrom_step hr st1]; exact hfin1⟩
        iFrame
      · rw [denote_kEnvGet, hflg] at hbr; simp only [KVal.denote, hne_sub] at hbr
        have hr23 : r = 23 := by
          by_contra hne; rw [bne_0xc0_true_of_lt (show r + 1 < 24 by omega)] at hbr; cases hbr
        have hfin0' : keccakF1600Round st0 rcVal = keccakF1600 s0 := by
          rw [← hfin0, keccakRoundFrom_step hr st0]; simp only [hr23, rcVal]; exact (keccakRoundFrom_24 _).symm
        have hfin1' : keccakF1600Round st1 rcVal = keccakF1600 s1 := by
          rw [← hfin1, keccakRoundFrom_step hr st1]; simp only [hr23, rcVal]; exact (keccakRoundFrom_24 _).symm
        rw [← map_kEnvGet_eq_envGetList, hfargs, map_denote_exitKVal _ _ _ _ _ _ _ _ _ hbdE, hfin0', hfin1']
        dsimp only [contProp] at *; iApply hcont; iFrame)
      (P := (RODataAtomLoaded keccakRcAtom pl ∗
          ptsTo (rcA + BitVec.ofNat 64 (8 * r)) .discarded (leBytes64 rcVal) ∗ contProp) -∗
        VDec.V2.wpBlock onExit cfg fn ab post b
          (evalLoopParams st0 st1 rcA (BitVec.ofNat 64 (8 * r)) passVals spec.params) tailPost))
      with [hslots] as hrun
    iApply hrun; iFrame
  iStart as [hrc hslots hcont]
  iApply (hloop 24 tBid _); dsimp only [Inv]; iExists 0; iExists s0; iExists s1
  iSplitL []; · iPureIntro; exact ⟨by decide, rfl, rfl, rfl, keccakRoundFrom_zero s0, keccakRoundFrom_zero s1⟩
  iFrame

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
