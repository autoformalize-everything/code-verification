/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqOpsBlobA1s2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqIteChkRBA1s2 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompIteChkRLemmas
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Reflective `ValLev` / `NatLN` Engine (`AuthSigValLev`)

Untrusted proof infrastructure module (`std3` axioms only). Provides the fuel-bounded
`ValLev` / `evalExprLev` / `evalCompLev` byte-shape and `NatLN` / `compFitsW` soundness engine.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev

open OracleComp
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auPTagCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)

/-! ## §1. Reflective Byte-Shape (`BLen` / `TyLev`), `NatLN` Growth, `compFitsW`, & Query-Arg Soundness -/

section ReflectiveBounds

local macro "opt_split " h:ident " : " e:term " => " x:ident " at " t:ident : tactic =>
  `(tactic| (rcases $h:ident : $e with _ | $x:ident <;>
    first | (simp [$h:ident] at $t:ident; done) | (simp only [$h:ident] at $t:ident; try dsimp only at $t:ident)))

local macro "bool_split " h:ident " : " e:term " at " t:ident : tactic =>
  `(tactic| (rcases $h:ident : $e with _ | _ <;>
    first | (simp [$h:ident] at $t:ident; done) | (simp only [$h:ident] at $t:ident; try dsimp only at $t:ident)))

local macro "some_eq " t:ident : tactic =>
  `(tactic| (injection $t:ident with $t:ident; subst $t:ident))

private abbrev sdI := pqAuthSigAndDdhIface

set_option linter.unusedSimpArgs false

open _root_.ReductionDsl (AtomicSort UniformSamplerTag atomicPureOps bits foldML iterM)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_consumeFirstML_mem
  gsupp_findML_mem gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right foldML_append_single)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen AuthSigDdhArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (AuthSpqrKeyGuard)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (BoundedVal boundedVal_valFitsW
  sEnc_bytes_len sEnc_pbytes_len sEnc_pu32_len)

/-- Refined query-domain guard for `Auth.sig` (`#4 PQ-AU-RES-sig`), bounding `mk` (`≤ 16384`),
`ad` (`≤ 200000`), and `pt`/`ct` (`≤ 2 ^ 17`) so `pqChalAnsBudget` stays strictly below `2 ^ 23`. -/
@[expose] def AuSigShortDom :
    (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop
  | .inl (.inr (.spqrInitSend _ _)), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inl (.inr (.spqrInitRecv _ _)), (k, msg) => k.length ≤ 32 ∧ msg.length ≤ 2 ^ 17
  | .inl (.inr (.aeadEnc _ _ _)), (mk, (ad, pt)) =>
      (mk.1.length ≤ 16384 ∧ mk.2.1.length ≤ 16384 ∧ mk.2.2.length ≤ 16384) ∧
        ad.length ≤ 200000 ∧ pt.length ≤ 2 ^ 17
  | .inl (.inr (.aeadDec _ _ _)), (mk, (ad, ct)) =>
      (mk.1.length ≤ 16384 ∧ mk.2.1.length ≤ 16384 ∧ mk.2.2.length ≤ 16384) ∧
        ad.length ≤ 200000 ∧ ct.length ≤ 2 ^ 17
  | _, _ => True

/-- Symbolic 5-component linear byte-length bound `c + k1*L1 + k2*L2 + k3*L3 + k4*L4`. -/
structure BLen where
  c  : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  deriving DecidableEq, Repr

@[expose] def BLen.eval (L1 L2 L3 L4 : ℕ) (b : BLen) : ℕ :=
  b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4

@[expose] def BLen.const (c : ℕ) : BLen := ⟨c, 0, 0, 0, 0⟩

@[expose] def BLen.inc (d : ℕ) (b : BLen) : BLen := ⟨b.c + d, b.k1, b.k2, b.k3, b.k4⟩

@[expose] def BLen.add (a b : BLen) : BLen :=
  ⟨a.c + b.c, a.k1 + b.k1, a.k2 + b.k2, a.k3 + b.k3, a.k4 + b.k4⟩

@[expose] def natMaxB (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private theorem le_natMaxB_left (a b : ℕ) : a ≤ natMaxB a b := by
  unfold natMaxB; split <;> [exact Nat.ble_eq.mp ‹_›; exact le_rfl]

private theorem le_natMaxB_right (a b : ℕ) : b ≤ natMaxB a b := by
  unfold natMaxB; rcases hb : Nat.ble a b with _ | _
  · have : ¬ a ≤ b := fun h => by rw [Nat.ble_eq.mpr h] at hb; cases hb
    simp [hb]; omega
  · simp [hb]

private theorem natMaxB_le {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) : natMaxB a b ≤ c := by
  unfold natMaxB; split <;> assumption

@[expose] def BLen.normL4 (b : BLen) : BLen :=
  ⟨b.c, 0, 0, 0, natMaxB b.k1 (natMaxB b.k2 b.k3) + b.k4⟩

@[expose] def BLen.join (a b : BLen) : BLen :=
  if Nat.beq a.k4 0 && Nat.beq b.k4 0 then
    ⟨natMaxB a.c b.c, natMaxB a.k1 b.k1, natMaxB a.k2 b.k2, natMaxB a.k3 b.k3, 0⟩
  else
    let na := a.normL4
    let nb := b.normL4
    ⟨natMaxB na.c nb.c, 0, 0, 0, natMaxB na.k4 nb.k4⟩

@[expose] def BLen.leB (a b : BLen) : Bool :=
  Nat.ble a.c b.c && Nat.ble a.k1 b.k1 && Nat.ble a.k2 b.k2 &&
    Nat.ble a.k3 b.k3 && Nat.ble a.k4 b.k4

theorem BLen.eval_const (L1 L2 L3 L4 c : ℕ) : (BLen.const c).eval L1 L2 L3 L4 = c := by
  simp [BLen.const, BLen.eval]

theorem BLen.eval_inc (L1 L2 L3 L4 d : ℕ) (b : BLen) :
    (b.inc d).eval L1 L2 L3 L4 = b.eval L1 L2 L3 L4 + d := by
  simp [BLen.inc, BLen.eval]; omega

theorem BLen.eval_add (L1 L2 L3 L4 : ℕ) (a b : BLen) :
    (a.add b).eval L1 L2 L3 L4 = a.eval L1 L2 L3 L4 + b.eval L1 L2 L3 L4 := by
  simp only [BLen.add, BLen.eval, Nat.add_mul]; omega

theorem BLen.eval_le_of_leB {a b : BLen} (h : a.leB b = true) (L1 L2 L3 L4 : ℕ) :
    a.eval L1 L2 L3 L4 ≤ b.eval L1 L2 L3 L4 := by
  simp only [BLen.leB, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [BLen.eval]
  have h1 := Nat.mul_le_mul_right L1 h.1.1.1.2
  have h2 := Nat.mul_le_mul_right L2 h.1.1.2
  have h3 := Nat.mul_le_mul_right L3 h.1.2
  have h4 := Nat.mul_le_mul_right L4 h.2
  omega

theorem BLen.eval_le_normL4 {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (b : BLen) :
    b.eval L1 L2 L3 L4 ≤ b.normL4.eval L1 L2 L3 L4 := by
  set M := natMaxB b.k1 (natMaxB b.k2 b.k3)
  have hk1 : b.k1 ≤ M := le_natMaxB_left _ _
  have hk2 : b.k2 ≤ M := le_trans (le_natMaxB_left _ _) (le_natMaxB_right _ _)
  have hk3 : b.k3 ≤ M := le_trans (le_natMaxB_right _ _) (le_natMaxB_right _ _)
  have m1 := Nat.mul_le_mul_right L1 hk1
  have m2 := Nat.mul_le_mul_right L2 hk2
  have m3 := Nat.mul_le_mul_right L3 hk3
  have msum : M * L1 + M * L2 + M * L3 ≤ M * L4 := by
    have e : M * L1 + M * L2 + M * L3 = M * (L1 + L2 + L3) := by ring
    rw [e]; exact Nat.mul_le_mul_left M hsum
  simp only [BLen.normL4, BLen.eval, Nat.zero_mul, Nat.add_mul]
  change b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4 ≤
    b.c + 0 + 0 + 0 + (M * L4 + b.k4 * L4)
  omega

private theorem blen_eval_join_lr {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (a b : BLen) :
    a.eval L1 L2 L3 L4 ≤ (a.join b).eval L1 L2 L3 L4 ∧
      b.eval L1 L2 L3 L4 ≤ (a.join b).eval L1 L2 L3 L4 := by
  unfold BLen.join
  rcases h0 : (Nat.beq a.k4 0 && Nat.beq b.k4 0) with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h : ∀ (x : BLen), x.normL4.c ≤ natMaxB a.normL4.c b.normL4.c →
        x.normL4.k4 ≤ natMaxB a.normL4.k4 b.normL4.k4 →
        x.eval L1 L2 L3 L4 ≤
          (BLen.mk (natMaxB a.normL4.c b.normL4.c) 0 0 0 (natMaxB a.normL4.k4 b.normL4.k4)).eval
            L1 L2 L3 L4 := fun x hc hk =>
      le_trans (BLen.eval_le_normL4 hsum x) (by
        simp only [BLen.eval, BLen.normL4] at hc hk ⊢
        have := Nat.mul_le_mul_right L4 hk; omega)
    exact ⟨h a (le_natMaxB_left _ _) (le_natMaxB_left _ _),
      h b (le_natMaxB_right _ _) (le_natMaxB_right _ _)⟩
  · simp only [↓reduceIte]
    obtain ⟨ha0, hb0⟩ := (Bool.and_eq_true _ _).mp h0
    have h : ∀ (x : BLen), x.k4 = 0 →
        x.c ≤ natMaxB a.c b.c → x.k1 ≤ natMaxB a.k1 b.k1 →
        x.k2 ≤ natMaxB a.k2 b.k2 → x.k3 ≤ natMaxB a.k3 b.k3 →
        x.eval L1 L2 L3 L4 ≤
          (BLen.mk (natMaxB a.c b.c) (natMaxB a.k1 b.k1) (natMaxB a.k2 b.k2)
            (natMaxB a.k3 b.k3) 0).eval L1 L2 L3 L4 := fun x hx4 hc h1 h2 h3 => by
      simp only [BLen.eval, hx4]
      have := Nat.mul_le_mul_right L1 h1; have := Nat.mul_le_mul_right L2 h2
      have := Nat.mul_le_mul_right L3 h3; omega
    exact ⟨h a (Nat.eq_of_beq_eq_true ha0) (le_natMaxB_left _ _) (le_natMaxB_left _ _)
        (le_natMaxB_left _ _) (le_natMaxB_left _ _),
      h b (Nat.eq_of_beq_eq_true hb0) (le_natMaxB_right _ _) (le_natMaxB_right _ _)
        (le_natMaxB_right _ _) (le_natMaxB_right _ _)⟩

theorem BLen.eval_join_left {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (a b : BLen) :
    a.eval L1 L2 L3 L4 ≤ (a.join b).eval L1 L2 L3 L4 :=
  (blen_eval_join_lr hsum a b).1

theorem BLen.eval_join_right {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (a b : BLen) :
    b.eval L1 L2 L3 L4 ≤ (a.join b).eval L1 L2 L3 L4 :=
  (blen_eval_join_lr hsum a b).2

/-- Base-sort byte-length shape (`BLen` on `.pbytes` and `.bytes`, `Unit` on other sorts). -/
@[reducible, expose] def BaseLev : AtomicSort → Type
  | .pbytes _ => BLen
  | .bytes _ => BLen
  | _ => Unit

@[expose] def baseLevConst (b : BLen) : (s : AtomicSort) → BaseLev s
  | .pbytes _ => b
  | .bytes _ => b
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey
  | .plain | .pt | .ghostSt | .binSt => ()

@[expose] def baseLevJoin : (s : AtomicSort) → BaseLev s → BaseLev s → BaseLev s
  | .pbytes _, a, b => a.join b
  | .bytes _, a, b => a.join b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => ()

@[expose] def baseLevNormL4 : (s : AtomicSort) → BaseLev s → BaseLev s
  | .pbytes _, b => b.normL4
  | .bytes _, b => b.normL4
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _
  | .fin _, _ | .pk, _ | .idKey, _ | .plain, _ | .pt, _ | .ghostSt, _ | .binSt, _ => ()

@[expose] def baseLevLeB : (s : AtomicSort) → BaseLev s → BaseLev s → Bool
  | .pbytes _, a, b => a.leB b
  | .bytes _, a, b => a.leB b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => true

/-- Per-type byte-length shape tree (`BLen` on `.pbytes` and `.bytes`, `Unit` on other leaves). -/
@[reducible, expose] def TyLev : Ty pqAtomicSig → Type
  | .base s => BaseLev s
  | .unit => Unit
  | .bool => Unit
  | .nat => Bool
  | .opt t => TyLev t
  | .prod t u => TyLev t × TyLev u
  | .sum t u => TyLev t × TyLev u
  | .list t => TyLev t
  | .tbl t => TyLev t

@[expose] def tyLevConst (b : BLen) : (t : Ty pqAtomicSig) → TyLev t
  | .base s => baseLevConst b s
  | .unit | .bool => ()
  | .nat => false
  | .opt t => tyLevConst b t
  | .prod t u => (tyLevConst b t, tyLevConst b u)
  | .sum t u => (tyLevConst b t, tyLevConst b u)
  | .list t => tyLevConst b t
  | .tbl t => tyLevConst b t

@[expose] def tyLevJoin : (t : Ty pqAtomicSig) → TyLev t → TyLev t → TyLev t
  | .base s, a, b => baseLevJoin s a b
  | .unit, _, _ | .bool, _, _ => ()
  | .nat, a, b => a && b
  | .opt t, a, b => tyLevJoin t a b
  | .prod t u, a, b => (tyLevJoin t a.1 b.1, tyLevJoin u a.2 b.2)
  | .sum t u, a, b => (tyLevJoin t a.1 b.1, tyLevJoin u a.2 b.2)
  | .list t, a, b => tyLevJoin t a b
  | .tbl t, a, b => tyLevJoin t a b

@[expose] def tyLevNormL4 : (t : Ty pqAtomicSig) → TyLev t → TyLev t
  | .base s, a => baseLevNormL4 s a
  | .unit, _ | .bool, _ => ()
  | .nat, b => b
  | .opt t, a => tyLevNormL4 t a
  | .prod t u, a => (tyLevNormL4 t a.1, tyLevNormL4 u a.2)
  | .sum t u, a => (tyLevNormL4 t a.1, tyLevNormL4 u a.2)
  | .list t, a => tyLevNormL4 t a
  | .tbl t, a => tyLevNormL4 t a

@[expose] def tyLevLeB : (t : Ty pqAtomicSig) → TyLev t → TyLev t → Bool
  | .base s, a, b => baseLevLeB s a b
  | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => !b || a
  | .opt t, a, b => tyLevLeB t a b
  | .prod t u, a, b => tyLevLeB t a.1 b.1 && tyLevLeB u a.2 b.2
  | .sum t u, a, b => tyLevLeB t a.1 b.1 && tyLevLeB u a.2 b.2
  | .list t, a, b => tyLevLeB t a b
  | .tbl t, a, b => tyLevLeB t a b

/-- Base sorts allowed in `Auth.sig` (fixed-width bitvectors/words + `pbytes` + `bytes`). -/
@[expose] def auSigBaseOk : AtomicSort → Bool
  | .pbytes _ | .bytes _ | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 => true
  | _ => false

/-- Type free of `.list` and `.tbl` (holds on all reached `AtomicPureOp` domains/codomains). -/
@[expose] def auSigFlatTy : Ty pqAtomicSig → Bool
  | .base s => auSigBaseOk s
  | .unit | .bool | .nat => true
  | .opt t => auSigFlatTy t
  | .prod t u | .sum t u => auSigFlatTy t && auSigFlatTy u
  | .list _ | .tbl _ => false

@[expose] def tyNodeCnt : Ty pqAtomicSig → ℕ
  | .base _ | .unit | .bool | .nat | .list _ | .tbl _ => 1
  | .opt t => tyNodeCnt t + 1
  | .prod t u | .sum t u => tyNodeCnt t + tyNodeCnt u + 1

/-- Semantic meaning of `TyLev`: every `.pbytes`/`.bytes` leaf has byte length `≤ b.eval L1 L2 L3 L4`,
and every base sort satisfies `auSigBaseOk`. -/
@[expose] def ValLev (L1 L2 L3 L4 : ℕ) : (t : Ty pqAtomicSig) → TyLev t → t.denote → Prop
  | .base (.pbytes _), b, v => List.length v ≤ b.eval L1 L2 L3 L4
  | .base (.bytes _), b, v => List.length v ≤ b.eval L1 L2 L3 L4
  | .base s, _, _ => auSigBaseOk s = true
  | .unit, _, _ => True
  | .bool, _, _ => True
  | .nat, b, v => b = true → v < 2 ^ 200
  | .opt _, _, none => True
  | .opt t, sh, some x => ValLev L1 L2 L3 L4 t sh x
  | .prod t u, sh, v => ValLev L1 L2 L3 L4 t sh.1 v.1 ∧ ValLev L1 L2 L3 L4 u sh.2 v.2
  | .sum t _, sh, .inl x => ValLev L1 L2 L3 L4 t sh.1 x
  | .sum _ u, sh, .inr y => ValLev L1 L2 L3 L4 u sh.2 y
  | .list t, sh, xs => ∀ x ∈ xs, ValLev L1 L2 L3 L4 t sh x
  | .tbl t, sh, f => ∀ i, ValLev L1 L2 L3 L4 t sh (f i)

/-- Context of `TyLev` shapes. -/
inductive EnvLevShp : List (Ty pqAtomicSig) → Type
  | nil : EnvLevShp []
  | cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
      TyLev t → EnvLevShp Γ → EnvLevShp (t :: Γ)

private abbrev econs {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (s : TyLev t) (sh : EnvLevShp Γ) : EnvLevShp (t :: Γ) :=
  EnvLevShp.cons (t := t) s sh

@[expose] def EnvLevShp.get : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Var Γ t → TyLev t
  | _, _, .cons s _, .zero => s
  | _, _, .cons _ sh, .succ v => sh.get v

@[expose] def EnvLev (L1 L2 L3 L4 : ℕ) : {Γ : List (Ty pqAtomicSig)} →
    EnvLevShp Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons s sh, .cons x ρ => ValLev L1 L2 L3 L4 t s x ∧ EnvLev L1 L2 L3 L4 sh ρ

theorem envLev_get {L1 L2 L3 L4 : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvLevShp Γ) (ρ : Env Γ)
      (v : Var Γ t), EnvLev L1 L2 L3 L4 sh ρ → ValLev L1 L2 L3 L4 t (sh.get v) (ρ.get v)
  | _ :: _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ sh, .cons _ ρ, .succ v, h => envLev_get sh ρ v h.2

theorem valLev_join_left {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t) {v : t.denote},
      ValLev L1 L2 L3 L4 t a v → ValLev L1 L2 L3 L4 t (tyLevJoin t a b) v
  | .base s, a, b, v, h => by
      cases s <;> first | exact h | exact le_trans h (BLen.eval_join_left hsum a b)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, a, b, _, h => fun hab => h ((Bool.and_eq_true a b).mp hab).1
  | .opt _, _, _, none, _ => trivial
  | .opt t, a, b, some _, h => valLev_join_left hsum t a b h
  | .prod t u, a, b, _, h => ⟨valLev_join_left hsum t a.1 b.1 h.1, valLev_join_left hsum u a.2 b.2 h.2⟩
  | .sum t _, a, b, .inl _, h => valLev_join_left hsum t a.1 b.1 h
  | .sum _ u, a, b, .inr _, h => valLev_join_left hsum u a.2 b.2 h
  | .list t, a, b, _, h => fun x hx => valLev_join_left hsum t a b (h x hx)
  | .tbl t, a, b, _, h => fun i => valLev_join_left hsum t a b (h i)

theorem valLev_join_right {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t) {v : t.denote},
      ValLev L1 L2 L3 L4 t b v → ValLev L1 L2 L3 L4 t (tyLevJoin t a b) v
  | .base s, a, b, v, h => by
      cases s <;> first | exact h | exact le_trans h (BLen.eval_join_right hsum a b)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, a, b, _, h => fun hab => h ((Bool.and_eq_true a b).mp hab).2
  | .opt _, _, _, none, _ => trivial
  | .opt t, a, b, some _, h => valLev_join_right hsum t a b h
  | .prod t u, a, b, _, h => ⟨valLev_join_right hsum t a.1 b.1 h.1, valLev_join_right hsum u a.2 b.2 h.2⟩
  | .sum t _, a, b, .inl _, h => valLev_join_right hsum t a.1 b.1 h
  | .sum _ u, a, b, .inr _, h => valLev_join_right hsum u a.2 b.2 h
  | .list t, a, b, _, h => fun x hx => valLev_join_right hsum t a b (h x hx)
  | .tbl t, a, b, _, h => fun i => valLev_join_right hsum t a b (h i)

theorem valLev_of_leB {L1 L2 L3 L4 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t) {v : t.denote},
      tyLevLeB t a b = true → ValLev L1 L2 L3 L4 t a v → ValLev L1 L2 L3 L4 t b v
  | .base s, a, b, v, hle, hv => by
      cases s <;> first | exact hv | exact le_trans hv (BLen.eval_le_of_leB hle L1 L2 L3 L4)
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, a, b, _, hle, hv => fun hb => by subst hb; simp [tyLevLeB] at hle; exact hv hle
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, a, b, some _, hle, hv => valLev_of_leB t a b hle hv
  | .prod t u, a, b, _, hle, hv => by
      simp only [tyLevLeB, Bool.and_eq_true] at hle
      exact ⟨valLev_of_leB t a.1 b.1 hle.1 hv.1, valLev_of_leB u a.2 b.2 hle.2 hv.2⟩
  | .sum t _, a, b, .inl _, hle, hv => by
      simp only [tyLevLeB, Bool.and_eq_true] at hle
      exact valLev_of_leB t a.1 b.1 hle.1 hv
  | .sum _ u, a, b, .inr _, hle, hv => by
      simp only [tyLevLeB, Bool.and_eq_true] at hle
      exact valLev_of_leB u a.2 b.2 hle.2 hv
  | .list t, a, b, _, hle, hv => fun x hx => valLev_of_leB t a b hle (hv x hx)
  | .tbl t, a, b, _, hle, hv => fun i => valLev_of_leB t a b hle (hv i)

theorem valLev_normL4 {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) {v : t.denote},
      ValLev L1 L2 L3 L4 t sh v → ValLev L1 L2 L3 L4 t (tyLevNormL4 t sh) v
  | .base s, sh, v, hv => by
      cases s <;> first | exact hv | exact le_trans hv (BLen.eval_le_normL4 hsum sh)
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, hv => hv
  | .opt _, _, none, _ => trivial
  | .opt t, sh, some _, hv => valLev_normL4 hsum t sh hv
  | .prod t u, sh, _, hv => ⟨valLev_normL4 hsum t sh.1 hv.1, valLev_normL4 hsum u sh.2 hv.2⟩
  | .sum t _, sh, .inl _, hv => valLev_normL4 hsum t sh.1 hv
  | .sum _ u, sh, .inr _, hv => valLev_normL4 hsum u sh.2 hv
  | .list t, sh, _, hv => fun x hx => valLev_normL4 hsum t sh (hv x hx)
  | .tbl t, sh, _, hv => fun i => valLev_normL4 hsum t sh (hv i)

/-- Global intermediate `BLen` ceiling (`4000000 + 2*L1 + 2*L2 + 2*L3 + 4*L4`). -/
@[expose] def BLen.okCap (b : BLen) : Bool :=
  Nat.ble b.c 4000000 && Nat.ble (natMaxB b.k1 (natMaxB b.k2 b.k3) + b.k4) 3

private theorem blen_okCap_parts {b : BLen} (h : b.okCap = true) :
    b.c ≤ 4000000 ∧ b.k1 ≤ 3 ∧ b.k2 ≤ 3 ∧ b.k3 ≤ 3 ∧ b.k4 ≤ 3 ∧
      natMaxB b.k1 (natMaxB b.k2 b.k3) + b.k4 ≤ 3 := by
  simp only [BLen.okCap, Bool.and_eq_true, Nat.ble_eq] at h
  have hM : natMaxB b.k1 (natMaxB b.k2 b.k3) ≤ 3 := by omega
  have h23 : natMaxB b.k2 b.k3 ≤ 3 := le_trans (le_natMaxB_right _ _) hM
  exact ⟨h.1, le_trans (le_natMaxB_left _ _) hM, le_trans (le_natMaxB_left _ _) h23,
    le_trans (le_natMaxB_right _ _) h23, by omega, h.2⟩

theorem BLen.okCap_to_leB {b : BLen} (h : b.okCap = true) :
    b.leB ⟨4000000, 3, 3, 3, 3⟩ = true := by
  obtain ⟨hc, h1, h2, h3, h4, _⟩ := blen_okCap_parts h
  simp only [BLen.leB, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨⟨⟨hc, h1⟩, h2⟩, h3⟩, h4⟩

@[expose] def baseLevCapOk : (s : AtomicSort) → BaseLev s → Bool
  | .pbytes _, b => b.okCap
  | .bytes _, b => b.okCap
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _
  | .fin _, _ | .pk, _ | .idKey, _ | .plain, _ | .pt, _ | .ghostSt, _ | .binSt, _ => true

@[expose] def tyLevCapOk : (t : Ty pqAtomicSig) → TyLev t → Bool
  | .base s, b => baseLevCapOk s b
  | .unit, _ | .bool, _ | .nat, _ => true
  | .opt t, a => tyLevCapOk t a
  | .prod t u, a => tyLevCapOk t a.1 && tyLevCapOk u a.2
  | .sum t u, a => tyLevCapOk t a.1 && tyLevCapOk u a.2
  | .list t, a => tyLevCapOk t a
  | .tbl t, a => tyLevCapOk t a

@[expose] def envLevCapOk : {Γ : List (Ty pqAtomicSig)} → EnvLevShp Γ → Bool
  | [], .nil => true
  | t :: _, .cons s sh => tyLevCapOk t s && envLevCapOk sh

/-- Operator byte-shape transfer (`none` rejects unreached composite/wire ops or oversized blobs). -/
@[expose] def evalOpLevRaw : (o : AtomicPureOp) → TyLev (pqAtomicOps.dom o) →
    Option (TyLev (pqAtomicOps.cod o))
  | .pbytesLit _ v, _ => some (.const v.length)
  | .bytesLit _ v, _ => some (.const v.length)
  | .pbytesCat _ _, s => some (s.1.add s.2)
  | .bytesCat _ _, s => some (s.1.add s.2)
  | .pbytesCons _ _, a => some (a.inc 1)
  | .bytesCons _ _, a => some (a.inc 1)
  | .pbytesWiden _ _, a => some a
  | .bytesWiden _ _, a => some a
  | .pbytesTakeK _ k, _ => some (.const k)
  | .bytesTakeK _ k, _ => some (.const k)
  | .pbytesTake _, s => some s.2
  | .bytesTake _, s => some s.2
  | .pbytesDrop _, s => some s.2
  | .bytesDrop _, s => some s.2
  | .pbytesToBytes _, a => some a
  | .bytesToPbytes _, a => some a
  | .bv256ToPbytes32, _ => some (.const 32)
  | .bv256ToBytes32, _ => some (.const 32)
  | .u32BeBytes, _ => some (.const 4)
  | .u64LeBytes, _ => some (.const 8)
  | .bv128ToBytes16, _ => some (.const 16)
  | .bv512ToBytes64, _ => some (.const 64)
  | .bv512ToPbytes64, _ => some (.const 64)
  | .pbVarint, b => if b then some (.const 201) else none
  | .pbytesLen _, b => if b.okCap then some true else none
  | .bytesLen _, b => if b.okCap then some true else none
  | .pu32ToNat, _ | .u8ToNat, _ | .u32ToNat, _ => some true
  | .pbytesEq _ _, _ | .bytesEq _ _, _ | .bytesLtOp _ _, _
  | .pu32Lit _, _ | .pu32OfNat, _ | .pu32Eq, _ | .pu32ToU32, _ | .u32ToPu32, _
  | .u8Lit _, _ | .u8OfNat, _ | .u8Eq, _ | .u8Lt, _
  | .u32Lit _, _ | .u32OfNat, _ | .u32Eq, _ | .u32Lt, _ | .u32Add, _ | .u32Sub, _
  | .u64Lit _, _ | .u64OfNat, _ | .u64Eq, _ | .u64Lt, _ | .u64Add, _ | .u64Sub, _ | .u64Trunc8, _
  | .bytesToU64Le, _
  | .bv128Lit _, _ | .bv128Eq, _ | .bv128Xor, _ | .bytesToBv128, _
  | .bv256Lit _, _ | .bv256Eq, _ | .pbytesToBv256, _ | .bytesToBv256, _
  | .bv512Lit _, _ => some ()
  | _, _ => none

@[expose] def evalOpLev (o : AtomicPureOp) (s : TyLev (pqAtomicOps.dom o)) :
    Option (TyLev (pqAtomicOps.cod o)) :=
  match evalOpLevRaw o s with
  | some s' => if tyLevCapOk (pqAtomicOps.cod o) s' then some s' else none
  | none => none

theorem evalOpLev_unfold {o : AtomicPureOp} {s : TyLev (pqAtomicOps.dom o)}
    {s' : TyLev (pqAtomicOps.cod o)} (h : evalOpLev o s = some s') :
    evalOpLevRaw o s = some s' ∧ tyLevCapOk (pqAtomicOps.cod o) s' = true := by
  dsimp only [evalOpLev] at h
  rcases hr : evalOpLevRaw o s with _ | r <;> simp [hr] at h
  exact ⟨h.2 ▸ rfl, h.2 ▸ h.1⟩

theorem evalOpLev_flat {o : AtomicPureOp} {s : TyLev (pqAtomicOps.dom o)}
    {s' : TyLev (pqAtomicOps.cod o)} (h : evalOpLev o s = some s') :
    auSigFlatTy (pqAtomicOps.dom o) = true ∧ auSigFlatTy (pqAtomicOps.cod o) = true ∧
      tyNodeCnt (pqAtomicOps.dom o) ≤ 8 ∧ tyNodeCnt (pqAtomicOps.cod o) ≤ 8 := by
  have ⟨hr, _⟩ := evalOpLev_unfold h
  cases o <;>
    first
    | (solve | cases hr)
    | (dsimp [auSigFlatTy, auSigBaseOk, tyNodeCnt, pqAtomicOps, atomicPureOps, AtomicPureOp.dom,
         AtomicPureOp.cod, PB, ReductionDsl.B, ReductionDsl.PU32, ReductionDsl.U8, ReductionDsl.U32,
         ReductionDsl.U64, ReductionDsl.BV128, ReductionDsl.BV256, ReductionDsl.BV512]; decide)

theorem evalOpLev_sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194) (o : AtomicPureOp)
    (s : TyLev (pqAtomicOps.dom o)) {s' : TyLev (pqAtomicOps.cod o)}
    (ho0 : evalOpLev o s = some s') (v : (pqAtomicOps.dom o).denote)
    (hv : ValLev L1 L2 L3 L4 (pqAtomicOps.dom o) s v) :
    ValLev L1 L2 L3 L4 (pqAtomicOps.cod o) s' (pqAtomicOps.eval o v) := by
  have ⟨ho, _⟩ := evalOpLev_unfold ho0
  cases o with
  | pbytesLit _ _ | bytesLit _ _ =>
      cases ho
      dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB,
        ReductionDsl.B]
      rw [BLen.eval_const]
  | pbytesCat _ _ | bytesCat _ _ =>
      cases ho; dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
        AtomicPureOp.eval, PB, ReductionDsl.B] at hv ⊢
      rw [List.length_append, BLen.eval_add]; exact Nat.add_le_add hv.1 hv.2
  | pbytesCons _ _ | bytesCons _ _ =>
      cases ho; dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
        AtomicPureOp.eval, PB, ReductionDsl.B] at hv ⊢
      rw [List.length_cons, BLen.eval_inc]; exact Nat.add_le_add_right hv 1
  | pbytesWiden _ _ | bytesWiden _ _ => cases ho; exact hv
  | pbytesTakeK _ _ | bytesTakeK _ _ =>
      cases ho
      dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB,
        ReductionDsl.B]
      rw [BLen.eval_const]; exact List.length_take_le _ _
  | pbytesTake _ | bytesTake _ =>
      cases ho; exact le_trans (List.length_take_le' v.1 v.2) hv.2
  | pbytesDrop _ | bytesDrop _ =>
      cases ho; simp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
        AtomicPureOp.eval, PB, ReductionDsl.B, List.length_drop] at hv ⊢
      exact le_trans (Nat.sub_le _ _) hv.2
  | pbytesToBytes _ | bytesToPbytes _ =>
      cases ho
      dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
        AtomicPureOp.eval, PB, ReductionDsl.B] at hv ⊢
      simpa [CryptoVerification.E2E.ofU8, CryptoVerification.E2E.toU8] using hv
  | bv256ToPbytes32 | bv256ToBytes32 | u32BeBytes | u64LeBytes
  | bv128ToBytes16 | bv512ToBytes64 | bv512ToPbytes64 =>
      cases ho
      dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB,
        ReductionDsl.B, CryptoGames.HMAC.toBEBytes, CryptoVerification.LibsignalSpqrV1.coinBytes,
        ReductionDsl.toLEBytes, CryptoVerification.LibsignalAesCbc.toLEBytes]
      rw [BLen.eval_const]; simp [SignalPqxdh.word256ToBytes]
  | pbVarint =>
      dsimp only [evalOpLevRaw] at ho; rcases hs : (s : Bool) with _ | _ <;> simp [hs] at ho
      subst ho
      have hbits := Computational.Proofs.WordRAM.Compile.CodeSizeReq.bits_le_of_lt_two_pow
        (by decide : 0 < 200) (hv hs)
      have hlen := Computational.Proofs.ReductionDsl.AtomicSizeHonest.pbVarint_length_le_bits (v : ℕ)
      dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
      rw [BLen.eval_const]; exact le_trans hlen (Nat.add_le_add_right hbits 1)
  | pbytesLen _ | bytesLen _ =>
      dsimp only [evalOpLevRaw] at ho; rcases hcap : s.okCap with _ | _ <;> simp [hcap] at ho
      subst ho; intro _
      have hle := le_trans hv (BLen.eval_le_of_leB (BLen.okCap_to_leB hcap) L1 L2 L3 L4)
      simp only [BLen.eval] at hle; change List.length v < 2 ^ 200; omega
  | pu32ToNat => cases ho; intro _; exact lt_trans (v : UInt32).toBitVec.isLt (by decide)
  | u8ToNat => cases ho; intro _; exact lt_trans (v : BitVec 8).isLt (by decide)
  | u32ToNat => cases ho; intro _; exact lt_trans (v : BitVec 32).isLt (by decide)
  | _ =>
      simp [evalOpLevRaw] at ho
      try simp [ValLev, auSigBaseOk, pqAtomicOps, atomicPureOps, AtomicPureOp.cod,
        ReductionDsl.PU32, ReductionDsl.U8, ReductionDsl.U32, ReductionDsl.U64,
        ReductionDsl.BV128, ReductionDsl.BV256, ReductionDsl.BV512]

/-- Symbolic-free expression byte-shape evaluator (`2`-step fixed point on `foldrB`). -/
@[expose] def evalExprLev : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Expr pqAtomicOps Γ t → Option (TyLev t)
  | _, _, sh, .var v => some (sh.get v)
  | _, _, _, .unit | _, _, _, .bool _ => some ()
  | _, _, _, .nat _ => some false
  | _, .opt t, _, .none => some (tyLevConst (.const 0) t)
  | _, .list t, _, .nil => some (tyLevConst (.const 0) t)
  | _, _, sh, .add a b | _, _, sh, .sub a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some _, some _ => some false
      | _, _ => none
  | _, _, sh, .lt a b | _, _, sh, .eqN a b | _, _, sh, .and a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some _, some _ => some ()
      | _, _ => none
  | _, _, sh, .mulK _ a | _, _, sh, .divK _ a | _, _, sh, .modK _ a | _, _, sh, .len a =>
      match evalExprLev sh a with
      | some _ => some false
      | none => none
  | _, _, sh, .not a =>
      match evalExprLev sh a with
      | some _ => some ()
      | none => none
  | _, _, sh, .pair a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some sa, some sb => some (sa, sb)
      | _, _ => none
  | _, _, sh, .fst a =>
      match evalExprLev sh a with
      | some s => some s.1
      | none => none
  | _, _, sh, .snd a =>
      match evalExprLev sh a with
      | some s => some s.2
      | none => none
  | _, .sum _ u, sh, .inl a =>
      match evalExprLev sh a with
      | some sa => some (sa, tyLevConst (.const 0) u)
      | none => none
  | _, .sum t _, sh, .inr b =>
      match evalExprLev sh b with
      | some sb => some (tyLevConst (.const 0) t, sb)
      | none => none
  | _, _, sh, .some (t := t0) a =>
      match evalExprLev sh a with
      | some sa => some (sa : TyLev (.opt t0))
      | none => none
  | _, t, sh, .ite c a b =>
      match evalExprLev sh c, evalExprLev sh a, evalExprLev sh b with
      | some _, some sa, some sb => some (tyLevJoin t sa sb)
      | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprLev sh e with
      | some se =>
          match evalExprLev sh n, evalExprLev (EnvLevShp.cons (t := t0) se sh) s with
          | some sn, some ss => some (tyLevJoin t sn ss)
          | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprLev sh e with
      | some se =>
          match evalExprLev (.cons se.1 sh) l, evalExprLev (.cons se.2 sh) r with
          | some sl, some sr => some (tyLevJoin t sl sr)
          | _, _ => none
      | none => none
  | _, _, sh, .letE e b =>
      match evalExprLev sh e with
      | some se => evalExprLev (.cons se sh) b
      | none => none
  | _, _, sh, .op o a =>
      match evalExprLev sh a with
      | some sa => evalOpLev o sa
      | none => none
  | _, .list t, sh, .cons x l =>
      match evalExprLev sh x, evalExprLev sh l with
      | some sx, some sl =>
          let sx' := tyLevNormL4 t sx
          if tyLevCapOk t sx' then some (tyLevJoin t sx' sl) else none
      | _, _ => none
  | _, _, sh, .take n l =>
      match evalExprLev sh n, evalExprLev sh l with
      | some _, some sl => some sl
      | _, _ => none
  | _, .list t, sh, .appendL _ a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some sa, some sb => some (tyLevJoin t sa sb)
      | _, _ => none
  | _, _, sh, .findB (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some (sl : TyLev (.opt t0))
          | none => none
      | none => none
  | _, _, sh, .anyB (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, sh, .mapB (t := t0) (u := u0) _ l f =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (EnvLevShp.cons (t := t0) sl sh) f with
          | some sf => some (sf : TyLev (.list u0))
          | none => none
      | none => none
  | _, t, sh, .foldrB (t := t0) _ l z f =>
      match evalExprLev sh l, evalExprLev sh z with
      | some sl, some sz =>
          match evalExprLev (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with
          | some s1 =>
              let inv := tyLevJoin t sz s1
              match evalExprLev (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with
              | some s2 => if tyLevLeB t s2 inv then some inv else none
              | none => none
          | none => none
      | _, _ => none
  | _, _, sh, .tconst (t := t0) a =>
      match evalExprLev sh a with
      | some sa => some (sa : TyLev (.tbl t0))
      | none => none
  | _, _, sh, .tget m i =>
      match evalExprLev sh m, evalExprLev sh i with
      | some sm, some _ => some sm
      | _, _ => none
  | _, .tbl t, sh, .tset m i a =>
      match evalExprLev sh m, evalExprLev sh i, evalExprLev sh a with
      | some sm, some _, some sa => some (tyLevJoin t sm sa)
      | _, _, _ => none

local macro "esplit " h:ident " : " sh:term ", " e:term " => " x:ident " at " t:ident : tactic =>
  `(tactic| opt_split $h : evalExprLev $sh $e => $x at $t)

theorem evalExprLev_sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (sh : EnvLevShp Γ) {s : TyLev t} (ρ : Env Γ),
      evalExprLev sh e = some s → EnvLev L1 L2 L3 L4 sh ρ →
        ValLev L1 L2 L3 L4 t s (e.eval ρ) := by
  intro Γ t e; induction e with
  | var v => intro sh _ ρ he hρ; some_eq he; exact envLev_get sh ρ v hρ
  | unit | bool _ | none | lt _ _ _ _ | eqN _ _ _ _ | and _ _ _ _ | not _ _ | anyB _ _ _ _ _ =>
      intro _ _ _ _ _; trivial
  | nat _ => intro _ _ _ he _; some_eq he; intro h; cases h
  | nil => intro _ _ _ _ _ _ hx; nomatch hx
  | add a b _ _ | sub a b _ _ =>
      intro sh _ _ he _; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he; some_eq he; intro h; cases h
  | mulK _ a _ | divK _ a _ | modK _ a _ | len a _ =>
      intro sh _ _ he _; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; some_eq he; intro h; cases h
  | pair a b iha ihb =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he; some_eq he
      exact ⟨iha sh ρ ha hρ, ihb sh ρ hb hρ⟩
  | fst a iha =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; some_eq he; exact (iha sh ρ ha hρ).1
  | snd a iha =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; some_eq he; exact (iha sh ρ ha hρ).2
  | inl a iha | inr a iha | some a iha =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; some_eq he; exact iha sh ρ ha hρ
  | ite c a b _ iha ihb =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit hc : sh, c => sc at he; esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he
      some_eq he; simp only [Expr.eval]
      split <;> [exact valLev_join_left hsum _ sa sb (iha sh ρ ha hρ);
        exact valLev_join_right hsum _ sa sb (ihb sh ρ hb hρ)]
  | @caseOpt _ t0 _ e n s0 ihe ihn ihs =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit he0 : sh, e => se at he; esplit hn : sh, n => sn at he
      esplit hs : econs (t := t0) se sh, s0 => ss at he; some_eq he
      have hve := ihe sh ρ he0 hρ; simp only [Expr.eval]
      rcases hx : e.eval ρ with _ | x
      · exact valLev_join_left hsum _ sn ss (ihn sh ρ hn hρ)
      · rw [hx] at hve; exact valLev_join_right hsum _ sn ss (ihs _ (.cons x ρ) hs ⟨hve, hρ⟩)
  | caseSum e l r ihe ihl ihr =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit he0 : sh, e => se at he; esplit hl : .cons se.1 sh, l => sl at he
      esplit hr : .cons se.2 sh, r => sr at he; some_eq he
      have hve := ihe sh ρ he0 hρ; simp only [Expr.eval]
      rcases hx : e.eval ρ with x | y <;> rw [hx] at hve
      · exact valLev_join_left hsum _ sl sr (ihl _ (.cons x ρ) hl ⟨hve, hρ⟩)
      · exact valLev_join_right hsum _ sl sr (ihr _ (.cons y ρ) hr ⟨hve, hρ⟩)
  | letE e b ihe ihb =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit he0 : sh, e => se at he; exact ihb _ (.cons (e.eval ρ) ρ) he ⟨ihe sh ρ he0 hρ, hρ⟩
  | op o a iha =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; exact evalOpLev_sound hL200 o sa he (a.eval ρ) (iha sh ρ ha hρ)
  | @cons _ t0 x l ihx ihl =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit hx : sh, x => sx at he; esplit hl : sh, l => sl at he
      bool_split hcx : tyLevCapOk t0 (tyLevNormL4 t0 sx) at he; some_eq he; intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact valLev_join_left hsum t0 _ sl (valLev_normL4 hsum t0 sx (ihx sh ρ hx hρ))
      · exact valLev_join_right hsum t0 _ sl (ihl sh ρ hl hρ y hy')
  | take n l _ ihl =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit hn : sh, n => sn at he; esplit hl : sh, l => sl at he
      some_eq he; intro y hy; exact ihl sh ρ hl hρ y (List.mem_of_mem_take hy)
  | @appendL _ t0 K a b iha ihb =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he; some_eq he; intro y hy
      rcases List.mem_append.mp (List.mem_of_mem_take hy) with hy' | hy'
      · exact valLev_join_left hsum t0 sa sb (iha sh ρ ha hρ y hy')
      · exact valLev_join_right hsum t0 sa sb (ihb sh ρ hb hρ y hy')
  | @findB _ t0 K l p ihl _ =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hp : econs (t := t0) sl sh, p => sp at he; some_eq he
      have hvl := ihl sh ρ hl hρ; simp only [Expr.eval]
      rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
      · trivial
      · exact hvl v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | @mapB _ t0 u0 K l f ihl ihf =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hf : econs (t := t0) sl sh, f => sf at he; some_eq he
      intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ihf _ (.cons x ρ) hf ⟨ihl sh ρ hl hρ x (List.mem_of_mem_take hx), hρ⟩
  | @foldrB _ t0 u0 K l z f ihl ihz ihf =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hz : sh, z => sz at he
      esplit hf1 : econs (t := t0) sl (.cons sz sh), f => s1 at he; set inv := tyLevJoin u0 sz s1
      esplit hf2 : econs (t := t0) sl (.cons inv sh), f => s2 at he
      bool_split hle : tyLevLeB u0 s2 inv at he; some_eq he
      have hvl := ihl sh ρ hl hρ; have hvz := valLev_join_left hsum u0 sz s1 (ihz sh ρ hz hρ)
      suffices ∀ ys : List _, (∀ x ∈ ys, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x) →
          ValLev L1 L2 L3 L4 u0 inv (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) from
        this ((l.eval ρ).take K) (fun x hx => hvl x (List.mem_of_mem_take hx))
      intro ys; induction ys with
      | nil => intro _; exact hvz
      | cons y ys ih =>
          intro hys; exact valLev_of_leB u0 s2 inv hle
            (ihf _ (.cons y (.cons _ ρ)) hf2 ⟨hys y List.mem_cons_self, ih (fun x hx => hys x (List.mem_cons_of_mem y hx)), hρ⟩)
  | tconst a iha =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; some_eq he; intro _; exact iha sh ρ ha hρ
  | tget m i ihm _ =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit hm : sh, m => sm at he; esplit hi : sh, i => si at he; some_eq he; exact ihm sh ρ hm hρ _
  | @tset _ t0 m i a ihm _ iha =>
      intro sh _ ρ he hρ; dsimp only [evalExprLev] at he
      esplit hm : sh, m => sm at he; esplit hi : sh, i => si at he; esplit ha : sh, a => sa at he
      some_eq he; intro j; simp only [Expr.eval]
      split <;> [exact valLev_join_right hsum t0 sm sa (iha sh ρ ha hρ);
        exact valLev_join_left hsum t0 sm sa (ihm sh ρ hm hρ j)]

/-- Output `TyLev` byte-cap of `pqAuthSigAndDdhIface` oracle answers (`spqrSendCap` on
`spqrInitSend`, `932068` on `spqrInitRecv` / `aeadEnc` / `aeadDec`, and `14564` on fixed tags). -/
@[expose] def queryOutLevCap (spqrSendCap : ℕ) : pqAuthSigAndDdhIface.Tag → ℕ
  | .inl (.inr (.spqrInitSend _ _)) => spqrSendCap
  | .inl (.inr (.spqrInitRecv _ _)) | .inl (.inr (.aeadEnc _ _ _))
  | .inl (.inr (.aeadDec _ _ _)) => 932068
  | .inl (.inl .kemKeyGen) | .inl (.inl .kemEncaps) => 29128
  | _ => 14564

@[expose] def queryOutLev (spqrSendCap : ℕ) (g : pqAuthSigAndDdhIface.Tag) :
    TyLev (pqAuthSigAndDdhIface.cod g) :=
  tyLevConst (.const (queryOutLevCap spqrSendCap g)) (pqAuthSigAndDdhIface.cod g)

/-- Query-argument `BLen` checker:
* Always checks `AuthSpqrKeyGuard` (`≤ 32`B on `spqrInitSend` `(k, r)` and `spqrInitRecv` `k`),
  and that all variable-width query arguments have `normL4` bounded by `(1000000, 0, 0, 0, 2)`
  (giving `AuthSigDdhArgLen (1000000 + 2 * L4)` at all `n`), plus `pt`/`ct`/`spqrRecv msg` `normL4`
  bounded by `(0, 0, 0, 0, 1)` (giving `AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` whenever
  `L4 ≤ 2 ^ 17`).
* When `tight = true`, ALSO checks `mk.leB ⟨16384, 0, 0, 0, 0⟩` and `ad.normL4.leB ⟨65000, 0, 0, 0, 1⟩`
  on `aeadEnc` and `aeadDec` (giving `AuSigShortDom` whenever `L1 + L2 + L3 ≤ L4 ≤ 2 ^ 17`). -/
@[expose] def qArgLevChk (tight : Bool) :
    (g : pqAuthSigAndDdhIface.Tag) → TyLev (pqAuthSigAndDdhIface.dom g) → Bool
  | .inl (.inl (.sigSign _)), (_, (bm, _)) => bm.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inl (.inl (.sigVerify _)), (_, (bm, _)) => bm.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inl (.inl (.hkdfDerive96 _)), bm => bm.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inl (.inl _), _ => true
  | .inl (.inr (.spqrInitSend _ _)), (bk, br) =>
      bk.leB (.const 32) && br.leB (.const 32)
  | .inl (.inr (.spqrInitRecv _ _)), (bk, bm) =>
      bk.leB (.const 32) && bm.normL4.leB ⟨0, 0, 0, 0, 1⟩
  | .inl (.inr (.deriveMsgKeys _)), (_, bs) =>
      bs.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inl (.inr (.aeadEnc _ _ _)), (bmk, (bad, bpt)) =>
      bad.normL4.leB ⟨1000000, 0, 0, 0, 2⟩ && bpt.normL4.leB ⟨0, 0, 0, 0, 1⟩ &&
        (!tight || (bmk.1.leB (.const 16384) && bmk.2.1.leB (.const 16384) &&
          bmk.2.2.leB (.const 16384) && bad.normL4.leB ⟨65000, 0, 0, 0, 1⟩))
  | .inl (.inr (.aeadDec _ _ _)), (bmk, (bad, bct)) =>
      bad.normL4.leB ⟨1000000, 0, 0, 0, 2⟩ && bct.normL4.leB ⟨0, 0, 0, 0, 1⟩ &&
        (!tight || (bmk.1.leB (.const 16384) && bmk.2.1.leB (.const 16384) &&
          bmk.2.2.leB (.const 16384) && bad.normL4.leB ⟨65000, 0, 0, 0, 1⟩))
  | .inl (.inr _), _ => true
  | .inr (.inl _), bm => bm.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inr (.inr ()), _ => true

/-- Symbolic-free computation byte-shape evaluator + query-argument checker (`2`-step fixed point on
`iter` and `foldM`). -/
@[expose] def evalCompLev (spqrSendCap : ℕ) (tight : Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Option (TyLev t)
  | _, _, sh, .ret e => evalExprLev sh e
  | _, _, sh, .bind c k =>
      match evalCompLev spqrSendCap tight sh c with
      | some sc => evalCompLev spqrSendCap tight (.cons sc sh) k
      | none => none
  | _, t, sh, .ite b c d =>
      match evalExprLev sh b, evalCompLev spqrSendCap tight sh c,
          evalCompLev spqrSendCap tight sh d with
      | some _, some sc, some sd => some (tyLevJoin t sc sd)
      | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLev spqrSendCap tight sh n,
              evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) se sh) s with
          | some sn, some ss => some (tyLevJoin t sn ss)
          | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLev spqrSendCap tight (.cons se.1 sh) l,
              evalCompLev spqrSendCap tight (.cons se.2 sh) r with
          | some sl, some sr => some (tyLevJoin t sl sr)
          | _, _ => none
      | none => none
  | _, _, sh, .sample s e =>
      match evalExprLev sh e with
      | some _ => some (tyLevConst (.const 0) (pqAuthSigAndDdhIface.smp.sTy s))
      | none => none
  | _, _, sh, .query g e =>
      match evalExprLev sh e with
      | some se =>
          if qArgLevChk tight g se then some (queryOutLev spqrSendCap g) else none
      | none => none
  | _, t, sh, .iter _ e body =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLev spqrSendCap tight (.cons se sh) body with
          | some s1 =>
              let inv := tyLevJoin t se s1
              match evalCompLev spqrSendCap tight (.cons inv sh) body with
              | some s2 => if tyLevLeB t s2 inv then some inv else none
              | none => none
          | none => none
      | none => none
  | _, _, sh, .findM (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some (sl : TyLev (.opt t0))
          | none => none
      | none => none
  | _, _, sh, .anyM (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, sh, .mapM (t := t0) (u := u0) _ l f =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) f with
          | some sf => some (sf : TyLev (.list u0))
          | none => none
      | none => none
  | _, _, sh, .consumeFirstM (t := t0) _ l p mk =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p,
              evalExprLev (EnvLevShp.cons (t := t0) sl sh) mk with
          | some _, some sm => some ((), tyLevJoin t0 (sl : TyLev t0) sm)
          | _, _ => none
      | none => none
  | _, b, sh, .foldM (t := t0) _ l z f =>
      match evalExprLev sh l, evalExprLev sh z with
      | some sl, some sz =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with
          | some s1 =>
              let inv := tyLevJoin b sz s1
              match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with
              | some s2 => if tyLevLeB b s2 inv then some inv else none
              | none => none
          | none => none
      | _, _ => none

/-! ### §1b. Soundness of `evalCompLev`, `NatLN` / `compFitsW` -/

private def layOnlyPbytes : {t : Ty pqAtomicSig} →
    Computational.Proofs.WordRAM.Native.Layout.Lay t → Bool
  | _, .unit | _, .bool => true
  | _, .base s _ => match (s : AtomicSort) with | .pbytes _ => true | _ => false
  | _, .opt L => layOnlyPbytes L
  | _, .prod L M | _, .sum L M => layOnlyPbytes L && layOnlyPbytes M
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => false

private theorem valLev_const_of_layOnlyPbytes (L1 L2 L3 L4 K : ℕ) :
    ∀ {t : Ty pqAtomicSig} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t),
      layOnlyPbytes L = true → ∀ (v : t.denote),
      (layEnc sEnc L v).length ≤ K * 9 → ValLev L1 L2 L3 L4 t (tyLevConst (.const K) t) v
  | _, .unit, _, _, _ | _, .bool, _, _, _ => trivial
  | _, .base s fr, h, v, hlen => by
      change AtomicSort at s
      cases s <;> simp [layOnlyPbytes] at h
      rename_i k
      have hs : (sEnc (S := pqAtomicSig) (AtomicSort.pbytes k) v).length = List.length v * 9 + 1 :=
        sEnc_pbytes_len k v
      simp only [layEnc] at hlen
      dsimp only [ValLev, tyLevConst, baseLevConst]
      rw [BLen.eval_const]
      omega
  | _, .opt _, _, none, _ => trivial
  | _, .opt L, h, some a, hlen =>
      valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K L h a
        (le_trans (by simp [layEnc]) hlen)
  | _, .prod L M, h, v, hlen => by
      dsimp only [layOnlyPbytes] at h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      exact ⟨valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K L h1 v.1
          (le_trans (by simp [layEnc]) hlen),
        valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K M h2 v.2
          (le_trans (by simp [layEnc]) hlen)⟩
  | _, .sum L _, h, .inl a, hlen => by
      dsimp only [layOnlyPbytes] at h
      exact valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K L ((Bool.and_eq_true _ _).mp h).1 a
        (le_trans (by simp [layEnc]) hlen)
  | _, .sum _ M, h, .inr b, hlen => by
      dsimp only [layOnlyPbytes] at h
      exact valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K M ((Bool.and_eq_true _ _).mp h).2 b
        (le_trans (by simp [layEnc]) hlen)
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ | _, .tag _, h, _, _ => by
      simp [layOnlyPbytes] at h

theorem queryOutLev_sound {L1 L2 L3 L4 spqrSendCap : ℕ}
    {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hy : nativeAnsAG pqAuthSigDdhAnsBridge capG g x y) :
    ValLev L1 L2 L3 L4 (pqAuthSigAndDdhIface.cod g) (queryOutLev spqrSendCap g) y := by
  have hc := hAll g
  have hLay : layOnlyPbytes (pqAuthSigDdhAnsBridge.codLay g) = true := by
    dsimp only [pqAuthSigDdhAnsBridge,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthSigDdhCodLay,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.msgKeysLay,
      Computational.Proofs.WordRAM.Native.PqLay.ptagLay,
      Computational.Proofs.WordRAM.Native.PqLay.pbLay]
    rcases g with (pt | ft) | (m | ⟨⟩)
    · cases pt <;> rfl
    · cases ft <;> rfl
    · rfl
    · rfl
  have hCap : capG g ≤ queryOutLevCap spqrSendCap g * 9 := by
    rcases g with (pt | ft) | (m | ⟨⟩)
    · cases pt <;> (dsimp only [auAuthSigDdhCapG, auPTagCapG, queryOutLevCap] at hc ⊢; omega)
    · cases ft with
      | spqrInitSend p c => exact hSend p c
      | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
          dsimp only [auAuthSigDdhCapG, auPTagCapG, authAnsCap, queryOutLevCap] at hc ⊢; omega
      | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
          dsimp only [auAuthSigDdhCapG, auPTagCapG, queryOutLevCap] at hc ⊢; omega
    · dsimp only [auAuthSigDdhCapG, queryOutLevCap] at hc ⊢; omega
    · dsimp only [auAuthSigDdhCapG, queryOutLevCap] at hc ⊢; omega
  exact valLev_const_of_layOnlyPbytes L1 L2 L3 L4 (queryOutLevCap spqrSendCap g)
    (pqAuthSigDdhAnsBridge.codLay g) hLay y (le_trans hy hCap)

/-- Bundled query-argument guarantee established by `qArgLevChk`. -/
@[expose] def AuSigQArgInv (L4 : ℕ) (tight : Bool)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote) : Prop :=
  AuthSigDdhArgLen (1000000 + 2 * L4) g x ∧
  (match g with | .inl t => AuthSpqrKeyGuard t x | .inr _ => True) ∧
  (L4 ≤ 2 ^ 17 → AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x) ∧
  (tight = true → L4 ≤ 2 ^ 17 → AuSigShortDom g x)

theorem qArgLevChk_sound {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (tight : Bool)
    (g : pqAuthSigAndDdhIface.Tag) (se : TyLev (pqAuthSigAndDdhIface.dom g))
    (x : (pqAuthSigAndDdhIface.dom g).denote)
    (hq : qArgLevChk tight g se = true)
    (hv : ValLev L1 L2 L3 L4 (pqAuthSigAndDdhIface.dom g) se x) :
    AuSigQArgInv L4 tight g x := by
  have norm_le : ∀ {b c : BLen} {n : ℕ}, n ≤ b.eval L1 L2 L3 L4 → b.normL4.leB c = true →
      n ≤ c.eval L1 L2 L3 L4 := fun hn hle =>
    le_trans hn (le_trans (BLen.eval_le_normL4 hsum _) (BLen.eval_le_of_leB hle L1 L2 L3 L4))
  have const_le : ∀ {b : BLen} {k n : ℕ}, n ≤ b.eval L1 L2 L3 L4 → b.leB (.const k) = true → n ≤ k :=
    fun hn hle => by have h := le_trans hn (BLen.eval_le_of_leB hle L1 L2 L3 L4); simpa [BLen.const, BLen.eval] using h
  have hArg2 : ∀ {b : BLen} {n : ℕ}, n ≤ b.eval L1 L2 L3 L4 →
      b.normL4.leB ⟨1000000, 0, 0, 0, 2⟩ = true → n ≤ 1000000 + 2 * L4 := fun hn hle => by
    have h := norm_le hn hle; simp only [BLen.eval] at h; omega
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt with
    | sigSign _ | sigVerify _ => exact ⟨hArg2 hv.2.1 hq, trivial, fun _ => trivial, fun _ _ => trivial⟩
    | hkdfDerive96 _ => exact ⟨hArg2 hv hq, trivial, fun _ => trivial, fun _ _ => trivial⟩
    | _ => exact ⟨trivial, trivial, fun _ => trivial, fun _ _ => trivial⟩
  · cases ft with
    | spqrInitSend _ _ =>
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq
        have hk := const_le hv.1 h1; have hr := const_le hv.2 h2
        exact ⟨trivial, ⟨hk, hr⟩, fun _ => ⟨hk, hr⟩, fun _ _ => ⟨hk, hr⟩⟩
    | spqrInitRecv _ _ =>
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq
        have hk := const_le hv.1 h1; have hm := norm_le hv.2 h2
        simp only [BLen.eval] at hm
        exact ⟨by show x.2.length ≤ 1000000 + 2 * L4; omega, hk,
          fun hL4 => ⟨hk, by show x.2.length ≤ 2 ^ 17; omega⟩,
          fun _ hL4 => ⟨hk, by show x.2.length ≤ 2 ^ 17; omega⟩⟩
    | deriveMsgKeys s =>
        rcases x with ⟨_, _ | bs⟩
        · exact ⟨fun _ h => by simp at h, trivial, fun _ => trivial, fun _ _ => trivial⟩
        · exact ⟨fun bs' hbs' => by cases Option.some.inj hbs'; exact hArg2 hv.2 hq,
            trivial, fun _ => trivial, fun _ _ => trivial⟩
    | aeadEnc _ _ _ | aeadDec _ _ _ =>
        rcases x with ⟨⟨mk1, mk2, mk3⟩, ad, pt⟩; rcases se with ⟨⟨smk1, smk2, smk3⟩, sad, spt⟩
        simp only [qArgLevChk, Bool.and_eq_true] at hq
        have had := hArg2 hv.2.1 hq.1.1; have hpt := norm_le hv.2.2 hq.1.2
        simp only [BLen.eval] at hpt
        refine ⟨⟨had, by show pt.length ≤ 1000000 + 2 * L4; omega⟩, trivial,
          fun hL4 => by show pt.length ≤ 2 ^ 17; omega, fun ht hL4 => ?_⟩
        subst ht; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq
        have had2 := norm_le hv.2.1 hq.2.2; simp only [BLen.eval] at had2
        exact ⟨⟨const_le hv.1.1 hq.2.1.1.1, const_le hv.1.2.1 hq.2.1.1.2, const_le hv.1.2.2 hq.2.1.2⟩,
          by show ad.length ≤ 200000; omega, by show pt.length ≤ 2 ^ 17; omega⟩
    | _ => exact ⟨trivial, trivial, fun _ => trivial, fun _ _ => trivial⟩
  · exact ⟨hArg2 hv hq, trivial, fun _ => trivial, fun _ _ => trivial⟩
  · exact ⟨trivial, trivial, fun _ => trivial, fun _ _ => trivial⟩

theorem sample_valLev_const_zero (L1 L2 L3 L4 : ℕ)
    (s : pqAuthSigAndDdhIface.smp.Samp) (_ : (pqAuthSigAndDdhIface.smp.sDom s).denote)
    (v : (pqAuthSigAndDdhIface.smp.sTy s).denote) :
    ValLev L1 L2 L3 L4 (pqAuthSigAndDdhIface.smp.sTy s)
      (tyLevConst (.const 0) (pqAuthSigAndDdhIface.smp.sTy s)) v := by
  rcases s with _ | _ | mb
  · trivial
  · intro h; cases h
  · cases mb <;> rfl

theorem evalCompLev_sound {L1 L2 L3 L4 spqrSendCap : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t} (ρ : Env Γ),
      evalCompLev spqrSendCap tight sh c = some sc → EnvLev L1 L2 L3 L4 sh ρ →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        ValLev L1 L2 L3 L4 t sc v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuSigQArgInv L4 tight) c ρ := by
  let A := nativeAnsAG pqAuthSigDdhAnsBridge capG
  have hES := fun {Γ t} e sh {s} ρ he hρ => evalExprLev_sound (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) hL200 hsum (Γ := Γ) (t := t) e sh (s := s) ρ he hρ
  intro Γ t c; induction c with
  | ret e => intro sh _ ρ hc hρ; exact ⟨fun v hv => by rw [mem_gsupp_pure hv]; exact hES e sh ρ hc hρ, trivial⟩
  | bind c k ihc ihk =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      opt_split hc0 : evalCompLev spqrSendCap tight sh c => s0 at hc
      obtain ⟨hvc, hqc⟩ := ihc sh ρ hc0 hρ
      exact ⟨fun v hv => by obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; exact (ihk _ (.cons x ρ) hc ⟨hvc x hx, hρ⟩).1 v hv',
        hqc, fun x hx => (ihk _ (.cons x ρ) hc ⟨hvc x hx, hρ⟩).2⟩
  | ite b c d ihc ihd =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit hb : sh, b => sb at hc; opt_split hc1 : evalCompLev spqrSendCap tight sh c => s1 at hc
      opt_split hd1 : evalCompLev spqrSendCap tight sh d => s2 at hc; some_eq hc; simp only [wireEval, compQFit]
      cases b.eval ρ
      · obtain ⟨hvd, hqd⟩ := ihd sh ρ hd1 hρ; exact ⟨fun v hv => valLev_join_right hsum _ s1 s2 (hvd v hv), hqd⟩
      · obtain ⟨hvc, hqc⟩ := ihc sh ρ hc1 hρ; exact ⟨fun v hv => valLev_join_left hsum _ s1 s2 (hvc v hv), hqc⟩
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hn : evalCompLev spqrSendCap tight sh n => sn at hc
      opt_split hs : evalCompLev spqrSendCap tight (econs (t := t0) se sh) s0 => ss at hc
      some_eq hc; have hve := hES e sh ρ he hρ; simp only [wireEval, compQFit]
      rcases hex : e.eval ρ with _ | x
      · obtain ⟨hvn, hqn⟩ := ihn sh ρ hn hρ; exact ⟨fun v hv => valLev_join_left hsum _ sn ss (hvn v hv), hqn⟩
      · rw [hex] at hve; obtain ⟨hvs, hqs⟩ := ihs _ (.cons x ρ) hs ⟨hve, hρ⟩
        exact ⟨fun v hv => valLev_join_right hsum _ sn ss (hvs v hv), hqs⟩
  | caseSum e l r ihl ihr =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hl : evalCompLev spqrSendCap tight (.cons se.1 sh) l => sl at hc
      opt_split hr : evalCompLev spqrSendCap tight (.cons se.2 sh) r => sr at hc
      some_eq hc; have hve := hES e sh ρ he hρ; simp only [wireEval, compQFit]
      rcases hex : e.eval ρ with x | y <;> rw [hex] at hve
      · obtain ⟨hvl, hql⟩ := ihl _ (.cons x ρ) hl ⟨hve, hρ⟩; exact ⟨fun v hv => valLev_join_left hsum _ sl sr (hvl v hv), hql⟩
      · obtain ⟨hvr, hqr⟩ := ihr _ (.cons y ρ) hr ⟨hve, hρ⟩; exact ⟨fun v hv => valLev_join_right hsum _ sl sr (hvr v hv), hqr⟩
  | sample s e =>
      intro sh _ ρ hc _; dsimp only [evalCompLev] at hc; esplit he : sh, e => se at hc; some_eq hc
      exact ⟨fun v _ => sample_valLev_const_zero L1 L2 L3 L4 s (e.eval ρ) v, trivial⟩
  | query g e =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; bool_split hq : qArgLevChk tight g se at hc; some_eq hc
      exact ⟨fun y hy => queryOutLev_sound hSend hAll g (e.eval ρ) y (gsupp_query_inr_subset A g _ hy),
        qArgLevChk_sound hsum tight g se (e.eval ρ) hq (hES e sh ρ he hρ)⟩
  | iter n e body ihb =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hb1 : evalCompLev spqrSendCap tight (.cons se sh) body => s1 at hc
      set inv := tyLevJoin _ se s1; opt_split hb2 : evalCompLev spqrSendCap tight (.cons inv sh) body => s2 at hc
      bool_split hle : tyLevLeB _ s2 inv at hc; some_eq hc
      have hve := valLev_join_left hsum _ se s1 (hES e sh ρ he hρ)
      have hIter : ∀ j a, a ∈ gsupp sdI A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) →
          ValLev L1 L2 L3 L4 _ inv a := by
        intro j; induction j with
        | zero => intro a ha; rw [mem_gsupp_pure ha]; exact hve
        | succ j ih =>
            intro a ha; rw [iterM_succ_right] at ha; obtain ⟨a0, ha0, ha'⟩ := mem_gsupp_bind ha
            exact valLev_of_leB _ s2 inv hle ((ihb _ (.cons a0 ρ) hb2 ⟨ih a0 ha0, hρ⟩).1 a ha')
      exact ⟨hIter n, fun j _ a ha => (ihb _ (.cons a ρ) hb2 ⟨hIter j a ha, hρ⟩).2⟩
  | @findM _ t0 K l p ihp =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hp : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) p => sp at hc
      some_eq hc; have hvl := hES l sh ρ hl hρ
      exact ⟨fun v hv => by cases v with | none => trivial | some x => exact hvl x (List.mem_of_mem_take (gsupp_findML_mem A _ _ x hv)),
        fun x hx => (ihp _ (.cons x ρ) hp ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
  | @anyM _ t0 K l p ihp =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hp : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) p => sp at hc
      have hvl := hES l sh ρ hl hρ
      exact ⟨fun _ _ => trivial, fun x hx => (ihp _ (.cons x ρ) hp ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
  | @mapM _ t0 u0 K l f ihf =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hf : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) f => sf at hc
      some_eq hc; have hvl := hES l sh ρ hl hρ
      exact ⟨fun ys hys y hy => by
          obtain ⟨_, hmem⟩ := gsupp_mapML_mem A _ _ _ hys; obtain ⟨x, hx, hy'⟩ := hmem y hy
          exact (ihf _ (.cons x ρ) hf ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).1 y hy',
        fun x hx => (ihf _ (.cons x ρ) hf ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
  | @consumeFirstM _ t0 K l p mk ihp =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hp : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) p => sp at hc
      esplit hm : econs (t := t0) sl sh, mk => sm at hc; some_eq hc; have hvl := hES l sh ρ hl hρ
      refine ⟨fun v hv => ⟨trivial, fun y hy => ?_⟩, fun x hx => (ihp _ (.cons x ρ) hp ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
      obtain ⟨_, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ _ hv
      obtain ⟨x, hx, heq | heq⟩ := hmem y hy <;> rw [heq]
      · exact valLev_join_left hsum t0 (sl : TyLev t0) sm (hvl x (List.mem_of_mem_take hx))
      · exact valLev_join_right hsum t0 (sl : TyLev t0) sm (hES mk _ (.cons x ρ) hm ⟨hvl x (List.mem_of_mem_take hx), hρ⟩)
  | @foldM _ t0 b0 K l z f ihf =>
      intro sh _ ρ hc hρ; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; esplit hz : sh, z => sz at hc
      opt_split hf1 : evalCompLev spqrSendCap tight (econs (t := t0) sl (.cons sz sh)) f => s1 at hc
      set inv := tyLevJoin b0 sz s1
      opt_split hf2 : evalCompLev spqrSendCap tight (econs (t := t0) sl (.cons inv sh)) f => s2 at hc
      bool_split hle : tyLevLeB b0 s2 inv at hc; some_eq hc
      have hvl := hES l sh ρ hl hρ; have hvz := valLev_join_left hsum b0 sz s1 (hES z sh ρ hz hρ)
      have hFold : ∀ xs : List t0.denote, (∀ x ∈ xs, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x) →
          ∀ acc ∈ gsupp sdI A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
          ValLev L1 L2 L3 L4 b0 inv acc := by
        intro xs; induction xs using List.reverseRecOn with
        | nil => intro _ acc hacc; rw [mem_gsupp_pure hacc]; exact hvz
        | append_singleton xs x ih =>
            intro hxs acc hacc; rw [foldML_append_single] at hacc; obtain ⟨acc0, hacc0, hacc'⟩ := mem_gsupp_bind hacc
            exact valLev_of_leB b0 s2 inv hle ((ihf _ (.cons x (.cons acc0 ρ)) hf2
              ⟨hxs x (List.mem_append_right _ (by simp)), ih (fun y hy => hxs y (List.mem_append_left _ hy)) acc0 hacc0, hρ⟩).1 acc hacc')
      exact ⟨hFold ((l.eval ρ).take K) (fun x hx => hvl x (List.mem_of_mem_take hx)),
        fun j _ x hx acc hacc => (ihf _ (.cons x (.cons acc ρ)) hf2
          ⟨hvl x (List.mem_of_getElem? hx), hFold ((l.eval ρ).take j) (fun y hy => hvl y (List.mem_of_mem_take hy)) acc hacc, hρ⟩).2⟩

theorem BLen.okCap_const {c : ℕ} (hc : c ≤ 4000000) : (BLen.const c).okCap = true := by
  simp [BLen.okCap, BLen.const, natMaxB, Nat.ble_eq, hc]

theorem BLen.okCap_join {a b : BLen} (ha : a.okCap = true) (hb : b.okCap = true) :
    (a.join b).okCap = true := by
  obtain ⟨hac, ha1, ha2, ha3, _, ham⟩ := blen_okCap_parts ha
  obtain ⟨hbc, hb1, hb2, hb3, _, hbm⟩ := blen_okCap_parts hb
  unfold BLen.join
  rcases h0 : (Nat.beq a.k4 0 && Nat.beq b.k4 0) with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, BLen.okCap, BLen.normL4, Bool.and_eq_true, Nat.ble_eq]
    have hm0 : natMaxB 0 (natMaxB 0 0) = 0 := rfl; rw [hm0, Nat.zero_add]
    exact ⟨natMaxB_le hac hbc, natMaxB_le ham hbm⟩
  · simp only [↓reduceIte, BLen.okCap, Bool.and_eq_true, Nat.ble_eq, Nat.add_zero]
    exact ⟨natMaxB_le hac hbc,
      natMaxB_le (natMaxB_le ha1 hb1) (natMaxB_le (natMaxB_le ha2 hb2) (natMaxB_le ha3 hb3))⟩

theorem BLen.eval_of_okCap {L1 L2 L3 L4 L : ℕ} (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L)
    (h4 : L4 ≤ L) {b : BLen} (hb : b.okCap = true) :
    b.eval L1 L2 L3 L4 ≤ 4000000 + 10 * L := by
  simp only [BLen.okCap, Bool.and_eq_true, Nat.ble_eq] at hb
  set M := natMaxB b.k1 (natMaxB b.k2 b.k3)
  have m1 := Nat.mul_le_mul (le_natMaxB_left b.k1 (natMaxB b.k2 b.k3)) h1
  have m2 := Nat.mul_le_mul (le_trans (le_natMaxB_left b.k2 b.k3) (le_natMaxB_right b.k1 (natMaxB b.k2 b.k3))) h2
  have m3 := Nat.mul_le_mul (le_trans (le_natMaxB_right b.k2 b.k3) (le_natMaxB_right b.k1 (natMaxB b.k2 b.k3))) h3
  have m4 := Nat.mul_le_mul_left b.k4 h4
  have htot : (3 * M + b.k4) * L ≤ 10 * L := Nat.mul_le_mul_right L (by omega)
  simp only [BLen.eval]
  have heq : M * L + M * L + M * L + b.k4 * L = (3 * M + b.k4) * L := by ring
  dsimp only [M] at heq htot
  omega

theorem tyLevCapOk_const {c : ℕ} (hc : c ≤ 4000000) :
    ∀ (t : Ty pqAtomicSig), tyLevCapOk t (tyLevConst (.const c) t) = true
  | .base s => by cases s <;> simp [tyLevConst, baseLevConst, tyLevCapOk, baseLevCapOk, BLen.okCap_const hc]
  | .unit | .bool | .nat => rfl
  | .opt t | .list t | .tbl t => tyLevCapOk_const hc t
  | .prod t u | .sum t u => by
      simp [tyLevConst, tyLevCapOk, tyLevCapOk_const hc t, tyLevCapOk_const hc u]

theorem tyLevCapOk_join :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t),
      tyLevCapOk t a = true → tyLevCapOk t b = true → tyLevCapOk t (tyLevJoin t a b) = true
  | .base s, a, b, ha, hb => by
      cases s <;> first | rfl | exact BLen.okCap_join ha hb
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ => rfl
  | .opt t, a, b, ha, hb | .list t, a, b, ha, hb | .tbl t, a, b, ha, hb =>
      tyLevCapOk_join t a b ha hb
  | .prod t u, a, b, ha, hb | .sum t u, a, b, ha, hb => by
      simp only [tyLevCapOk, Bool.and_eq_true] at ha hb
      simp [tyLevJoin, tyLevCapOk, tyLevCapOk_join t a.1 b.1 ha.1 hb.1,
        tyLevCapOk_join u a.2 b.2 ha.2 hb.2]

theorem envLevCapOk_cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {s : TyLev t} {sh : EnvLevShp Γ} (hs : tyLevCapOk t s = true) (hsh : envLevCapOk sh = true) :
    envLevCapOk (EnvLevShp.cons (t := t) s sh) = true := by
  unfold envLevCapOk; simp [hs, hsh]

theorem EnvLev_cons {L1 L2 L3 L4 : ℕ} {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {s : TyLev t} {sh : EnvLevShp Γ} {x : t.denote} {ρ : Env Γ}
    (hx : ValLev L1 L2 L3 L4 t s x) (hρ : EnvLev L1 L2 L3 L4 sh ρ) :
    EnvLev L1 L2 L3 L4 (EnvLevShp.cons (t := t) s sh) (.cons x ρ) :=
  ⟨hx, hρ⟩

theorem envLevCapOk_get :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvLevShp Γ) (v : Var Γ t),
      envLevCapOk sh = true → tyLevCapOk t (sh.get v) = true
  | _ :: _, _, .cons _ _, .zero, h => (Bool.and_eq_true _ _).mp h |>.1
  | _ :: _, _, .cons _ sh, .succ v, h => envLevCapOk_get sh v ((Bool.and_eq_true _ _).mp h |>.2)

theorem evalExprLev_capOk :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (sh : EnvLevShp Γ) {se : TyLev t},
      envLevCapOk sh = true → evalExprLev sh e = some se → tyLevCapOk t se = true := by
  intro Γ t e; induction e with
  | var v => intro sh _ hsh he; some_eq he; exact envLevCapOk_get sh v hsh
  | unit | bool _ | nat _ | add _ _ _ _ | sub _ _ _ _ | lt _ _ _ _ | eqN _ _ _ _ | and _ _ _ _
  | mulK _ _ _ | divK _ _ _ | modK _ _ _ | not _ _ | len _ _ | anyB _ _ _ _ _ => intro _ _ _ _; rfl
  | none | nil => intro _ _ _ he; some_eq he; exact tyLevCapOk_const (Nat.zero_le _) _
  | pair a b iha ihb =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he; some_eq he
      simp [tyLevCapOk, iha sh hsh ha, ihb sh hsh hb]
  | fst a iha =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; some_eq he; exact ((Bool.and_eq_true _ _).mp (iha sh hsh ha)).1
  | snd a iha =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; some_eq he; exact ((Bool.and_eq_true _ _).mp (iha sh hsh ha)).2
  | inl a iha =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; some_eq he; simp [tyLevCapOk, iha sh hsh ha, tyLevCapOk_const (Nat.zero_le _)]
  | inr b ihb =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hb : sh, b => sb at he; some_eq he; simp [tyLevCapOk, tyLevCapOk_const (Nat.zero_le _), ihb sh hsh hb]
  | some a iha | tconst a iha =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he; esplit ha : sh, a => sa at he; some_eq he; exact iha sh hsh ha
  | ite c a b _ iha ihb =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hc : sh, c => sc at he; esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he
      some_eq he; exact tyLevCapOk_join _ sa sb (iha sh hsh ha) (ihb sh hsh hb)
  | @caseOpt _ t0 _ e n s0 ihe ihn ihs =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit he0 : sh, e => se0 at he; esplit hn : sh, n => sn at he
      esplit hs : econs (t := t0) se0 sh, s0 => ss at he; some_eq he
      exact tyLevCapOk_join _ sn ss (ihn sh hsh hn) (ihs _ (envLevCapOk_cons (ihe sh hsh he0) hsh) hs)
  | caseSum e l r ihe ihl ihr =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit he0 : sh, e => se0 at he; esplit hl : .cons se0.1 sh, l => sl at he; esplit hr : .cons se0.2 sh, r => sr at he
      some_eq he; have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (ihe sh hsh he0)
      exact tyLevCapOk_join _ sl sr (ihl _ (envLevCapOk_cons hc1 hsh) hl) (ihr _ (envLevCapOk_cons hc2 hsh) hr)
  | letE e b ihe ihb =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he; esplit he0 : sh, e => se0 at he
      exact ihb _ (envLevCapOk_cons (ihe sh hsh he0) hsh) he
  | op o a _ =>
      intro sh _ _ he; dsimp only [evalExprLev] at he; esplit ha : sh, a => sa at he; exact (evalOpLev_unfold he).2
  | @cons _ t0 x l _ ihl =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hx : sh, x => sx at he; esplit hl : sh, l => sl at he
      bool_split hcx : tyLevCapOk t0 (tyLevNormL4 t0 sx) at he; some_eq he
      exact tyLevCapOk_join t0 _ sl hcx (ihl sh hsh hl)
  | take n l _ ihl =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hn : sh, n => sn at he; esplit hl : sh, l => sl at he; some_eq he; exact ihl sh hsh hl
  | @appendL _ t0 _ a b iha ihb =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he; some_eq he
      exact tyLevCapOk_join t0 sa sb (iha sh hsh ha) (ihb sh hsh hb)
  | @findB _ t0 _ l p ihl _ =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hp : econs (t := t0) sl sh, p => sp at he; some_eq he; exact ihl sh hsh hl
  | @mapB _ t0 _ _ l f ihl ihf =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hf : econs (t := t0) sl sh, f => sf at he; some_eq he
      exact ihf _ (envLevCapOk_cons (ihl sh hsh hl) hsh) hf
  | @foldrB _ t0 u0 _ l z f ihl ihz ihf =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hz : sh, z => sz at he
      esplit hf1 : econs (t := t0) sl (.cons sz sh), f => s1 at he; set inv := tyLevJoin u0 sz s1
      esplit hf2 : econs (t := t0) sl (.cons inv sh), f => s2 at he
      bool_split hle : tyLevLeB u0 s2 inv at he; some_eq he; have hcz := ihz sh hsh hz
      exact tyLevCapOk_join u0 sz s1 hcz (ihf _ (envLevCapOk_cons (ihl sh hsh hl) (envLevCapOk_cons hcz hsh)) hf1)
  | tget m i ihm _ =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hm : sh, m => sm at he; esplit hi : sh, i => si at he; some_eq he; exact ihm sh hsh hm
  | @tset _ t0 m i a ihm _ iha =>
      intro sh _ hsh he; dsimp only [evalExprLev] at he
      esplit hm : sh, m => sm at he; esplit hi : sh, i => si at he; esplit ha : sh, a => sa at he
      some_eq he; exact tyLevCapOk_join t0 sm sa (ihm sh hsh hm) (iha sh hsh ha)

theorem queryOutLev_capOk {spqrSendCap : ℕ} (hs : spqrSendCap ≤ 4000000)
    (g : pqAuthSigAndDdhIface.Tag) :
    tyLevCapOk (pqAuthSigAndDdhIface.cod g) (queryOutLev spqrSendCap g) = true :=
  tyLevCapOk_const (by rcases g with (pt | ft) | (m | ⟨⟩) <;>
    first | (cases pt <;> (dsimp only [queryOutLevCap]; omega))
          | (cases ft <;> (dsimp only [queryOutLevCap]; omega))
          | (dsimp only [queryOutLevCap]; omega)) _

theorem evalCompLev_capOk {spqrSendCap : ℕ} (hs : spqrSendCap ≤ 4000000) (tight : Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t},
      envLevCapOk sh = true → evalCompLev spqrSendCap tight sh c = some sc →
      tyLevCapOk t sc = true := by
  intro Γ t c; induction c with
  | ret e => intro sh _ hsh hc; exact evalExprLev_capOk e sh hsh hc
  | bind c k ihc ihk =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      opt_split hc0 : evalCompLev spqrSendCap tight sh c => s0 at hc
      exact ihk _ (envLevCapOk_cons (ihc sh hsh hc0) hsh) hc
  | ite b c d ihc ihd =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      esplit hb : sh, b => sb at hc; opt_split hc1 : evalCompLev spqrSendCap tight sh c => s1 at hc
      opt_split hd1 : evalCompLev spqrSendCap tight sh d => s2 at hc; some_eq hc
      exact tyLevCapOk_join _ s1 s2 (ihc sh hsh hc1) (ihd sh hsh hd1)
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hn : evalCompLev spqrSendCap tight sh n => sn at hc
      opt_split hs0 : evalCompLev spqrSendCap tight (econs (t := t0) se sh) s0 => ss at hc; some_eq hc
      exact tyLevCapOk_join _ sn ss (ihn sh hsh hn) (ihs _ (envLevCapOk_cons (evalExprLev_capOk e sh hsh he) hsh) hs0)
  | caseSum e l r ihl ihr =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hl : evalCompLev spqrSendCap tight (.cons se.1 sh) l => sl at hc
      opt_split hr : evalCompLev spqrSendCap tight (.cons se.2 sh) r => sr at hc; some_eq hc
      have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hsh he)
      exact tyLevCapOk_join _ sl sr (ihl _ (envLevCapOk_cons hc1 hsh) hl) (ihr _ (envLevCapOk_cons hc2 hsh) hr)
  | sample s e =>
      intro sh _ _ hc; dsimp only [evalCompLev] at hc; esplit he : sh, e => se at hc; some_eq hc
      exact tyLevCapOk_const (Nat.zero_le _) _
  | query g e =>
      intro sh _ _ hc; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; bool_split hq : qArgLevChk tight g se at hc; some_eq hc; exact queryOutLev_capOk hs g
  | iter n e body ihb =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hb1 : evalCompLev spqrSendCap tight (.cons se sh) body => s1 at hc
      set inv := tyLevJoin _ se s1; opt_split hb2 : evalCompLev spqrSendCap tight (.cons inv sh) body => s2 at hc
      bool_split hle : tyLevLeB _ s2 inv at hc; some_eq hc; have hce := evalExprLev_capOk e sh hsh he
      exact tyLevCapOk_join _ se s1 hce (ihb _ (envLevCapOk_cons hce hsh) hb1)
  | @findM _ t0 _ l p _ =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hp : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) p => sp at hc
      some_eq hc; exact evalExprLev_capOk l sh hsh hl
  | @anyM _ _ _ _ _ _ => intro _ _ _ _; rfl
  | @mapM _ t0 _ _ l f ihf =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hf : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) f => sf at hc
      some_eq hc; exact ihf _ (envLevCapOk_cons (evalExprLev_capOk l sh hsh hl) hsh) hf
  | @consumeFirstM _ t0 _ l p mk _ =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hp : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) p => sp at hc
      esplit hm : econs (t := t0) sl sh, mk => sm at hc; some_eq hc; have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hsh hl
      exact tyLevCapOk_join t0 (sl : TyLev t0) sm hcl (evalExprLev_capOk mk _ (envLevCapOk_cons hcl hsh) hm)
  | @foldM _ t0 b0 _ l z f ihf =>
      intro sh _ hsh hc; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; esplit hz : sh, z => sz at hc
      opt_split hf1 : evalCompLev spqrSendCap tight (econs (t := t0) sl (.cons sz sh)) f => s1 at hc
      set inv := tyLevJoin b0 sz s1
      opt_split hf2 : evalCompLev spqrSendCap tight (econs (t := t0) sl (.cons inv sh)) f => s2 at hc
      bool_split hle : tyLevLeB b0 s2 inv at hc; some_eq hc
      have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hsh hl; have hcz := evalExprLev_capOk z sh hsh hz
      exact tyLevCapOk_join b0 sz s1 hcz (ihf _ (envLevCapOk_cons hcl (envLevCapOk_cons hcz hsh)) hf1)

/-- Recursive `.nat` and `.list`-length upper bound `N`. -/
@[expose] def NatLN (N : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .nat, n => n ≤ N
  | .list t, xs => xs.length ≤ N ∧ ∀ x ∈ xs, NatLN N t x
  | .opt _, none => True
  | .opt t, some x => NatLN N t x
  | .prod t u, v => NatLN N t v.1 ∧ NatLN N u v.2
  | .sum t _, .inl x => NatLN N t x
  | .sum _ u, .inr y => NatLN N u y
  | .tbl t, f => ∀ i, NatLN N t (f i)
  | .base _, _ | .unit, _ | .bool, _ => True

@[expose] def EnvLN (N : ℕ) : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons x ρ => NatLN N t x ∧ EnvLN N ρ

theorem NatLN.mono {N N' : ℕ} (h : N ≤ N') :
    ∀ (t : Ty pqAtomicSig) {v : t.denote}, NatLN N t v → NatLN N' t v
  | .nat, _, hv => le_trans hv h
  | .list t, _, hv => ⟨le_trans hv.1 h, fun x hx => NatLN.mono h t (hv.2 x hx)⟩
  | .opt _, none, _ => trivial
  | .opt t, some _, hv => NatLN.mono h t hv
  | .prod t u, _, hv => ⟨NatLN.mono h t hv.1, NatLN.mono h u hv.2⟩
  | .sum t _, .inl _, hv => NatLN.mono h t hv
  | .sum _ u, .inr _, hv => NatLN.mono h u hv
  | .tbl t, _, hv => fun i => NatLN.mono h t (hv i)
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial

theorem EnvLN.mono {N N' : ℕ} (h : N ≤ N') :
    ∀ {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ}, EnvLN N ρ → EnvLN N' ρ
  | [], .nil, _ => trivial
  | t :: _, .cons _ _, hρ => ⟨NatLN.mono h t hρ.1, EnvLN.mono h hρ.2⟩

theorem envLN_get {N : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ρ : Env Γ) (v : Var Γ t),
      EnvLN N ρ → NatLN N t (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ρ, .succ v, h => envLN_get ρ v h.2

/-- Types containing neither `.nat` nor `.list` have `NatLN N t v` unconditionally. -/
@[expose] def noNatListTy : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool => true
  | .nat | .list _ => false
  | .opt t | .tbl t => noNatListTy t
  | .prod t u | .sum t u => noNatListTy t && noNatListTy u

theorem natLN_of_noNatList (N : ℕ) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), noNatListTy t = true → NatLN N t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, h | .list _, _, h => Bool.noConfusion h
  | .opt _, none, _ => trivial
  | .opt t, some x, h => natLN_of_noNatList N t x h
  | .prod t u, v, h => by
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      exact ⟨natLN_of_noNatList N t v.1 h1, natLN_of_noNatList N u v.2 h2⟩
  | .sum t _, .inl x, h => natLN_of_noNatList N t x ((Bool.and_eq_true _ _).mp h).1
  | .sum _ u, .inr y, h => natLN_of_noNatList N u y ((Bool.and_eq_true _ _).mp h).2
  | .tbl t, f, h => fun i => natLN_of_noNatList N t (f i) h

theorem sEnc_base_le {L1 L2 L3 L4 L : ℕ} (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (s : AtomicSort) (sh : BaseLev s) (v : pqAtomicSig.den s)
    (hc : baseLevCapOk s sh = true) (hv : ValLev L1 L2 L3 L4 (.base s) sh v) :
    (sEnc (S := pqAtomicSig) s v).length ≤ 9 * (4000000 + 10 * L) + 512 := by
  cases s with
  | pbytes _ => rw [sEnc_pbytes_len]; have := le_trans hv (BLen.eval_of_okCap h1 h2 h3 h4 hc); omega
  | bytes _ => rw [sEnc_bytes_len]; have := le_trans hv (BLen.eval_of_okCap h1 h2 h3 h4 hc); omega
  | pu32 => rw [sEnc_pu32_len]; omega
  | u8 | u32 | u64 | bv128 | bv256 | bv512 => change (BitCodec.encode v).length ≤ _; simp
  | _ => simp [ValLev, auSigBaseOk] at hv

theorem valLev_natLN_boundedVal {L1 L2 L3 L4 L N : ℕ}
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L) :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) {v : t.denote},
      tyLevCapOk t sh = true →
      ValLev L1 L2 L3 L4 t sh v →
      NatLN N t v →
      BoundedVal (9 * (4000000 + 10 * L) + 512) N N t v
  | .base s, sh, v, hc, hv, _ => sEnc_base_le h1 h2 h3 h4 s sh v hc hv
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, _, hn => hn
  | .opt _, _, none, _, _, _ => trivial
  | .opt t, sh, some _, hc, hv, hn => valLev_natLN_boundedVal h1 h2 h3 h4 t sh hc hv hn
  | .prod t u, sh, _, hc, hv, hn => by
      obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      exact ⟨valLev_natLN_boundedVal h1 h2 h3 h4 t sh.1 hc1 hv.1 hn.1,
        valLev_natLN_boundedVal h1 h2 h3 h4 u sh.2 hc2 hv.2 hn.2⟩
  | .sum t _, sh, .inl _, hc, hv, hn =>
      valLev_natLN_boundedVal h1 h2 h3 h4 t sh.1 ((Bool.and_eq_true _ _).mp hc).1 hv hn
  | .sum _ u, sh, .inr _, hc, hv, hn =>
      valLev_natLN_boundedVal h1 h2 h3 h4 u sh.2 ((Bool.and_eq_true _ _).mp hc).2 hv hn
  | .list t, sh, _, hc, hv, hn =>
      ⟨hn.1, fun x hx => valLev_natLN_boundedVal h1 h2 h3 h4 t sh hc (hv x hx) (hn.2 x hx)⟩
  | .tbl t, sh, _, hc, hv, hn =>
      fun i => valLev_natLN_boundedVal h1 h2 h3 h4 t sh hc (hv i) (hn i)

theorem valLev_natLN_valFitsW {w L1 L2 L3 L4 L N : ℕ}
    (hb : Fits w (9 * (4000000 + 10 * L) + 512)) (hn : Fits w N)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    {t : Ty pqAtomicSig} {sh : TyLev t} {v : t.denote}
    (hc : tyLevCapOk t sh = true) (hv : ValLev L1 L2 L3 L4 t sh v) (hln : NatLN N t v) :
    ValFitsW w sEnc t v :=
  boundedVal_valFitsW hb hn hn (valLev_natLN_boundedVal h1 h2 h3 h4 t sh hc hv hln)

theorem flatTy_io_le {w L1 L2 L3 L4 L : ℕ}
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L) :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) (v : t.denote),
      auSigFlatTy t = true → tyLevCapOk t sh = true →
      ValLev L1 L2 L3 L4 t sh v → ValFitsW w sEnc t v →
      t.io v ≤ tyNodeCnt t * (w + 4000000 + 10 * L + 16)
  | .base s, sh, v, _, hc, hv, _ => by
      cases s with
      | pbytes _ | bytes _ =>
          have := le_trans hv (BLen.eval_of_okCap h1 h2 h3 h4 hc)
          dsimp only [ReductionDsl.Ty.io, pqAtomicSig, ReductionDsl.atomicSig, AtomicSort.io, tyNodeCnt]; omega
      | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 =>
          simp only [ReductionDsl.Ty.io, pqAtomicSig, ReductionDsl.atomicSig, AtomicSort.io, tyNodeCnt]; omega
      | _ => simp [ValLev, auSigBaseOk] at hv
  | .unit, _, _, _, _, _, _ | .bool, _, _, _, _, _, _ => by simp [ReductionDsl.Ty.io, tyNodeCnt]
  | .nat, _, n, _, _, _, hf => by
      have hbw : bits n ≤ w + 1 := by
        rcases Nat.eq_zero_or_pos w with rfl | hw1
        · have hn0 : @Eq Nat n 0 := Nat.lt_one_iff.mp hf
          change bits (n : ℕ) ≤ 1; rw [hn0]; decide
        · exact le_trans (Computational.Proofs.WordRAM.Compile.CodeSizeReq.bits_le_of_lt_two_pow hw1 hf) (Nat.le_succ w)
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]; omega
  | .opt _, _, none, _, _, _, _ => by dsimp only [ReductionDsl.Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .opt t, sh, some a, hfl, hc, hv, hf => by
      have := flatTy_io_le h1 h2 h3 h4 t sh a hfl hc hv hf
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .prod t u, sh, v, hfl, hc, hv, hf => by
      obtain ⟨hfl1, hfl2⟩ := (Bool.and_eq_true _ _).mp hfl; obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      have := flatTy_io_le h1 h2 h3 h4 t sh.1 v.1 hfl1 hc1 hv.1 hf.1
      have := flatTy_io_le h1 h2 h3 h4 u sh.2 v.2 hfl2 hc2 hv.2 hf.2
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .sum t u, sh, .inl x, hfl, hc, hv, hf => by
      have := flatTy_io_le h1 h2 h3 h4 t sh.1 x ((Bool.and_eq_true _ _).mp hfl).1 ((Bool.and_eq_true _ _).mp hc).1 hv hf
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .sum t u, sh, .inr y, hfl, hc, hv, hf => by
      have := flatTy_io_le h1 h2 h3 h4 u sh.2 y ((Bool.and_eq_true _ _).mp hfl).2 ((Bool.and_eq_true _ _).mp hc).2 hv hf
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .list _, _, _, hfl, _, _, _ | .tbl _, _, _, hfl, _, _, _ => Bool.noConfusion hfl

/-- Extracts literal `k` from `Expr.nat k` without indexed dependent elimination. -/
@[expose] def isNatLit? : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Option ℕ
  | _, _, .nat k => some k
  | _, _, _ => none

private theorem isNatLit?_spec_aux {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) {k : ℕ} (h : isNatLit? e = some k) (w : ℕ) (ρ : Env Γ) :
    t = .nat ∧ HEq (e.eval ρ) k ∧ (Fits w k → exprFitsW w sEnc e ρ) := by
  cases e <;> simp [isNatLit?] at h
  subst h; exact ⟨rfl, HEq.rfl, id⟩

theorem isNatLit?_spec {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ .nat) {k : ℕ}
    (h : isNatLit? e = some k) (w : ℕ) (ρ : Env Γ) :
    e.eval ρ = k ∧ (Fits w k → exprFitsW w sEnc e ρ) := by
  obtain ⟨_, heq, hf⟩ := isNatLit?_spec_aux e h w ρ
  exact ⟨eq_of_heq heq, hf⟩

/-- Structural `.nat`/`.list` growth checker (no `.mulK`, and every `.add` adds a `.nat` literal). -/
@[expose] def exprLNOk : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ _ => false
  | _, _, .add a b =>
      match isNatLit? b with
      | some _ => exprLNOk a
      | none => match isNatLit? a with
        | some _ => exprLNOk b
        | none => false
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b => exprLNOk a && exprLNOk b
  | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .len a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .tconst a => exprLNOk a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprLNOk c && exprLNOk a && exprLNOk b
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => exprLNOk l && exprLNOk p
  | _, _, .foldrB _ l z f => exprLNOk l && exprLNOk z && exprLNOk f

@[expose] def exprDelta : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a => exprDelta a
  | _, _, .add a b =>
      match isNatLit? b with
      | some k => exprDelta a + k
      | none => match isNatLit? a with
        | some k => k + exprDelta b
        | none => exprDelta a + exprDelta b
  | _, _, .cons x l => exprDelta x + exprDelta l + 1
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b =>
      exprDelta a + exprDelta b
  | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .len a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .tconst a => exprDelta a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprDelta c + exprDelta a + exprDelta b
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => exprDelta l + exprDelta p
  | _, _, .foldrB K l z f => exprDelta l + exprDelta z + K * exprDelta f

@[expose] def sumCapsExpr : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 0
  | _, _, .nat n => n
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => k + sumCapsExpr a
  | _, _, .not a | _, _, .len a | _, _, .fst a | _, _, .snd a | _, _, .inl a
  | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .tconst a => sumCapsExpr a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .letE a b => sumCapsExpr a + sumCapsExpr b
  | _, _, .appendL K a b => K + sumCapsExpr a + sumCapsExpr b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      sumCapsExpr c + sumCapsExpr a + sumCapsExpr b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      K + sumCapsExpr l + sumCapsExpr p
  | _, _, .foldrB K l z f => K + sumCapsExpr l + sumCapsExpr z + sumCapsExpr f

theorem isNatLit?_le_sumCaps {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) {k : ℕ} (h : isNatLit? e = some k) : k ≤ sumCapsExpr e := by
  cases e <;> simp [isNatLit?, sumCapsExpr] at h ⊢
  omega

@[expose] def compLNOk : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLNOk e
  | _, _, .bind c k => compLNOk c && compLNOk k
  | _, _, .ite b c d => exprLNOk b && compLNOk c && compLNOk d
  | _, _, .caseOpt e n s => exprLNOk e && compLNOk n && compLNOk s
  | _, _, .caseSum e l r => exprLNOk e && compLNOk l && compLNOk r
  | _, _, .iter _ e body => exprLNOk e && compLNOk body
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p => exprLNOk l && compLNOk p
  | _, _, .consumeFirstM _ l p mk => exprLNOk l && compLNOk p && exprLNOk mk
  | _, _, .foldM _ l z f => exprLNOk l && exprLNOk z && compLNOk f

@[expose] def compDelta : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprDelta e
  | _, _, .bind c k => compDelta c + compDelta k
  | _, _, .ite b c d => exprDelta b + compDelta c + compDelta d
  | _, _, .caseOpt e n s => exprDelta e + compDelta n + compDelta s
  | _, _, .caseSum e l r => exprDelta e + compDelta l + compDelta r
  | _, _, .iter K e body => exprDelta e + K * compDelta body
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p => exprDelta l + compDelta p
  | _, _, .consumeFirstM _ l p mk => exprDelta l + compDelta p + exprDelta mk
  | _, _, .foldM K l z f => exprDelta l + exprDelta z + K * compDelta f

@[expose] def sampIdxCap : pqAuthSigAndDdhIface.smp.Samp → ℕ
  | UniformSamplerTag.index K => K
  | _ => 0

@[expose] def sumCapsComp : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → ℕ
  | _, _, .ret e | _, _, .query _ e => sumCapsExpr e
  | _, _, .sample s e => sampIdxCap s + sumCapsExpr e
  | _, _, .bind c k => sumCapsComp c + sumCapsComp k
  | _, _, .ite b c d => sumCapsExpr b + sumCapsComp c + sumCapsComp d
  | _, _, .caseOpt e n s => sumCapsExpr e + sumCapsComp n + sumCapsComp s
  | _, _, .caseSum e l r => sumCapsExpr e + sumCapsComp l + sumCapsComp r
  | _, _, .iter K e body => K + sumCapsExpr e + sumCapsComp body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      K + sumCapsExpr l + sumCapsComp p
  | _, _, .consumeFirstM K l p mk => K + sumCapsExpr l + sumCapsComp p + sumCapsExpr mk
  | _, _, .foldM K l z f => K + sumCapsExpr l + sumCapsExpr z + sumCapsComp f

theorem evalOp_natLN {L1 L2 L3 L4 L N : ℕ}
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L) (hN : 9000000000 + 10 * L ≤ N)
    (o : AtomicPureOp) (sa : TyLev (pqAtomicOps.dom o)) {s' : TyLev (pqAtomicOps.cod o)}
    (ho : evalOpLev o sa = some s') (hca : tyLevCapOk (pqAtomicOps.dom o) sa = true)
    (x : (pqAtomicOps.dom o).denote) (hvx : ValLev L1 L2 L3 L4 (pqAtomicOps.dom o) sa x) :
    NatLN N (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  have ⟨hr, _⟩ := evalOpLev_unfold ho
  cases o with
  | pbytesLen _ | bytesLen _ =>
      have := le_trans hvx (BLen.eval_of_okCap h1 h2 h3 h4 hca); show List.length x ≤ N; omega
  | pu32ToNat => have := UInt32.toNat_lt (x : UInt32); show (x : UInt32).toNat ≤ N; omega
  | u8ToNat => have := (x : BitVec 8).isLt; show (x : BitVec 8).toNat ≤ N; omega
  | u32ToNat => have := (x : BitVec 32).isLt; show (x : BitVec 32).toNat ≤ N; omega
  | _ => first | (solve | cases hr) | exact natLN_of_noNatList N _ _ rfl

theorem EnvLN_cons {N : ℕ} {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {x : t.denote} {ρ : Env Γ} (hx : NatLN N t x) (hρ : EnvLN N ρ) :
    EnvLN N (.cons x ρ) :=
  ⟨hx, hρ⟩

private structure LNEnv (L1 L2 L3 L4 N : ℕ) {Γ : List (Ty pqAtomicSig)}
    (sh : EnvLevShp Γ) (ρ : Env Γ) : Prop where
  cap : envLevCapOk sh = true
  lev : EnvLev L1 L2 L3 L4 sh ρ
  ln : EnvLN N ρ

private theorem LNEnv.cons {L1 L2 L3 L4 N N' : ℕ} {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {sh : EnvLevShp Γ} {ρ : Env Γ} {s : TyLev t} {x : t.denote}
    (hE : LNEnv L1 L2 L3 L4 N sh ρ) (hN : N ≤ N')
    (hc : tyLevCapOk t s = true) (hv : ValLev L1 L2 L3 L4 t s x) (hn : NatLN N' t x) :
    LNEnv L1 L2 L3 L4 N' (EnvLevShp.cons (t := t) s sh) (.cons x ρ) :=
  ⟨envLevCapOk_cons hc hE.cap, EnvLev_cons hv hE.lev, EnvLN_cons hn (EnvLN.mono hN hE.ln)⟩

private theorem LNEnv.consTake {L1 L2 L3 L4 N K : ℕ} {t0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194) (hsum : L1 + L2 + L3 ≤ L4)
    {sh : EnvLevShp Γ} {ρ : Env Γ} (hE : LNEnv L1 L2 L3 L4 N sh ρ)
    (l : Expr pqAtomicOps Γ (.list t0)) {sl : TyLev t0} (hl : evalExprLev sh l = some (sl : TyLev (.list t0)))
    (hnl : NatLN (N + exprDelta l) (.list t0) (l.eval ρ)) {x : t0.denote} (hx : x ∈ (l.eval ρ).take K) :
    LNEnv L1 L2 L3 L4 (N + exprDelta l) (econs (t := t0) sl sh) (.cons x ρ) :=
  let hx' := List.mem_of_mem_take hx
  hE.cons (Nat.le_add_right _ _) (evalExprLev_capOk l sh hE.cap hl)
    (evalExprLev_sound hL200 hsum l sh ρ hl hE.lev x hx') (hnl.2 x hx')

theorem exprLN_fitsW_sound {w L1 L2 L3 L4 L : ℕ}
    (hL : L ≤ 2 ^ 192) (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hsum : L1 + L2 + L3 ≤ L4) (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1))) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (sh : EnvLevShp Γ) {se : TyLev t} (ρ : Env Γ) (N : ℕ),
      9000000000 + 10 * L + sumCapsExpr e ≤ N → Fits w (N + exprDelta e + 1) →
      envLevCapOk sh = true → EnvLev L1 L2 L3 L4 sh ρ → EnvLN N ρ →
      evalExprLev sh e = some se → exprLNOk e = true →
      NatLN (N + exprDelta e) t (e.eval ρ) ∧ exprFitsW w sEnc e ρ := by
  intro Γ t e sh se ρ N hB hNF hcap hlev hln he hok
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  suffices hAux : ∀ (M : ℕ), (∀ {k}, k ≤ M → Fits w k) →
      ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (sh : EnvLevShp Γ) {se : TyLev t} (ρ : Env Γ) (N' : ℕ),
      9000000000 + 10 * L + sumCapsExpr e ≤ N' → N' + exprDelta e + 1 ≤ M →
      LNEnv L1 L2 L3 L4 N' sh ρ → evalExprLev sh e = some se → exprLNOk e = true →
      NatLN (N' + exprDelta e) t (e.eval ρ) ∧ exprFitsW w sEnc e ρ from
    hAux (N + exprDelta e + 1) (fun hk => fits_mono hk hNF) e sh ρ N hB le_rfl ⟨hcap, hlev, hln⟩ he hok
  clear hB hNF hcap hlev hln he hok se sh ρ N e Γ t
  intro M hF Γ t e; induction e with
  | var v => intro _ _ ρ N _ _ hE _ _; exact ⟨NatLN.mono (by dsimp only [exprDelta]; omega) _ (envLN_get ρ v hE.ln), trivial⟩
  | unit | bool _ | none => intro _ _ _ _ _ _ _ _ _; exact ⟨trivial, trivial⟩
  | nil => intro _ _ _ _ _ _ _ _ _; exact ⟨⟨Nat.zero_le _, fun _ hx => nomatch hx⟩, trivial⟩
  | nat n =>
      intro _ _ _ N hB hM _ _ _; dsimp only [sumCapsExpr, exprDelta] at hB hM
      exact ⟨by show n ≤ N + 0; omega, hF (by omega)⟩
  | mulK _ _ _ => intro _ _ _ _ _ _ _ _ hok; simp [exprLNOk] at hok
  | add a b iha ihb =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he
      dsimp only [sumCapsExpr, exprLNOk, exprDelta] at hB hM hok ⊢
      cases hb_lit : isNatLit? b with
      | none =>
          simp only [hb_lit] at hok hM ⊢; cases ha_lit : isNatLit? a with
          | none => simp [ha_lit] at hok
          | some k =>
              simp only [ha_lit] at hok hM ⊢; have hk_le := isNatLit?_le_sumCaps a ha_lit
              obtain ⟨ha_ev, ha_fit⟩ := isNatLit?_spec a ha_lit w ρ
              obtain ⟨hnb, hfb⟩ := ihb sh ρ N (by omega) (by omega) hE hb hok
              have hs : @LE.le Nat _ (Nat.add (a.eval ρ) (b.eval ρ)) (N + (k + exprDelta b)) :=
                Nat.le_trans (Nat.add_le_add (Nat.le_of_eq ha_ev) hnb) (by omega)
              exact ⟨hs, ha_fit (hF (by show k ≤ M; omega)), hfb, hF (Nat.le_trans hs (by omega))⟩
      | some k =>
          simp only [hb_lit] at hok hM ⊢; have hk_le := isNatLit?_le_sumCaps b hb_lit
          obtain ⟨hb_ev, hb_fit⟩ := isNatLit?_spec b hb_lit w ρ
          obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (by omega) hE ha hok
          have hs : @LE.le Nat _ (Nat.add (a.eval ρ) (b.eval ρ)) (N + (exprDelta a + k)) :=
            Nat.le_trans (Nat.add_le_add hna (Nat.le_of_eq hb_ev)) (by omega)
          exact ⟨hs, hfa, hb_fit (hF (by show k ≤ M; omega)), hF (Nat.le_trans hs (by omega))⟩
  | sub a b iha ihb =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (by omega) hE ha h1'
      exact ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hna (by omega)), hfa, (ihb sh ρ N (by omega) (by omega) hE hb h2').2⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      exact ⟨trivial, (iha sh ρ N (by omega) (by omega) hE ha h1').2, (ihb sh ρ N (by omega) (by omega) hE hb h2').2⟩
  | divK k a iha | modK k a iha =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) hM hE ha hok
      exact ⟨by first | exact le_trans (Nat.div_le_self _ _) hna | exact le_trans (Nat.mod_le _ _) hna, hF (by omega), hfa⟩
  | not a iha =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; exact ⟨trivial, (iha sh ρ N hB hM hE ha hok).2⟩
  | len a iha | fst a iha =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; obtain ⟨hna, hfa⟩ := iha sh ρ N hB hM hE ha hok; exact ⟨hna.1, hfa⟩
  | snd a iha =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; obtain ⟨hna, hfa⟩ := iha sh ρ N hB hM hE ha hok; exact ⟨hna.2, hfa⟩
  | inl a iha | inr a iha | some a iha =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; exact iha sh ρ N hB hM hE ha hok
  | pair a b iha ihb =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (by omega) hE ha h1'
      obtain ⟨hnb, hfb⟩ := ihb sh ρ N (by omega) (by omega) hE hb h2'
      exact ⟨⟨NatLN.mono (by omega) _ hna, NatLN.mono (by omega) _ hnb⟩, hfa, hfb⟩
  | ite c a b ihc iha ihb =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hc : sh, c => sc at he; esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he
      simp only [exprLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      have hfc := (ihc sh ρ N (by omega) (by omega) hE hc hok.1.1).2
      simp only [Expr.eval, exprFitsW]; cases c.eval ρ
      · obtain ⟨hnb, hfb⟩ := ihb sh ρ N (by omega) (by omega) hE hb hok.2; exact ⟨NatLN.mono (by omega) _ hnb, hfc, hfb⟩
      · obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (by omega) hE ha hok.1.2; exact ⟨NatLN.mono (by omega) _ hna, hfc, hfa⟩
  | @caseOpt _ t0 _ e n s0 ihe ihn ihs =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit he0 : sh, e => se0 at he; esplit hn : sh, n => sn at he; esplit hs : econs (t := t0) se0 sh, s0 => ss at he
      simp only [exprLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hne, hfe⟩ := ihe sh ρ N (by omega) (by omega) hE he0 hok.1.1
      have hve := evalExprLev_sound hL200 hsum e sh ρ he0 hE.lev; have hce : tyLevCapOk t0 se0 = true := evalExprLev_capOk e sh hE.cap he0
      simp only [Expr.eval, exprFitsW]; rcases hex : e.eval ρ with _ | x
      · obtain ⟨hnn, hfn⟩ := ihn sh ρ N (by omega) (by omega) hE hn hok.1.2; exact ⟨NatLN.mono (by omega) _ hnn, hfe, hfn⟩
      · rw [hex] at hve hne
        obtain ⟨hns, hfs⟩ := ihs _ (.cons x ρ) (N + exprDelta e) (by omega) (by omega) (hE.cons (by omega) hce hve hne) hs hok.2
        exact ⟨NatLN.mono (by omega) _ hns, hfe, hfs⟩
  | caseSum e l r ihe ihl ihr =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit he0 : sh, e => se0 at he; esplit hl : .cons se0.1 sh, l => sl at he; esplit hr : .cons se0.2 sh, r => sr at he
      simp only [exprLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hne, hfe⟩ := ihe sh ρ N (by omega) (by omega) hE he0 hok.1.1
      have hve := evalExprLev_sound hL200 hsum e sh ρ he0 hE.lev
      have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hE.cap he0)
      simp only [Expr.eval, exprFitsW]; rcases hex : e.eval ρ with x | y <;> rw [hex] at hve hne
      · obtain ⟨hnl, hfl⟩ := ihl _ (.cons x ρ) (N + exprDelta e) (by omega) (by omega) (hE.cons (by omega) hc1 hve hne) hl hok.1.2
        exact ⟨NatLN.mono (by omega) _ hnl, hfe, hfl⟩
      · obtain ⟨hnr, hfr⟩ := ihr _ (.cons y ρ) (N + exprDelta e) (by omega) (by omega) (hE.cons (by omega) hc2 hve hne) hr hok.2
        exact ⟨NatLN.mono (by omega) _ hnr, hfe, hfr⟩
  | letE e b ihe ihb =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he; esplit he0 : sh, e => se0 at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hne, hfe⟩ := ihe sh ρ N (by omega) (by omega) hE he0 h1'
      obtain ⟨hnb, hfb⟩ := ihb _ (.cons (e.eval ρ) ρ) (N + exprDelta e) (by omega) (by omega)
        (hE.cons (by omega) (evalExprLev_capOk e sh hE.cap he0) (evalExprLev_sound hL200 hsum e sh ρ he0 hE.lev) hne) he h2'
      exact ⟨NatLN.mono (by omega) _ hnb, hfe, hfb⟩
  | op o a iha =>
      intro sh se ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hna, hfa⟩ := iha sh ρ N hB hM hE ha hok
      have hva := evalExprLev_sound hL200 hsum a sh ρ ha hE.lev; have hca := evalExprLev_capOk a sh hE.cap ha
      have hvo := evalOpLev_sound hL200 o sa he (a.eval ρ) hva; have hco := (evalOpLev_unfold he).2
      have hno := evalOp_natLN (N := N + exprDelta a) h1 h2 h3 h4 (by omega) o sa he hca (a.eval ρ) hva
      have hfl := evalOpLev_flat he; have hnFit := hF (by omega : N + exprDelta a ≤ M)
      have hvDom := valLev_natLN_valFitsW hbFits hnFit h1 h2 h3 h4 hca hva hna
      have hvCod := valLev_natLN_valFitsW hbFits hnFit h1 h2 h3 h4 hco hvo hno
      have := flatTy_io_le h1 h2 h3 h4 _ sa (a.eval ρ) hfl.1 hca hva hvDom
      have := flatTy_io_le h1 h2 h3 h4 _ se (pqAtomicOps.eval o (a.eval ρ)) hfl.2.1 hco hvo hvCod
      have hioW : pqAtomicOps.ioW o (a.eval ρ) ≤ 16 * (w + 4000000 + 10 * L + 16) := by
        dsimp only [pqAtomicOps, atomicPureOps, ReductionDsl.Ops.ioW] at *
        have := Nat.mul_le_mul_right (w + 4000000 + 10 * L + 16) hfl.2.2.1
        have := Nat.mul_le_mul_right (w + 4000000 + 10 * L + 16) hfl.2.2.2; omega
      exact ⟨hno, hfa, hvCod, fits_mono (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hioW 1)) hioFits⟩
  | cons x l ihx ihl =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hx : sh, x => sx at he; esplit hl : sh, l => sl at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hnx, hfx⟩ := ihx sh ρ N (by omega) (by omega) hE hx h1'
      obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (by omega) hE hl h2'
      have hlen := hnl.1
      exact ⟨⟨by dsimp only [Expr.eval, List.length_cons]; omega, fun y hy => (List.mem_cons.mp hy).elim
        (fun h => h ▸ NatLN.mono (by omega) _ hnx) (fun hy' => NatLN.mono (by omega) _ (hnl.2 y hy'))⟩, hfx, hfl, hF (by omega)⟩
  | take n l ihn ihl =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hn : sh, n => sn at he; esplit hl : sh, l => sl at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (by omega) hE hl h2'
      exact ⟨⟨by dsimp only [Expr.eval]; have := List.length_take_le' (n.eval ρ) (l.eval ρ); have := hnl.1; omega,
        fun y hy => NatLN.mono (by omega) _ (hnl.2 y (List.mem_of_mem_take hy))⟩,
        (ihn sh ρ N (by omega) (by omega) hE hn h1').2, hfl⟩
  | appendL K a b iha ihb =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; esplit hb : sh, b => sb at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (by omega) hE ha h1'
      obtain ⟨hnb, hfb⟩ := ihb sh ρ N (by omega) (by omega) hE hb h2'
      exact ⟨⟨by dsimp only [Expr.eval]; have := List.length_take_le K (a.eval ρ ++ b.eval ρ); omega,
        fun y hy => (List.mem_append.mp (List.mem_of_mem_take hy)).elim
          (fun hy' => NatLN.mono (by omega) _ (hna.2 y hy')) (fun hy' => NatLN.mono (by omega) _ (hnb.2 y hy'))⟩,
        hF (by omega), hfa, hfb⟩
  | @findB _ t0 K l p ihl ihp =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hp : econs (t := t0) sl sh, p => sp at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (by omega) hE hl h1'
      exact ⟨by simp only [Expr.eval]; cases hf : ((l.eval ρ).take K).find? _ with
          | none => trivial | some v => exact NatLN.mono (by omega) _ (hnl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))),
        hF (by omega), hfl, fun x hx => (ihp _ (.cons x ρ) (N + exprDelta l) (by omega) (by omega) (hE.consTake hL200 hsum l hl hnl hx) hp h2').2⟩
  | @anyB _ t0 K l p ihl ihp =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hp : econs (t := t0) sl sh, p => sp at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (by omega) hE hl h1'
      exact ⟨trivial, hF (by omega), hfl, fun x hx =>
        (ihp _ (.cons x ρ) (N + exprDelta l) (by omega) (by omega) (hE.consTake hL200 hsum l hl hnl hx) hp h2').2⟩
  | @mapB _ t0 _ K l f ihl ihf =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hf : econs (t := t0) sl sh, f => sf at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (by omega) hE hl h1'
      have step := fun x (hx : x ∈ (l.eval ρ).take K) => ihf _ (.cons x ρ) (N + exprDelta l) (by omega) (by omega) (hE.consTake hL200 hsum l hl hnl hx) hf h2'
      exact ⟨⟨by dsimp only [Expr.eval]; rw [List.length_map]; have := List.length_take_le K (l.eval ρ); omega,
        fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact NatLN.mono (by omega) _ (step x hx).1⟩,
        hF (by omega), hfl, fun x hx => (step x hx).2⟩
  | @foldrB _ t0 u0 K l z f ihl ihz ihf =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hl : sh, l => sl at he; esplit hz : sh, z => sz at he
      esplit hf1 : econs (t := t0) sl (.cons sz sh), f => s1 at he; set inv := tyLevJoin u0 sz s1
      esplit hf2 : econs (t := t0) sl (.cons inv sh), f => s2 at he; bool_split hle : tyLevLeB u0 s2 inv at he
      simp only [exprLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (by omega) hE hl hok.1.1
      obtain ⟨hnz, hfz⟩ := ihz sh ρ N (by omega) (by omega) hE hz hok.1.2
      have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hE.lev; have hvz := valLev_join_left hsum u0 sz s1 (evalExprLev_sound hL200 hsum z sh ρ hz hE.lev)
      have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hE.cap hl; have hcz := evalExprLev_capOk z sh hE.cap hz
      have hcinv := tyLevCapOk_join u0 sz s1 hcz (evalExprLev_capOk f _ (envLevCapOk_cons hcl (envLevCapOk_cons hcz hE.cap)) hf1)
      let N0 := N + exprDelta l + exprDelta z
      have hStep : ∀ k, k < K → ∀ (x : t0.denote) (acc : u0.denote),
          ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x → NatLN (N + exprDelta l) t0 x →
          ValLev L1 L2 L3 L4 u0 inv acc → NatLN (N0 + k * exprDelta f) u0 acc →
          NatLN (N0 + (k + 1) * exprDelta f) u0 (f.eval (.cons x (.cons acc ρ))) ∧ exprFitsW w sEnc f (.cons x (.cons acc ρ)) :=
        fun k hk x acc hvx hnx hvacc hnacc => by
          have hmul : k * exprDelta f + exprDelta f ≤ K * exprDelta f := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right (exprDelta f) hk
          have hE' := (hE.cons (by dsimp only [N0]; omega) hcinv hvacc hnacc).cons le_rfl hcl hvx (NatLN.mono (by dsimp only [N0]; omega) t0 hnx)
          obtain ⟨hnf, hff⟩ := ihf _ (.cons x (.cons acc ρ)) (N0 + k * exprDelta f) (by dsimp only [N0]; omega) (by dsimp only [N0]; omega) hE' hf2 hok.2
          exact ⟨NatLN.mono (by dsimp only [N0]; simp [Nat.add_mul]; omega) u0 hnf, hff⟩
      have hFold : ∀ ys : List t0.denote, ys.length ≤ K →
          (∀ x ∈ ys, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x ∧ NatLN (N + exprDelta l) t0 x) →
          ValLev L1 L2 L3 L4 u0 inv (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
          NatLN (N0 + ys.length * exprDelta f) u0 (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) := by
        intro ys; induction ys with
        | nil => intro _ _; exact ⟨hvz, NatLN.mono (by dsimp only [N0]; omega) u0 hnz⟩
        | cons y ys ih =>
            intro hlen hys; simp only [List.length_cons] at hlen
            obtain ⟨hv_a, hn_a⟩ := ih (by omega) (fun x hx => hys x (List.mem_cons_of_mem y hx))
            obtain ⟨hvy, hny⟩ := hys y List.mem_cons_self
            exact ⟨valLev_of_leB u0 s2 inv hle (evalExprLev_sound hL200 hsum f _ _ hf2 (EnvLev_cons hvy (EnvLev_cons hv_a hE.lev))),
              (hStep ys.length (by omega) y _ hvy hny hv_a hn_a).1⟩
      have htl := List.length_take_le K (l.eval ρ)
      have htm : ∀ x ∈ (l.eval ρ).take K, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x ∧ NatLN (N + exprDelta l) t0 x :=
        fun x hx => ⟨hvl x (List.mem_of_mem_take hx), hnl.2 x (List.mem_of_mem_take hx)⟩
      have := Nat.mul_le_mul_right (exprDelta f) htl
      refine ⟨NatLN.mono (by dsimp only [N0]; omega) u0 (hFold _ htl htm).2, hF (by omega), hfl, hfz, fun j x hjx => ?_⟩
      have hdl : (((l.eval ρ).take K).drop (j + 1)).length < K := by
        have := (List.getElem?_eq_some_iff.mp hjx).1; simp only [List.length_drop]; omega
      obtain ⟨hv_a, hn_a⟩ := hFold _ (Nat.le_of_lt hdl) (fun y hy => htm y (List.mem_of_mem_drop hy))
      obtain ⟨hvx, hnx⟩ := htm x (List.mem_of_getElem? hjx)
      exact (hStep _ hdl x _ hvx hnx hv_a hn_a).2
  | tconst a iha =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit ha : sh, a => sa at he; obtain ⟨hna, hfa⟩ := iha sh ρ N hB hM hE ha hok; exact ⟨fun _ => hna, hfa⟩
  | tget m i ihm ihi =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hm : sh, m => sm at he; esplit hi : sh, i => si at he
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hnm, hfm⟩ := ihm sh ρ N (by omega) (by omega) hE hm h1'
      exact ⟨NatLN.mono (by omega) _ (hnm _), hfm, (ihi sh ρ N (by omega) (by omega) hE hi h2').2⟩
  | tset m i a ihm ihi iha =>
      intro sh _ ρ N hB hM hE he hok; dsimp only [evalExprLev] at he
      esplit hm : sh, m => sm at he; esplit hi : sh, i => si at he; esplit ha : sh, a => sa at he
      simp only [exprLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsExpr, exprDelta] at hB hM ⊢
      obtain ⟨hnm, hfm⟩ := ihm sh ρ N (by omega) (by omega) hE hm hok.1.1
      obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (by omega) hE ha hok.2
      exact ⟨fun j => by simp only [Expr.eval]; split <;> [exact NatLN.mono (by omega) _ hna; exact NatLN.mono (by omega) _ (hnm j)],
        hfm, (ihi sh ρ N (by omega) (by omega) hE hi hok.1.2).2, hfa⟩

theorem sample_natLN_fitsW {w N : ℕ} (hb : Fits w (9 * 4000000 + 512)) (hn : Fits w N)
    (s : pqAuthSigAndDdhIface.smp.Samp) (x : (pqAuthSigAndDdhIface.smp.sDom s).denote)
    (hTag : sampIdxCap s ≤ N)
    (v : (pqAuthSigAndDdhIface.smp.sTy s).denote)
    (hv : v ∈ support (pqAuthSigAndDdhIface.smp.samp s x)) :
    NatLN N (pqAuthSigAndDdhIface.smp.sTy s) v ∧
      ValFitsW w sEnc (pqAuthSigAndDdhIface.smp.sTy s) v := by
  rcases s with _ | K | mb
  · exact ⟨trivial, trivial⟩
  · dsimp only [sampIdxCap] at hTag
    dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface,
      ReductionDsl.atomicBaseSamplers, ReductionDsl.unifSamplers,
      ReductionDsl.sampleIndex] at hv ⊢
    split at hv
    · have hlt : @LT.lt Nat _ v K := by simpa using hv
      have hvle : @LE.le Nat _ v N := Nat.le_trans (Nat.le_of_lt hlt) hTag
      exact ⟨hvle, fits_mono hvle hn⟩
    · have hv0 : @Eq Nat v 0 := by simpa using hv
      have hvle : @LE.le Nat _ v N := by rw [hv0]; exact Nat.zero_le N
      exact ⟨hvle, fits_mono hvle hn⟩
  · have hvl := sample_valLev_const_zero 0 0 0 0 (.base mb) x v
    have hcap := tyLevCapOk_const (Nat.zero_le _) (pqAuthSigAndDdhIface.smp.sTy (.base mb))
    have hno : NatLN N (pqAuthSigAndDdhIface.smp.sTy (.base mb)) v := by cases mb <;> trivial
    exact ⟨hno, valLev_natLN_valFitsW (L := 0) (by simpa using hb) hn le_rfl le_rfl le_rfl le_rfl
      hcap hvl hno⟩

theorem query_cod_noNatList (g : pqAuthSigAndDdhIface.Tag) :
    noNatListTy (pqAuthSigAndDdhIface.cod g) = true := by
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt <;> rfl
  · cases ft <;> rfl
  · rfl
  · rfl

theorem compLN_fitsW_sound {w L1 L2 L3 L4 L spqrSendCap : ℕ}
    (hsCap : spqrSendCap ≤ 4000000) (hL : L ≤ 2 ^ 192)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L) (hsum : L1 + L2 + L3 ≤ L4)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t} (ρ : Env Γ) (N : ℕ),
      9000000000 + 10 * L + sumCapsComp c ≤ N → Fits w (N + compDelta c + 1) →
      envLevCapOk sh = true → EnvLev L1 L2 L3 L4 sh ρ → EnvLN N ρ →
      evalCompLev spqrSendCap tight sh c = some sc → compLNOk c = true →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        NatLN (N + compDelta c) t v) ∧
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ := by
  intro Γ t c sh sc ρ N hB hNF hcap hlev hln hc hok
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  let A := nativeAnsAG pqAuthSigDdhAnsBridge capG
  suffices hAux : ∀ (M : ℕ), (∀ {k}, k ≤ M → Fits w k) →
      ∀ {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t} (ρ : Env Γ) (N' : ℕ),
      9000000000 + 10 * L + sumCapsComp c ≤ N' → N' + compDelta c + 1 ≤ M →
      LNEnv L1 L2 L3 L4 N' sh ρ → evalCompLev spqrSendCap tight sh c = some sc → compLNOk c = true →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        NatLN (N' + compDelta c) t v) ∧
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ from
    hAux (N + compDelta c + 1) (fun hk => fits_mono hk hNF) c sh ρ N hB le_rfl ⟨hcap, hlev, hln⟩ hc hok
  clear hB hNF hcap hlev hln hc hok sc sh ρ N c Γ t
  intro M hF
  have hExpr : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (sh : EnvLevShp Γ) {se : TyLev t} (ρ : Env Γ) (N' : ℕ),
      9000000000 + 10 * L + sumCapsExpr e ≤ N' → N' + exprDelta e + 1 ≤ M →
      LNEnv L1 L2 L3 L4 N' sh ρ → evalExprLev sh e = some se → exprLNOk e = true →
      NatLN (N' + exprDelta e) t (e.eval ρ) ∧ exprFitsW w sEnc e ρ :=
    fun e sh _ ρ N' hB' hM' hE' he' hok' =>
      exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N' hB' (hF hM') hE'.cap hE'.lev hE'.ln he' hok'
  intro Γ t c; induction c with
  | ret e =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev, sumCapsComp, compDelta] at hc hB hM ⊢
      obtain ⟨hne, hfe⟩ := hExpr e sh ρ N hB hM hE hc hok
      exact ⟨fun v hv => by rw [mem_gsupp_pure hv]; exact hne, hfe⟩
  | bind c k ihc ihk =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      opt_split hc0 : evalCompLev spqrSendCap tight sh c => s0 at hc
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hnc, hfc⟩ := ihc sh ρ N (by omega) (by omega) hE hc0 h1'
      have hvc := (evalCompLev_sound hL200 hsum tight hSend hAll c sh ρ hc0 hE.lev).1
      have hcs0 := evalCompLev_capOk hsCap tight c sh hE.cap hc0
      have hK := fun x hx => ihk _ (.cons x ρ) (N + compDelta c) (by omega) (by omega)
        (hE.cons (by omega) hcs0 (hvc x hx) (hnc x hx)) hc h2'
      exact ⟨fun v hv => by obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; exact NatLN.mono (by omega) _ ((hK x hx).1 v hv'),
        hfc, fun x hx => ⟨valLev_natLN_valFitsW hbFits (hF (by omega)) h1 h2 h3 h4 hcs0 (hvc x hx) (hnc x hx), (hK x hx).2⟩⟩
  | ite b c d ihc ihd =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit hb : sh, b => sb at hc; opt_split hc1 : evalCompLev spqrSendCap tight sh c => s1 at hc
      opt_split hd1 : evalCompLev spqrSendCap tight sh d => s2 at hc
      simp only [compLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      have hfb := (hExpr b sh ρ N (by omega) (by omega) hE hb hok.1.1).2
      simp only [wireEval, compFitsW]; cases b.eval ρ
      · obtain ⟨hnd, hfd⟩ := ihd sh ρ N (by omega) (by omega) hE hd1 hok.2; exact ⟨fun v hv => NatLN.mono (by omega) _ (hnd v hv), hfb, hfd⟩
      · obtain ⟨hnc, hfc⟩ := ihc sh ρ N (by omega) (by omega) hE hc1 hok.1.2; exact ⟨fun v hv => NatLN.mono (by omega) _ (hnc v hv), hfb, hfc⟩
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hn : evalCompLev spqrSendCap tight sh n => sn at hc
      opt_split hs : evalCompLev spqrSendCap tight (econs (t := t0) se sh) s0 => ss at hc
      simp only [compLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hne, hfe⟩ := hExpr e sh ρ N (by omega) (by omega) hE he hok.1.1
      have hve := evalExprLev_sound hL200 hsum e sh ρ he hE.lev; have hce : tyLevCapOk t0 se = true := evalExprLev_capOk e sh hE.cap he
      simp only [wireEval, compFitsW]; rcases hex : e.eval ρ with _ | x
      · obtain ⟨hnn, hfn⟩ := ihn sh ρ N (by omega) (by omega) hE hn hok.1.2; exact ⟨fun v hv => NatLN.mono (by omega) _ (hnn v hv), hfe, hfn⟩
      · rw [hex] at hve hne
        obtain ⟨hns, hfs⟩ := ihs _ (.cons x ρ) (N + exprDelta e) (by omega) (by omega) (hE.cons (by omega) hce hve hne) hs hok.2
        exact ⟨fun v hv => NatLN.mono (by omega) _ (hns v hv), hfe, hfs⟩
  | caseSum e l r ihl ihr =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hl : evalCompLev spqrSendCap tight (.cons se.1 sh) l => sl at hc
      opt_split hr : evalCompLev spqrSendCap tight (.cons se.2 sh) r => sr at hc
      simp only [compLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hne, hfe⟩ := hExpr e sh ρ N (by omega) (by omega) hE he hok.1.1
      have hve := evalExprLev_sound hL200 hsum e sh ρ he hE.lev
      have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hE.cap he)
      simp only [wireEval, compFitsW]; rcases hex : e.eval ρ with x | y <;> rw [hex] at hve hne
      · obtain ⟨hnl, hfl⟩ := ihl _ (.cons x ρ) (N + exprDelta e) (by omega) (by omega) (hE.cons (by omega) hc1 hve hne) hl hok.1.2
        exact ⟨fun v hv => NatLN.mono (by omega) _ (hnl v hv), hfe, hfl⟩
      · obtain ⟨hnr, hfr⟩ := ihr _ (.cons y ρ) (N + exprDelta e) (by omega) (by omega) (hE.cons (by omega) hc2 hve hne) hr hok.2
        exact ⟨fun v hv => NatLN.mono (by omega) _ (hnr v hv), hfe, hfr⟩
  | sample s e =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      have hTag : sampIdxCap s ≤ N + exprDelta e := by omega
      have hb0 := fits_mono (by omega : 9 * 4000000 + 512 ≤ 9 * (4000000 + 10 * L) + 512) hbFits
      have hn0 := hF (by omega : N + exprDelta e ≤ M)
      exact ⟨fun v hv => (sample_natLN_fitsW hb0 hn0 s (e.eval ρ) hTag v (gsupp_coins_subset A _ hv)).1,
        (hExpr e sh ρ N (by omega) hM hE he hok).2, fun v hv => (sample_natLN_fitsW hb0 hn0 s (e.eval ρ) hTag v hv).2⟩
  | query g e =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; bool_split hq : qArgLevChk tight g se at hc
      dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      exact ⟨fun y _ => natLN_of_noNatList (N + exprDelta e) _ y (query_cod_noNatList g),
        (hExpr e sh ρ N hB hM hE he hok).2,
        fun y hy => valLev_natLN_valFitsW hbFits (hF (by omega)) h1 h2 h3 h4 (queryOutLev_capOk hsCap g)
          (queryOutLev_sound (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) hSend hAll g _ y hy)
          (natLN_of_noNatList (N + exprDelta e) _ y (query_cod_noNatList g))⟩
  | iter K e body ihb =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit he : sh, e => se at hc; opt_split hb1 : evalCompLev spqrSendCap tight (.cons se sh) body => s1 at hc
      set inv := tyLevJoin _ se s1; opt_split hb2 : evalCompLev spqrSendCap tight (.cons inv sh) body => s2 at hc
      bool_split hle : tyLevLeB _ s2 inv at hc; obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok
      dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hne, hfe⟩ := hExpr e sh ρ N (by omega) (by omega) hE he h1'
      have hve := valLev_join_left hsum _ se s1 (evalExprLev_sound hL200 hsum e sh ρ he hE.lev)
      have hce := evalExprLev_capOk e sh hE.cap he
      have hcinv := tyLevCapOk_join _ se s1 hce (evalCompLev_capOk hsCap tight body _ (envLevCapOk_cons hce hE.cap) hb1)
      have hStep := fun (j : ℕ) (hj : j < K) a (hva : ValLev L1 L2 L3 L4 _ inv a) (hna : NatLN (N + exprDelta e + j * compDelta body) _ a) => by
        have hmul : j * compDelta body + compDelta body ≤ K * compDelta body := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right (compDelta body) hj
        exact ihb _ (.cons a ρ) (N + exprDelta e + j * compDelta body) (by omega) (by omega) (hE.cons (by omega) hcinv hva hna) hb2 h2'
      have hIter : ∀ j ≤ K, ∀ a ∈ gsupp sdI A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
          ValLev L1 L2 L3 L4 _ inv a ∧ NatLN (N + exprDelta e + j * compDelta body) _ a := by
        intro j; induction j with
        | zero => intro _ a ha; rw [mem_gsupp_pure ha]; exact ⟨hve, by simpa using hne⟩
        | succ j ih =>
            intro hj a ha; rw [iterM_succ_right] at ha; obtain ⟨a0, ha0, ha'⟩ := mem_gsupp_bind ha
            obtain ⟨hva0, hna0⟩ := ih (by omega) a0 ha0
            exact ⟨valLev_of_leB _ s2 inv hle ((evalCompLev_sound hL200 hsum tight hSend hAll body _ (.cons a0 ρ) hb2 (EnvLev_cons hva0 hE.lev)).1 a ha'),
              NatLN.mono (by simp [Nat.add_mul]; omega) _ ((hStep j (by omega) a0 hva0 hna0).1 a ha')⟩
      refine ⟨fun v hv => NatLN.mono (by omega) _ (hIter K le_rfl v hv).2, hF (by omega), hfe, fun j hj a ha => ?_⟩
      obtain ⟨hva, hna⟩ := hIter j (Nat.le_of_lt hj) a ha
      have := Nat.mul_le_mul_right (compDelta body) (Nat.le_of_lt hj)
      exact ⟨valLev_natLN_valFitsW hbFits (hF (by omega)) h1 h2 h3 h4 hcinv hva hna, (hStep j hj a hva hna).2⟩
  | @findM _ t0 K l p ihp =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hp : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) p => sp at hc
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := hExpr l sh ρ N (by omega) (by omega) hE hl h1'
      exact ⟨fun v hv => by cases v with | none => trivial | some x => exact NatLN.mono (by omega) _ (hnl.2 x (List.mem_of_mem_take (gsupp_findML_mem A _ _ x hv))),
        hF (by omega), hfl, fun x hx => (ihp _ (.cons x ρ) (N + exprDelta l) (by omega) (by omega) (hE.consTake hL200 hsum l hl hnl hx) hp h2').2⟩
  | @anyM _ t0 K l p ihp =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hp : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) p => sp at hc
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := hExpr l sh ρ N (by omega) (by omega) hE hl h1'
      exact ⟨fun _ _ => trivial, hF (by omega), hfl, fun x hx =>
        (ihp _ (.cons x ρ) (N + exprDelta l) (by omega) (by omega) (hE.consTake hL200 hsum l hl hnl hx) hp h2').2⟩
  | @mapM _ t0 _ K l f ihf =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hf : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) f => sf at hc
      obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := hExpr l sh ρ N (by omega) (by omega) hE hl h1'
      have step := fun x (hx : x ∈ (l.eval ρ).take K) => ihf _ (.cons x ρ) (N + exprDelta l) (by omega) (by omega) (hE.consTake hL200 hsum l hl hnl hx) hf h2'
      refine ⟨fun ys hys => ?_, hF (by omega), hfl, fun x hx => (step x hx).2⟩
      obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ _ _ hys
      exact ⟨by have := List.length_take_le K (l.eval ρ); omega,
        fun y hy => by obtain ⟨x, hx, hy'⟩ := hmem y hy; exact NatLN.mono (by omega) _ ((step x hx).1 y hy')⟩
  | @consumeFirstM _ t0 K l p mk ihp =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; opt_split hp : evalCompLev spqrSendCap tight (econs (t := t0) sl sh) p => sp at hc
      esplit hm : econs (t := t0) sl sh, mk => sm at hc
      simp only [compLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := hExpr l sh ρ N (by omega) (by omega) hE hl hok.1.1
      have stepM := fun x (hx : x ∈ (l.eval ρ).take K) => hExpr mk _ (.cons x ρ) (N + exprDelta l) (by omega) (by omega) (hE.consTake hL200 hsum l hl hnl hx) hm hok.2
      refine ⟨fun v hv => ⟨trivial, ?_⟩, hF (by omega), hfl, fun x hx =>
        ⟨(ihp _ (.cons x ρ) (N + exprDelta l) (by omega) (by omega) (hE.consTake hL200 hsum l hl hnl hx) hp hok.1.2).2, (stepM x hx).2⟩⟩
      obtain ⟨hlen, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ _ hv
      exact ⟨by have := List.length_take_le' K (l.eval ρ); have := hnl.1; omega, fun y hy => by
        obtain ⟨x, hx, heq | heq⟩ := hmem y hy <;> rw [heq]
        · exact NatLN.mono (by omega) _ (hnl.2 x (List.mem_of_mem_take hx))
        · exact NatLN.mono (by omega) _ (stepM x hx).1⟩
  | @foldM _ t0 b0 K l z f ihf =>
      intro sh _ ρ N hB hM hE hc hok; dsimp only [evalCompLev] at hc
      esplit hl : sh, l => sl at hc; esplit hz : sh, z => sz at hc
      opt_split hf1 : evalCompLev spqrSendCap tight (econs (t := t0) sl (.cons sz sh)) f => s1 at hc
      set inv := tyLevJoin b0 sz s1
      opt_split hf2 : evalCompLev spqrSendCap tight (econs (t := t0) sl (.cons inv sh)) f => s2 at hc
      bool_split hle : tyLevLeB b0 s2 inv at hc
      simp only [compLNOk, Bool.and_eq_true] at hok; dsimp only [sumCapsComp, compDelta] at hB hM ⊢
      obtain ⟨hnl, hfl⟩ := hExpr l sh ρ N (by omega) (by omega) hE hl hok.1.1
      obtain ⟨hnz, hfz⟩ := hExpr z sh ρ N (by omega) (by omega) hE hz hok.1.2
      have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hE.lev; have hvz := valLev_join_left hsum b0 sz s1 (evalExprLev_sound hL200 hsum z sh ρ hz hE.lev)
      have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hE.cap hl; have hcz := evalExprLev_capOk z sh hE.cap hz
      have hcinv := tyLevCapOk_join b0 sz s1 hcz (evalCompLev_capOk hsCap tight f _ (envLevCapOk_cons hcl (envLevCapOk_cons hcz hE.cap)) hf1)
      let N0 := N + exprDelta l + exprDelta z
      have hStep := fun (k : ℕ) (hk : k < K) (x : t0.denote) (acc : b0.denote)
          (hvx : ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x) (hnx : NatLN (N + exprDelta l) t0 x)
          (hvacc : ValLev L1 L2 L3 L4 b0 inv acc) (hnacc : NatLN (N0 + k * compDelta f) b0 acc) => by
        have hmul : k * compDelta f + compDelta f ≤ K * compDelta f := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right (compDelta f) hk
        have hE' := (hE.cons (by dsimp only [N0]; omega) hcinv hvacc hnacc).cons le_rfl hcl hvx (NatLN.mono (by dsimp only [N0]; omega) t0 hnx)
        exact ihf _ (.cons x (.cons acc ρ)) (N0 + k * compDelta f) (by dsimp only [N0]; omega) (by dsimp only [N0]; omega) hE' hf2 hok.2
      have hFold : ∀ xs : List t0.denote, xs.length ≤ K →
          (∀ x ∈ xs, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x ∧ NatLN (N + exprDelta l) t0 x) →
          ∀ acc ∈ gsupp sdI A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
          ValLev L1 L2 L3 L4 b0 inv acc ∧ NatLN (N0 + xs.length * compDelta f) b0 acc := by
        intro xs; induction xs using List.reverseRecOn with
        | nil => intro _ _ acc hacc; rw [mem_gsupp_pure hacc]; exact ⟨hvz, NatLN.mono (by dsimp only [N0]; omega) b0 hnz⟩
        | append_singleton xs x ih =>
            intro hlen hxs acc hacc; simp only [List.length_append, List.length_singleton] at hlen
            rw [foldML_append_single] at hacc; obtain ⟨acc0, hacc0, hacc'⟩ := mem_gsupp_bind hacc
            obtain ⟨hv0, hn0⟩ := ih (by omega) (fun y hy => hxs y (List.mem_append_left _ hy)) acc0 hacc0
            obtain ⟨hvx, hnx⟩ := hxs x (List.mem_append_right _ (by simp))
            exact ⟨valLev_of_leB b0 s2 inv hle ((evalCompLev_sound hL200 hsum tight hSend hAll f _ (.cons x (.cons acc0 ρ)) hf2 (EnvLev_cons hvx (EnvLev_cons hv0 hE.lev))).1 acc hacc'),
              NatLN.mono (by dsimp only [N0]; simp [Nat.add_mul]; omega) b0 ((hStep xs.length (by omega) x acc0 hvx hnx hv0 hn0).1 acc hacc')⟩
      have htl := List.length_take_le K (l.eval ρ)
      have htm : ∀ x ∈ (l.eval ρ).take K, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x ∧ NatLN (N + exprDelta l) t0 x :=
        fun x hx => ⟨hvl x (List.mem_of_mem_take hx), hnl.2 x (List.mem_of_mem_take hx)⟩
      have := Nat.mul_le_mul_right (compDelta f) htl
      refine ⟨fun v hv => NatLN.mono (by dsimp only [N0]; omega) b0 (hFold _ htl htm v hv).2,
        hF (by omega), hfl, hfz, fun j hj x hjx acc hacc => ?_⟩
      have hjl := List.length_take_le j (l.eval ρ)
      obtain ⟨hvacc, hnacc⟩ := hFold ((l.eval ρ).take j) (le_trans hjl (Nat.le_of_lt hj))
        (fun y hy => ⟨hvl y (List.mem_of_mem_take hy), hnl.2 y (List.mem_of_mem_take hy)⟩) acc hacc
      have := Nat.mul_le_mul_right (compDelta f) hjl; have := Nat.mul_le_mul_right (compDelta f) (Nat.le_of_lt hj)
      have hnacc' : NatLN (N0 + j * compDelta f) b0 acc := NatLN.mono (by dsimp only [N0]; omega) b0 hnacc
      exact ⟨valLev_natLN_valFitsW hbFits (hF (by dsimp only [N0]; omega)) h1 h2 h3 h4 hcinv hvacc hnacc',
        (hStep j hj x acc (hvl x (List.mem_of_getElem? hjx)) (hnl.2 x (List.mem_of_getElem? hjx)) hvacc hnacc').2⟩

end ReflectiveBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev
