/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`levBaseAbs` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (`PipeBundle` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe
-- proof-setup: allow-public-import (`AuthKindFuels` in exported signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
-- proof-setup: allow-public-import (`avlHeightCap` in exported signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
-- proof-setup: allow-public-import (`UnboundedAuthSide` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
-- proof-setup: allow-public-import (`pqAuthEMF`, `pqAuthMFOpB` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import ProofLib.Solvers

/-!
# Symbolic Shape / Work Domain & Pure-Op Soundness for PQXDH `Auth` (`PqAuthRegimeDomain`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Defines the `levBaseAbs`-backed abstract domain (`pqBaseAbs`, `LinB`, `NatB`, `FuelTag`, `WorkP`,
`RShp`, `REnv`), `pqAuthEMF` pure-op evaluators (`pqOpOut`, `pqOpWork`, `pqOpEval`), global
`UnboundedAuthSide` headroom (`unboundedAuthSide_fitGlob`), and `reSampPipeEq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Iface PB Sig Ty Var bits
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (pbVarint_length_le_bits)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe (PipeBundle astCompM_reSampC_inv
  cDepth_reSampC compFitsW_reSampC_of compQFit_reSampC_of gsupp_reSampC_subset unReSampAst
  unReSampSiteD)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (LevBaseDom levBaseAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (sEnc_bv128_length sEnc_bv256_length
  sEnc_u32_length sEnc_u64_length sEnc_u8_length)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (sEnc_bv512_length)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (sEnc_pu32_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB
  pqAuthEMF_opTableOKSize_opB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (sEnc_bytes_len sEnc_pbytes_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqEMF_opX_bv256ToPbytes32
  pqEMF_opX_bytesEq_le pqEMF_opX_bytesLtOp_le pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons
  pqEMF_opX_pbytesDrop pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesTakeK
  pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32OfNat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)

/-! ## §1. `pqBaseAbs` & Symbolic Shape / Work Algebra -/

@[expose] def pqLevPred : (b : AtomicSort) → ℕ → pqAtomicSig.den b → Prop
  | .pbytes _, k, bs | .bytes _, k, bs => bs.length ≤ k
  | _, _, _ => True

theorem pqLevPred_mono (b : AtomicSort) (k₁ k₂ : ℕ) (v : pqAtomicSig.den b) (h : k₁ ≤ k₂) :
    pqLevPred b k₁ v → pqLevPred b k₂ v := by
  cases b <;> first | exact (·.trans h) | exact id

/-- Shared `levBaseAbs` base domain for all PQXDH `Auth` reductions. -/
@[expose] def pqBaseAbs : BaseAbs pqAtomicSig sEnc :=
  levBaseAbs pqAtomicSig sEnc pqLevPred pqLevPred_mono

@[expose] def pbDom (L : ℕ) : LevBaseDom := ⟨L, L, 9 * L + 1⟩
@[expose] def fixDom (sz enc : ℕ) : LevBaseDom := ⟨0, sz, enc⟩

private theorem blocks_div_le (x : ℕ) (w₀ : ℕ+) : (x + w₀.val - 1) / w₀.val ≤ x := by
  have hw := w₀.pos
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by bound_solve)]
  · exact Nat.div_le_of_le_mul (Nat.sub_le_iff_le_add.mpr (by nlinarith))

theorem sat_pbDom {w L : ℕ} {m : ℕ+} {bs : Bytes} (h : bs.length ≤ L) :
    AbsVal.Sat pqBaseAbs w (PB m) (pbDom L) bs :=
  ⟨h, (blocks_div_le bs.length m).trans h, by
    change (sEnc (S := pqAtomicSig) (.pbytes m) bs).length ≤ 9 * L + 1
    rw [sEnc_pbytes_len]; bound_solve⟩

theorem sat_bytesDom {w L : ℕ} {m : ℕ+} {bs : List (BitVec 8)} (h : bs.length ≤ L) :
    AbsVal.Sat pqBaseAbs w (B m) (pbDom L) bs :=
  ⟨h, (blocks_div_le bs.length m).trans h, by
    change (sEnc (S := pqAtomicSig) (.bytes m) bs).length ≤ 9 * L + 1
    rw [sEnc_bytes_len]; bound_solve⟩

/-- Linear byte-length bound `c + aM * M` (`M = 0` worst-case, `M = |m|` honest). -/
structure LinB where
  c : ℕ
  aM : ℕ
  deriving DecidableEq, Repr

namespace LinB

@[expose] def eval (M : ℕ) (b : LinB) : ℕ := b.c + b.aM * M
@[expose] def const (c : ℕ) : LinB := ⟨c, 0⟩
@[expose] def add (a b : LinB) : LinB := ⟨a.c + b.c, a.aM + b.aM⟩
@[expose] def join (a b : LinB) : LinB :=
  if a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c then a
  else if b.aM = 0 ∧ a.c + a.aM * 2 ^ 20 ≤ b.c then b
  else ⟨max a.c b.c, max a.aM b.aM⟩
@[expose] def le (a b : LinB) : Bool := decide (a.c ≤ b.c) && decide (a.aM ≤ b.aM)
@[expose] def pick (a b : LinB) : LinB :=
  if a.aM < b.aM then a else if b.aM < a.aM then b else if a.c ≤ b.c then a else b
@[expose] def fitsOk (b : LinB) : Bool := decide (b.c ≤ 2 ^ 24) && decide (b.aM ≤ 16)

theorem le_eval {M : ℕ} {a b : LinB} (h : a.le b = true) : a.eval M ≤ b.eval M := by
  simp only [le, Bool.and_eq_true, decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right M h.2; simp only [eval]; bound_solve

theorem join_left {M : ℕ} (hM : M ≤ 2 ^ 20) (a b : LinB) : a.eval M ≤ (a.join b).eval M := by
  unfold join; split_ifs with h1 h2
  · exact le_rfl
  · have := Nat.mul_le_mul_left a.aM hM
    simp only [eval, h2.1, Nat.zero_mul, Nat.add_zero]; bound_solve
  · have := Nat.mul_le_mul_right M (le_max_left a.aM b.aM)
    simp only [eval]; bound_solve

theorem join_right {M : ℕ} (hM : M ≤ 2 ^ 20) (a b : LinB) : b.eval M ≤ (a.join b).eval M := by
  unfold join; split_ifs with h1 h2
  · have := Nat.mul_le_mul_left b.aM hM
    simp only [eval, h1.1, Nat.zero_mul, Nat.add_zero]; bound_solve
  · exact le_rfl
  · have := Nat.mul_le_mul_right M (le_max_right a.aM b.aM)
    simp only [eval]; bound_solve

theorem pick_ok (M : ℕ) {x y : ℕ} {a b : LinB} (hx : x ≤ a.eval M) (hy : y ≤ b.eval M) :
    min x y ≤ (a.pick b).eval M := by
  unfold pick; split_ifs <;> bound_solve

theorem eval_add (M : ℕ) (a b : LinB) : a.eval M + b.eval M = (a.add b).eval M := by
  simp only [add, eval]; nat_ring

theorem eval_le_of_fitsOk {M : ℕ} (hM : M ≤ 2 ^ 20) {b : LinB} (hb : b.fitsOk = true) :
    b.eval M ≤ 2 ^ 25 := by
  simp only [fitsOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  have := Nat.mul_le_mul hb.2 hM
  simp only [eval]; bound_solve

end LinB

/-- Symbolic nat / list-length bound `c + aI * I + aN * N0`. -/
structure NatB where
  c : ℕ
  aI : ℕ
  aN : ℕ
  deriving DecidableEq, Repr

namespace NatB

@[expose] def eval (I N0 : ℕ) (b : NatB) : ℕ := b.c + b.aI * I + b.aN * N0
@[expose] def const (c : ℕ) : NatB := ⟨c, 0, 0⟩
@[expose] def ofN : NatB := ⟨0, 0, 1⟩
@[expose] def add (a b : NatB) : NatB := ⟨a.c + b.c, a.aI + b.aI, a.aN + b.aN⟩
@[expose] def smul (k : ℕ) (a : NatB) : NatB := ⟨k * a.c, k * a.aI, k * a.aN⟩
@[expose] def join (a b : NatB) : NatB := ⟨max a.c b.c, max a.aI b.aI, max a.aN b.aN⟩
@[expose] def le (a b : NatB) : Bool :=
  decide (a.c ≤ b.c) && decide (a.aI ≤ b.aI) && decide (a.aN ≤ b.aN)
@[expose] def leShift (k : ℕ) (a b : NatB) : Bool :=
  decide (a.c ≤ b.c + b.aN * k ∧ a.aI ≤ b.aI ∧ a.aN ≤ b.aN)
@[expose] def leStep (a b : NatB) : Bool :=
  decide (a.c ≤ b.c + b.aI) && decide (a.aI ≤ b.aI) && decide (a.aN ≤ b.aN)
@[expose] def bumpI (d : ℕ) (a : NatB) : NatB := ⟨a.c, a.aI + d, a.aN⟩
@[expose] def bumpDiff (s a : NatB) : NatB :=
  if s.le a then a else a.bumpI (min 2 (max 1 (s.c - a.c)))
@[expose] def fitsOk (b : NatB) : Bool :=
  (decide (b.aI = 0) && decide (b.aN = 0) && decide (b.c < 2 ^ 64)) ||
    (decide (b.c ≤ 2 ^ 33) && decide (b.aI ≤ 5000) && decide (b.aN ≤ 10000))

theorem le_eval {I N0 : ℕ} {a b : NatB} (h : a.le b = true) : a.eval I N0 ≤ b.eval I N0 := by
  simp only [le, Bool.and_eq_true, decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right I h.1.2; have := Nat.mul_le_mul_right N0 h.2
  simp only [eval]; bound_solve

theorem leShift_eval {k I N0 : ℕ} {a b : NatB} (h : leShift k a b = true) :
    a.eval I N0 ≤ b.eval I (N0 + k) := by
  simp only [leShift, decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right I h.2.1; have := Nat.mul_le_mul_right N0 h.2.2
  simp only [eval, Nat.mul_add]; bound_solve

theorem leStep_eval {I N0 : ℕ} {a b : NatB} (h : a.leStep b = true) :
    a.eval I N0 ≤ b.eval (I + 1) N0 := by
  simp only [leStep, Bool.and_eq_true, decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right I h.1.2; have := Nat.mul_le_mul_right N0 h.2
  simp only [eval, Nat.mul_add, Nat.mul_one]; bound_solve

theorem eval_add (I N0 : ℕ) (a b : NatB) :
    a.eval I N0 + b.eval I N0 = (a.add b).eval I N0 := by
  simp only [add, eval]; nat_ring

theorem eval_smul (I N0 k : ℕ) (a : NatB) : k * a.eval I N0 = (a.smul k).eval I N0 := by
  simp only [smul, eval]; nat_ring

theorem fits_of_fitsOk {w I N0 : ℕ} (hw64 : 64 ≤ w) (hIN : I ≤ 10 * N0)
    (hGlob : Fits w (2 ^ 34 + 100000 * N0)) {b : NatB} (hb : b.fitsOk = true) :
    Fits w (b.eval I N0) := by
  simp only [fitsOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  unfold Fits at hGlob ⊢
  rcases hb with ⟨⟨hI0, hN0⟩, hc⟩ | ⟨⟨hc, hI⟩, hN⟩
  · simp only [eval, hI0, hN0, Nat.zero_mul, Nat.add_zero]; exact lt_of_lt_of_le hc h64
  · simp only [eval]
    have := Nat.mul_le_mul hI hIN; have := Nat.mul_le_mul_right N0 hN; bound_solve

end NatB

/-- Symbolic loop-fuel tag matching `AuthKindFuels` and AVL height caps. -/
inductive FuelTag where
  | const (k : ℕ)
  | kOn (m c : ℕ)
  | kRo (m c : ℕ)
  | kCap
  deriving DecidableEq, Repr

namespace FuelTag

@[expose] def eval (F : AuthKindFuels) : FuelTag → ℕ
  | .const k => k
  | .kOn m c => m * F.K_on + c
  | .kRo m c => m * F.K_ro + c
  | .kCap => avlHeightCap F.K_cap

@[expose] def toNatB : FuelTag → NatB
  | .const k => NatB.const k
  | .kOn m c | .kRo m c => ⟨c, 0, m⟩
  | .kCap => NatB.const 390

@[expose] def small (N0 : ℕ) : FuelTag → Prop
  | .const k => k ≤ N0
  | .kOn m c | .kRo m c => m ≤ 8 ∧ c ≤ 1024
  | .kCap => True

@[expose] def collapseI (tag : FuelTag) (a : NatB) : NatB :=
  match tag with
  | .const k => ⟨a.c + a.aI * k, 0, a.aN⟩
  | .kCap => ⟨a.c + a.aI * 390, 0, a.aN⟩
  | .kOn m c | .kRo m c => ⟨a.c + a.aI * c, 0, a.aN + a.aI * m⟩

theorem eval_collapseI {F : AuthKindFuels} {N0 : ℕ}
    (hOn : F.K_on ≤ N0) (hRo : F.K_ro ≤ N0) (hCap : avlHeightCap F.K_cap ≤ 390)
    (tag : FuelTag) (a : NatB) {m : ℕ} (hm : m ≤ tag.eval F) (I' : ℕ) :
    a.eval m N0 ≤ (collapseI tag a).eval I' N0 := by
  cases tag with
  | const k =>
      simp only [eval] at hm
      have := Nat.mul_le_mul_left a.aI hm
      simp only [collapseI, NatB.eval, Nat.zero_mul, Nat.add_zero]; bound_solve
  | kOn m' c' =>
      simp only [eval] at hm
      simp only [collapseI, NatB.eval, Nat.zero_mul, Nat.add_zero]
      have h1 := Nat.mul_le_mul_left a.aI hm
      have h2 : a.aI * (m' * F.K_on) ≤ a.aI * m' * N0 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hOn)
      rw [Nat.mul_add] at h1; rw [Nat.add_mul]; bound_solve
  | kRo m' c' =>
      simp only [eval] at hm
      simp only [collapseI, NatB.eval, Nat.zero_mul, Nat.add_zero]
      have h1 := Nat.mul_le_mul_left a.aI hm
      have h2 : a.aI * (m' * F.K_ro) ≤ a.aI * m' * N0 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRo)
      rw [Nat.mul_add] at h1; rw [Nat.add_mul]; bound_solve
  | kCap =>
      simp only [eval] at hm
      have := Nat.mul_le_mul_left a.aI (hm.trans hCap)
      simp only [collapseI, NatB.eval, Nat.zero_mul, Nat.add_zero]; bound_solve

end FuelTag

/-- Symbolic `dynX` work polynomial over `(F : AuthKindFuels, M : ℕ)`. -/
structure WorkP where
  c0 : ℕ
  cM : ℕ
  cOn : ℕ
  cOnM : ℕ
  cOn2 : ℕ
  cRo : ℕ
  cRoM : ℕ
  cCap : ℕ
  cCapM : ℕ
  deriving DecidableEq, Repr

namespace WorkP

@[expose] def eval (F : AuthKindFuels) (M : ℕ) (p : WorkP) : ℕ :=
  p.c0 + p.cM * M + p.cOn * F.K_on + p.cOnM * (F.K_on * M) + p.cOn2 * (F.K_on * F.K_on) +
    p.cRo * F.K_ro + p.cRoM * (F.K_ro * M) +
    p.cCap * avlHeightCap F.K_cap + p.cCapM * (avlHeightCap F.K_cap * M)

@[expose] def zero : WorkP := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def const (c : ℕ) : WorkP := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def lin (c kM : ℕ) : WorkP := ⟨c, kM, 0, 0, 0, 0, 0, 0, 0⟩

@[expose] def add (a b : WorkP) : WorkP :=
  ⟨a.c0 + b.c0, a.cM + b.cM, a.cOn + b.cOn, a.cOnM + b.cOnM, a.cOn2 + b.cOn2,
   a.cRo + b.cRo, a.cRoM + b.cRoM, a.cCap + b.cCap, a.cCapM + b.cCapM⟩

@[expose] def join (a b : WorkP) : WorkP :=
  ⟨max a.c0 b.c0, max a.cM b.cM, max a.cOn b.cOn, max a.cOnM b.cOnM, max a.cOn2 b.cOn2,
   max a.cRo b.cRo, max a.cRoM b.cRoM, max a.cCap b.cCap, max a.cCapM b.cCapM⟩

@[expose] def smul (k : ℕ) (a : WorkP) : WorkP :=
  ⟨k * a.c0, k * a.cM, k * a.cOn, k * a.cOnM, k * a.cOn2,
   k * a.cRo, k * a.cRoM, k * a.cCap, k * a.cCapM⟩

@[expose] def mulTag : FuelTag → WorkP → Option WorkP
  | .const k, p => some (p.smul k)
  | .kOn m c, p =>
      if p.cOnM = 0 ∧ p.cOn2 = 0 ∧ p.cRo = 0 ∧ p.cRoM = 0 ∧ p.cCap = 0 ∧ p.cCapM = 0 then
        some ((p.smul c).add ⟨0, 0, m * p.c0, m * p.cM, m * p.cOn, 0, 0, 0, 0⟩)
      else none
  | .kRo m c, p =>
      if p.cOn = 0 ∧ p.cOnM = 0 ∧ p.cOn2 = 0 ∧ p.cRo = 0 ∧ p.cRoM = 0 ∧ p.cCap = 0 ∧ p.cCapM = 0 then
        some ((p.smul c).add ⟨0, 0, 0, 0, 0, m * p.c0, m * p.cM, 0, 0⟩)
      else none
  | .kCap, p =>
      if p.cOn = 0 ∧ p.cOnM = 0 ∧ p.cOn2 = 0 ∧ p.cRo = 0 ∧ p.cRoM = 0 ∧ p.cCap = 0 ∧ p.cCapM = 0 then
        some ⟨0, 0, 0, 0, 0, 0, 0, p.c0, p.cM⟩
      else none

theorem eval_zero (F : AuthKindFuels) (M : ℕ) : zero.eval F M = 0 := by simp [eval, zero]

theorem eval_add (F : AuthKindFuels) (M : ℕ) (a b : WorkP) :
    a.eval F M + b.eval F M = (a.add b).eval F M := by
  simp only [eval, add]; nat_ring

theorem eval_join_left (F : AuthKindFuels) (M : ℕ) (a b : WorkP) :
    a.eval F M ≤ (a.join b).eval F M := by
  simp only [eval, join]
  have := Nat.mul_le_mul_right M (le_max_left a.cM b.cM)
  have := Nat.mul_le_mul_right F.K_on (le_max_left a.cOn b.cOn)
  have := Nat.mul_le_mul_right (F.K_on * M) (le_max_left a.cOnM b.cOnM)
  have := Nat.mul_le_mul_right (F.K_on * F.K_on) (le_max_left a.cOn2 b.cOn2)
  have := Nat.mul_le_mul_right F.K_ro (le_max_left a.cRo b.cRo)
  have := Nat.mul_le_mul_right (F.K_ro * M) (le_max_left a.cRoM b.cRoM)
  have := Nat.mul_le_mul_right (avlHeightCap F.K_cap) (le_max_left a.cCap b.cCap)
  have := Nat.mul_le_mul_right (avlHeightCap F.K_cap * M) (le_max_left a.cCapM b.cCapM)
  bound_solve

theorem eval_join_right (F : AuthKindFuels) (M : ℕ) (a b : WorkP) :
    b.eval F M ≤ (a.join b).eval F M := by
  simp only [eval, join]
  have := Nat.mul_le_mul_right M (le_max_right a.cM b.cM)
  have := Nat.mul_le_mul_right F.K_on (le_max_right a.cOn b.cOn)
  have := Nat.mul_le_mul_right (F.K_on * M) (le_max_right a.cOnM b.cOnM)
  have := Nat.mul_le_mul_right (F.K_on * F.K_on) (le_max_right a.cOn2 b.cOn2)
  have := Nat.mul_le_mul_right F.K_ro (le_max_right a.cRo b.cRo)
  have := Nat.mul_le_mul_right (F.K_ro * M) (le_max_right a.cRoM b.cRoM)
  have := Nat.mul_le_mul_right (avlHeightCap F.K_cap) (le_max_right a.cCap b.cCap)
  have := Nat.mul_le_mul_right (avlHeightCap F.K_cap * M) (le_max_right a.cCapM b.cCapM)
  bound_solve

theorem eval_smul (F : AuthKindFuels) (M k : ℕ) (a : WorkP) :
    k * a.eval F M = (a.smul k).eval F M := by
  simp only [eval, smul]; nat_ring

theorem eval_mulTag {F : AuthKindFuels} {M K : ℕ}
    {tg : FuelTag} {p r : WorkP} (hK : K ≤ tg.eval F) (hmt : mulTag tg p = some r) :
    K * p.eval F M ≤ r.eval F M := by
  refine (Nat.mul_le_mul_right _ hK).trans ?_
  cases tg with
  | const k =>
      simp only [mulTag, Option.some.injEq] at hmt; subst hmt
      exact (eval_smul F M k p).le
  | kOn m c =>
      simp only [mulTag] at hmt; split_ifs at hmt with hz
      simp only [Option.some.injEq] at hmt; subst hmt
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
      rw [← eval_add, ← eval_smul, FuelTag.eval]
      simp only [eval, h1, h2, h3, h4, h5, h6, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      exact (by nat_ring : (m * F.K_on + c) * (p.c0 + p.cM * M + p.cOn * F.K_on) = _).le
  | kRo m c =>
      simp only [mulTag] at hmt; split_ifs at hmt with hz
      simp only [Option.some.injEq] at hmt; subst hmt
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz
      rw [← eval_add, ← eval_smul, FuelTag.eval]
      simp only [eval, h0, h1, h2, h3, h4, h5, h6, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      exact (by nat_ring : (m * F.K_ro + c) * (p.c0 + p.cM * M) = _).le
  | kCap =>
      simp only [mulTag] at hmt; split_ifs at hmt with hz
      simp only [Option.some.injEq] at hmt; subst hmt
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz
      simp only [FuelTag.eval, eval, h0, h1, h2, h3, h4, h5, h6,
        Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      exact (by nat_ring : avlHeightCap F.K_cap * (p.c0 + p.cM * M) = _).le

end WorkP

/-- Boolean decidability helpers for `BoolAbs.Le`, `OptTag.Le`, `SumTag.Le`. -/
@[expose] def boolLeB : BoolAbs → BoolAbs → Bool
  | .bot, _ | _, .top | .ff, .ff | .tt, .tt => true
  | _, _ => false

theorem boolLeB_ok {a b : BoolAbs} (h : boolLeB a b = true) : BoolAbs.Le a b := by
  cases a <;> cases b <;> simp [boolLeB] at h <;> trivial

@[expose] def optLeB : OptTag → OptTag → Bool
  | .bot, _ | _, .any | .none, .none | .some, .some => true
  | _, _ => false

theorem optLeB_ok {a b : OptTag} (h : optLeB a b = true) : OptTag.Le a b := by
  cases a <;> cases b <;> simp [optLeB] at h <;> trivial

@[expose] def sumLeB : SumTag → SumTag → Bool
  | .bot, _ | _, .any | .inl, .inl | .inr, .inr => true
  | _, _ => false

theorem sumLeB_ok {a b : SumTag} (h : sumLeB a b = true) : SumTag.Le a b := by
  cases a <;> cases b <;> simp [sumLeB] at h <;> trivial

/-- Base-sort reflective shape (`LinB` for byte arrays, `Unit` for fixed-width words). -/
@[reducible, expose] def BaseShp : AtomicSort → Type
  | .pbytes _ | .bytes _ => LinB
  | _ => Unit

namespace BaseShp

@[expose] def bot : (b : AtomicSort) → BaseShp b
  | .pbytes _ | .bytes _ => LinB.const 0
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _
  | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => ()

@[expose] def join : (b : AtomicSort) → BaseShp b → BaseShp b → BaseShp b
  | .pbytes _, a, c | .bytes _, a, c => LinB.join a c
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _ | .bv512, _, _
  | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _ | .pt, _, _ | .ghostSt, _, _
  | .binSt, _, _ => ()

@[expose] def le : (b : AtomicSort) → BaseShp b → BaseShp b → Bool
  | .pbytes _, a, c | .bytes _, a, c => LinB.le a c
  | _, _, _ => true

@[expose] def capsOk : (b : AtomicSort) → BaseShp b → Bool
  | .pbytes _, a | .bytes _, a => LinB.fitsOk a
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _ => true
  | _, _ => false

@[expose] def toAbsVal (M : ℕ) : (b : AtomicSort) → BaseShp b → LevBaseDom
  | .pbytes _, a | .bytes _, a => pbDom (a.eval M)
  | .pu32, _ | .u32, _ => fixDom 1 32
  | .u8, _ => fixDom 1 8
  | .u64, _ => fixDom 1 64
  | .bv128, _ => fixDom 1 128
  | .bv256, _ => fixDom 1 256
  | .bv512, _ => fixDom 2 512
  | _, _ => fixDom 1 1

end BaseShp

/-- Structural reflective shape over `Ty pqAtomicSig`. -/
@[reducible, expose] def RShp : Ty pqAtomicSig → Type
  | .base b => BaseShp b
  | .unit => Unit
  | .bool => BoolAbs
  | .nat => NatB
  | .opt t => OptTag × RShp t
  | .prod t u => RShp t × RShp u
  | .sum t u => SumTag × RShp t × RShp u
  | .list t => NatB × RShp t
  | .tbl t => RShp t

namespace RShp

@[expose] def bot : (t : Ty pqAtomicSig) → RShp t
  | .base b => BaseShp.bot b
  | .unit => ()
  | .bool => BoolAbs.bot
  | .nat => NatB.const 0
  | .opt t => (OptTag.bot, bot t)
  | .prod t u => (bot t, bot u)
  | .sum t u => (SumTag.bot, bot t, bot u)
  | .list t => (NatB.const 0, bot t)
  | .tbl t => bot t

@[expose] def join : (t : Ty pqAtomicSig) → RShp t → RShp t → RShp t
  | .base b, a, c => BaseShp.join b a c
  | .unit, _, _ => ()
  | .bool, a, b => BoolAbs.join a b
  | .nat, a, b => NatB.join a b
  | .opt t, (t1, a), (t2, b) => (OptTag.join t1 t2, join t a b)
  | .prod t u, (a1, a2), (b1, b2) => (join t a1 b1, join u a2 b2)
  | .sum t u, (t1, a1, a2), (t2, b1, b2) => (SumTag.join t1 t2, join t a1 b1, join u a2 b2)
  | .list t, (l1, a), (l2, b) => (NatB.join l1 l2, join t a b)
  | .tbl t, a, b => join t a b

private def relWith (pNat : NatB → NatB → Bool) : (t : Ty pqAtomicSig) → RShp t → RShp t → Bool
  | .base b, a, c => BaseShp.le b a c
  | .unit, _, _ => true
  | .bool, a, b => boolLeB a b
  | .nat, a, b => pNat a b
  | .opt t, (t1, a), (t2, b) => optLeB t1 t2 && relWith pNat t a b
  | .prod t u, (a1, a2), (b1, b2) => relWith pNat t a1 b1 && relWith pNat u a2 b2
  | .sum t u, (t1, a1, a2), (t2, b1, b2) =>
      sumLeB t1 t2 && relWith pNat t a1 b1 && relWith pNat u a2 b2
  | .list t, (l1, a), (l2, b) => pNat l1 l2 && relWith pNat t a b
  | .tbl t, a, b => relWith pNat t a b

@[expose] def le : (t : Ty pqAtomicSig) → RShp t → RShp t → Bool
  | .base b, a, c => BaseShp.le b a c
  | .unit, _, _ => true
  | .bool, a, b => boolLeB a b
  | .nat, a, b => NatB.le a b
  | .opt t, (t1, a), (t2, b) => optLeB t1 t2 && le t a b
  | .prod t u, (a1, a2), (b1, b2) => le t a1 b1 && le u a2 b2
  | .sum t u, (t1, a1, a2), (t2, b1, b2) => sumLeB t1 t2 && le t a1 b1 && le u a2 b2
  | .list t, (l1, a), (l2, b) => NatB.le l1 l2 && le t a b
  | .tbl t, a, b => le t a b

@[expose] def leShift (k : ℕ) : (t : Ty pqAtomicSig) → RShp t → RShp t → Bool
  | .base b, a, c => BaseShp.le b a c
  | .unit, _, _ => true
  | .bool, a, b => boolLeB a b
  | .nat, a, b => NatB.leShift k a b
  | .opt t, (t1, a), (t2, b) => optLeB t1 t2 && leShift k t a b
  | .prod t u, (a1, a2), (b1, b2) => leShift k t a1 b1 && leShift k u a2 b2
  | .sum t u, (t1, a1, a2), (t2, b1, b2) => sumLeB t1 t2 && leShift k t a1 b1 && leShift k u a2 b2
  | .list t, (l1, a), (l2, b) => NatB.leShift k l1 l2 && leShift k t a b
  | .tbl t, a, b => leShift k t a b

@[expose] def leStep : (t : Ty pqAtomicSig) → RShp t → RShp t → Bool
  | .base b, a, c => BaseShp.le b a c
  | .unit, _, _ => true
  | .bool, a, b => boolLeB a b
  | .nat, a, b => NatB.leStep a b
  | .opt t, (t1, a), (t2, b) => optLeB t1 t2 && leStep t a b
  | .prod t u, (a1, a2), (b1, b2) => leStep t a1 b1 && leStep u a2 b2
  | .sum t u, (t1, a1, a2), (t2, b1, b2) => sumLeB t1 t2 && leStep t a1 b1 && leStep u a2 b2
  | .list t, (l1, a), (l2, b) => NatB.leStep l1 l2 && leStep t a b
  | .tbl t, a, b => leStep t a b

@[expose] def noM : (t : Ty pqAtomicSig) → RShp t → Bool
  | .base (.pbytes _), a | .base (.bytes _), a => decide (a.aM = 0)
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => true
  | .opt t, (_, a) => noM t a
  | .prod t u, (a, b) => noM t a && noM u b
  | .sum t u, (_, a, b) => noM t a && noM u b
  | .list t, (_, a) => noM t a
  | .tbl t, a => noM t a

@[expose] def bumpI (d : ℕ) : (t : Ty pqAtomicSig) → RShp t → RShp t
  | .base _, a => a
  | .unit, _ => ()
  | .bool, b => b
  | .nat, a => NatB.bumpI d a
  | .opt t, (tg, a) => (tg, bumpI d t a)
  | .prod t u, (a, b) => (bumpI d t a, bumpI d u b)
  | .sum t u, (tg, a, b) => (tg, bumpI d t a, bumpI d u b)
  | .list t, (l, a) => (NatB.bumpI d l, bumpI d t a)
  | .tbl t, a => bumpI d t a

@[expose] def bumpDiff : (t : Ty pqAtomicSig) → RShp t → RShp t → RShp t
  | .base _, _, a => a
  | .unit, _, _ => ()
  | .bool, _, b => b
  | .nat, s, a => NatB.bumpDiff s a
  | .opt t, (_, s), (tg, a) => (tg, bumpDiff t s a)
  | .prod t u, (s1, s2), (a, b) => (bumpDiff t s1 a, bumpDiff u s2 b)
  | .sum t u, (_, s1, s2), (tg, a, b) => (tg, bumpDiff t s1 a, bumpDiff u s2 b)
  | .list t, (ls, s), (la, a) => (NatB.bumpDiff ls la, bumpDiff t s a)
  | .tbl t, s, a => bumpDiff t s a

@[expose] def collapseI (tag : FuelTag) : (t : Ty pqAtomicSig) → RShp t → RShp t
  | .base _, a => a
  | .unit, _ => ()
  | .bool, b => b
  | .nat, a => FuelTag.collapseI tag a
  | .opt t, (tg, a) => (tg, collapseI tag t a)
  | .prod t u, (a, b) => (collapseI tag t a, collapseI tag u b)
  | .sum t u, (tg, a, b) => (tg, collapseI tag t a, collapseI tag u b)
  | .list t, (l, a) => (FuelTag.collapseI tag l, collapseI tag t a)
  | .tbl t, a => collapseI tag t a

@[expose] def capsOk : (t : Ty pqAtomicSig) → RShp t → Bool
  | .base b, a => BaseShp.capsOk b a
  | .unit, _ | .bool, _ => true
  | .nat, a => a.fitsOk
  | .opt t, (_, a) => capsOk t a
  | .prod t u, (a, b) => capsOk t a && capsOk u b
  | .sum t u, (_, a, b) => capsOk t a && capsOk u b
  | .list t, (l, a) => l.fitsOk && capsOk t a
  | .tbl t, a => capsOk t a

/-- Lift a reflective shape `RShp t` into `AutoAbsIntV2`'s `AbsVal pqBaseAbs t`. -/
@[expose] def toAbsVal (M I N0 : ℕ) : (t : Ty pqAtomicSig) → RShp t → AbsVal pqBaseAbs t
  | .base b, a => BaseShp.toAbsVal M b a
  | .unit, _ => ()
  | .bool, b => b
  | .nat, a => NatAbs.mk (a.eval I N0) false
  | .opt t, (tg, a) => (tg, toAbsVal M I N0 t a)
  | .prod t u, (a, b) => (toAbsVal M I N0 t a, toAbsVal M I N0 u b)
  | .sum t u, (tg, a, b) => (tg, toAbsVal M I N0 t a, toAbsVal M I N0 u b)
  | .list t, (l, a) => (l.eval I N0, toAbsVal M I N0 t a)
  | .tbl t, a => toAbsVal M I N0 t a

private theorem toAbsVal_relWith {M I₁ N₁ I₂ N₂ : ℕ} {pNat : NatB → NatB → Bool}
    (hNat : ∀ a b, pNat a b = true → a.eval I₁ N₁ ≤ b.eval I₂ N₂) :
    ∀ (t : Ty pqAtomicSig) (a b : RShp t), relWith pNat t a b = true →
      AbsVal.Le pqBaseAbs t (toAbsVal M I₁ N₁ t a) (toAbsVal M I₂ N₂ t b)
  | .base b₀, a, b, h => by
      cases b₀ with
      | pbytes _ | bytes _ =>
          have hl := LinB.le_eval (M := M) h
          exact ⟨hl, hl, show 9 * a.eval M + 1 ≤ 9 * b.eval M + 1 by bound_solve⟩
      | _ => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _, _, _ => trivial
  | .bool, _, _, h => boolLeB_ok h
  | .nat, _, _, h => ⟨hNat _ _ h, id⟩
  | .opt t, (_, a), (_, b), h => by
      simp only [relWith, Bool.and_eq_true] at h
      exact ⟨optLeB_ok h.1, toAbsVal_relWith hNat t a b h.2⟩
  | .prod t u, (a1, a2), (b1, b2), h => by
      simp only [relWith, Bool.and_eq_true] at h
      exact ⟨toAbsVal_relWith hNat t a1 b1 h.1, toAbsVal_relWith hNat u a2 b2 h.2⟩
  | .sum t u, (_, a1, a2), (_, b1, b2), h => by
      simp only [relWith, Bool.and_eq_true] at h
      exact ⟨sumLeB_ok h.1.1, toAbsVal_relWith hNat t a1 b1 h.1.2,
        toAbsVal_relWith hNat u a2 b2 h.2⟩
  | .list t, (l1, a), (l2, b), h => by
      simp only [relWith, Bool.and_eq_true] at h
      exact ⟨hNat l1 l2 h.1, toAbsVal_relWith hNat t a b h.2⟩
  | .tbl t, a, b, h => toAbsVal_relWith hNat t a b h

private theorem le_eq_relWith : ∀ t a b, le t a b = relWith NatB.le t a b
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .opt t, (_, a), (_, b) => by simp only [le, relWith, le_eq_relWith t a b]
  | .prod t u, (a1, a2), (b1, b2) => by
      simp only [le, relWith, le_eq_relWith t a1 b1, le_eq_relWith u a2 b2]
  | .sum t u, (_, a1, a2), (_, b1, b2) => by
      simp only [le, relWith, le_eq_relWith t a1 b1, le_eq_relWith u a2 b2]
  | .list t, (_, a), (_, b) => by simp only [le, relWith, le_eq_relWith t a b]
  | .tbl t, a, b => le_eq_relWith t a b

private theorem leShift_eq_relWith (k : ℕ) :
    ∀ t a b, leShift k t a b = relWith (NatB.leShift k) t a b
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .opt t, (_, a), (_, b) => by simp only [leShift, relWith, leShift_eq_relWith k t a b]
  | .prod t u, (a1, a2), (b1, b2) => by
      simp only [leShift, relWith, leShift_eq_relWith k t a1 b1, leShift_eq_relWith k u a2 b2]
  | .sum t u, (_, a1, a2), (_, b1, b2) => by
      simp only [leShift, relWith, leShift_eq_relWith k t a1 b1, leShift_eq_relWith k u a2 b2]
  | .list t, (_, a), (_, b) => by simp only [leShift, relWith, leShift_eq_relWith k t a b]
  | .tbl t, a, b => leShift_eq_relWith k t a b

private theorem leStep_eq_relWith : ∀ t a b, leStep t a b = relWith NatB.leStep t a b
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .opt t, (_, a), (_, b) => by simp only [leStep, relWith, leStep_eq_relWith t a b]
  | .prod t u, (a1, a2), (b1, b2) => by
      simp only [leStep, relWith, leStep_eq_relWith t a1 b1, leStep_eq_relWith u a2 b2]
  | .sum t u, (_, a1, a2), (_, b1, b2) => by
      simp only [leStep, relWith, leStep_eq_relWith t a1 b1, leStep_eq_relWith u a2 b2]
  | .list t, (_, a), (_, b) => by simp only [leStep, relWith, leStep_eq_relWith t a b]
  | .tbl t, a, b => leStep_eq_relWith t a b

theorem toAbsVal_le {M I N0 : ℕ} (t : Ty pqAtomicSig) (a b : RShp t) (h : le t a b = true) :
    AbsVal.Le pqBaseAbs t (toAbsVal M I N0 t a) (toAbsVal M I N0 t b) :=
  toAbsVal_relWith (fun _ _ => NatB.le_eval) t a b (le_eq_relWith t a b ▸ h)

theorem toAbsVal_leShift {M I N0 k : ℕ} (t : Ty pqAtomicSig) (a b : RShp t)
    (h : leShift k t a b = true) :
    AbsVal.Le pqBaseAbs t (toAbsVal M I N0 t a) (toAbsVal M I (N0 + k) t b) :=
  toAbsVal_relWith (fun _ _ => NatB.leShift_eval) t a b (leShift_eq_relWith k t a b ▸ h)

theorem toAbsVal_leStep {M I N0 : ℕ} (t : Ty pqAtomicSig) (a b : RShp t)
    (h : leStep t a b = true) :
    AbsVal.Le pqBaseAbs t (toAbsVal M I N0 t a) (toAbsVal M (I + 1) N0 t b) :=
  toAbsVal_relWith (fun _ _ => NatB.leStep_eval) t a b (leStep_eq_relWith t a b ▸ h)

theorem toAbsVal_mono_N0 {M I N0 N0' : ℕ} (hN : N0 ≤ N0') :
    ∀ (t : Ty pqAtomicSig) (a : RShp t),
      AbsVal.Le pqBaseAbs t (toAbsVal M I N0 t a) (toAbsVal M I N0' t a)
  | .base b₀, _ => by cases b₀ <;> exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _ => trivial
  | .bool, b => BoolAbs.le_refl b
  | .nat, _ => ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _, id⟩
  | .opt t, (tg, a) => ⟨OptTag.le_refl tg, toAbsVal_mono_N0 hN t a⟩
  | .prod t u, (a, b) => ⟨toAbsVal_mono_N0 hN t a, toAbsVal_mono_N0 hN u b⟩
  | .sum t u, (tg, a, b) => ⟨SumTag.le_refl tg, toAbsVal_mono_N0 hN t a, toAbsVal_mono_N0 hN u b⟩
  | .list t, (_, a) => ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _, toAbsVal_mono_N0 hN t a⟩
  | .tbl t, a => toAbsVal_mono_N0 hN t a

theorem toAbsVal_noM {M1 M2 I N0 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (a : RShp t), noM t a = true →
      toAbsVal M1 I N0 t a = toAbsVal M2 I N0 t a
  | .base b₀, a, h => by
      cases b₀ with
      | pbytes _ | bytes _ =>
          simp only [noM, decide_eq_true_eq] at h
          simp only [toAbsVal, BaseShp.toAbsVal, LinB.eval, h, Nat.zero_mul]; rfl
      | _ => rfl
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .opt t, (tg, a), h => congrArg (tg, ·) (toAbsVal_noM t a h)
  | .prod t u, (a, b), h => by
      simp only [noM, Bool.and_eq_true] at h
      exact Prod.ext (toAbsVal_noM t a h.1) (toAbsVal_noM u b h.2)
  | .sum t u, (tg, a, b), h => by
      simp only [noM, Bool.and_eq_true] at h
      exact congrArg (tg, ·) (Prod.ext (toAbsVal_noM t a h.1) (toAbsVal_noM u b h.2))
  | .list t, (l, a), h => congrArg (l.eval I N0, ·) (toAbsVal_noM t a h)
  | .tbl t, a, h => toAbsVal_noM t a h

private theorem natB_join_le (I N0 : ℕ) (a b : NatB) :
    max (a.eval I N0) (b.eval I N0) ≤ (a.join b).eval I N0 := by
  simp only [NatB.join, NatB.eval]
  have := Nat.mul_le_mul_right I (le_max_left a.aI b.aI)
  have := Nat.mul_le_mul_right I (le_max_right a.aI b.aI)
  have := Nat.mul_le_mul_right N0 (le_max_left a.aN b.aN)
  have := Nat.mul_le_mul_right N0 (le_max_right a.aN b.aN)
  bound_solve

theorem toAbsVal_join_eq {M : ℕ} (hM : M ≤ 2 ^ 20) (I N0 : ℕ) :
    ∀ (t : Ty pqAtomicSig) (a b : RShp t),
      AbsVal.Le pqBaseAbs t (AbsVal.join pqBaseAbs t (toAbsVal M I N0 t a) (toAbsVal M I N0 t b))
        (toAbsVal M I N0 t (join t a b))
  | .base b₀, a, b => by
      cases b₀ with
      | pbytes _ | bytes _ =>
          have h1 := LinB.join_left hM a b
          have h2 := LinB.join_right hM a b
          exact ⟨max_le h1 h2, max_le h1 h2, by
            change max (9 * a.eval M + 1) (9 * b.eval M + 1) ≤ 9 * (LinB.join a b).eval M + 1
            bound_solve⟩
      | _ => exact ⟨max_le le_rfl le_rfl, max_le le_rfl le_rfl, max_le le_rfl le_rfl⟩
  | .unit, _, _ => trivial
  | .bool, _, _ => BoolAbs.le_refl _
  | .nat, a, b => ⟨natB_join_le I N0 a b, id⟩
  | .opt t, (_, a), (_, b) => ⟨OptTag.le_refl _, toAbsVal_join_eq hM I N0 t a b⟩
  | .prod t u, (a1, a2), (b1, b2) =>
      ⟨toAbsVal_join_eq hM I N0 t a1 b1, toAbsVal_join_eq hM I N0 u a2 b2⟩
  | .sum t u, (_, a1, a2), (_, b1, b2) =>
      ⟨SumTag.le_refl _, toAbsVal_join_eq hM I N0 t a1 b1, toAbsVal_join_eq hM I N0 u a2 b2⟩
  | .list t, (l1, a), (l2, b) => ⟨natB_join_le I N0 l1 l2, toAbsVal_join_eq hM I N0 t a b⟩
  | .tbl t, a, b => toAbsVal_join_eq hM I N0 t a b

theorem toAbsVal_bot_le (M I N0 : ℕ) :
    ∀ (t : Ty pqAtomicSig),
      AbsVal.Le pqBaseAbs t (AbsVal.bot pqBaseAbs t) (toAbsVal M I N0 t (bot t))
  | .base b₀ => by cases b₀ <;> exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | .unit => trivial
  | .bool => BoolAbs.le_refl _
  | .nat => ⟨Nat.zero_le _, id⟩
  | .opt t => ⟨OptTag.le_refl _, toAbsVal_bot_le M I N0 t⟩
  | .prod t u => ⟨toAbsVal_bot_le M I N0 t, toAbsVal_bot_le M I N0 u⟩
  | .sum t u => ⟨SumTag.le_refl _, toAbsVal_bot_le M I N0 t, toAbsVal_bot_le M I N0 u⟩
  | .list t => ⟨Nat.zero_le _, toAbsVal_bot_le M I N0 t⟩
  | .tbl t => toAbsVal_bot_le M I N0 t

theorem toAbsVal_bumpI_zero (M N0 d : ℕ) :
    ∀ (t : Ty pqAtomicSig) (a : RShp t),
      AbsVal.Le pqBaseAbs t (toAbsVal M 0 N0 t a) (toAbsVal M 0 N0 t (bumpI d t a))
  | .base b₀, _ => by cases b₀ <;> exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _ => trivial
  | .bool, _ => BoolAbs.le_refl _
  | .nat, _ => ⟨by simp only [toAbsVal, bumpI, NatB.bumpI, NatB.eval]; bound_solve, id⟩
  | .opt t, (_, a) => ⟨OptTag.le_refl _, toAbsVal_bumpI_zero M N0 d t a⟩
  | .prod t u, (a, b) => ⟨toAbsVal_bumpI_zero M N0 d t a, toAbsVal_bumpI_zero M N0 d u b⟩
  | .sum t u, (_, a, b) =>
      ⟨SumTag.le_refl _, toAbsVal_bumpI_zero M N0 d t a, toAbsVal_bumpI_zero M N0 d u b⟩
  | .list t, (_, a) =>
      ⟨by simp only [toAbsVal, bumpI, NatB.bumpI, NatB.eval]; bound_solve,
        toAbsVal_bumpI_zero M N0 d t a⟩
  | .tbl t, a => toAbsVal_bumpI_zero M N0 d t a

theorem toAbsVal_bumpDiff_zero (M N0 : ℕ) :
    ∀ (t : Ty pqAtomicSig) (s a : RShp t),
      AbsVal.Le pqBaseAbs t (toAbsVal M 0 N0 t a) (toAbsVal M 0 N0 t (bumpDiff t s a))
  | .base b₀, _, _ => by cases b₀ <;> exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _, _ => trivial
  | .bool, _, _ => BoolAbs.le_refl _
  | .nat, s, a => ⟨by
      dsimp only [toAbsVal, bumpDiff, NatB.bumpDiff, NatB.bumpI, NatB.eval]
      split_ifs <;> bound_solve, id⟩
  | .opt t, (_, s), (_, a) => ⟨OptTag.le_refl _, toAbsVal_bumpDiff_zero M N0 t s a⟩
  | .prod t u, (s1, s2), (a, b) =>
      ⟨toAbsVal_bumpDiff_zero M N0 t s1 a, toAbsVal_bumpDiff_zero M N0 u s2 b⟩
  | .sum t u, (_, s1, s2), (_, a, b) =>
      ⟨SumTag.le_refl _, toAbsVal_bumpDiff_zero M N0 t s1 a, toAbsVal_bumpDiff_zero M N0 u s2 b⟩
  | .list t, (ls, s), (la, a) =>
      ⟨by dsimp only [toAbsVal, bumpDiff, NatB.bumpDiff, NatB.bumpI, NatB.eval]
          split_ifs <;> bound_solve,
        toAbsVal_bumpDiff_zero M N0 t s a⟩
  | .tbl t, s, a => toAbsVal_bumpDiff_zero M N0 t s a

theorem toAbsVal_collapseI {F : AuthKindFuels} {M N0 : ℕ}
    (hOn : F.K_on ≤ N0) (hRo : F.K_ro ≤ N0) (hCap : avlHeightCap F.K_cap ≤ 390)
    (tag : FuelTag) {m : ℕ} (hm : m ≤ tag.eval F) (I' : ℕ) :
    ∀ (t : Ty pqAtomicSig) (a : RShp t),
      AbsVal.Le pqBaseAbs t (toAbsVal M m N0 t a) (toAbsVal M I' N0 t (collapseI tag t a))
  | .base b₀, _ => by cases b₀ <;> exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _ => trivial
  | .bool, _ => BoolAbs.le_refl _
  | .nat, a => ⟨FuelTag.eval_collapseI hOn hRo hCap tag a hm I', id⟩
  | .opt t, (_, a) => ⟨OptTag.le_refl _, toAbsVal_collapseI hOn hRo hCap tag hm I' t a⟩
  | .prod t u, (a, b) =>
      ⟨toAbsVal_collapseI hOn hRo hCap tag hm I' t a,
        toAbsVal_collapseI hOn hRo hCap tag hm I' u b⟩
  | .sum t u, (_, a, b) =>
      ⟨SumTag.le_refl _, toAbsVal_collapseI hOn hRo hCap tag hm I' t a,
        toAbsVal_collapseI hOn hRo hCap tag hm I' u b⟩
  | .list t, (l, a) =>
      ⟨FuelTag.eval_collapseI hOn hRo hCap tag l hm I',
        toAbsVal_collapseI hOn hRo hCap tag hm I' t a⟩
  | .tbl t, a => toAbsVal_collapseI hOn hRo hCap tag hm I' t a

theorem toAbsVal_caps {w M I N0 : ℕ} (hw64 : 64 ≤ w) (hM : M ≤ 2 ^ 20) (hIN : I ≤ 10 * N0)
    (hGlob : Fits w (2 ^ 34 + 100000 * N0)) :
    ∀ (t : Ty pqAtomicSig) (a : RShp t), capsOk t a = true →
      AbsVal.Caps pqBaseAbs w t (toAbsVal M I N0 t a)
  | .base b₀, a, h => by
      have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
      cases b₀ with
      | pbytes _ | bytes _ =>
          have hL := LinB.eval_le_of_fitsOk hM h
          exact lt_of_lt_of_le (show 9 * a.eval M + 1 < 2 ^ 64 by bound_solve) h64
      | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 =>
          dsimp only [AbsVal.Caps, toAbsVal, BaseShp.toAbsVal, fixDom, pqBaseAbs, levBaseAbs]
          exact lt_of_lt_of_le (by decide) h64
      | _ => simp [capsOk, BaseShp.capsOk] at h
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, a, h => NatB.fits_of_fitsOk hw64 hIN hGlob h
  | .opt t, (_, a), h => Or.inr (Or.inr (toAbsVal_caps hw64 hM hIN hGlob t a h))
  | .prod t u, (a, b), h => by
      simp only [capsOk, Bool.and_eq_true] at h
      exact ⟨toAbsVal_caps hw64 hM hIN hGlob t a h.1, toAbsVal_caps hw64 hM hIN hGlob u b h.2⟩
  | .sum t u, (_, a, b), h => by
      simp only [capsOk, Bool.and_eq_true] at h
      exact ⟨Or.inr (Or.inr (toAbsVal_caps hw64 hM hIN hGlob t a h.1)),
        Or.inr (Or.inr (toAbsVal_caps hw64 hM hIN hGlob u b h.2))⟩
  | .list t, (l, a), h => by
      simp only [capsOk, Bool.and_eq_true] at h
      exact ⟨NatB.fits_of_fitsOk hw64 hIN hGlob h.1, toAbsVal_caps hw64 hM hIN hGlob t a h.2⟩
  | .tbl t, a, h => toAbsVal_caps hw64 hM hIN hGlob t a h

end RShp

/-- Reflective abstract environment over `RShp`. -/
inductive REnv : List (Ty pqAtomicSig) → Type
  | nil : REnv []
  | cons {t Γ} : RShp t → REnv Γ → REnv (t :: Γ)

namespace REnv

@[expose] def get : ∀ {Γ t}, REnv Γ → Var Γ t → RShp t
  | _, _, .cons a _, .zero => a
  | _, _, .cons _ ε, .succ v => ε.get v

@[expose] def toAbsEnv (M I N0 : ℕ) : ∀ {Γ}, REnv Γ → AbsEnv pqBaseAbs Γ
  | _, .nil => .nil
  | _, .cons a ε => .cons (RShp.toAbsVal M I N0 _ a) (ε.toAbsEnv M I N0)

theorem get_toAbsEnv (M I N0 : ℕ) :
    ∀ {Γ t} (ε : REnv Γ) (v : Var Γ t),
      AbsEnv.get pqBaseAbs (ε.toAbsEnv M I N0) v = RShp.toAbsVal M I N0 t (ε.get v)
  | _, _, .cons _ _, .zero => rfl
  | _, _, .cons _ ε, .succ v => get_toAbsEnv M I N0 ε v

/-- Environment has zero `aI` coefficients (so `toAbsEnv M I N0` is independent of `I`). -/
@[expose] def noI : ∀ {Γ}, REnv Γ → Bool
  | _, .nil => true
  | _, .cons a ε => RShp.le _ a (RShp.collapseI (.const 0) _ a) && ε.noI

theorem shp_noI_eq {M I₁ I₂ N0 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (a : RShp t),
      RShp.le t a (RShp.collapseI (.const 0) t a) = true →
      RShp.toAbsVal M I₁ N0 t a = RShp.toAbsVal M I₂ N0 t a
  | .base b₀, _, _ => by cases b₀ <;> rfl
  | .unit, _, _ | .bool, _, _ => rfl
  | .nat, a, h => by
      simp only [RShp.le, RShp.collapseI, FuelTag.collapseI, NatB.le, Bool.and_eq_true] at h
      have haI : a.aI = 0 := Nat.eq_zero_of_le_zero (of_decide_eq_true h.1.2)
      simp only [RShp.toAbsVal, NatB.eval, haI, Nat.zero_mul]
  | .opt t, (tg, a), h => by
      simp only [RShp.le, RShp.collapseI, Bool.and_eq_true] at h
      exact congrArg (tg, ·) (shp_noI_eq t a h.2)
  | .prod t u, (a, b), h => by
      simp only [RShp.le, RShp.collapseI, Bool.and_eq_true] at h
      exact Prod.ext (shp_noI_eq t a h.1) (shp_noI_eq u b h.2)
  | .sum t u, (tg, a, b), h => by
      simp only [RShp.le, RShp.collapseI, Bool.and_eq_true] at h
      exact congrArg (tg, ·) (Prod.ext (shp_noI_eq t a h.1.2) (shp_noI_eq u b h.2))
  | .list t, (l, a), h => by
      simp only [RShp.le, RShp.collapseI, FuelTag.collapseI, NatB.le, Bool.and_eq_true] at h
      have hlI : l.aI = 0 := Nat.eq_zero_of_le_zero (of_decide_eq_true h.1.1.2)
      refine Prod.ext ?_ (shp_noI_eq t a h.2)
      dsimp only [RShp.toAbsVal, NatB.eval]; rw [hlI, Nat.zero_mul, Nat.zero_mul]
  | .tbl t, a, h => shp_noI_eq t a h

theorem toAbsEnv_noI_eq {M I₁ I₂ N0 : ℕ} :
    ∀ {Γ} (ε : REnv Γ), ε.noI = true → ε.toAbsEnv M I₁ N0 = ε.toAbsEnv M I₂ N0
  | _, .nil, _ => rfl
  | _, .cons a ε, h => by
      simp only [noI, Bool.and_eq_true] at h
      dsimp only [toAbsEnv]
      rw [shp_noI_eq _ a h.1, toAbsEnv_noI_eq ε h.2]

end REnv

/-! ## §2. Operator Shapes, IO Bounds, & `pqAuthEMF` Work Soundness -/

section OpEval

@[expose] def baseIoCap : (b : AtomicSort) → RShp (.base b) → Option LinB
  | .pbytes _, s | .bytes _, s => some ⟨(s.c + 62) / 32 + 1, (s.aM + 31) / 32⟩
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ => some ⟨1, 0⟩
  | .bv512, _ => some ⟨2, 0⟩
  | _, _ => none

@[expose] def ioCapR : (t : Ty pqAtomicSig) → RShp t → Option LinB
  | .base b, s => baseIoCap b s
  | .unit, _ | .bool, _ | .nat, _ => some ⟨1, 0⟩
  | .opt t, (_, s) => (ioCapR t s).map fun b => ⟨b.c + 1, b.aM⟩
  | .prod t u, (s1, s2) => do
      let a ← ioCapR t s1; let b ← ioCapR u s2
      some ⟨1 + a.c + b.c, a.aM + b.aM⟩
  | .sum t u, (_, s1, s2) => do
      let a ← ioCapR t s1; let b ← ioCapR u s2
      some ⟨1 + max a.c b.c, max a.aM b.aM⟩
  | .list _, _ | .tbl _, _ => none

private theorem div_lin_le (a b M d : ℕ) (hd : 0 < d) :
    (a + b * M) / d ≤ (a + d - 1) / d + (b + d - 1) / d * M := by
  have h1 : a ≤ (a + d - 1) / d * d := by
    have hdm := Nat.div_add_mod (a + d - 1) d; have hml := Nat.mod_lt (a + d - 1) hd
    rw [Nat.mul_comm] at hdm; bound_solve
  have h2 : b ≤ (b + d - 1) / d * d := by
    have hdm := Nat.div_add_mod (b + d - 1) d; have hml := Nat.mod_lt (b + d - 1) hd
    rw [Nat.mul_comm] at hdm; bound_solve
  have h3 : b * M ≤ (b + d - 1) / d * M * d :=
    (Nat.mul_le_mul_right M h2).trans (by nat_ring : _ = _).le
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm d, Nat.add_mul]; bound_solve)

theorem ioCapR_ok {w M I N0 : ℕ} (hw192 : w ≤ 192) :
    ∀ (t : Ty pqAtomicSig) (s : RShp t) (b : LinB) (x : t.denote),
      ioCapR t s = some b → ValFitsW w sEnc t x →
      AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M I N0 t s) x →
      t.io x ≤ b.eval M
  | .base b₀, s, b, x, hb, _, hsat => by
      cases b₀ with
      | pbytes _ | bytes _ =>
          simp only [ioCapR, baseIoCap, Option.some.injEq] at hb; subst hb
          have hx : x.length ≤ s.c + s.aM * M := hsat.1
          have hd := div_lin_le (s.c + 31) s.aM M 32 (by decide)
          have h0 : (x.length + 31) / 32 ≤ (s.c + 31 + s.aM * M) / 32 :=
            Nat.div_le_div_right (by bound_solve)
          rw [show s.c + 31 + 32 - 1 = s.c + 62 by bound_solve,
            show s.aM + 32 - 1 = s.aM + 31 by bound_solve] at hd
          show (x.length + 31) / 32 + 1 ≤ (s.c + 62) / 32 + 1 + (s.aM + 31) / 32 * M
          bound_solve
      | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 =>
          simp only [ioCapR, baseIoCap, Option.some.injEq] at hb; subst hb
          simp [Ty.io, _root_.ReductionDsl.AtomicSort.io, LinB.eval]
      | _ => simp [ioCapR, baseIoCap] at hb
  | .unit, _, b, _, hb, _, _ | .bool, _, b, _, hb, _, _ => by
      simp only [ioCapR, Option.some.injEq] at hb; subst hb; simp [Ty.io, LinB.eval]
  | .nat, _, b, x, hb, hfit, _ => by
      simp only [ioCapR, Option.some.injEq] at hb; subst hb
      have hx : x < 2 ^ 192 := lt_of_lt_of_le hfit (Nat.pow_le_pow_right (by decide) hw192)
      have hbits : bits x ≤ 192 := bits_le_of_lt_two_pow (by decide) hx
      show bits x / 256 + 1 ≤ 1 + 0 * M; bound_solve
  | .opt t, (tg, s), b, x, hb, hfit, hsat => by
      simp only [ioCapR, Option.map_eq_some_iff] at hb
      obtain ⟨a, h1, rfl⟩ := hb
      cases x with
      | none => show 1 ≤ a.c + 1 + a.aM * M; bound_solve
      | some v =>
          have hsat' : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M I N0 t s) v := by
            cases tg <;> simp [AbsVal.Sat, RShp.toAbsVal] at hsat <;> exact hsat
          have hv := ioCapR_ok hw192 t s a v h1 hfit hsat'
          simp only [Ty.io, LinB.eval] at hv ⊢; bound_solve
  | .prod t u, (s1, s2), b, (x1, x2), hb, hfit, hsat => by
      simp only [ioCapR, bind, Option.bind_eq_some_iff, Option.some.injEq] at hb
      obtain ⟨a, h1, c, h2, rfl⟩ := hb
      have hv1 := ioCapR_ok hw192 t s1 a x1 h1 hfit.1 hsat.1
      have hv2 := ioCapR_ok hw192 u s2 c x2 h2 hfit.2 hsat.2
      simp only [Ty.io, LinB.eval, Nat.add_mul] at hv1 hv2 ⊢; bound_solve
  | .sum t u, (tg, s1, s2), b, x, hb, hfit, hsat => by
      simp only [ioCapR, bind, Option.bind_eq_some_iff, Option.some.injEq] at hb
      obtain ⟨a, h1, c, h2, rfl⟩ := hb
      cases x with
      | inl v =>
          have hsat' : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M I N0 t s1) v := by
            cases tg <;> simp [AbsVal.Sat, RShp.toAbsVal] at hsat <;> exact hsat
          have hv := ioCapR_ok hw192 t s1 a v h1 hfit hsat'
          have := Nat.mul_le_mul_right M (le_max_left a.aM c.aM)
          simp only [Ty.io, LinB.eval] at hv ⊢; bound_solve
      | inr v =>
          have hsat' : AbsVal.Sat pqBaseAbs w u (RShp.toAbsVal M I N0 u s2) v := by
            cases tg <;> simp [AbsVal.Sat, RShp.toAbsVal] at hsat <;> exact hsat
          have hv := ioCapR_ok hw192 u s2 c v h2 hfit hsat'
          have := Nat.mul_le_mul_right M (le_max_right a.aM c.aM)
          simp only [Ty.io, LinB.eval] at hv ⊢; bound_solve
  | .list _, _, _, _, hb, _, _ | .tbl _, _, _, _, hb, _, _ => by simp [ioCapR] at hb

/-- Output shape of every flat pure op in `pqAuthMFOpB`. -/
@[expose] def pqOpOut : (o : AtomicPureOp) → RShp (pqAtomicOps.dom o) →
    Option (RShp (pqAtomicOps.cod o))
  | .pbytesLit _ v, _ | .bytesLit _ v, _ => some (LinB.const v.length)
  | .pbytesCat _ _, (a, b) | .bytesCat _ _, (a, b) => some (a.add b)
  | .bytesAppend8, (a, _) => some ⟨a.c + 8, a.aM⟩
  | .bytesAppend16, (a, _) => some ⟨a.c + 16, a.aM⟩
  | .pbytesCons _ _, a | .bytesCons _ _, a => some ⟨a.c + 1, a.aM⟩
  | .pbytesWiden _ _, a | .bytesWiden _ _, a
  | .pbytesToBytes _, a | .bytesToPbytes _, a => some a
  | .pbytesTakeK _ k, _ | .bytesTakeK _ k, _ => some (LinB.const k.val)
  | .pbytesTake _, (_, a) | .bytesTake _, (_, a)
  | .pbytesDrop _, (_, a) | .bytesDrop _, (_, a) => some a
  | .pbytesLen _, a | .bytesLen _, a => some (NatB.const (a.c + a.aM * 2 ^ 20))
  | .pbVarint, _ => some (LinB.const 193)
  | .bv256ToPbytes32, _ | .bv256ToBytes32, _ => some (LinB.const 32)
  | .u32BeBytes, _ => some (LinB.const 4)
  | .u64LeBytes, _ => some (LinB.const 8)
  | .bv128ToBytes16, _ => some (LinB.const 16)
  | .bv512ToBytes64, _ | .bv512ToPbytes64, _ => some (LinB.const 64)
  | .u8ToNat, _ => some (NatB.const 255)
  | .pu32ToNat, _ | .u32ToNat, _ => some (NatB.const 4294967295)
  | .u64ToNat, _ => some (NatB.const 18446744073709551615)
  | .pbytesEq _ _, _ | .bytesEq _ _, _ | .bytesLtOp _ _, _ | .pu32Eq, _ | .u8Eq, _ | .u8Lt, _
  | .u32Eq, _ | .u32Lt, _ | .u64Eq, _ | .u64Lt, _ | .bv128Eq, _ | .bv256Eq, _ => some .top
  | .pu32Lit _, _ | .pu32OfNat, _ | .u32ToPu32, _ | .u8Lit _, _ | .u8OfNat, _ | .u64Trunc8, _
  | .u32Lit _, _ | .u32OfNat, _ | .pu32ToU32, _ | .u32Add, _ | .u32Sub, _
  | .u64Lit _, _ | .u64OfNat, _ | .u64Add, _ | .u64Sub, _ | .bytesToU64Le, _
  | .bv128Lit _, _ | .bv128Xor, _ | .bytesToBv128, _
  | .bv256Lit _, _ | .pbytesToBv256, _ | .bytesToBv256, _ | .bv512Lit _, _ => some ()
  | _, _ => none

/-- Tight `WorkP` bound for `(pqAuthEMF w).opX` (`64 ≤ w ≤ 192`). -/
@[expose] def pqOpWork (o : AtomicPureOp) (s : RShp (pqAtomicOps.dom o))
    (s' : RShp (pqAtomicOps.cod o)) : Option WorkP :=
  match o with
  | .bytesEq _ _ | .pbytesEq _ _ =>
      let p := LinB.pick s.1 s.2
      some (WorkP.lin (139 * (p.c / 64 + 2)) (3 * p.aM))
  | .bytesLtOp _ _ =>
      let p := LinB.pick s.1 s.2
      some (WorkP.lin (63 * p.c + 86) (63 * p.aM))
  | .pbytesWiden _ _ | .pbytesToBytes _ => some (WorkP.const 6)
  | .pbytesLen _ => some (WorkP.const 13)
  | .pu32OfNat => some (WorkP.const 16)
  | .bv256ToPbytes32 => some (WorkP.const 1436)
  | .pbytesTakeK _ _ | .pbytesCons _ _ => some (WorkP.lin (38 * s.c + 66) (38 * s.aM))
  | .pbytesDrop _ => some (WorkP.lin (38 * s.2.c + 66) (38 * s.2.aM))
  | .pbytesCat _ _ => some (WorkP.lin (38 * (s.1.c + s.2.c) + 66) (38 * (s.1.aM + s.2.aM)))
  | _ => do
      let a ← ioCapR _ s; let b ← ioCapR _ s'
      some (WorkP.lin (1377 * pqAtomicOps.cost o + 1377 * (a.c + b.c)) (1377 * (a.aM + b.aM)))

/-- Combined operator evaluator: checks `pqAuthMFOpB`, output shape, `capsOk`, IO fits, and work. -/
@[expose] def pqOpEval (o : AtomicPureOp) (s : RShp (pqAtomicOps.dom o)) :
    Option (RShp (pqAtomicOps.cod o) × WorkP) :=
  if pqAuthMFOpB o then do
    let s' ← pqOpOut o s
    if RShp.capsOk _ s' then do
      let ia ← ioCapR _ s; let ib ← ioCapR _ s'; let wp ← pqOpWork o s s'
      if ia.fitsOk && ib.fitsOk then some (s', wp) else none
    else none
  else none

private theorem natB_const_len_sat {w M I N0 K x c a : ℕ} (hM : M ≤ K) (h1 : x ≤ c + a * M) :
    AbsVal.Sat pqBaseAbs w .nat (RShp.toAbsVal M I N0 .nat (NatB.const (c + a * K))) x := by
  simp only [AbsVal.Sat, RShp.toAbsVal, NatB.const, NatB.eval, Nat.zero_mul, Nat.add_zero]
  exact Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left a hM) c)

theorem pqOpOut_ok {w M I N0 : ℕ} (hw192 : w ≤ 192) (hM : M ≤ 2 ^ 20)
    (o : AtomicPureOp) (s : RShp (pqAtomicOps.dom o)) (s' : RShp (pqAtomicOps.cod o))
    (h : pqOpOut o s = some s') (x : (pqAtomicOps.dom o).denote)
    (hfit : ValFitsW w sEnc (pqAtomicOps.dom o) x)
    (hsat : AbsVal.Sat pqBaseAbs w (pqAtomicOps.dom o) (RShp.toAbsVal M I N0 _ s) x) :
    AbsVal.Sat pqBaseAbs w (pqAtomicOps.cod o) (RShp.toAbsVal M I N0 _ s')
      (pqAtomicOps.eval o x) := by
  cases o with
  | pbytesLit _ v =>
    cases h
    exact sat_pbDom (by simp [AtomicPureOp.eval, LinB.const, LinB.eval])
  | bytesLit _ v =>
    cases h
    exact sat_bytesDom (by simp [AtomicPureOp.eval, LinB.const, LinB.eval])
  | pbytesCat _ _ =>
    cases h
    have h1 : x.1.length ≤ s.1.eval M := hsat.1.1
    have h2 : x.2.length ≤ s.2.eval M := hsat.2.1
    exact sat_pbDom (by
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      rw [List.length_append, ← LinB.eval_add]; exact Nat.add_le_add h1 h2)
  | bytesCat _ _ =>
    cases h
    have h1 : x.1.length ≤ s.1.eval M := hsat.1.1
    have h2 : x.2.length ≤ s.2.eval M := hsat.2.1
    exact sat_bytesDom (by
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      rw [List.length_append, ← LinB.eval_add]; exact Nat.add_le_add h1 h2)
  | bytesAppend8 =>
    cases h
    have h1 : x.1.length ≤ s.1.c + s.1.aM * M := hsat.1.1
    exact sat_bytesDom (by
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval, LinB.eval]
      rw [List.length_append, List.length_take]; clear * - h1; omega)
  | bytesAppend16 =>
    cases h
    have h1 : x.1.length ≤ s.1.c + s.1.aM * M := hsat.1.1
    exact sat_bytesDom (by
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval, LinB.eval]
      rw [List.length_append, List.length_take]; clear * - h1; omega)
  | pbytesCons _ _ =>
    cases h
    have h1 : x.length ≤ s.c + s.aM * M := hsat.1
    exact sat_pbDom (by simp only [AtomicPureOp.eval, LinB.eval, List.length_cons]; clear * - h1; omega)
  | bytesCons _ _ =>
    cases h
    have h1 : x.length ≤ s.c + s.aM * M := hsat.1
    exact sat_bytesDom (by simp only [AtomicPureOp.eval, LinB.eval, List.length_cons]; clear * - h1; omega)
  | pbytesWiden _ _ => cases h; exact sat_pbDom hsat.1
  | bytesWiden _ _ => cases h; exact sat_bytesDom hsat.1
  | pbytesToBytes _ =>
    cases h
    have h1 : x.length ≤ s.eval M := hsat.1
    exact sat_bytesDom (by simpa [AtomicPureOp.eval, CryptoVerification.E2E.ofU8] using h1)
  | bytesToPbytes _ =>
    cases h
    have h1 : x.length ≤ s.eval M := hsat.1
    exact sat_pbDom (by simpa [AtomicPureOp.eval, CryptoVerification.E2E.toU8] using h1)
  | pbytesTakeK _ k =>
    cases h
    exact sat_pbDom (by simp [AtomicPureOp.eval, LinB.const, LinB.eval])
  | bytesTakeK _ k =>
    cases h
    exact sat_bytesDom (by simp [AtomicPureOp.eval, LinB.const, LinB.eval])
  | pbytesTake _ => cases h; exact sat_pbDom ((List.length_take_le' x.1 x.2).trans hsat.2.1)
  | bytesTake _ => cases h; exact sat_bytesDom ((List.length_take_le' x.1 x.2).trans hsat.2.1)
  | pbytesDrop _ =>
    cases h
    have h1 : x.2.length ≤ s.2.eval M := hsat.2.1
    exact sat_pbDom (by
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      rw [List.length_drop]; exact Nat.sub_le_of_le_add (Nat.le_add_right_of_le h1))
  | bytesDrop _ =>
    cases h
    have h1 : x.2.length ≤ s.2.eval M := hsat.2.1
    exact sat_bytesDom (by
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      rw [List.length_drop]; exact Nat.sub_le_of_le_add (Nat.le_add_right_of_le h1))
  | pbytesLen _ | bytesLen _ =>
    cases h
    exact natB_const_len_sat hM hsat.1
  | pbVarint =>
    cases h
    have hx : x < 2 ^ 192 := lt_of_lt_of_le hfit (Nat.pow_le_pow_right (by decide) hw192)
    have hb : bits x ≤ 192 := bits_le_of_lt_two_pow (by decide) hx
    have hlen := pbVarint_length_le_bits x
    exact sat_pbDom (by
      simp only [AtomicPureOp.eval, LinB.const, LinB.eval, Nat.zero_mul, Nat.add_zero]
      clear * - hb hlen; omega)
  | bv256ToPbytes32 =>
    cases h
    exact sat_pbDom (by
      simp only [AtomicPureOp.eval, SignalPqxdh.word256ToBytes, List.length_ofFn,
        LinB.const, LinB.eval, Nat.zero_mul, Nat.add_zero]
      exact le_rfl)
  | bv256ToBytes32 =>
    cases h
    exact sat_bytesDom (by
      simp only [AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32, List.length_ofFn,
        LinB.const, LinB.eval, Nat.zero_mul, Nat.add_zero]
      exact le_rfl)
  | u32BeBytes =>
    cases h
    exact sat_bytesDom (by
      simp only [AtomicPureOp.eval, CryptoGames.HMAC.toBEBytes, List.length_ofFn,
        LinB.const, LinB.eval, Nat.zero_mul, Nat.add_zero]
      exact le_rfl)
  | u64LeBytes | bv128ToBytes16 =>
    cases h
    exact sat_bytesDom (by
      simp only [AtomicPureOp.eval, _root_.ReductionDsl.toLEBytes, List.length_ofFn,
        LinB.const, LinB.eval, Nat.zero_mul, Nat.add_zero]
      exact le_rfl)
  | bv512ToBytes64 =>
    cases h
    exact sat_bytesDom (by simp [AtomicPureOp.eval, CryptoVerification.LibsignalSpqrV1.coinBytes_length,
      LinB.const, LinB.eval])
  | bv512ToPbytes64 =>
    cases h
    exact sat_pbDom (by simp [AtomicPureOp.eval, CryptoVerification.E2E.toU8,
      CryptoVerification.LibsignalSpqrV1.coinBytes_length, LinB.const, LinB.eval])
  | u8ToNat | u32ToNat | u64ToNat =>
    cases h
    simp only [AbsVal.Sat, AtomicPureOp.eval, RShp.toAbsVal, NatB.const, NatB.eval,
      Nat.zero_mul, Nat.add_zero]
    exact Nat.le_pred_of_lt x.isLt
  | pu32ToNat =>
    cases h
    simp only [AbsVal.Sat, AtomicPureOp.eval, RShp.toAbsVal, NatB.const, NatB.eval,
      Nat.zero_mul, Nat.add_zero]
    exact Nat.le_pred_of_lt x.toBitVec.isLt
  | pbytesEq _ _ | bytesEq _ _ | bytesLtOp _ _ | pu32Eq | u8Eq | u8Lt
  | u32Eq | u32Lt | u64Eq | u64Lt | bv128Eq | bv256Eq =>
    cases h; trivial
  | pu32Lit _ | pu32OfNat | u32ToPu32 =>
    cases h; exact ⟨trivial, le_rfl, (sEnc_pu32_length 0 Empty _).le⟩
  | u8Lit _ | u8OfNat | u64Trunc8 =>
    cases h; exact ⟨trivial, le_rfl, (sEnc_u8_length 0 Empty _).le⟩
  | u32Lit _ | u32OfNat | pu32ToU32 | u32Add | u32Sub =>
    cases h; exact ⟨trivial, le_rfl, (sEnc_u32_length 0 Empty _).le⟩
  | u64Lit _ | u64OfNat | u64Add | u64Sub | bytesToU64Le =>
    cases h; exact ⟨trivial, le_rfl, (sEnc_u64_length 0 Empty _).le⟩
  | bv128Lit _ | bv128Xor | bytesToBv128 =>
    cases h; exact ⟨trivial, le_rfl, (sEnc_bv128_length 0 Empty _).le⟩
  | bv256Lit _ | pbytesToBv256 | bytesToBv256 =>
    cases h; exact ⟨trivial, le_rfl, (sEnc_bv256_length 0 Empty _).le⟩
  | bv512Lit _ =>
    cases h; exact ⟨trivial, le_rfl, (sEnc_bv512_length 0 Empty _).le⟩
  | _ => cases h

private theorem pqOpWork_ok_fallback {w M I N0 : ℕ} {F : AuthKindFuels} (hw64 : 64 ≤ w)
    (hw192 : w ≤ 192) (o : AtomicPureOp) (hB : pqAuthMFOpB o = true)
    (s : RShp (pqAtomicOps.dom o)) (s' : RShp (pqAtomicOps.cod o)) (wp : WorkP)
    (x : (pqAtomicOps.dom o).denote) (hfit : ValFitsW w sEnc (pqAtomicOps.dom o) x)
    (hfit' : ValFitsW w sEnc (pqAtomicOps.cod o) (pqAtomicOps.eval o x))
    (hsat : AbsVal.Sat pqBaseAbs w (pqAtomicOps.dom o) (RShp.toAbsVal M I N0 _ s) x)
    (hsat' : AbsVal.Sat pqBaseAbs w (pqAtomicOps.cod o) (RShp.toAbsVal M I N0 _ s')
      (pqAtomicOps.eval o x))
    (hM' : (do
      let a ← ioCapR _ s; let b ← ioCapR _ s'
      some (WorkP.lin (1377 * pqAtomicOps.cost o + 1377 * (a.c + b.c))
        (1377 * (a.aM + b.aM)))) = some wp) :
    (pqAuthEMF w).opX o x ≤ wp.eval F M := by
  have hGen := pqAuthEMF_opTableOKSize_opB w hw64 o hB x
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hM'
  obtain ⟨a, ha, b, hb, rfl⟩ := hM'
  have h1 := ioCapR_ok hw192 _ s a x ha hfit hsat
  have h2 := ioCapR_ok hw192 _ s' b _ hb hfit' hsat'
  have hSz : Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w o x ≤
      (pqAtomicOps.dom o).io x + (pqAtomicOps.cod o).io (pqAtomicOps.eval o x) := by
    cases o with
    | bytesEq _ _ | pbytesEq _ _ =>
        dsimp only [Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz,
          pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.dom,
          AtomicPureOp.cod, Ty.io, _root_.ReductionDsl.AtomicSort.io]
        have hd1 : min x.1.length x.2.length / w ≤ x.1.length / 32 :=
          (Nat.div_le_div_left (by bound_solve : 32 ≤ w) (by decide)).trans
            (Nat.div_le_div_right (Nat.min_le_left _ _))
        have hd2 : x.1.length / 32 ≤ (x.1.length + 31) / 32 :=
          Nat.div_le_div_right (by bound_solve)
        bound_solve
    | _ => exact le_rfl
  simp only [LinB.eval] at h1 h2
  refine hGen.trans ?_
  simp only [WorkP.eval, WorkP.lin, Nat.zero_mul, Nat.add_zero]
  have hmul : 1377 * Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w o x ≤
      1377 * ((a.c + a.aM * M) + (b.c + b.aM * M)) :=
    Nat.mul_le_mul_left 1377 (hSz.trans (Nat.add_le_add h1 h2))
  have e : 1377 * (a.aM + b.aM) * M = 1377 * (a.aM * M) + 1377 * (b.aM * M) := by nat_ring
  rw [e]; bound_solve

private theorem eqOp_work_le {F : AuthKindFuels} {w M x1 x2 : ℕ} {s1 s2 : LinB} (hw64 : 64 ≤ w)
    (h1 : x1 ≤ s1.eval M) (h2 : x2 ≤ s2.eval M) {opX : ℕ}
    (hE : opX ≤ 139 * (min x1 x2 / w + 1)) :
    opX ≤ (WorkP.lin (139 * ((LinB.pick s1 s2).c / 64 + 2)) (3 * (LinB.pick s1 s2).aM)).eval
      F M := by
  have hp := LinB.pick_ok M h1 h2
  have hd1 : min x1 x2 / w ≤ min x1 x2 / 64 := Nat.div_le_div_left hw64 (by decide)
  have hd2 := Nat.div_le_div_right (c := 64) hp
  simp only [LinB.eval, WorkP.eval, WorkP.lin, Nat.zero_mul, Nat.add_zero] at hd2 ⊢
  generalize (LinB.pick s1 s2) = p at hd2 ⊢
  have e : 3 * p.aM * M = 3 * (p.aM * M) := by nat_ring
  rw [e]; generalize p.aM * M = Y at hd2 ⊢; bound_solve

theorem pqOpWork_ok {w M I N0 : ℕ} {F : AuthKindFuels} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (o : AtomicPureOp) (hB : pqAuthMFOpB o = true)
    (s : RShp (pqAtomicOps.dom o)) (s' : RShp (pqAtomicOps.cod o)) (wp : WorkP)
    (hwp : pqOpWork o s s' = some wp) (x : (pqAtomicOps.dom o).denote)
    (hfit : ValFitsW w sEnc (pqAtomicOps.dom o) x)
    (hfit' : ValFitsW w sEnc (pqAtomicOps.cod o) (pqAtomicOps.eval o x))
    (hsat : AbsVal.Sat pqBaseAbs w (pqAtomicOps.dom o) (RShp.toAbsVal M I N0 _ s) x)
    (hsat' : AbsVal.Sat pqBaseAbs w (pqAtomicOps.cod o) (RShp.toAbsVal M I N0 _ s')
      (pqAtomicOps.eval o x)) :
    (pqAuthEMF w).opX o x ≤ wp.eval F M := by
  cases o with
  | bytesEq m n =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      exact eqOp_work_le hw64 hsat.1.1 hsat.2.1 (pqEMF_opX_bytesEq_le w m n x.1 x.2)
  | pbytesEq m n =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      exact eqOp_work_le hw64 hsat.1.1 hsat.2.1 (pqEMF_opX_pbytesEq_le w m n x.1 x.2)
  | bytesLtOp m n =>
      rcases x with ⟨x1, x2⟩
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      have hE := pqEMF_opX_bytesLtOp_le w m n x1 x2
      have hp := LinB.pick_ok M hsat.1.1 hsat.2.1
      simp only [LinB.eval, WorkP.eval, WorkP.lin, Nat.zero_mul, Nat.add_zero] at hp ⊢
      generalize (LinB.pick s.1 s.2) = p at hp ⊢
      change (Computational.Proofs.WordRAM.Compile.PqMFTable.pqEMF w).opX (.bytesLtOp m n) (x1, x2) ≤ _
      rw [Nat.mul_assoc]; bound_solve
  | pbytesWiden m n =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      exact (pqEMF_opX_pbytesWiden w m n x).le.trans (by simp [WorkP.eval, WorkP.const])
  | pbytesToBytes m =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      exact (pqEMF_opX_pbytesToBytes w m x).le.trans (by simp [WorkP.eval, WorkP.const])
  | pbytesLen m =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      exact (pqEMF_opX_pbytesLen w m x).le.trans (by simp [WorkP.eval, WorkP.const])
  | pu32OfNat =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      exact (pqEMF_opX_pu32OfNat w x).le.trans (by simp [WorkP.eval, WorkP.const])
  | bv256ToPbytes32 =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      exact (pqEMF_opX_bv256ToPbytes32 w x).le.trans (by simp [WorkP.eval, WorkP.const])
  | pbytesTakeK n k =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      have h1 : x.length ≤ s.c + s.aM * M := hsat.1
      refine (pqEMF_opX_pbytesTakeK w n k x).le.trans ?_
      simp only [WorkP.eval, WorkP.lin, Nat.zero_mul, Nat.add_zero]; rw [Nat.mul_assoc]; bound_solve
  | pbytesCons b n =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      have h1 : x.length ≤ s.c + s.aM * M := hsat.1
      refine (pqEMF_opX_pbytesCons w b n x).le.trans ?_
      simp only [WorkP.eval, WorkP.lin, Nat.zero_mul, Nat.add_zero]; rw [Nat.mul_assoc]; bound_solve
  | pbytesDrop n =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      have h1 : x.2.length ≤ s.2.c + s.2.aM * M := hsat.2.1
      refine (pqEMF_opX_pbytesDrop w n x.1 x.2).le.trans ?_
      simp only [WorkP.eval, WorkP.lin, Nat.zero_mul, Nat.add_zero]; rw [Nat.mul_assoc]; bound_solve
  | pbytesCat m n =>
      simp only [pqOpWork, Option.some.injEq] at hwp; subst hwp
      have h1 : x.1.length ≤ s.1.c + s.1.aM * M := hsat.1.1
      have h2 : x.2.length ≤ s.2.c + s.2.aM * M := hsat.2.1
      refine (pqEMF_opX_pbytesCat w m n x.1 x.2).le.trans ?_
      simp only [WorkP.eval, WorkP.lin, Nat.zero_mul, Nat.add_zero]
      have e : 38 * (s.1.aM + s.2.aM) * M = 38 * (s.1.aM * M) + 38 * (s.2.aM * M) := by nat_ring
      rw [e]; bound_solve
  | _ => exact pqOpWork_ok_fallback hw64 hw192 _ hB s s' wp x hfit hfit' hsat hsat' hwp

end OpEval

/-! ## §5. Global `UnboundedAuthSide` Headroom & `reSampPipeEq` -/

theorem unboundedAuthSide_fitGlob_step {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 2) :
    Fits w (2 ^ 34 + 100000 * (max (2 ^ 32) (b.q_total + 2 ^ 20) + 1560 * k)) := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hs.1.1
  have hsp := PqCanonTouchedAt.canonSpace_auth_lt_two_pow_w hs
  have hmin : 500 * ((b.q_total + 1) * (authNIO n + 1)) ≤
      min (PqCanonRes.pqCanonTUnif S b (authNIO n))
        (PqCanonRes.pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) :=
    le_min (by unfold PqCanonRes.pqCanonTUnif; bound_solve)
      (by unfold PqCanonRes.pqCanonTSplit; bound_solve)
  have hnio : 2 ^ 20 ≤ authNIO n := le_max_right _ _
  have hcs : 500 * ((b.q_total + 1) * 2 ^ 20) ≤
      PqCanonKeyIndExec.canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) := by
    unfold PqCanonKeyIndExec.canonSpace
    have h500 : 500 * ((b.q_total + 1) * 2 ^ 20) ≤ 500 * ((b.q_total + 1) * (authNIO n + 1)) :=
      Nat.mul_le_mul_left 500 (Nat.mul_le_mul_left _ (by bound_solve))
    bound_solve
  unfold Fits
  rcases le_total (2 ^ 32) (b.q_total + 2 ^ 20) with hle | hle
  · rw [max_eq_right hle]
    have hq : 2 ^ 34 + 100000 * ((b.q_total + 2 ^ 20) + 1560 * k) ≤
        500 * ((b.q_total + 1) * 2 ^ 20) := by bound_solve
    exact lt_of_le_of_lt (hq.trans hcs) hsp
  · rw [max_eq_left hle]
    have hq : 2 ^ 34 + 100000 * (2 ^ 32 + 1560 * k) < 2 ^ 64 := by bound_solve
    exact lt_of_lt_of_le hq h64

/-- Under `UnboundedAuthSide S b w n`, `N0 := max (2 ^ 32) (b.q_total + 2 ^ 20)` satisfies
`Fits w (2 ^ 34 + 100000 * N0)`. -/
theorem unboundedAuthSide_fitGlob {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Fits w (2 ^ 34 + 100000 * max (2 ^ 32) (b.q_total + 2 ^ 20)) := by
  simpa using unboundedAuthSide_fitGlob_step hs (k := 0) (by bound_solve)

theorem dynX_reSampC_eq_of_suppEq {S₀ O₀ ι₀ T₀} {I₀ : Iface (ι := ι₀) S₀ T₀} (f : SampFn I₀)
    (hEq : ∀ s x, support (f s x) = support (I₀.smp.samp s x)) (A : AnsPred (reSampI I₀ f))
    (W : SiteD O₀ (reSampI I₀ f)) {Γ t} (c : Comp O₀ I₀ Γ t) (ρ : Env Γ) :
    dynX (I := reSampI I₀ f) A W (reSampC f c) ρ = dynX (I := I₀) A (unReSampSiteD W) c ρ := by
  have hG {Γ' t'} (cm : Comp O₀ I₀ Γ' t') (ρ' : Env Γ') :=
    RoBothAvlReach.gsupp_reSampC_eq f hEq A cm ρ'
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c _ ih1 ih2 => simp only [reSampC, dynX, ih1, ih2, hG c ρ]
  | ite _ _ _ ih1 ih2 => simp only [reSampC, dynX, ih1, ih2]; rfl
  | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      simp only [reSampC, dynX]; cases e.eval ρ <;> simp [unReSampSiteD, ih1, ih2]
  | iter _ e bd ih =>
      have hS (k) := hG (.iter k e bd) ρ
      simp only [reSampC, dynX, wireEval] at hS ⊢; simp only [hS, ih]; rfl
  | foldM _ l z bd ih =>
      have hS (k) := hG (.foldM k l z bd) ρ
      simp only [reSampC, dynX, wireEval] at hS ⊢; simp only [hS, ih]; rfl
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      simp only [reSampC, dynX, ih]; rfl

/-- Exact-support `reSampC` `PipeBundle` (unconditionally inhabited without `GsuppFiniteAll`). -/
@[expose] def reSampPipeEq {S₀ O₀ ι₀ T₀} {I₀ : Iface (ι := ι₀) S₀ T₀} (f : SampFn I₀)
    (hEq : ∀ s x, support (f s x) = support (I₀.smp.samp s x)) :
    PipeBundle S₀ S₀ O₀ O₀ I₀ (reSampI I₀ f) :=
  let hSub (s x y) (h : y ∈ support (f s x)) := (hEq s x) ▸ h
  { Pre _ := True, mapCtx := id, mapTy := id, mapEnv := id, mapVal _ := id
    liftComp c _ := reSampC f c, pullAns := id, pullQDom := id, pullSiteD := unReSampSiteD
    pullAst := unReSampAst, EncRel _ e₁ e₂ := e₁ = e₂, depthMul := 1, depthAdd := 0
    pullQWt wt _ := wt, pullSWt _ ws := ws
    envFitsW_transport h _ hE := h ▸ hE
    gsupp_transport A c _ ρ y hy := ⟨y, gsupp_reSampC_subset f hSub A c ρ y hy, rfl⟩
    compFitsW_transport h A c _ ρ _ hF _ := h ▸ compFitsW_reSampC_of f hSub A c ρ hF
    compQFit_transport A Q c _ ρ hQ := compQFit_reSampC_of f hSub A Q c ρ hQ
    dynX_transport A W c _ ρ := (dynX_reSampC_eq_of_suppEq f hEq A W c ρ).le
    astCompM_transport sp c _ := (astCompM_reSampC_inv f sp c).le
    cDepth_transport c _ := by rw [cDepth_reSampC f c]; bound_solve
    queries_transport wt ws c _ := by
      have hq : ∀ {Γ t} (cm : Comp O₀ I₀ Γ t),
          Comp.queries (I := reSampI I₀ f) wt ws (reSampC f cm) = Comp.queries (I := I₀) wt ws cm := by
        intro _ _ cm; induction cm <;> simp only [reSampC, Comp.queries, *]
      exact (hq c).le }

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
