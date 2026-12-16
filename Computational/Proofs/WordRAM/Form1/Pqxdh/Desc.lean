/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFSampR  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.PqTagCapNumeric
import ProofLib.Solvers

/-!
# Tight Description-Size Dischargers & AST Stat Counters for PQXDH (`Desc`)

Untrusted, proofs only (`std3` axioms only). Provides:
1. `dslExprSize_le_size` and `dslCompSize_le_size`;
2. Tight per-instruction `ramProgramBits_le_44_wide` and two-threshold `wideSum_le_of_smallP`;
3. `isPqMFTbl0Op`, `pqMFTbl0_covers_of_isPqMFTbl0Op`, `pqTightExprLen`, `exprLen_pqEMF_le`,
   `pqTightCompLen`, `compSamps`, `compQueries`, `genW_codePrim_shift`, and `red{Samps,Queries}{1,2}`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.Desc

open OracleSpec
open _root_.MainSecurity (RAMInstr RAMProgram natFieldBits ramInstrBits ramProgramBits)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig Ty
  TwoStageCostedReduction pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideBits_le wideSum wideSum_append
  wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW SmallP instrFieldsLe_of_smallF
  offs_cons sp_copyFin wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (dslCompSize dslExprSize)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natToBits_length_le_iff)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen exprLen)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqTbl_covers inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBvXor (atomicBvXorTbl atomicBvXorTbl_covers_bv128Xor)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl
  atomicCheckShortCtTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (atomicScalarWordTbl
  atomicScalarWordTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl
  atomicWordTbl_covers_bytesLen atomicWordTbl_covers_bytesToPbytes atomicWordTbl_covers_bytesWiden
  atomicWordTbl_covers_pbytesLen atomicWordTbl_covers_pbytesToBytes atomicWordTbl_covers_pbytesWiden)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarEqTbl
  atomicScalarEqTbl_covers atomicScalarTbl atomicScalarTbl_covers)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extL pqMFTbl pqMFTbl0 pqMFTbl0_bnd)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)

/-! ## 1. DSL AST Size Bounds -/

theorem dslExprSize_le_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    dslExprSize e ≤ e.size := by
  induction e <;> simp only [dslExprSize, Expr.size] <;> bound_solve

theorem dslCompSize_le_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    dslCompSize c ≤ c.size := by
  induction c with
  | ret e | sample _ e | query _ e | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
    have := dslExprSize_le_size e; simp only [dslCompSize, Comp.size]; bound_solve
  | bind _ _ _ _ => simp only [dslCompSize, Comp.size]; bound_solve
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := dslExprSize_le_size l; have := dslExprSize_le_size mk
    simp only [dslCompSize, Comp.size]; bound_solve

/-! ## 2. Tight Per-Instruction `ramInstrBits` & Two-Threshold `wideSum` Shift -/

theorem natFieldBits_le_of_lt_two_pow {n k : Nat} (h : n < 2 ^ k) :
    natFieldBits n ≤ 2 * k + 2 := by
  have hl := (natToBits_length_le_iff n k).2 h
  unfold natFieldBits; bound_solve

private theorem natFieldBits_fin_numRegs (x : Fin numRegs) : natFieldBits x.val ≤ 10 :=
  natFieldBits_le_of_lt_two_pow (k := 4) x.isLt

private theorem fmax_le_of_instrFieldsLe {r N : Nat} {i : RAMInstr r}
    (h : Computational.Proofs.WordRAM.Compile.DescBits.InstrFieldsLe N i) : fmax i ≤ N := by
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, i, j⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t | ⟨⟨i, j⟩ | ⟨i, j⟩, t⟩ |
      ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩ <;>
    simp only [Computational.Proofs.WordRAM.Compile.DescBits.InstrFieldsLe, fmax] at h ⊢ <;> bound_solve

private theorem ramInstrBits_le_44_wide {N₀ : Nat} (hN₀ : 15 ≤ N₀) (i : RAMInstr numRegs) :
    ramInstrBits i ≤ 44 + natFieldBits N₀ + wideBits N₀ i := by
  have hAux : ∀ {v rMax : Nat}, rMax ≤ 15 →
      natFieldBits v ≤ natFieldBits N₀ + (if max rMax v ≤ N₀ then 0 else natFieldBits (max rMax v)) := by
    intro v rMax hr
    by_cases hle : max rMax v ≤ N₀
    · simp only [hle, ite_true]; exact (natFieldBits_mono (by bound_solve : v ≤ N₀)).trans (Nat.le_add_right _ _)
    · simp only [hle, ite_false]; rw [show max rMax v = v by omega]; bound_solve
  have hFin15 : ∀ x : Fin numRegs, x.val ≤ 15 := fun x => by have := x.isLt; simp only [numRegs] at this; omega
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, j, k⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t | ⟨⟨j, k⟩ | ⟨j, k⟩, t⟩ |
      ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩
  · have := natFieldBits_fin_numRegs d; have := hAux (v := v) (hFin15 d)
    by_cases hle : max d.val v ≤ N₀ <;>
      simp only [wideBits, ramInstrBits, fmax, hle, ite_true, ite_false] at * <;> omega
  · have := natFieldBits_fin_numRegs d; have := natFieldBits_fin_numRegs s
    simp only [ramInstrBits]; bound_solve
  · have := natFieldBits_fin_numRegs d; have := natFieldBits_fin_numRegs j; have := natFieldBits_fin_numRegs k
    simp only [ramInstrBits]; bound_solve
  · have := natFieldBits_fin_numRegs d; have := natFieldBits_fin_numRegs a
    simp only [ramInstrBits]; bound_solve
  · have := natFieldBits_fin_numRegs a; have := natFieldBits_fin_numRegs s
    simp only [ramInstrBits]; bound_solve
  · unfold wideBits; simp only [ramInstrBits, fmax]
    by_cases hle : t ≤ N₀ <;> simp only [hle, ite_true, ite_false]
    · have := natFieldBits_mono hle; bound_solve
    · bound_solve
  · have := natFieldBits_fin_numRegs j; have := natFieldBits_fin_numRegs k
    have hj := hFin15 j; have hk := hFin15 k
    have := hAux (v := t) (rMax := max j.val k.val) (by bound_solve)
    have hmx : max j.val (max k.val t) = max (max j.val k.val) t := by omega
    unfold wideBits; simp only [ramInstrBits, fmax, hmx]; omega
  · have := natFieldBits_fin_numRegs j; have := natFieldBits_fin_numRegs k
    have hj := hFin15 j; have hk := hFin15 k
    have := hAux (v := t) (rMax := max j.val k.val) (by bound_solve)
    have hmx : max j.val (max k.val t) = max (max j.val k.val) t := by omega
    unfold wideBits; simp only [ramInstrBits, fmax, hmx]; omega
  · have := natFieldBits_fin_numRegs d; have := natFieldBits_fin_numRegs s
    simp only [ramInstrBits]; bound_solve
  · have := natFieldBits_fin_numRegs p; have := natFieldBits_fin_numRegs l
    have := natFieldBits_fin_numRegs o; have := natFieldBits_fin_numRegs n
    simp only [ramInstrBits]; bound_solve
  · have := natFieldBits_fin_numRegs p; have := natFieldBits_fin_numRegs l
    have := natFieldBits_fin_numRegs o; have := natFieldBits_fin_numRegs n
    have hp := hFin15 p; have hl := hFin15 l; have ho := hFin15 o; have hn := hFin15 n
    have := hAux (v := m) (rMax := max p.val (max l.val (max o.val n.val))) (by bound_solve)
    have hmx : max m (max p.val (max l.val (max o.val n.val))) =
      max (max p.val (max l.val (max o.val n.val))) m := by omega
    unfold wideBits; simp only [ramInstrBits, fmax, hmx]; omega
  · have := natFieldBits_fin_numRegs p; have := natFieldBits_fin_numRegs l
    simp only [ramInstrBits]; bound_solve

private theorem instrBitsSum_le_44_wide {N₀ : Nat} (hN₀ : 15 ≤ N₀) (p : RAMProgram numRegs) :
    (p.map ramInstrBits).sum ≤ p.length * (44 + natFieldBits N₀) + wideSum N₀ p := by
  induction p with
  | nil => simp [wideSum]
  | cons i p ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, wideSum_cons, Nat.succ_mul]
    have hi := ramInstrBits_le_44_wide hN₀ i; bound_solve

/-- **Tight `ramProgramBits` bound at threshold `N₀` (`15 ≤ N₀`).** -/
theorem ramProgramBits_le_44_wide {N₀ : Nat} (hN₀ : 15 ≤ N₀) (p : RAMProgram numRegs) :
    ramProgramBits p ≤
      12 + natFieldBits p.length + p.length * (44 + natFieldBits N₀) + wideSum N₀ p := by
  unfold ramProgramBits
  have hn : natFieldBits numRegs ≤ 12 := natFieldBits_le_of_lt_two_pow (k := 5) (by simp [numRegs])
  have hi := instrBitsSum_le_44_wide hN₀ p; bound_solve

/-- **Two-threshold `wideSum` shift:** any `SmallP N` block of length `|p|` contributes at most
`|p| * natFieldBits N` wide bits when measured against a smaller threshold `N₀`. -/
theorem wideSum_le_of_smallP {N₀ N : Nat} (hN : 15 ≤ N) {p : List (RAMInstr numRegs)}
    (h : SmallP N p) : wideSum N₀ p ≤ p.length * natFieldBits N := by
  induction p with
  | nil => simp [wideSum]
  | cons i p ih =>
    simp only [SmallP] at h
    rw [wideSum_cons, List.length_cons, Nat.succ_mul]
    have hi : wideBits N₀ i ≤ natFieldBits N :=
      (wideBits_le N₀ i).trans (natFieldBits_mono (fmax_le_of_instrFieldsLe (instrFieldsLe_of_smallF hN h.1)))
    have hp := ih h.2; bound_solve

theorem natFieldBits_le_386_of_lt_w192 {N w : Nat} (hNw : N < 2 ^ w) (hw192 : w ≤ 192) :
    natFieldBits N ≤ 386 :=
  natFieldBits_le_of_lt_two_pow (k := 192)
    (lt_of_lt_of_le hNw (Nat.pow_le_pow_right (by decide) hw192))

theorem natFieldBits_two_pow_20_le : natFieldBits (2 ^ 20) ≤ 44 :=
  natFieldBits_le_of_lt_two_pow (k := 21) (by norm_num)

theorem natFieldBits_two_pow_22_le : natFieldBits (2 ^ 22) ≤ 48 :=
  natFieldBits_le_of_lt_two_pow (k := 23) (by norm_num)

/-! ## 3. Tight AST Code-Length, `pqMFTbl0` Coverage, & `GenW` Shift -/

/-- Decidable classifier for ops in `pqMFTbl0` (`TblBnd` length `+48`). -/
@[expose] def isPqMFTbl0Op : AtomicPureOp → Bool
  | .pbytesEq .. | .bytesEq .. | .pkEq | .idKeyEq | .finEq .. | .plainEq ..
  | .pbytesWiden .. | .bytesWiden .. | .pbytesToBytes .. | .bytesToPbytes ..
  | .pbytesLen .. | .bytesLen ..
  | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat | .pu32ToU32 | .u32ToPu32
  | .pu32ToNat | .u8ToNat | .u8Lt | .u32ToNat | .u32Lt | .u32Add | .u32Sub
  | .u64ToNat | .u64Lt | .u64Add | .u64Sub | .u64Trunc8
  | .pu32Eq | .u8Eq | .u32Eq | .u64Eq | .bv128Eq | .bv256Eq
  | .checkShortCiphertext | .bv128Xor => true
  | _ => false

theorem pqMFTbl0_covers_of_isPqMFTbl0Op (w : Nat) {o : AtomicPureOp}
    (h : isPqMFTbl0Op o = true) : (pqMFTbl0 w).Covers o := by
  have hBE : ∀ o', (compBlobEqTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inl h')))
  have hL1b : ∀ o', (atomicL1bTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr h')))
  have hW : ∀ o', (atomicWordTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    hL1b _ (InlineTbl.orElse_covers (Or.inl h'))
  have hS : ∀ o', (atomicScalarTbl 0 Empty).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    hL1b _ (InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inl h'))))
  have hSE : ∀ o', (atomicScalarEqTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    hL1b _ (InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr h'))))
  have hSW : ∀ o', (atomicScalarWordTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inl h')))
  have hCSC : ∀ o', (atomicCheckShortCtTbl 0 Empty).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inl h')))))
  have hBX : ∀ o', (atomicBvXorTbl 0 Empty w).Covers o' → (pqMFTbl0 w).Covers o' := fun _ h' =>
    InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr h')))))
  cases o <;> first
    | (simp only [isPqMFTbl0Op] at h; exact Bool.noConfusion h)
    | exact hBE _ (blobEqTbl_covers w _ rfl)
    | exact hW _ (atomicWordTbl_covers_pbytesWiden 0 Empty w _ _)
    | exact hW _ (atomicWordTbl_covers_bytesWiden 0 Empty w _ _)
    | exact hW _ (atomicWordTbl_covers_pbytesToBytes 0 Empty w _)
    | exact hW _ (atomicWordTbl_covers_bytesToPbytes 0 Empty w _)
    | exact hW _ (atomicWordTbl_covers_pbytesLen 0 Empty w _)
    | exact hW _ (atomicWordTbl_covers_bytesLen 0 Empty w _)
    | (refine hS _ (atomicScalarTbl_covers 0 Empty ?_); simp; done)
    | (refine hSW _ (atomicScalarWordTbl_covers 0 Empty w ?_); simp; done)
    | (refine hSE _ (atomicScalarEqTbl_covers 0 Empty w ?_); simp; done)
    | exact hCSC _ (atomicCheckShortCtTbl_covers 0 Empty)
    | exact hBX _ (atomicBvXorTbl_covers_bv128Xor 0 Empty w)

private theorem pqEMF_opLen_tight {w : Nat} (hw : 64 ≤ w) (o : AtomicPureOp) (la : Nat) :
    (pqEMF w).opLen o la ≤ la + (if isPqMFTbl0Op o then 48 else 98) := by
  by_cases h : isPqMFTbl0Op o = true
  · simp only [h, ite_true]
    have hCov := pqMFTbl0_covers_of_isPqMFTbl0Op w h; unfold InlineTbl.Covers at hCov
    cases h0 : pqMFTbl0 w o with
    | none => exact absurd h0 hCov
    | some io =>
      have hTbl : pqMFTbl w o = some io := by unfold pqMFTbl InlineTbl.orElse; rw [h0]
      simp only [pqEMF, inlineE, withInlineE, hTbl]
      exact (pqMFTbl0_bnd w hw (N := w) (by bound_solve) le_rfl).len_le o io h0 la
  · simp only [h, Bool.false_eq_true, ite_false]
    exact (pqEMF_extL w hw (C := 98) le_rfl).op o la

/-- Static `w`-independent upper bound on `exprLen (pqEMF w) e`. -/
@[expose] def pqTightExprLen : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Nat
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b => pqTightExprLen a + pqTightExprLen b + 10
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a => pqTightExprLen a + 8
  | _, _, .lt a b => pqTightExprLen a + pqTightExprLen b + 11
  | _, _, .eqN a b => pqTightExprLen a + pqTightExprLen b + 15
  | _, _, .ite c a b => pqTightExprLen c + pqTightExprLen a + pqTightExprLen b + 6
  | _, _, .pair a b => pqTightExprLen a + pqTightExprLen b + 18
  | _, _, .fst a | _, _, .snd a => pqTightExprLen a + 9
  | _, _, .inl a | _, _, .inr a | _, _, .some a => pqTightExprLen a + 16
  | _, _, .caseOpt e n s => pqTightExprLen e + pqTightExprLen n + pqTightExprLen s + 21
  | _, _, .caseSum e l r => pqTightExprLen e + pqTightExprLen l + pqTightExprLen r + 39
  | _, _, .letE x b => pqTightExprLen x + pqTightExprLen b + 6
  | _, _, .op o a => pqTightExprLen a + (if isPqMFTbl0Op o then 48 else 98)
  | _, _, .nil => 11
  | _, _, .cons x l => pqTightExprLen x + pqTightExprLen l + 28
  | _, _, .len l => pqTightExprLen l + 5
  | _, _, .take n l => pqTightExprLen n + pqTightExprLen l + 19
  | _, _, .appendL _ a b => pqTightExprLen a + pqTightExprLen b + 37
  | _, _, .findB _ l q | _, _, .anyB _ l q | _, _, .mapB _ l q =>
    pqTightExprLen l + pqTightExprLen q + 98
  | _, _, .foldrB _ l z f => pqTightExprLen l + pqTightExprLen z + pqTightExprLen f + 98
  | _, _, .tconst a => pqTightExprLen a + 13
  | _, _, .tget m i => pqTightExprLen m + pqTightExprLen i + 26
  | _, _, .tset m i a => pqTightExprLen m + pqTightExprLen i + pqTightExprLen a + 52

theorem exprLen_pqEMF_le {w : Nat} (hw : 64 ≤ w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprLen (pqEMF w) e ≤ pqTightExprLen e := by
  have hEL := pqEMF_extL w hw (C := 98) le_rfl
  intro Γ t e
  induction e with
  | op o a ih =>
    have hop := pqEMF_opLen_tight hw o (exprLen (pqEMF w) a)
    simp only [exprLen, pqTightExprLen]; bound_solve
  | findB K a b iha ihb =>
    have := hEL.findB K (exprLen (pqEMF w) a) (exprLen (pqEMF w) b)
    simp only [exprLen, pqTightExprLen]; bound_solve
  | anyB K a b iha ihb =>
    have := hEL.anyB K (exprLen (pqEMF w) a) (exprLen (pqEMF w) b)
    simp only [exprLen, pqTightExprLen]; bound_solve
  | mapB K a b iha ihb =>
    have := hEL.mapB K (exprLen (pqEMF w) a) (exprLen (pqEMF w) b)
    simp only [exprLen, pqTightExprLen]; bound_solve
  | foldrB K a b c iha ihb ihc =>
    have := hEL.foldrB K (exprLen (pqEMF w) a) (exprLen (pqEMF w) b) (exprLen (pqEMF w) c)
    simp only [exprLen, pqTightExprLen]; bound_solve
  | _ => simp only [exprLen, pqTightExprLen] at *; bound_solve

/-- Static `w`-independent upper bound on `compLen (pqEMF w) (pqECTgR …) cm`. -/
@[expose] def pqTightCompLen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Nat
  | _, _, .ret e => pqTightExprLen e
  | _, _, .bind c k => pqTightCompLen c + pqTightCompLen k + 6
  | _, _, .ite b c d => pqTightExprLen b + pqTightCompLen c + pqTightCompLen d + 6
  | _, _, .caseOpt e n s => pqTightExprLen e + pqTightCompLen n + pqTightCompLen s + 21
  | _, _, .caseSum e l r => pqTightExprLen e + pqTightCompLen l + pqTightCompLen r + 39
  | _, _, .sample _ e => pqTightExprLen e + 47
  | _, _, .query _ e => pqTightExprLen e + 725
  | _, _, .iter _ e b => pqTightExprLen e + pqTightCompLen b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b => pqTightExprLen e + pqTightCompLen b + 47
  | _, _, .mapM _ e b => pqTightExprLen e + pqTightCompLen b + 52
  | _, _, .consumeFirstM _ l p mk => pqTightExprLen l + pqTightCompLen p + pqTightExprLen mk + 104
  | _, _, .foldM _ l z f => pqTightExprLen l + pqTightExprLen z + pqTightCompLen f + 47

/-- Count of `.sample` nodes in `cm`. -/
@[expose] def compSamps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret _ | _, _, .query _ _ => 0
  | _, _, .sample _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    compSamps c + compSamps k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSamps b

/-- Count of `.query` nodes in `cm`. -/
@[expose] def compQueries {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    compQueries c + compQueries k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueries b

/-- Two-threshold `codePrim` `GenW` lemma: an inner `PrimW N` primitive block of length `lP` adds
at most `lP * natFieldBits N` wide bits at smaller threshold `N₀ ≤ N`. -/
theorem genW_codePrim_shift {N₀ N : Nat} (hN₀ : 15 ≤ N₀) (hNN : N₀ ≤ N)
    {gE gP : Gen} {lE rE La lP rP : Nat}
    (hE : GenW N₀ gE lE rE La) (hP : PrimW N gP lP rP) :
    GenW N₀ (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2)))
      (La + lP * natFieldBits N) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by bound_solve) (by bound_solve)
  obtain ⟨h3, h4⟩ := hP ((dst + 1) :: offs) (dst + 2) (o + lE)
    (offs_cons (by bound_solve) (fun k hk => le_trans (ho k hk) hNN)) (by bound_solve) (by bound_solve)
  have hN : 15 ≤ N := by bound_solve
  have wP := wideSum_le_of_smallP (N₀ := N₀) hN h4; rw [h3] at wP
  have eF := wideSum_of_smallP hN₀
    (sp_copyFin (N := N₀) (k := dst + 2) (dst := dst) (by bound_solve) (by bound_solve))
  simp only [codePrim, List.length_append, wideSum_append, eF, copyFin_length]
  exact ⟨by bound_solve, by bound_solve⟩

/-- Total `.sample` count across 1-stage phases. -/
@[expose] def redSamps1 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Nat :=
  compSamps R.init + compSamps R.handle + compSamps R.finish

/-- Total `.query` count across 1-stage phases. -/
@[expose] def redQueries1 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Nat :=
  compQueries R.init + compQueries R.handle + compQueries R.finish

/-- Total `.sample` count across 2-stage phases. -/
@[expose] def redSamps2 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  compSamps R.init + compSamps R.handlePre + compSamps R.chDone +
    compSamps R.resume + compSamps R.handlePost + compSamps R.finish

/-- Total `.query` count across 2-stage phases. -/
@[expose] def redQueries2 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  compQueries R.init + compQueries R.handlePre + compQueries R.chDone +
    compQueries R.resume + compQueries R.handlePost + compQueries R.finish

end Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
