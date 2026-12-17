/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PP  -- proof-setup: allow-public-import

/-!
# Form-1 headline assembly: decision-independent obligations

Untrusted. Discharges description-bit bounds, per-stage time bounds, and `RAMRedOK` / `RAMRed2OK`
packaging for compiled headline reductions.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecLayoutOK CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL ExtW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp
  compileCodec_descBits_op_lt_two_pow_64_192 dslRedSize redOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC compileCodec)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (compileCodec2)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PP (compileRed2B_codecRC2PP_descBits_eq)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW
  compileRed2B_codecRC2PW_descBits_eq)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_prim_domain lawful_prim_sigma)
open MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer RAMHandleChainHaltsWithin
  RAMStage1ChainHaltsWithin TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec)
open MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 RAMTwoStageTotalTime adviceBudget
  ramBudget ramBudget2)
open ReductionDsl (CostedReduction GameCodec Iface Ops Sig TwoStageCostedReduction Ty)
open SignalPqxdh (QueryBudget Setup primSpec)
open SignalPqxdh.Security.RAM (RAMRed2OK RAMRedOK pqxdhRAMTime pqxdhRAMTimeSplit)

namespace Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations

open OracleComp OracleSpec

section DescBits

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

theorem withKindFuels_compileCodecB_descBits (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (ks : List Nat) :
    (withKindFuels (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)) ks).descBits =
      (compileCodec w E EC R cc FB HB dst xI xS xF).descBits := rfl

theorem withKindFuels_compileCodecB_descBits_le_op {N w C : Nat} {opW : O.Op → Nat} (B : Nat)
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S) (FB HB dst xI xS xF : Nat) (ks : List Nat) {cP τ n Tm : Nat}
    (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hC52 : 52 ≤ C)
    (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E)
    (hECL : ExtLC C EC) (hc : CodecSmall cc N) (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533)
    (hLit : redOpW opW R ≤ 2 ^ 60) :
    (withKindFuels (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)) ks).descBits ≤
      (ramBudget w n Tm).desc := by
  have h := compileCodec_descBits_op_lt_two_pow_64_192 E EC R cc FB HB dst xI xS xF hN hw hNw
    hw192 hC52 hCQ hEW hECW hEL hECL hc hL hcP hs hτ1 hτ hLit
  rw [withKindFuels_compileCodecB_descBits]; simp only [ramBudget, adviceBudget]; omega

theorem withKindFuels2_compileRed2B_PW_descBits (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {cc ccI ccP ccC ccR ccO ccF : CodecCode S}
    (hI : SameCode cc ccI) (hP : SameCode cc ccP) (hC : SameCode cc ccC) (hR : SameCode cc ccR)
    (hO : SameCode cc ccO) (hF : SameCode cc ccF)
    (FB HB dst xI xP xC xR xO xF Kw : Nat) (ksPre ksPost : List Nat) :
    (withKindFuels2 (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw))
        ksPre ksPost).descBits =
      (compileCodec2 w E EC R cc FB HB dst xI xP xC xR xO xF).descBits := by
  show (compileRed2B B w E EC R
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).descBits = _
  rw [← compileRed2B_codecRC2PW_descBits_eq,
    ← compileRed2B_codecRC2PP_descBits_eq B w E EC R hI hP hC hR hO hF FB HB dst xI xP xC xR xO xF
      xI xP xC xR xO xF]
  rfl

end DescBits

theorem stageTimes_of_totalTime {R : TwoStageRAMTransducer} {q Tm : Nat}
    (h : RAMTwoStageTotalTime R q Tm) (hPre : R.tPre ≤ Tm) (hPost : R.tPost ≤ Tm) :
    R.tPre ≤ Tm ∧ R.tInit + q * R.tPre + R.tCD ≤ Tm ∧
      R.tPost ≤ Tm ∧ R.tRes + q * R.tPost + R.tFin ≤ Tm := by
  unfold RAMTwoStageTotalTime at h
  have h1 := Nat.mul_le_mul_left q (le_max_left R.tPre R.tPost)
  have h2 := Nat.mul_le_mul_left q (le_max_right R.tPre R.tPost)
  omega

theorem handlerFuels_le_of_totalTime {R : TwoStageRAMTransducer} {q Tm : Nat}
    (h : RAMTwoStageTotalTime R q Tm) (hq : 1 ≤ q) : R.tPre ≤ Tm ∧ R.tPost ≤ Tm := by
  unfold RAMTwoStageTotalTime at h
  have h1 : max R.tPre R.tPost ≤ q * max R.tPre R.tPost := by
    simpa [Nat.one_mul] using Nat.mul_le_mul_right (max R.tPre R.tPost) hq
  have h2 := le_max_left R.tPre R.tPost; have h3 := le_max_right R.tPre R.tPost; omega

section HeadlineShaped

variable {ι ιT : Type} {G : OracleSpec ι} {T : OracleSpec ιT}

theorem ramRedOK_of {ιW : Type} {W : OracleSpec ιW} {In Out : Type}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (S : Setup) (b : QueryBudget) (w n q_off : Nat) (counts : Fin 2 → Nat)
    (wire : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer)
    (hLD : LawfulBitCodec W.Domain) (hLS : LawfulBitCodec (Σ q : W.Domain, W.Range q))
    (hD : R.descBits < 2 ^ 64) (hS : R.tStep ≤ pqxdhRAMTime S b n)
    (hT : R.tInit + b.q_total * R.tStep + R.tFin ≤ pqxdhRAMTime S b n)
    (hC : RAMHandleChainHaltsWithin wire R w MainSecurity.RAMMacros.none b.q_total n
      (ramBudget w n (pqxdhRAMTime S b n)).space)
    (hK : RAMKindBudget R w n 2 counts (pqxdhRAMTimeSplit S b q_off n)) :
    RAMRedOK S b w n q_off counts wire R :=
  ⟨⟨hLD, hLS.canon, by simp only [ramBudget, adviceBudget]; omega, hS, hT, hC⟩, hK⟩

theorem ramRed2OK_of' {In₁ Ch In₂ Out : Type}
    (S : Setup) (b : QueryBudget) (w n q_off : Nat) (counts : Fin 2 → Nat)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (hD : R.descBits < 2 ^ 64)
    (hTot : RAMTwoStageTotalTime R b.q_total (pqxdhRAMTime S b n))
    (hPre : R.tPre ≤ pqxdhRAMTime S b n) (hPost : R.tPost ≤ pqxdhRAMTime S b n)
    (hC : RAMStage1ChainHaltsWithin wire R w MainSecurity.RAMMacros.none b.q_total b.q_total n
      (ramBudget2 w n (pqxdhRAMTime S b n) (pqxdhRAMTime S b n)).space)
    (hK : RAMKindBudget2 R w n 2 counts (pqxdhRAMTimeSplit S b q_off n)) :
    RAMRed2OK S b w n q_off counts wire R := by
  obtain ⟨t1, t2, t3, t4⟩ := stageTimes_of_totalTime hTot hPre hPost
  exact ⟨⟨lawful_prim_domain, lawful_prim_sigma.canon, lawful_prim_domain, lawful_prim_sigma.canon,
    by simp only [ramBudget2, adviceBudget]; omega, t1, t2, t3, t4, hC⟩, hTot, hK⟩

end HeadlineShaped

end Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
