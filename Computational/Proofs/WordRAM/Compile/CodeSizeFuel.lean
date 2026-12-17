/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Per-`n` fuel charges, two-stage (`red2`) code size, and `< 2 ^ 64` advice closure (untrusted) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeFuel

open _root_.MainSecurity (natFieldBits ramProgramBits TwoStageRAMTransducer)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface GameCodec TwoStageCostedReduction bits)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_iff bits_mono)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs compSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.Phase (stStoreCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg
  ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (store3Code splitCode resGlue finGlue cdPC
  resPC fin2PC prePC cdPC_caps resPC_caps fin2PC_caps prePC_caps codecRC2 compileCodec2)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall initPC_caps handlePC_caps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow lt_two_pow_bits'
  bits_mul_le ramDescH)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (dslRed2Size dslCompSize_pos
  compSize_le_two_dslCompSize ExtWOp compOpW CompOps compilePhase_caps_op)

/-! ## 1. Per-`n` fuel records and `RAMWidthOK` bounds -/

@[expose] def adviceBudget : Nat := 2 ^ 64
@[expose] def wTop : Nat := 192
@[expose] def RAMWordWindow (w : Nat) : Prop := 35 ≤ w ∧ w ≤ 192
@[expose] def RAMWordWindow' (w : Nat) : Prop := 35 ≤ w ∧ w ≤ wTop
@[expose] def ramTime (costBudget q n : Nat) : Nat := 1024 * (costBudget + (q + 1) * (n + 1)) + 1024
@[expose] def RAMWidthOK (w T n : Nat) : Prop := Nat.log 2 ((T + n + 1) * (w + 1)) + 1 ≤ w

structure RAMFuels2 where
  tInit : Nat
  tPre : Nat
  tCD : Nat
  tRes : Nat
  tPost : Nat
  tFin : Nat

@[expose] def RAMFuels2.bits (f : RAMFuels2) : Nat :=
  natFieldBits f.tInit + natFieldBits f.tPre + natFieldBits f.tCD +
    natFieldBits f.tRes + natFieldBits f.tPost + natFieldBits f.tFin

@[expose] def withFuels2 (P : TwoStageRAMTransducer) (f : RAMFuels2) : TwoStageRAMTransducer :=
  { P with
      tInit := f.tInit, tPre := f.tPre, tCD := f.tCD,
      tRes := f.tRes, tPost := f.tPost, tFin := f.tFin, tPreK := [], tPostK := [] }

@[expose] def compiledFuels2 (P : TwoStageRAMTransducer) (q : Nat) : RAMFuels2 where
  tInit := P.tInit; tPre := if q = 0 then 0 else P.tPre; tCD := P.tCD
  tRes := P.tRes; tPost := if q = 0 then 0 else P.tPost; tFin := P.tFin

theorem lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : RAMWidthOK w T n) : T + n + 1 < 2 ^ w := by
  unfold RAMWidthOK at hw
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((T + n + 1) * (w + 1))
  have h2 : 2 ^ (Nat.log 2 ((T + n + 1) * (w + 1)) + 1) ≤ 2 ^ w := by bound_solve
  have h3 := Nat.le_mul_of_pos_right (T + n + 1) (by omega : 0 < w + 1)
  omega

theorem time_lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : RAMWidthOK w T n) : T < 2 ^ w := by
  have := lt_two_pow_of_ramWidthOK hw; omega

theorem wire_lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : RAMWidthOK w T n) : n < 2 ^ w := by
  have := lt_two_pow_of_ramWidthOK hw; omega

theorem natFieldBits_le_of_lt_two_pow {t m : Nat} (ht : t < 2 ^ m) : natFieldBits t ≤ 2 * m + 2 := by
  unfold natFieldBits; have := (natToBits_length_le_iff t m).2 ht; omega

theorem RAMFuels2.bits_le_of_lt_two_pow {f : RAMFuels2} {T w : Nat}
    (hI : f.tInit ≤ T) (hP : f.tPre ≤ T) (hC : f.tCD ≤ T) (hR : f.tRes ≤ T)
    (hO : f.tPost ≤ T) (hF : f.tFin ≤ T) (hTw : T < 2 ^ w) : f.bits ≤ 12 * w + 12 := by
  have h := fun {t} (ht : t ≤ T) => natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt ht hTw)
  have := h hI; have := h hP; have := h hC; have := h hR; have := h hO; have := h hF
  unfold RAMFuels2.bits; omega

/-! ## 2. Two-stage (`red2`) code-size and `descBits` assembly -/

section TwoStageCodeSize

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

structure PhaseCodeSameProg (pc₀ pc : PhaseCode) : Prop where
  pre : pc₀.pre = pc.pre
  suf : pc₀.suf = pc.suf
  ptr : pc₀.ptr = pc.ptr
  len : pc₀.len = pc.len
  offs : pc₀.offs = pc.offs
  dst : pc₀.dst = pc.dst

theorem compilePhase_eq_of_sameProg (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    {pc₀ pc : PhaseCode} (h : PhaseCodeSameProg pc₀ pc) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) : compilePhase w E EC pc₀ cm = compilePhase w E EC pc cm := by
  simp only [compilePhase, phaseProg, h.pre, h.suf, h.ptr, h.len, h.offs, h.dst]

structure RedCode2SameProg (rc₀ rc : RedCode2) : Prop where
  init : PhaseCodeSameProg rc₀.init rc.init
  pre : PhaseCodeSameProg rc₀.pre rc.pre
  cd : PhaseCodeSameProg rc₀.cd rc.cd
  res : PhaseCodeSameProg rc₀.res rc.res
  post : PhaseCodeSameProg rc₀.post rc.post
  fin : PhaseCodeSameProg rc₀.fin rc.fin

@[expose] def red2OpW (opW : O.Op → Nat)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  compOpW opW R.init + compOpW opW R.handlePre + compOpW opW R.chDone +
    compOpW opW R.resume + compOpW opW R.handlePost + compOpW opW R.finish

@[expose] def Red2Ops (P : O.Op → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop :=
  CompOps P R.init ∧ CompOps P R.handlePre ∧ CompOps P R.chDone ∧
    CompOps P R.resume ∧ CompOps P R.handlePost ∧ CompOps P R.finish

structure CodecLayoutOK2 (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (N FB HB dst cP : Nat) : Prop where
  fb : FB ≤ N
  hb : HB ≤ N
  dstN : dst ≤ N
  cpI : cc.desLen rIn + cc.serLen aIn + 18 ≤ cP
  cpP : cc.desLen Cd.Q + cc.serLen (.sum Cd.R ch) + 46 ≤ cP
  cpC : cc.desLen aOut + cc.serLen ch + 14 ≤ cP
  cpR : cc.desLen rIn2 + cc.serLen Cd.R + 23 ≤ cP
  cpO : cc.desLen Cd.Q + cc.serLen Cd.R + 18 ≤ cP
  cpF : cc.desLen (.prod aOut rIn2) + cc.serLen out + 19 ≤ cP
  endI : 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2 + cc.serLen aIn ≤ N
  endP : cc.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2 + cc.serLen (.sum Cd.R ch) + 21 ≤ N
  endC : cc.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2 + cc.serLen ch ≤ N
  endR : cc.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2 + cc.serLen Cd.R ≤ N
  endO : cc.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2 + cc.serLen Cd.R ≤ N
  endF : cc.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2 + cc.serLen out ≤ N
  reqI : dst + compReq E EC R.init ≤ N
  reqP : dst + compReq E EC R.handlePre ≤ N
  reqC : dst + compReq E EC R.chDone ≤ N
  reqR : dst + compReq E EC R.resume ≤ N
  reqO : dst + compReq E EC R.handlePost ≤ N
  reqF : dst + compReq E EC R.finish ≤ N

private def phaseDescCap (N cP C k : Nat) : Nat :=
  28 * (cP + C * k + 1 + 2) * bits (cP + C * k + 1 + 16 + N) + 10 * k

theorem codecRC2_pre_and_frames {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF cP : Nat) (hN : 15 ≤ N) (hw : w ≤ N) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK2 E EC R cc N FB HB dst cP) :
    let rc := codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF
    (∀ pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N) ∧
    ((rc.init.dst + compReq E EC R.init ≤ N ∧ rc.init.pre.length + compLen E EC R.init ≤ N) ∧
      (rc.pre.dst + compReq E EC R.handlePre ≤ N ∧ rc.pre.pre.length + compLen E EC R.handlePre ≤ N) ∧
      (rc.cd.dst + compReq E EC R.chDone ≤ N ∧ rc.cd.pre.length + compLen E EC R.chDone ≤ N) ∧
      (rc.res.dst + compReq E EC R.resume ≤ N ∧ rc.res.pre.length + compLen E EC R.resume ≤ N) ∧
      (rc.post.dst + compReq E EC R.handlePost ≤ N ∧ rc.post.pre.length + compLen E EC R.handlePost ≤ N) ∧
      (rc.fin.dst + compReq E EC R.finish ≤ N ∧ rc.fin.pre.length + compLen E EC R.finish ≤ N)) := by
  have cI := (initPC_caps hN hc hw hL.fb hL.hb hL.dstN hL.endI (room := compReq E EC R.init) (xMax := xI)).mono hL.cpI
  have cP' := (prePC_caps hN hc hw hL.fb hL.dstN hL.endP (room := compReq E EC R.handlePre) (xMax := xP)).mono hL.cpP
  have cC := (cdPC_caps hN hc hw hL.fb hL.dstN hL.endC (room := compReq E EC R.chDone) (xMax := xC)).mono hL.cpC
  have cR := (resPC_caps hN hc hw hL.fb hL.dstN hL.endR (room := compReq E EC R.resume) (xMax := xR)).mono hL.cpR
  have cO := (handlePC_caps hN hc hw hL.fb hL.dstN hL.endO (room := compReq E EC R.handlePost) (xMax := xO)).mono hL.cpO
  have cF := (fin2PC_caps hN hc hw hL.fb hL.dstN hL.endF (room := compReq E EC R.finish) (xMax := xF)).mono hL.cpF
  refine ⟨fun pc hm => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have := hL.endI; have := hL.endP; have := hL.endC; have := hL.endR; have := hL.endO; have := hL.endF
    have := hL.reqI; have := hL.reqP; have := hL.reqC; have := hL.reqR; have := hL.reqO; have := hL.reqF
    simp only [codecRC2, initPC, prePC, cdPC, resPC, handlePC, fin2PC, List.length_append,
      cc.des_length, stStoreCode, resGlue, finGlue, splitCode, store3Code, List.length_cons,
      List.length_nil]; omega

private theorem phaseDescCap_le_linear {N w C cP k s τ : Nat}
    (hN : 15 ≤ N) (hNw : N < 2 ^ w) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hcP : cP ≤ 41 * (τ + 1) ^ 2)
    (hk : k ≤ 2 * s) (hτ : 1 ≤ τ) :
    phaseDescCap N cP C k ≤ 84 * (cP + C * k + 3) * (bits (s + τ + 1) + w) + 10 * k := by
  set Q := (τ + 1) ^ 2 with hQ; set P := (s + 1) * Q with hP; set b := bits (s + τ + 1) with hb
  have hQ4 : 4 ≤ Q := by
    rw [hQ]; have h2 : 2 ≤ τ + 1 := by omega
    change 2 ^ 2 ≤ (τ + 1) ^ 2; bound_solve
  have hw4 : 4 ≤ w := by
    by_contra h; have : w < 4 := by omega
    have : 2 ^ w < 2 ^ 4 := Nat.pow_lt_pow_right (by omega) this; omega
  have hPQ : s * Q + Q = P := by rw [hP]; nat_ring
  have hCk : C * k ≤ 26 * (s * Q) := by
    have : C * k ≤ 13 * Q * (2 * s) := by bound_solve
    have : 13 * Q * (2 * s) = 26 * (s * Q) := by nat_ring
    omega
  have hA' : cP + C * k + 1 + 17 ≤ 46 * P := by omega
  have hB1 : bits (cP + C * k + 1 + 16 + N) ≤ bits (cP + C * k + 1 + 17) + w := by
    have h1 := lt_two_pow_bits' (cP + C * k + 1 + 17)
    have hm1 := Nat.le_mul_of_pos_right (cP + C * k + 1 + 16) (Nat.two_pow_pos w)
    have hm2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos w)
    have : (cP + C * k + 1 + 16) * 2 ^ w + 2 ^ w = (cP + C * k + 1 + 17) * 2 ^ w := by nat_ring
    exact bits_le_of_lt_two_pow (by omega) (by rw [Nat.pow_add]; omega)
  have hB2 : bits (cP + C * k + 1 + 17) ≤ 6 + 3 * b := by
    have := bits_mono hA'; have := bits_mul_le 46 P
    have : bits P ≤ bits (s + 1) + bits Q := by rw [hP]; exact bits_mul_le _ _
    have : bits Q ≤ 2 * bits (τ + 1) := by have := bits_mul_le (τ + 1) (τ + 1); rw [hQ, sq]; omega
    have := bits_mono (show s + 1 ≤ s + τ + 1 by omega)
    have := bits_mono (show τ + 1 ≤ s + τ + 1 by omega)
    have : bits 46 = 6 := by decide
    omega
  have hMul : 28 * (cP + C * k + 1 + 2) * bits (cP + C * k + 1 + 16 + N) ≤
      28 * (cP + C * k + 1 + 2) * (3 * (b + w)) := by
    have hB3 : bits (cP + C * k + 1 + 16 + N) ≤ 3 * (b + w) := by omega
    apply Nat.mul_le_mul <;> bound_solve
  have : 28 * (cP + C * k + 1 + 2) * (3 * (b + w)) = 84 * (cP + C * k + 3) * (b + w) := by nat_ring
  unfold phaseDescCap; omega

theorem compileCodec2_descBits_add_le_ramDesc_add_op {N w C : Nat} {opW : O.Op → Nat}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) {cP s τ dBits : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E)
    (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK2 E EC R cc N FB HB dst cP) (hcP : cP ≤ 41 * (τ + 1) ^ 2)
    (hs : dslRed2Size R ≤ s) (hτ : 1 ≤ τ)
    (hd : dBits ≤ 3307 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    (compileCodec2 w E EC R cc FB HB dst xI xP xC xR xO xF).descBits + dBits ≤
      ramDescH s τ w + 5 * red2OpW opW R := by
  obtain ⟨hpre, ⟨d1, l1⟩, ⟨d2, l2⟩, ⟨d3, l3⟩, ⟨d4, l4⟩, ⟨d5, l5⟩, ⟨d6, l6⟩⟩ :=
    codecRC2_pre_and_frames E EC R cc FB HB dst xI xP xC xR xO xF cP hN hw hc hL
  let rc := codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF
  have hP : ∀ (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin] →
      pc.dst + compReq E EC cm ≤ N → pc.pre.length + compLen E EC cm ≤ N →
      ramProgramBits (compilePhase w E EC pc cm) ≤
        phaseDescCap N cP C (compSize cm) + 5 * compOpW opW cm := fun pc _ _ cm hm hdv hlv => by
    obtain ⟨hp1, hp2, hp3⟩ := hpre pc hm
    obtain ⟨c1, c2⟩ := compilePhase_caps_op E EC hN hw hC52 hEW hECW hEL hECL pc cm hp3 hdv hlv
    have := ramProgramBits_le_caps (N := N) (p := compilePhase w E EC pc cm)
      (L := cP + C * compSize cm + 1) (Wd := 2 * compSize cm + compOpW opW cm) (by omega) (by omega)
    simp only [phaseDescCap, numRegs] at this ⊢; omega
  have := hP rc.init R.init (by simp) d1 l1; have := hP rc.pre R.handlePre (by simp) d2 l2
  have := hP rc.cd R.chDone (by simp) d3 l3; have := hP rc.res R.resume (by simp) d4 l4
  have := hP rc.post R.handlePost (by simp) d5 l5; have := hP rc.fin R.finish (by simp) d6 l6
  have := dslCompSize_pos R.init; have := dslCompSize_pos R.handlePre
  have := dslCompSize_pos R.chDone; have := dslCompSize_pos R.resume
  have := dslCompSize_pos R.handlePost; have := dslCompSize_pos R.finish
  have := compSize_le_two_dslCompSize R.init; have := compSize_le_two_dslCompSize R.handlePre
  have := compSize_le_two_dslCompSize R.chDone; have := compSize_le_two_dslCompSize R.resume
  have := compSize_le_two_dslCompSize R.handlePost; have := compSize_le_two_dslCompSize R.finish
  unfold dslRed2Size at hs
  set K₁ := compSize R.init; set K₂ := compSize R.handlePre; set K₃ := compSize R.chDone
  set K₄ := compSize R.resume; set K₅ := compSize R.handlePost; set K₆ := compSize R.finish
  set Ksum := K₁ + K₂ + K₃ + K₄ + K₅ + K₆ with hKsumDef
  have hKsum : Ksum ≤ 2 * s := by omega
  have hLin := fun {k} (hk : k ≤ 2 * s) => phaseDescCap_le_linear hN hNw hCQ hcP hk hτ
  have := hLin (k := K₁) (by omega); have := hLin (k := K₂) (by omega)
  have := hLin (k := K₃) (by omega); have := hLin (k := K₄) (by omega)
  have := hLin (k := K₅) (by omega); have := hLin (k := K₆) (by omega)
  set Q := (τ + 1) ^ 2 with hQ; set bw := bits (s + τ + 1) + w with hbw
  have hQ4 : 4 ≤ Q := by
    rw [hQ]; have h2 : 2 ≤ τ + 1 := by omega
    change 2 ^ 2 ≤ (τ + 1) ^ 2; bound_solve
  have hbw6 : 6 ≤ bw := by
    have := bits_mono (show 2 ≤ s + τ + 1 by omega); have : bits 2 = 2 := by decide
    have hw4 : 4 ≤ w := by
      by_contra h; have : w < 4 := by omega
      have : 2 ^ w < 2 ^ 4 := Nat.pow_lt_pow_right (by omega) this; omega
    omega
  have hCKsum : C * Ksum ≤ 26 * (s * Q) := by
    have : C * Ksum ≤ 13 * Q * (2 * s) := by bound_solve
    have : 13 * Q * (2 * s) = 26 * (s * Q) := by nat_ring
    omega
  have hSumL : 6 * cP + C * Ksum + 18 ≤ (251 + 26 * s) * Q := by
    have : 246 * Q + 26 * (s * Q) + 5 * Q = (251 + 26 * s) * Q := by nat_ring
    omega
  have : 84 * (6 * cP + C * Ksum + 18) * bw ≤ 84 * ((251 + 26 * s) * Q) * bw := by bound_solve
  have h10K : 10 * Ksum ≤ s * (Q * bw) := by
    have : s * (4 * 6) ≤ s * (Q * bw) := by bound_solve
    omega
  have hMain : (84 * (251 + 26 * s) + s + 3307 * (s + 1)) * (Q * bw) ≤ 8192 * (s + 1) * (Q * bw) := by
    have hC8 : 84 * (251 + 26 * s) + s + 3307 * (s + 1) ≤ 8192 * (s + 1) := by omega
    apply Nat.mul_le_mul <;> bound_solve
  have : (84 * (251 + 26 * s) + s + 3307 * (s + 1)) * (Q * bw) =
      84 * ((251 + 26 * s) * Q) * bw + s * (Q * bw) + 3307 * (s + 1) * Q * bw := by nat_ring
  have : 84 * (cP + C * K₁ + 3) * bw + 84 * (cP + C * K₂ + 3) * bw + 84 * (cP + C * K₃ + 3) * bw +
      84 * (cP + C * K₄ + 3) * bw + 84 * (cP + C * K₅ + 3) * bw + 84 * (cP + C * K₆ + 3) * bw =
      84 * (6 * cP + C * Ksum + 18) * bw := by rw [hKsumDef]; nat_ring
  have eR : ramDescH s τ w = 8192 * (s + 1) * (Q * bw) := by simp only [ramDescH, hQ, hbw]; nat_ring
  simp only [compileCodec2, TwoStageRAMTransducer.descBits, compileRed2, mkTwoStage, red2OpW, eR]
  dsimp only [rc] at *
  omega

end TwoStageCodeSize

end Computational.Proofs.WordRAM.Compile.CodeSizeFuel
