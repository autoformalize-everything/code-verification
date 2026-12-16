/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.Schema  -- proof-setup: allow-public-import WireSchema, TagSchema, BaseCodec, WireView, compileDes*, compileSer* appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import Canonical TouchedBelow, RunTouched, BlockTouched, BlockExitsTouched appear in public signatures
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsRdAux
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.BitsWrAux

/-!
# Touched-Address Core & Bit-Level Reader/Writer Leaf Soundness (`CodecSchema/Leaves`)

**Not trusted.** Strictly layered above `CodecSchema/Schema`, `RamLib/`, `Native/*`, and
`Compile/MacroWord/` — zero upward imports of `Templates/*`, `Touched/*`, `Session/*`, or `Form1/*`.
Provides `DetBT` combinators and touched-aware bit-level reader/writer leaves (`putBit`, `wrBit`,
`wrConst`, `wrConstSeq`, `wrFix`, `wrNat`, `wrBlob`, `rdFix`, `rdNat`, `rdBase`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMInstr RAMBinOp
  RAMCond Fits wordsFor packBits natToBits bitsToNat ramStep)
open RamLib.Run (runIn runInK runIn_eq_ite mem_support_ramStep_of_ramStepWithin)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp BlobAt)
open Prims (exec execs Safe SafeAll safeAll_append execs_append)
open MacroExtDet (DetB det_straight det_seq det_ite_true det_ite_false det_loop det_vac)
open MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD fits_mono set_regs NavIn navCode
  navStep navSteps)
open MacroWord.Ser (iteC iteC_parts det_param)
open MacroWord.SerComb (det_point blockAt_app)
open MacroWord.LoopV (loopT det_loopK)
open DslWordCodecProofs (packBits_length)
open Native.Layout (Frame encList fixBits fixBits_length)
open Native.Code (BitsAt loopC rdBit maxCode rdNatBody rdNat rdFix putBit putD cpBit cpN cpFrame
  baseFin rdBase wrConst wrNat wrFix blobLen wrBlob putBit_length wrConst_length rdFix_length
  rdNat_length rdNatBody_length cpBit_length cpN_length loopC_length)
open Native.LeafSpec (RdPre RdPost rdNatT BasePre BasePost WrPre WrPost)
open Native.BitsWrAux (PBRegs PBPre PBPost preL tailL putBit_eq preL_regs preL_mem preL_safe
  tailL_safe putBit_det wordsFor_succ writeWords_writeWords_le)
open Native.BitsWr (lenR_ne loopC_parts fits_one fits_of_le_w packBits_length_mono WrInv wrInv_init
  wrPost_of_inv wrBit_det fixBody FixInv fixBody_det encodeNat_length natBody NatInv natBody_det
  wordsFor_lt blob_rd BlobInv blobBody blobBody_det)
open Native.BitsRdAux (rdBit_data rdBit_safe natIte_det encR encR_length encR_even encR_odd encR_end
  bitsAt_get pre_data rdFix_det rdNat_det)
open Native.BitsRdBase (wordsFor_mono fin_fit encList_split encList_length tailEnc drop_cons_step
  Env CpSt cp_regs cp_congr midL rd_mid pb_pre step_det baseFin_data rdBase_det)
open Native.SerI (wrConstSeq wrConstSeq_length wrPre_mono wrPre_after_post wrPost_nil wrPost_trans)
open Touched.Basic (TouchedBelow InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append
  execs_touchedBelow BlockTouched BlockExitsTouched blockTouched_of_det blockExitsTouched_of_det)

/-! ## §1. Canonical `Touched.Basic` & `DetBT` Combinators -/

section TouchedCore

variable {r : Nat}

/-- Decidable check that an instruction performs no memory load/store/query/macro. -/
@[expose] def isNoMem : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .jump _ | .branch _ _ => true
  | _ => false

/-- Decidable check that every instruction in a block is memory-free. -/
@[expose] def allNoMem (is : List (RAMInstr r)) : Bool := is.all isNoMem

theorem instrsTouchedBelow_of_noMem (B : Nat) : ∀ (is : List (RAMInstr r)),
    allNoMem is = true → ∀ c, InstrsTouchedBelow B is c
  | [], _, _ => trivial
  | i :: is, h, c => by
      simp only [allNoMem, List.all_cons, Bool.and_eq_true] at h
      refine ⟨?_, instrsTouchedBelow_of_noMem B is h.2 (exec i c)⟩
      cases i <;> simp_all [isNoMem, InstrTouchedBelow]

section RunAndDetBT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Unified deterministic + touched-address block contract**: a single `DetB` carrying
canonical `Touched.Basic.TouchedBelow (B c) c c'` directly in its postcondition. -/
abbrev DetBT (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (g : RAMCfg r → RAMCfg r)
    (Q : RAMCfg r → RAMCfg r → Prop) (t : Nat) (B : RAMCfg r → Nat) : Prop :=
  DetB (spec := spec) w M p o len Pre g (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') t

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

theorem DetBT.toDetB {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    DetB (spec := spec) w M p o len Pre g Q t :=
  h.mono' (fun _ h => h) (fun _ _ _ hq => hq.1) le_rfl

/-- Every `DetBT` implies canonical `Touched.Basic.BlockExitsTouched` for ALL deadlines `T`. -/
theorem DetBT.toBlockExitsTouched {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  blockExitsTouched_of_det h fun _ hpc hpre => (h.facts hpc hpre).2.1.2

/-- Every `DetBT` implies canonical `Touched.Basic.BlockTouched` for ALL deadlines `T`. -/
theorem DetBT.toBlockTouched {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  blockTouched_of_det h fun _ hpc hpre => (h.facts hpc hpre).2.1.2

theorem DetBT.mono {o len t t' : Nat} {Pre Pre' : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q Q' : RAMCfg r → RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) (ht : t ≤ t') :
    DetBT (spec := spec) w M p o len Pre' g Q' t' B' :=
  h.mono' hPre (fun c hpc hc ⟨hq, htb⟩ => ⟨hQ c hpc hc hq, htb.mono (hB c hpc hc)⟩) ht

theorem DetBT.monoPreB {o len t : Nat} {Pre Pre' : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c) (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) :
    DetBT (spec := spec) w M p o len Pre' g Q t B' :=
  h.mono hPre (fun _ _ _ hq => hq) hB le_rfl

theorem DetBT.len_eq {o l l' t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o l Pre g Q t B) (hl : l = l') :
    DetBT (spec := spec) w M p o l' Pre g Q t B := hl ▸ h

theorem detBT_vac (o len t : Nat) (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop)
    (B : RAMCfg r → Nat) :
    DetBT (spec := spec) w M p o len (fun _ => False) g Q t B := det_vac o len t g _

theorem detBT_vac_of {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat} (h : ∀ c, ¬ Pre c) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B :=
  ⟨id, (detBT_vac o len t id (fun _ _ => False) B).mono (fun c hc => h c hc)
    (fun c _ hc _ => (h c hc).elim) (fun _ _ _ => le_rfl) le_rfl⟩

theorem detBT_point {o len t : Nat} (Pre : RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (B : RAMCfg r → Nat)
    (h : ∀ c₀, c₀.pc = o → Pre c₀ →
      ∃ g, DetBT (spec := spec) w M p o len (fun c => c = c₀) g Q t B) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B :=
  det_point Pre (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') fun c₀ hpc hc =>
    let ⟨g, hg⟩ := h c₀ hpc hc
    ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl⟩

theorem detBT_param {α : Type} {o len t : Nat} (Pre : RAMCfg r → Prop) (key : RAMCfg r → α)
    (P : α → RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (hP : ∀ c, Pre c → P (key c) c)
    (h : ∀ a, ∃ g, DetBT (spec := spec) w M p o len (P a) g Q t B) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B :=
  det_param Pre key P (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') hP fun a =>
    let ⟨g, hg⟩ := h a
    ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl⟩

/-- Straight-line simple block with `SafeAll` and `InstrsTouchedBelow` meets `DetBT`. -/
theorem detBT_straight (is : List (RAMInstr r)) (o : Nat) (hb : BlockAt p o is)
    (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (hSafe : ∀ c, Pre c → SafeAll w is c)
    (hTch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) (fun _ _ => True) is.length B :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) is o hb).mono' hSafe
    (fun c hpc hc _ => ⟨trivial, execs_touchedBelow (hTch c hpc hc)⟩) le_rfl

/-- Memory-free straight-line block with `SafeAll` meets `DetBT` for ANY bound `B`. -/
theorem detBT_noMem (is : List (RAMInstr r)) (o : Nat) (hb : BlockAt p o is)
    (hnm : allNoMem is = true) (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (hSafe : ∀ c, Pre c → SafeAll w is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) (fun _ _ => True) is.length B :=
  detBT_straight is o hb Pre B hSafe (fun _ _ _ => instrsTouchedBelow_of_noMem _ is hnm _)

/-- Upgrade a `DetB` to `DetBT` using any `DetBT` proof over the same block. -/
theorem detB_with_bt {o len t t' : Nat} {Pre Pre' PreT : RAMCfg r → Prop}
    {g g' : RAMCfg r → RAMCfg r} {Q Q' : RAMCfg r → RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h0 : DetB (spec := spec) w M p o len Pre g Q t)
    (hT : DetBT (spec := spec) w M p o len PreT g' Q' t' B')
    (hP : ∀ c, Pre' c → Pre c) (hPT : ∀ c, Pre' c → PreT c) (hB : ∀ c, Pre' c → B' c ≤ B c) :
    DetBT (spec := spec) w M p o len Pre' g Q t B :=
  h0.mono' hP (fun c hpc hc hq => ⟨hq,
    (hT.toBlockTouched _ c (g c) ⟨hpc, hPT c hc⟩
      (by rw [h0.run c ⟨hpc, hP c hc⟩ _ le_rfl]; simp)).mono (hB c hc)⟩) le_rfl

private theorem ramStep_noMem_touched {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr) (hnm : isNoMem instr = true)
    (hs : RAMStep.next c' ∈ support (ramStep (spec := spec) w M p c)) :
    c'.touched = c.touched := by
  unfold ramStep at hs; rw [hp] at hs
  cases instr with
  | const _ _ | bin _ _ _ _ => dsimp only at hs; split_ifs at hs <;> simp_all
  | copy _ _ | jump _ | branch _ _ => dsimp only at hs; simp_all
  | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
      simp [isNoMem] at hnm

private theorem noMem_runIn_touched {lo hi : Nat}
    (hnm : ∀ i, lo ≤ i → i < hi → ∀ instr, p[i]? = some instr → isNoMem instr = true) :
    ∀ (k T : Nat) (c c' : RAMCfg r), T - c.time ≤ k →
      some c' ∈ support (runIn (spec := spec) w M p lo hi T c) → c'.touched = c.touched
  | 0, T, c, c', hk, hmem => by
      rw [runIn_eq_ite] at hmem; split_ifs at hmem with hR hlt
      · omega
      · simp at hmem
      · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hmem
        subst hmem; rfl
  | k + 1, T, c, c', hk, hmem => by
      rw [runIn_eq_ite] at hmem; split_ifs at hmem with hR hlt
      · obtain ⟨s, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hmem
        cases s with
        | next c₁ =>
            dsimp only [runInK] at hs1; split_ifs at hs1 with htm
            · obtain ⟨hs, _⟩ := mem_support_ramStep_of_ramStepWithin w M T p c c₁ hs0
              rcases hp : p[c.pc]? with _ | instr
              · simp [ramStep, hp] at hs
              · exact (noMem_runIn_touched hnm k T c₁ c' (by omega) hs1).trans
                  (ramStep_noMem_touched hp (hnm c.pc hR.1 hR.2 instr hp) hs)
            · simp at hs1
        | halt _ _ | fault => simp [runInK] at hs1
      · simp at hmem
      · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hmem
        subst hmem; rfl

/-- Any `DetB` over a memory-free block meets `DetBT` for EVERY bound `B`. -/
theorem detBT_noMem_block {o t : Nat} {is : List (RAMInstr r)} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop}
    (hb : BlockAt p o is) (hnm : allNoMem is = true)
    (h : DetB (spec := spec) w M p o is.length Pre g Q t) (B : RAMCfg r → Nat) :
    DetBT (spec := spec) w M p o is.length Pre g Q t B := by
  refine h.mono' (fun _ h => h) (fun c hpc hc hq => ⟨hq, TouchedBelow.of_eq ?_⟩) le_rfl
  have hmem : some (g c) ∈ support (runIn (spec := spec) w M p o (o + is.length) (c.time + t) c) := by
    rw [h.run c ⟨hpc, hc⟩ (c.time + t) le_rfl]; simp
  refine noMem_runIn_touched (fun i hi1 hi2 instr hpi => ?_) _ _ c (g c) le_rfl hmem
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi1
  have hj : j < is.length := by omega
  rw [hb j hj, List.getElem?_eq_getElem hj] at hpi
  have hinstr := Option.some.inj hpi
  subst hinstr
  exact (List.all_eq_true.1 hnm) _ (List.getElem_mem hj)

/-- Sequencing of `DetBT` blocks. -/
theorem detBT_seq {o la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop}
    {gA gB : RAMCfg r → RAMCfg r} {QA QB : RAMCfg r → RAMCfg r → Prop}
    {BA BB B : RAMCfg r → Nat}
    (hA : DetBT (spec := spec) w M p o la PreA gA QA tA BA)
    (hB : DetBT (spec := spec) w M p (o + la) lb PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c) :
    DetBT (spec := spec) w M p o (la + lb) PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) B :=
  (det_seq hA hB (fun c hpc hc hq => hmid c hpc hc hq.1)).mono' (fun _ h => h)
    (fun c hpc hc ⟨⟨hqA, htA⟩, ⟨hqB, htB⟩⟩ =>
      ⟨⟨hqA, hqB⟩, (htA.mono (hBA c hpc hc)).trans (htB.mono (hBB c hpc hc hqA))⟩) le_rfl

/-- Constant-bound sequencing of `DetBT` blocks. -/
theorem detBT_seqC {o la lb tA tB B₀ : Nat} {PreA PreB : RAMCfg r → Prop}
    {gA gB : RAMCfg r → RAMCfg r} {QA QB : RAMCfg r → RAMCfg r → Prop}
    (hA : DetBT (spec := spec) w M p o la PreA gA QA tA (fun _ => B₀))
    (hB : DetBT (spec := spec) w M p (o + la) lb PreB gB QB tB (fun _ => B₀))
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c)) :
    DetBT (spec := spec) w M p o (la + lb) PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) (fun _ => B₀) :=
  detBT_seq hA hB hmid (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

/-- `ite` taking the `then` branch under `DetBT`. -/
theorem detBT_ite_true {o le lt tT : Nat} (cnd : RAMCond r) {Pre PreT : RAMCfg r → Prop}
    {gT : RAMCfg r → RAMCfg r} {QT : RAMCfg r → RAMCfg r → Prop} {BT B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : DetBT (spec := spec) w M p (o + le + 2) lt PreT gT QT tT BT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2)))
    (hB : ∀ c, c.pc = o → Pre c → BT (goto c (o + le + 2)) ≤ B c) :
    DetBT (spec := spec) w M p o (le + 2 + lt) Pre (fun c => gT (goto c (o + le + 2)))
      (fun c c' => QT (goto c (o + le + 2)) c') (tT + 2) B :=
  (det_ite_true cnd hbr hj hT hc hPT).mono' (fun _ h => h)
    (fun c hpc hpre ⟨hq, ht⟩ => ⟨hq, (TouchedBelow.goto_left.mp ht).mono (hB c hpc hpre)⟩) le_rfl

/-- `ite` taking the `else` branch under `DetBT`. -/
theorem detBT_ite_false {o le lt tE : Nat} (cnd : RAMCond r) {Pre PreE : RAMCfg r → Prop}
    {gE : RAMCfg r → RAMCfg r} {QE : RAMCfg r → RAMCfg r → Prop} {BE B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hE : DetBT (spec := spec) w M p (o + 1) le PreE gE QE tE BE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hB : ∀ c, c.pc = o → Pre c → BE (goto c (o + 1)) ≤ B c) :
    DetBT (spec := spec) w M p o (le + 2 + lt) Pre
      (fun c => goto (gE (goto c (o + 1))) (o + (le + 2 + lt)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) B :=
  (det_ite_false cnd hbr hj hE hc hPE).mono' (fun _ h => h)
    (fun c hpc hpre ⟨hq, ht⟩ =>
      ⟨hq, (TouchedBelow.goto_right.mpr (TouchedBelow.goto_left.mp ht)).mono (hB c hpc hpre)⟩) le_rfl

/-- Counted loop under `DetBT` with fixed bound `B₀`. -/
theorem detBT_loop {o lb tB B₀ : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB (fun _ c' => Inv k c')
      tB (fun _ => B₀)) (K : Nat) :
    ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g (fun _ c' => Inv 0 c')
      (K * (tB + 2) + 1) (fun _ => B₀) := by
  refine detBT_point (Inv K) (fun _ c' => Inv 0 c') (fun _ => B₀) (fun c₀ _ hK => ?_)
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) cnd
    (fun j c => Inv j c ∧ TouchedBelow B₀ c₀ c) hbr hj
    (fun k c pc' ⟨h1, h2⟩ => ⟨hInv k c pc' h1, TouchedBelow.goto_right.mpr h2⟩)
    (fun c hpc ⟨h1, _⟩ => hcnd0 c hpc h1) (fun k c hpc ⟨h1, _⟩ => hcndS k c hpc h1)
    (fun k => (hB k).mono' (fun _ h => h.1)
      (fun _ _ ⟨_, ht0⟩ ⟨hi, htb⟩ => ⟨hi, ht0.trans htb⟩) le_rfl) K
  exact ⟨_, hL.mono' (fun c hc => by subst hc; exact ⟨hK, TouchedBelow.refl B₀ c⟩)
    (fun _ _ hc ⟨h0, ht⟩ => by subst hc; exact ⟨h0, ht⟩) le_rfl⟩

/-- Variable-time counted loop under `DetBT` with fixed bound `B₀`. -/
theorem detBT_loopK {o lb B₀ : Nat} (tB : Nat → Nat) (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop) (κ : RAMCfg r → Nat)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hB : ∀ k, ∃ g, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k) (fun _ => B₀)) (K : Nat) :
    ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g (fun _ c' => Inv 0 c')
      (loopT tB K) (fun _ => B₀) := by
  refine detBT_point (Inv K) (fun _ c' => Inv 0 c') (fun _ => B₀) (fun c₀ _ hK => ?_)
  obtain ⟨g, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) tB cnd
    (fun j c => Inv j c ∧ TouchedBelow B₀ c₀ c) κ hbr hj
    (fun k c pc' ⟨h1, h2⟩ => ⟨hInv k c pc' h1, TouchedBelow.goto_right.mpr h2⟩)
    (fun c hpc ⟨h1, _⟩ => hcnd0 c hpc h1) (fun k c hpc ⟨h1, _⟩ => hcndS k c hpc h1)
    (fun k c ⟨h1, _⟩ => hκ k c h1)
    (fun k => let ⟨gk, hgk⟩ := hB k
      ⟨gk, hgk.mono' (fun _ h => h.1) (fun _ _ ⟨_, ht0⟩ ⟨hi, htb⟩ => ⟨hi, ht0.trans htb⟩) le_rfl⟩) K
  exact ⟨g, hL.mono' (fun c hc => by subst hc; exact ⟨hK, TouchedBelow.refl B₀ c⟩)
    (fun _ _ hc ⟨h0, ht⟩ => by subst hc; exact ⟨h0, ht⟩) le_rfl⟩

end RunAndDetBT
end TouchedCore

/-! ## §2. Touched-Aware Bit-Level Reader & Writer Leaves (`DetBT`) -/

section LeafDetBT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local macro "dbt_st" : term => `(detBT_straight (spec := spec) (w := w) (M := M) (p := p))
local macro "dbt_nm" : term => `(detBT_noMem (spec := spec) (w := w) (M := M) (p := p))
local macro "dbt_lp" : term => `(detBT_loop (spec := spec) (w := w) (M := M) (p := p))
local macro "dbt_lpK" : term => `(detBT_loopK (spec := spec) (w := w) (M := M) (p := p))

private theorem rd6 {f g : Fin numRegs → Nat}
    (hR : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → f i = g i)
    (r : Fin numRegs) (h : r ≠ rX ∧ r ≠ rT ∧ r ≠ rI ∧ r ≠ rD ∧ r ≠ rN ∧ r ≠ rSB := by decide) :
    f r = g r := hR r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

private theorem rdb3 {f g : Fin numRegs → Nat}
    (hR : ∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → f i = g i)
    (r : Fin numRegs) (h : r ≠ rX ∧ r ≠ rT ∧ r ≠ rSB := by decide) :
    f r = g r := hR r h.1 h.2.1 h.2.2

private theorem pre3 {f g : Fin numRegs → Nat}
    (hR : ∀ i, i ≠ rD → i ≠ rN → i ≠ rI → f i = g i)
    (r : Fin numRegs) (h : r ≠ rD ∧ r ≠ rN ∧ r ≠ rI := by decide) :
    f r = g r := hR r h.1 h.2.1 h.2.2

private theorem wr4 {f g : Fin numRegs → Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (hR : ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → f i = g i)
    (r : Fin numRegs) (h : r ≠ rD ∧ r ≠ rX ∧ r ≠ rT ∧ r.val < 13 := by decide) :
    f r = g r := hR r h.1 h.2.1 h.2.2.1 (lenR_ne h13 h.2.2.2).symm

private theorem wrInv_rC {lenR : Fin numRegs} {m0 : Nat → Nat} {r0 : Fin numRegs → Nat}
    {acc new : List Bool} {k : Nat} {c : RAMCfg numRegs}
    (h13 : 13 ≤ lenR.val) (hW : WrInv w lenR m0 r0 acc new k c) :
    c.data.regs rC = r0 rC :=
  hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm

private theorem flat2_len : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length
  | [] => rfl
  | _ :: tl => by simp [flat2_len tl]; omega

private theorem wrInv_step {lenR : Fin numRegs} {m0 : Nat → Nat} {r0 : Fin numRegs → Nat}
    {acc new : List Bool} {k : Nat} {b : Bool} {c c' : RAMCfg numRegs}
    (h13 : 13 ≤ lenR.val) (hW : WrInv w lenR m0 r0 acc new (k + 1) c)
    (hp : WrPost w lenR (acc ++ new) [b] c c') :
    WrInv w lenR m0 r0 acc (new ++ [b]) k c' := by
  have hpre1 := wrPre_after_post h13
    (wrPre_mono hW.pre (by simp; omega) : WrPre w lenR (acc ++ new) ([b].length + k) c) hp
  refine ⟨by simpa [List.append_assoc] using hpre1, ?_, fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
  · rw [hp.2.1, hW.mem, wrInv_rC h13 hW, List.append_assoc]
    exact writeWords_writeWords_le _ _ (packBits_length_mono hW.pre.wpos (by simp))
  · rw [hp.2.2 i i1 i2 i3 i4 i5 i6 i7, hW.frame i i1 i2 i3 i4 i5 i6 i7]

theorem rdBit_touched_rC {B : Nat} {c : RAMCfg numRegs}
    (hw : c.data.regs rWR = w) (hlt : c.data.regs rC + c.data.regs rSB / w < B) :
    InstrsTouchedBelow B (rdBit rC rSB) c := by
  simp +decide [rdBit, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hw]
  omega

theorem rdBit_touched_rN {B : Nat} {c : RAMCfg numRegs}
    (hw : c.data.regs rWR = w) (hlt : c.data.regs rN + c.data.regs rSB / w < B) :
    InstrsTouchedBelow B (rdBit rN rSB) c := by
  simp +decide [rdBit, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hw]
  omega

/-- `navCode π` touches strictly `< H` whenever `NavIn mem H (regs rR) π` and `H ≤ B`. -/
theorem navCode_touched {H B : Nat} (π : List Bool) {c : RAMCfg numRegs}
    (h1 : c.data.regs rONE = 1) (hnav : NavIn c.data.mem H (c.data.regs rR) π) (hHB : H ≤ B) :
    InstrsTouchedBelow B (navCode π) c := by
  have hgo : ∀ (π : List Bool) (d : RAMCfg numRegs),
      d.data.regs rONE = 1 → NavIn d.data.mem H (d.data.regs rX) π →
      InstrsTouchedBelow B (navSteps π) d := by
    intro π; induction π with
    | nil => intro _ _ _; trivial
    | cons b tl ih =>
        intro d hd1 hnv; cases b <;>
          simp only [navSteps, List.flatMap_cons, navStep, List.cons_append, List.nil_append,
            InstrsTouchedBelow, InstrTouchedBelow]
        · have hlt : d.data.regs rX < B := by simp only [NavIn, Bool.false_eq_true, ite_false, Nat.add_zero] at hnv; omega
          exact ⟨hlt, ih _ (by simp [exec, hd1]) (by simpa [exec, NavIn] using hnv.2)⟩
        · have hlt : d.data.regs rX + 1 < B := by simp only [NavIn, ite_true] at hnv; omega
          exact ⟨trivial, by simp [exec, RAMBinOp.eval, hd1, hlt],
            ih _ (by simp [exec, hd1]) (by simpa [exec, RAMBinOp.eval, hd1, NavIn] using hnv.2)⟩
  exact ⟨trivial, hgo π _ (by simp [exec, h1]) (by simpa [exec] using hnav)⟩

/-! ### 2.1 Writer leaves (`putBit`, `wrConst`, `wrConstSeq`, `wrFix`, `wrNat`, `wrBlob`) -/

/-- `putBit rb rk e` meets `DetBT`, touching `< rb + e + wordsFor w (rk + 1)`. -/
theorem putBit_detBT (rb rk : Fin numRegs) (e : Bool) (hr : PBRegs rb rk) (o : Nat)
    (hb : BlockAt p o (putBit rb rk e o)) :
    ∃ g, DetBT (spec := spec) w M p o (putBit rb rk e o).length
      (fun c => ∃ acc b, PBPre w rb rk e acc b c) g
      (fun c c' => ∀ acc b, PBPre w rb rk e acc b c → PBPost w rb rk e acc b c c')
      ((if e then 1 else 0) + 11)
      (fun c => c.data.regs rb + (if e then 1 else 0) + wordsFor w (c.data.regs rk + 1)) := by
  have hb' : BlockAt p o (preL rb rk e ++ (iteC (.eq rX rZ) (o + (preL rb rk e).length)
      (fun _ => []) (fun _ => [.store rD rZ]) ++ tailL rk)) := by rw [← putBit_eq]; exact hb
  obtain ⟨hbr, hj, _, hTb⟩ := iteC_parts hb'.right.left
  have hilen : (iteC (.eq rX rZ) (o + (preL rb rk e).length) (fun _ => [])
      (fun _ => [.store rD rZ])).length = 0 + 2 + 1 := by simp [iteC]
  have htail := hb'.right.right; rw [hilen, Nat.add_assoc] at htail
  have hlen : (preL rb rk e).length + ((0 + 2 + 1) + (tailL rk).length) = (putBit rb rk e o).length := by
    rw [putBit_eq]; simp only [List.length_append, hilen]
  refine detBT_point _ _ _ (fun c0 _ ⟨acc, b, h⟩ => ?_)
  set B₀ := c0.data.regs rb + (if e then 1 else 0) + wordsFor w (c0.data.regs rk + 1)
  set d₀ := c0.data.regs rb + (if e then 1 else 0) + acc.length / w
  have hDlt : d₀ < B₀ := by simp only [d₀, B₀, h.len, wordsFor_succ h.wpos]; omega
  have hP := dbt_nm (preL rb rk e) o hb'.left (by cases e <;> rfl) (fun c => c = c0) (fun _ => B₀)
    (fun _ hc => hc ▸ preL_safe rb rk e hr c0 h.one (fits_mono h.fit (by rw [h.len]; omega)))
  have hpr := preL_regs rb rk e hr c0 h.one; have hpm := preL_mem rb rk e c0
  have hD1 : (execs (preL rb rk e) c0).data.regs rD = d₀ := by rw [hpr]; simp [h.len, h.wr, d₀]
  have hX1 : (execs (preL rb rk e) c0).data.regs rX = acc.length % w := by rw [hpr]; simp [h.len, h.wr]
  have hpo : ∀ i, i ≠ rD → i ≠ rX → (execs (preL rb rk e) c0).data.regs i = c0.data.regs i :=
    fun i hi1 hi2 => by rw [hpr]; simp [hi1, hi2]
  let Mid : RAMCfg numRegs → Prop := fun c => c.data.regs rD = d₀ ∧ c.data.regs rX = acc.length % w ∧
    c.data.regs rT = (if b then 1 else 0) ∧ c.data.regs rONE = 1 ∧ c.data.regs rk = acc.length ∧
    c.data.mem = (if acc.length % w = 0 then Function.update c0.data.mem d₀ 0 else c0.data.mem) ∧
    ∀ i, i ≠ rD → i ≠ rX → c.data.regs i = c0.data.regs i
  have hI : ∃ gI, DetBT (spec := spec) w M p (o + (preL rb rk e).length) (0 + 2 + 1)
      (fun c => c = execs (preL rb rk e) c0) gI (fun _ => Mid) 3 (fun _ => B₀) := by
    by_cases hmod : acc.length % w = 0
    · have hS := dbt_st [.store rD rZ] _ hTb
        (fun c => c.data.regs rD = d₀ ∧ c.data.regs rZ = 0 ∧ c.data.regs rX = acc.length % w ∧
          c.data.regs rT = (if b then 1 else 0) ∧ c.data.regs rONE = 1 ∧ c.data.regs rk = acc.length ∧
          c.data.mem = c0.data.mem ∧ ∀ i, i ≠ rD → i ≠ rX → c.data.regs i = c0.data.regs i)
        (fun _ => B₀) (fun _ _ => by simp [SafeAll, Safe])
        (fun _ _ hc => by simp [InstrsTouchedBelow, InstrTouchedBelow, hc.1, hDlt])
      refine ⟨_, (detBT_ite_true (.eq rX rZ) hbr hj hS
        (fun _ _ hc => by subst hc; simp [condHolds, hX1, hpo rZ (by decide) (by decide), h.zero, hmod])
        (fun _ _ hc => by
          subst hc; exact ⟨hD1, (hpo rZ (by decide) (by decide)).trans h.zero, hX1,
            (hpo rT (by decide) (by decide)).trans h.bit, (hpo rONE (by decide) (by decide)).trans h.one,
            (hpo rk hr.k_D hr.k_X).trans h.len, hpm, hpo⟩) (fun _ _ _ => le_rfl)).mono
        (fun _ h => h) (fun _ _ hc _ => by
          subst hc; exact ⟨by simp [exec, hD1], by simp [exec, hX1],
            by simp [exec, (hpo rT (by decide) (by decide)).trans h.bit],
            by simp [exec, (hpo rONE (by decide) (by decide)).trans h.one],
            by simp [exec, (hpo rk hr.k_D hr.k_X).trans h.len],
            by simp [exec, hpm, hD1, (hpo rZ (by decide) (by decide)).trans h.zero, hmod],
            fun i hi1 hi2 => by simp [exec, hpo i hi1 hi2]⟩) (fun _ _ _ => le_rfl) le_rfl⟩
    · have hE := dbt_st [] (o + (preL rb rk e).length + 1) (fun _ hi => by simp at hi)
        (fun c => c.data = (execs (preL rb rk e) c0).data) (fun _ => B₀) (fun _ _ => trivial) (fun _ _ _ => trivial)
      refine ⟨_, (detBT_ite_false (.eq rX rZ) (Pre := fun c => c = execs (preL rb rk e) c0) hbr hj hE
        (fun _ _ hc => by subst hc; simp [condHolds, hX1, hpo rZ (by decide) (by decide), h.zero, hmod])
        (fun _ _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)).mono (fun _ h => h) (fun _ _ hc _ => by
          subst hc; exact ⟨by simpa using hD1, by simpa using hX1,
            by simpa using (hpo rT (by decide) (by decide)).trans h.bit,
            by simpa using (hpo rONE (by decide) (by decide)).trans h.one,
            by simpa using (hpo rk hr.k_D hr.k_X).trans h.len, by simp [hpm, hmod],
            fun i hi1 hi2 => by simpa using hpo i hi1 hi2⟩) (fun _ _ _ => le_rfl) (by decide)⟩
  obtain ⟨_, hI⟩ := hI
  have hT := dbt_st (tailL rk) _ htail Mid (fun _ => B₀)
    (fun c hc => by
      have hsh : Fits w ((if b then 1 else 0) <<< (acc.length % w)) := by
        cases b
        · simp [Fits]
        · simp only [ite_true, Nat.shiftLeft_eq, Nat.one_mul, Fits]
          exact Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ h.wpos)
      have hcur : c.data.mem d₀ < 2 ^ w := by
        rw [hc.2.2.2.2.2.1]; split_ifs with hm
        · rw [Function.update_self]; exact Nat.two_pow_pos w
        · have hj : acc.length / w < (packBits w acc).length := by
            rw [packBits_length h.wpos]; exact Native.BitsWrAux.wordsFor_of_mod_ne h.wpos _ hm
          rw [show d₀ = _ from rfl, h.words _ hj, Native.BitsWrAux.packBits_getElem acc _ hj]
          exact lt_of_lt_of_le (MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow _)
            (Nat.pow_le_pow_right (by omega) (by simp))
      exact tailL_safe rk hr.k_X hr.k_T c (by rw [hc.2.2.1, hc.2.1]; exact hsh)
        (by rw [hc.1, hc.2.2.1, hc.2.1]; exact Nat.or_lt_two_pow hcur hsh)
        (by rw [hc.2.2.2.2.1, hc.2.2.2.1]; exact fits_mono h.fit (by omega)))
    (fun _ _ hc => by
      simp only [tailL, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, Function.update_apply,
        show (rD = rT) = False by decide, show (rD = rX) = False by decide, ite_false, hc.1, hDlt, and_self])
  have hAll := (detBT_seqC hP (detBT_seqC hI hT (fun _ _ _ hq => hq)) (fun _ _ hc _ => hc ▸ rfl)).len_eq hlen
  obtain ⟨g0, h0⟩ := putBit_det (spec := spec) (w := w) (M := M) (p := p) rb rk e hr o hb
  exact ⟨g0, detB_with_bt h0 hAll (fun _ hc => hc ▸ ⟨acc, b, h⟩) (fun _ h => h) (fun _ hc => hc ▸ le_rfl)⟩

/-- `wrBit` (`putBit rC lenR false`) under `DetBT`. -/
theorem wrBit_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : Nat)
    (hb : BlockAt p o (putBit rC lenR false o)) :
    ∃ g, DetBT (spec := spec) w M p o (putBit rC lenR false o).length
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, WrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, WrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 11
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  have hr : PBRegs rC lenR := ⟨by decide, by decide, by decide, lenR_ne h13 (by decide),
    lenR_ne h13 (by decide), lenR_ne h13 (by decide)⟩
  obtain ⟨g0, h0⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 o hb
  obtain ⟨_, hPB⟩ := putBit_detBT (spec := spec) (w := w) (M := M) (p := p) rC lenR false hr o hb
  exact ⟨g0, detB_with_bt h0 hPB (fun _ h => h)
    (fun _ ⟨_, _, acc, new, _, b, hW, hbit⟩ => ⟨acc ++ new, b,
      ⟨hW.pre.wpos, hW.pre.one, hW.pre.zero, hW.pre.wr, hbit, by simpa using hW.pre.words, hW.pre.len,
        fits_mono hW.pre.fit (by simp only [Bool.false_eq_true, ite_false]; omega)⟩⟩)
    (fun _ _ => by simp)⟩

/-- `wrConst lenR b` under `DetBT`, also preserving `rN`. -/
private theorem wrConst_detBT_keepN (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 12 (fun c => ∃ acc, WrPre w lenR acc 1 c) g
      (fun c c' => (∀ acc, WrPre w lenR acc 1 c → WrPost w lenR acc [b] c c') ∧
        c'.data.regs rN = c.data.regs rN) 16
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨hb1, hb2⟩ := blockAt_app (b₁ := [RAMInstr.copy rT (if b then rONE else rZ)]) hb rfl
  rw [List.length_singleton] at hb2
  have h1 := dbt_nm [RAMInstr.copy rT (if b then rONE else rZ)] o hb1 (by cases b <;> rfl)
    (fun c => ∃ acc, WrPre w lenR acc 1 c) (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1))
    (fun _ _ => by simp [SafeAll, Safe])
  obtain ⟨_, h2⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1) hb2
  have hmk : ∀ c acc, WrPre w lenR acc 1 c →
      WrInv w lenR c.data.mem c.data.regs acc [] 1 (execs [RAMInstr.copy rT (if b then rONE else rZ)] c) ∧
      (execs [RAMInstr.copy rT (if b then rONE else rZ)] c).data.regs rT = if b then 1 else 0 :=
    fun _ _ hpre => ⟨(wrInv_init hpre).set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
      by cases b <;> simp [exec, hpre.one, hpre.zero]⟩
  have h12 := (detBT_seq h1 (h2.len_eq (l' := 11) (by simp [putBit_length]))
    (fun c _ ⟨acc, hpre⟩ _ => ⟨c.data.mem, c.data.regs, acc, [], 0, b, (hmk c acc hpre).1, (hmk c acc hpre).2⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [exec, show rC ≠ rT by decide, lenR_ne h13 (by decide : rT.val < 13)])).len_eq
    (l' := 12) (by simp)
  exact ⟨_, h12.mono (fun _ h => h) (fun c _ ⟨acc0, hpre0⟩ ⟨_, hq2⟩ =>
    ⟨fun acc hpre => wrPost_of_inv (hq2 c.data.mem c.data.regs acc [] 0 b (hmk c acc hpre).1 (hmk c acc hpre).2).1,
     by simpa [exec] using wr4 h13 (hq2 c.data.mem c.data.regs acc0 [] 0 b (hmk c acc0 hpre0).1 (hmk c acc0 hpre0).2).2 rN⟩)
    (fun _ _ _ => le_rfl) (by simp)⟩

/-- `wrConst lenR b` under `DetBT`. -/
theorem wrConst_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 12 (fun c => ∃ acc, WrPre w lenR acc 1 c) g
      (fun c c' => ∀ acc, WrPre w lenR acc 1 c → WrPost w lenR acc [b] c c') 16
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g, hg⟩ := wrConst_detBT_keepN (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  exact ⟨g, hg.mono (fun _ h => h) (fun _ _ _ hq => hq.1) (fun _ _ _ => le_rfl) le_rfl⟩

/-- `wrConstSeq lenR bs` under `DetBT`. -/
theorem wrConstSeq_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    ∀ (bs acc : List Bool) (o : Nat), BlockAt p o (wrConstSeq lenR bs o) →
      ∃ g, DetBT (spec := spec) w M p o (12 * bs.length) (WrPre w lenR acc bs.length) g
        (WrPost w lenR acc bs) (16 * bs.length)
        (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length))
  | [], acc, o, _ => by
      have h0 := dbt_st [] o (fun _ hi => by simp at hi) (WrPre w lenR acc 0)
        (fun c => c.data.regs rC + wordsFor w (acc.length + 0)) (fun _ _ => trivial) (fun _ _ _ => trivial)
      exact ⟨_, (h0.mono (fun _ h => h) (fun c _ hc _ => wrPost_nil c hc) (fun _ _ _ => le_rfl) (by simp)).len_eq (by simp)⟩
  | b :: bs, acc, o, hc => by
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConst_length lenR b o)
      obtain ⟨_, h1⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb1
      have h1' := h1.mono (Pre' := WrPre w lenR acc (b :: bs).length) (Q' := WrPost w lenR acc [b])
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (b :: bs).length))
        (fun _ hc' => ⟨acc, wrPre_mono hc' (by simp)⟩) (fun _ _ hc' hq => hq acc (wrPre_mono hc' (by simp)))
        (fun _ _ hc' => by rw [hc'.len]; exact Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
      obtain ⟨_, h2⟩ := wrConstSeq_detBT lenR h13 bs (acc ++ [b]) (o + 12) hb2
      have h12 := detBT_seq h1' h2
        (fun _ _ hc' hq1 => wrPre_after_post h13
          (wrPre_mono hc' (by simp; omega) : WrPre w lenR acc ([b].length + bs.length) _) hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      exact ⟨_, (h12.mono (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => by simpa using wrPost_trans h13 hc'.wpos hq1 hq2)
        (fun _ _ _ => le_rfl) (by simp [List.length_cons]; omega)).len_eq (by simp [List.length_cons]; omega)⟩

private theorem wrLow_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (q : Nat)
    (hb : BlockAt p q (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1))) :
    ∃ g, DetBT (spec := spec) w M p q
      (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1)).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨hb1, hb2⟩ := blockAt_app (b₁ := [RAMInstr.bin .and rT rN rONE]) hb rfl
  rw [List.length_singleton] at hb2
  have h1 := dbt_nm [RAMInstr.bin .and rT rN rONE] q hb1 rfl
    (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c)
    (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1))
    (fun _ ⟨_, _, _, _, _, hW⟩ => by
      simp only [SafeAll, Safe, RAMBinOp.eval, hW.pre.one, and_true]
      exact fits_mono (fits_one hW.pre.wpos) Nat.and_le_right)
  obtain ⟨_, h2⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 1) hb2
  have hbit : ∀ (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1),
      (execs [RAMInstr.bin .and rT rN rONE] c).data.regs rT = if decide (c.data.regs rN % 2 = 1) then 1 else 0 :=
    fun c h1 => by rcases Nat.mod_two_eq_zero_or_one (c.data.regs rN) with h | h <;> simp [exec, RAMBinOp.eval, h1, h]
  have h12 := detBT_seq h1 h2
    (fun c _ ⟨m0, r0, acc, new, k, hW⟩ _ =>
      ⟨m0, r0, acc, new, k, decide (c.data.regs rN % 2 = 1),
        hW.set h13 rT (Or.inr (Or.inl rfl)) _ rfl, hbit c hW.pre.one⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [exec, show rC ≠ rT by decide, lenR_ne h13 (by decide : rT.val < 13)])
  refine ⟨_, (h12.mono (fun _ h => h) (fun c _ _ ⟨_, hq2⟩ m0 r0 acc new k hW => ?_)
    (fun _ _ _ => le_rfl) le_rfl).len_eq (by simp; omega)⟩
  have hset := hq2 m0 r0 acc new k _ (hW.set h13 rT (Or.inr (Or.inl rfl)) _ rfl) (hbit c hW.pre.one)
  exact ⟨hset.1, fun i i1 i2 i3 i4 => by rw [hset.2 i i1 i2 i3 i4]; simp [exec, i3]⟩

/-- **`wrFix lenR k` under `DetBT`**: writes `fixBits k n` and touches `< rC + wordsFor w (acc.length + k)`. -/
theorem wrFix_detBT (lenR : Fin numRegs) (k n : Nat) (acc : List Bool) (o : Nat)
    (h13 : 13 ≤ lenR.val) (hkw : k ≤ w) (hn : n < 2 ^ k) (hb : BlockAt p o (wrFix lenR k o)) :
    ∃ g, DetBT (spec := spec) w M p o 17
      (fun c => WrPre w lenR acc k c ∧ c.data.regs rN = n) g
      (WrPost w lenR acc (fixBits k n)) (24 * k + 8)
      (fun c => c.data.regs rC + wordsFor w (acc.length + k)) := by
  have hb' : BlockAt p o ([RAMInstr.const rI k] ++ loopC (.eq rI rZ) (o + 1) (fixBody lenR)) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hN0⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + k)
  have hA := dbt_nm [RAMInstr.const rI k] o hb'.left rfl (fun c => c = c0) (fun _ => B₀)
    (fun _ hc => hc ▸ by simp [SafeAll, Safe, fits_of_le_w hkw])
  obtain ⟨_, hWL⟩ := wrLow_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1 + 1) hbody.left
  have hTail := dbt_nm [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] _ hbody.right rfl
    (SafeAll w [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE]) (fun _ => B₀) (fun _ h => h)
  obtain ⟨gB0, hB0⟩ := fixBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
    c0.data.mem c0.data.regs acc k n (o + 1 + 1) hbody
  have hB : ∀ j, DetBT (spec := spec) w M p (o + 1 + 1) (fixBody lenR (o + 1 + 1)).length
      (FixInv w lenR c0.data.mem c0.data.regs acc k n (j + 1)) gB0
      (fun _ c' => FixInv w lenR c0.data.mem c0.data.regs acc k n j c') 14 (fun _ => B₀) := by
    intro j
    have hWL' := hWL.monoPreB (Pre' := FixInv w lenR c0.data.mem c0.data.regs acc k n (j + 1))
      (B' := fun _ => B₀) (fun _ ⟨pre, _, _, _, _, _, hW⟩ => ⟨c0.data.mem, c0.data.regs, acc, pre, j, hW⟩)
      (fun _ _ ⟨pre, hf, _, _, _, _, hW⟩ => by
        have := congrArg List.length hf; simp [fixBits_length] at this
        rw [wrInv_rC h13 hW, hW.pre.len, List.length_append]
        exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    have h12 := (detBT_seqC hWL' hTail (fun _ _ ⟨pre, _, hlt, hI, hjk, hkw', hW⟩ hq => by
      have hq' := hq c0.data.mem c0.data.regs acc pre j hW
      have hp1 : 2 ^ (j + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
      have hjw : j < 2 ^ w := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega : j ≤ w))
      simp only [SafeAll, Safe, exec, RAMBinOp.eval, Fits, set_regs, Function.update_apply,
        show (rI = rN) = False by decide, show (rONE = rN) = False by decide, ite_false,
        wr4 h13 hq'.2 rN, wr4 h13 hq'.2 rI, hq'.1.pre.one, hI, and_true, Nat.shiftRight_one]
      exact ⟨lt_of_le_of_lt (Nat.div_le_self _ 2) (by omega), by omega⟩)).len_eq
      (l' := (fixBody lenR (o + 1 + 1)).length) (by simp [fixBody, putBit_length])
    exact detB_with_bt (hB0 j) h12 (fun _ h => h) (fun _ h => h) (fun _ _ => le_rfl)
  obtain ⟨_, hL⟩ := dbt_lp (.eq rI rZ) (FixInv w lenR c0.data.mem c0.data.regs acc k n) hbr hj
    (fun _ _ _ ⟨pre, h1, h2, h3, h4, h5, h6⟩ => ⟨pre, h1, h2, h3, h4, h5, h6.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, _, _, hI, _, _, hW⟩ => by simp [condHolds, hI, hW.pre.zero])
    (fun _ _ _ ⟨_, _, _, hI, _, _, hW⟩ => by simp [condHolds, hI, hW.pre.zero]) hB k
  have hAL := (detBT_seqC hA hL (fun _ _ hc _ => by
    subst hc; exact ⟨[], by simp [exec, hN0], by simp [exec, hN0, hn], by simp [exec], le_rfl, hkw,
      (wrInv_init hpre).set h13 rI (Or.inr (Or.inr (Or.inl rfl))) _ rfl⟩)).len_eq (l' := 17)
      (by simp [fixBody, putBit_length])
  exact ⟨_, hAL.mono (fun _ h => h) (fun _ _ hc ⟨_, ⟨pre, hf, _, _, _, _, hW⟩⟩ => by
    subst hc; exact wrPost_of_inv (hW.new_eq (by simpa [fixBits] using hf.symm))) (fun _ _ hc => hc ▸ le_rfl) (by simp; omega)⟩

/-- **`wrNat lenR` under `DetBT`**: writes `BitCodec.encode n` and touches `< rC + wordsFor w (acc.length + |encode n|)`. -/
theorem wrNat_detBT (lenR : Fin numRegs) (n : Nat) (acc : List Bool) (o : Nat)
    (h13 : 13 ≤ lenR.val) (hn : Fits w n) (hb : BlockAt p o (wrNat lenR o)) :
    ∃ g, DetBT (spec := spec) w M p o 51
      (fun c => WrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) g
      (WrPost w lenR acc (BitCodec.encode n)) (32 * (BitCodec.encode n).length + 40)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)) := by
  have hbl : (natBody lenR (o + 1)).length = 25 := by simp [natBody, wrConst_length, putBit_length]
  have hnb_eq : (fun o' => wrConst lenR true o' ++ RAMInstr.bin .and rT rN rONE ::
      putBit rC lenR false (o' + 13) ++ [RAMInstr.bin .shiftRight rN rN rONE]) = natBody lenR := by
    funext o'; simp [natBody, List.append_assoc]
  have hb' : BlockAt p o (loopC (.eq rN rZ) o (natBody lenR) ++
      (wrConst lenR false (o + 27) ++ wrConst lenR false (o + 39))) := by
    dsimp only [wrNat] at hb; rw [hnb_eq] at hb; simpa [wrConst_length, putBit_length, hbl, Nat.add_assoc] using hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.left
  have hf1 : BlockAt p (o + 27) (wrConst lenR false (o + 27)) := by have := hb'.right.left; simpa [loopC, hbl] using this
  have hf2 : BlockAt p (o + 39) (wrConst lenR false (o + 39)) := by have := hb'.right.right; simpa [loopC, hbl, wrConst_length] using this
  refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hN0⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)
  obtain ⟨_, hC1⟩ := wrConst_detBT_keepN (spec := spec) (w := w) (M := M) (p := p) lenR h13 true (o + 1) hbody.left.left
  obtain ⟨_, hWL⟩ := wrLow_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1 + 12)
    (by simpa [wrConst_length] using hbody.left.right)
  have hSh := dbt_nm [RAMInstr.bin .shiftRight rN rN rONE] (o + 1 + 24)
    (by simpa [wrConst_length, putBit_length] using hbody.right) rfl
    (SafeAll w [RAMInstr.bin .shiftRight rN rN rONE]) (fun _ => B₀) (fun _ h => h)
  obtain ⟨gB0, hB0⟩ := natBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
    c0.data.mem c0.data.regs acc n (o + 1) hbody
  have hB : ∀ j, DetBT (spec := spec) w M p (o + 1) (natBody lenR (o + 1)).length
      (NatInv w lenR c0.data.mem c0.data.regs acc n (j + 1)) gB0
      (fun _ c' => NatInv w lenR c0.data.mem c0.data.regs acc n j c') 25 (fun _ => B₀) := by
    intro j
    have hpl : ∀ {pre : List Bool} {m : Nat}, natToBits n = pre ++ natToBits m → (natToBits m).length = j + 1 →
        (pre.flatMap fun b => [true, b]).length + 2 * (j + 1) + 2 = (BitCodec.encode n).length := by
      intro pre m hnb hlj; rw [encodeNat_length, hnb, List.length_append, hlj, flat2_len]; omega
    have hC1' := hC1.mono (Pre' := NatInv w lenR c0.data.mem c0.data.regs acc n (j + 1))
      (Q' := fun c c' => ∀ m0 r0 acc' new k, WrInv w lenR m0 r0 acc' new (k + 2) c →
        WrInv w lenR m0 r0 acc' (new ++ [true]) (k + 1) c' ∧ c'.data.regs rN = c.data.regs rN)
      (B' := fun _ => B₀)
      (fun _ ⟨pre, _, _, _, _, hW⟩ => ⟨acc ++ (pre.flatMap fun b => [true, b]), wrPre_mono hW.pre (by omega)⟩)
      (fun _ _ _ ⟨hq, hN⟩ _ _ _ _ _ hW => ⟨wrInv_step h13 hW (hq _ (wrPre_mono hW.pre (by omega))), hN⟩)
      (fun _ _ ⟨_, hnb, hlj, _, _, hW⟩ => by
        have := hpl hnb hlj; rw [wrInv_rC h13 hW, hW.pre.len, List.length_append]
        exact Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
    have h12 := detBT_seq hC1' (hWL.len_eq (l' := 12) (by simp [putBit_length]))
      (fun _ _ ⟨pre, _, _, _, _, hW⟩ hq => ⟨c0.data.mem, c0.data.regs, acc, _, 2 * j + 2, (hq _ _ _ _ _ (hW.mono (by omega))).1⟩)
      (fun _ _ _ => le_rfl)
      (fun _ _ ⟨pre, hnb, hlj, _, _, hW⟩ hq => by
        have h1 := (hq c0.data.mem c0.data.regs acc (pre.flatMap fun b => [true, b]) (2 * j + 2) (hW.mono (by omega))).1
        have := hpl hnb hlj; rw [wrInv_rC h13 h1, h1.pre.len, List.length_append, List.length_append, List.length_singleton]
        exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    have h123 := (detBT_seqC h12 hSh (fun _ _ ⟨pre, _, _, hle, hfn, hW⟩ ⟨hq1, hq2⟩ => by
      have h1 := hq1 c0.data.mem c0.data.regs acc (pre.flatMap fun b => [true, b]) (2 * j + 2) (hW.mono (by omega))
      have h2 := hq2 c0.data.mem c0.data.regs acc _ (2 * j + 2) h1.1
      simp only [SafeAll, Safe, RAMBinOp.eval, h2.1.pre.one, (wr4 h13 h2.2 rN).trans h1.2, Nat.shiftRight_one, and_true]
      exact fits_mono hfn (le_trans (Nat.div_le_self _ 2) hle))).len_eq
      (l' := (natBody lenR (o + 1)).length) (by rw [hbl]; rfl)
    exact detB_with_bt (hB0 j) h123 (fun _ h => h) (fun _ h => h) (fun _ _ => le_rfl)
  obtain ⟨_, hL⟩ := dbt_lp (.eq rN rZ) (NatInv w lenR c0.data.mem c0.data.regs acc n) hbr hj
    (fun _ _ _ ⟨pre, h1, h2, h3, h4, h5⟩ => ⟨pre, h1, h2, h3, h4, h5.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, _, hlj, _, _, hW⟩ => by
      have hz := Native.BitsWr.natToBits_eq_nil.1 (List.eq_nil_of_length_eq_zero hlj)
      simp [condHolds, hz, hW.pre.zero])
    (fun _ c _ ⟨_, _, hlj, _, _, hW⟩ => by
      have hne : c.data.regs rN ≠ 0 := fun h => by rw [h] at hlj; simp [natToBits] at hlj
      simp [condHolds, hne, hW.pre.zero]) hB (natToBits n).length
  obtain ⟨_, hF1⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 27) hf1
  obtain ⟨_, hF2⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 39) hf2
  have hF1' := hF1.mono (Pre' := NatInv w lenR c0.data.mem c0.data.regs acc n 0)
    (Q' := fun _ => WrInv w lenR c0.data.mem c0.data.regs acc (((natToBits n).flatMap fun b => [true, b]) ++ [false]) 1)
    (B' := fun _ => B₀)
    (fun _ ⟨pre, _, _, _, _, hW⟩ => ⟨acc ++ (pre.flatMap fun b => [true, b]), wrPre_mono hW.pre (by omega)⟩)
    (fun _ _ ⟨pre, hnb, hlj, _, _, hW⟩ hq => by
      have he : pre = natToBits n := by rw [List.eq_nil_of_length_eq_zero hlj, List.append_nil] at hnb; exact hnb.symm
      subst he; exact wrInv_step h13 hW (hq _ (wrPre_mono hW.pre (by omega))))
    (fun _ _ ⟨pre, hnb, hlj, _, _, hW⟩ => by
      have he : pre = natToBits n := by rw [List.eq_nil_of_length_eq_zero hlj, List.append_nil] at hnb; exact hnb.symm
      subst he; rw [wrInv_rC h13 hW, hW.pre.len, List.length_append]
      exact Nat.add_le_add_left (wordsFor_mono (by rw [encodeNat_length, flat2_len]; omega)) _) le_rfl
  have hF2' := hF2.mono
    (Pre' := WrInv w lenR c0.data.mem c0.data.regs acc (((natToBits n).flatMap fun b => [true, b]) ++ [false]) 1)
    (Q' := fun _ => WrPost w lenR acc (BitCodec.encode n) c0) (B' := fun _ => B₀)
    (fun _ hW => ⟨_, hW.pre⟩)
    (fun _ _ hW hq => wrPost_of_inv (c := c0) (new := ((natToBits n).flatMap fun b => [true, b]) ++ [false, false])
      (by simpa [List.append_assoc] using wrInv_step h13 hW (hq _ hW.pre)))
    (fun _ _ hW => by
      rw [wrInv_rC h13 hW, hW.pre.len, List.length_append, List.length_append, List.length_singleton]
      exact Nat.add_le_add_left (wordsFor_mono (by rw [encodeNat_length, flat2_len]; omega)) _) le_rfl
  have hAll := (detBT_seqC (detBT_seqC (hL.len_eq (by rw [hbl])) hF1' (fun _ _ _ h => h)) hF2'
    (fun _ _ _ h => h.2)).len_eq (l' := 51) (by decide)
  exact ⟨_, hAll.mono (Pre' := fun c => c = c0) (Q' := WrPost w lenR acc (BitCodec.encode n))
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length))
    (fun _ hc => by subst hc; exact ⟨[], by simp [hN0], by simp [hN0], by omega, hn,
      by rw [encodeNat_length] at hpre; simpa using wrInv_init hpre⟩)
    (fun _ _ hc ⟨_, hq⟩ => hc ▸ hq) (fun _ _ hc => hc ▸ le_rfl) (by rw [encodeNat_length]; omega)⟩

/-- **`wrBlob lenR` under `DetBT`**: writes blob payload `bs` and touches `< rC + wordsFor w (acc.length + bs.length)`. -/
theorem wrBlob_detBT (lenR : Fin numRegs) (hb_base hp x : Nat) (bs acc : List Bool) (o : Nat)
    (h13 : 13 ≤ lenR.val) (hb : BlockAt p o (wrBlob lenR o)) :
    ∃ g, DetBT (spec := spec) w M p o 27
      (fun c => WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb_base hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) g
      (WrPost w lenR acc bs) (24 * bs.length + 16)
      (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) := by
  have hbb_eq : (fun o' => rdBit rN rSB ++ putBit rC lenR false (o' + 8) ++ blobLen) = blobBody lenR := by
    funext o'; simp [blobBody, blobLen, List.append_assoc]
  have hb' : BlockAt p o ([RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE,
      .load rD rD] ++ loopC (.eq rSB rD) (o + 4) (blobBody lenR)) := by
    dsimp only [wrBlob] at hb; rw [hbb_eq] at hb; simpa [blobLen, List.append_assoc] using hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  have hbl : (blobBody lenR (o + 4 + 1)).length = 21 := by simp [blobBody, putBit_length, blobLen]
  refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hN0, hBl, hpC, hF⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + bs.length)
  have hxlt : x < B₀ := by have := hBl.2.2.1; omega
  have hA := dbt_st [RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE, .load rD rD] o hb'.left
    (fun c => c = c0) (fun _ => B₀)
    (fun _ hc => hc ▸ by
      have h0 : Fits w 0 := Nat.two_pow_pos w
      have hx1 : Fits w (x + 1) := fits_mono hF (by omega)
      have hx0 : Fits w x := fits_mono hF (by omega)
      simp +decide [SafeAll, Safe, exec, RAMBinOp.eval, hN0, hpre.one, h0, hx1, hx0])
    (fun _ _ hc => hc ▸ by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hN0, hpre.one, hxlt])
  obtain ⟨_, hWB⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 5 + 8)
    (by simpa [blobBody] using hbody.left.right)
  have hR := dbt_st (rdBit rN rSB) (o + 5) hbody.left.left
    (fun c => SafeAll w (rdBit rN rSB) c ∧ c.data.regs rWR = w ∧ c.data.regs rN + c.data.regs rSB / w < B₀)
    (fun _ => B₀) (fun _ h => h.1) (fun _ _ h => rdBit_touched_rN h.2.1 h.2.2)
  have hBL := dbt_st blobLen (o + 5 + 19) (by simpa [blobBody, putBit_length] using hbody.right)
    (fun c => SafeAll w blobLen c ∧ c.data.regs rONE = 1 ∧ c.data.regs rN - 1 < B₀) (fun _ => B₀)
    (fun _ h => h.1) (fun _ _ h => by simp only [blobLen, InstrsTouchedBelow, InstrTouchedBelow, exec,
      set_regs, RAMBinOp.eval, Function.update_apply, ite_true, h.2.1, h.2.2, true_and])
  obtain ⟨gB0, hB0⟩ := blobBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
    c0.data.mem c0.data.regs acc bs hb_base hp x (o + 5) hbody
  have hB : ∀ j, DetBT (spec := spec) w M p (o + 5) (blobBody lenR (o + 5)).length
      (BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x (j + 1)) gB0
      (fun _ c' => BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x j c') 21 (fun _ => B₀) := by
    intro j
    have hR' := hR.mono (Pre' := BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x (j + 1))
      (Q' := fun c c' => c' = execs (rdBit rN rSB) c ∧ BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x (j + 1) c)
      (B' := fun _ => B₀)
      (fun _ h => by
        have hsafe := (blob_rd h13 h).1; obtain ⟨hle, hSB, hN, _, hBl', _, _, hW⟩ := h
        have := wordsFor_lt hW.pre.wpos (by omega : bs.length - (j + 1) < bs.length); have := hBl'.2.2.1
        exact ⟨hsafe, hW.pre.wr, by rw [hN, hSB]; omega⟩) (fun _ _ hc _ => ⟨rfl, hc⟩) (fun _ _ _ => le_rfl) le_rfl
    have h12 := detBT_seq hR' (hWB.len_eq (l' := 11) (by simp [putBit_length]))
      (fun _ _ h _ => let ⟨_, hW', hT', _, _⟩ := blob_rd h13 h; ⟨c0.data.mem, c0.data.regs, acc, _, j, _, hW', hT'⟩)
      (fun _ _ _ => le_rfl)
      (fun _ _ h _ => by
        have hle := h.1; obtain ⟨_, hW', _, _, _⟩ := blob_rd h13 h
        rw [wrInv_rC h13 hW', hW'.pre.len, List.length_append, List.length_take]
        exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    have h123 := (detBT_seqC h12 hBL (fun _ _ h ⟨_, hq2⟩ => by
      obtain ⟨_, hW', hT', _, hN'⟩ := blob_rd h13 h
      have hq := hq2 c0.data.mem c0.data.regs acc _ j _ hW' hT'
      have hN2 : _ = x + 1 := (wr4 h13 hq.2 rN).trans hN'
      exact ⟨by simp only [blobLen, SafeAll, Safe, RAMBinOp.eval, hq.1.pre.one, hN2, Nat.add_sub_cancel, and_true]
                exact fits_mono h.2.2.2.2.2.2.1 (by omega), hq.1.pre.one, by rw [hN2]; omega⟩)).len_eq
      (l' := (blobBody lenR (o + 5)).length) (by simp [blobBody, putBit_length, blobLen])
    exact detB_with_bt (hB0 j) h123 (fun _ h => h) (fun _ h => h) (fun _ _ => le_rfl)
  obtain ⟨_, hL⟩ := dbt_lp (.eq rSB rD) (BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x) hbr hj
    (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, hSB, _, hD, _, _, _, _⟩ => by simp [condHolds, hSB, hD])
    (fun j _ _ ⟨hle, hSB, _, hD, _, _, _, _⟩ => by simp [condHolds, hSB, hD, show bs.length - (j + 1) ≠ bs.length by omega])
    hB bs.length
  have hAL := (detBT_seqC hA (hL.len_eq (l' := 23) (by simpa [List.length_cons] using hbl))
    (fun _ _ hc _ => by
      subst hc
      exact ⟨le_rfl, by simp [exec], by simp [exec, RAMBinOp.eval, hN0, hpre.one],
        by simp [exec, RAMBinOp.eval, hN0, hpre.one, hBl.1], hBl, hpC, hF,
        ((wrInv_init hpre).new_eq (by simp)).congr h13 (by simp [exec]) (fun i _ _ _ h4 h5 h6 => by simp [exec, h4, h5, h6])⟩)).len_eq
    (l' := 27) (by decide)
  exact ⟨_, hAL.mono (fun _ h => h) (fun _ _ hc ⟨_, ⟨_, _, _, _, _, _, _, hW⟩⟩ => by
    subst hc; exact wrPost_of_inv (hW.new_eq (by simp))) (fun _ _ hc => hc ▸ le_rfl) (by simp; omega)⟩

/-! ### 2.2 Reader leaves (`rdFix`, `rdNat`, `rdBase`) -/

/-- **`rdFix k` under `DetBT`**: reads `fixBits k n` and touches `< rC + (rSB + k) / w + 1`. -/
theorem rdFix_detBT (k n o : Nat) (hk : k ≤ w) (hn : n < 2 ^ k) (hb : BlockAt p o (rdFix k o)) :
    ∃ g, DetBT (spec := spec) w M p o 16 (RdPre w (fixBits k n)) g (RdPost (fixBits k n) n)
      (16 * k + 8) (fun c => c.data.regs rC + (c.data.regs rSB + k) / w + 1) := by
  have hb' : BlockAt p o ([RAMInstr.const rN 0, .const rI 0, .const rD k] ++
      loopC (.eq rI rD) (o + 3) (fun _ =>
        rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE])) := hb
  obtain ⟨hbr, hj, hbody⟩ := Native.BitsRdAux.loopC_parts hb'.right
  obtain ⟨g0, h0⟩ := rdFix_det (spec := spec) (w := w) (M := M) (p := p) k n o hk hn hb
  have h0' : DetB (spec := spec) w M p o 16 (RdPre w (fixBits k n)) g0 (RdPost (fixBits k n) n) (16 * k + 8) :=
    rdFix_length k o ▸ h0
  refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
  set B₀ := c0.data.regs rC + (c0.data.regs rSB + k) / w + 1
  have hA := dbt_nm [RAMInstr.const rN 0, .const rI 0, .const rD k] o hb'.left rfl (fun c => c = c0) (fun _ => B₀)
    (fun _ hc => hc ▸ by simp [SafeAll, Safe, Fits]; exact fits_of_le_w hk)
  have hB : ∀ j, DetBT (spec := spec) w M p (o + 4) 11 (Native.BitsRdAux.FixInv k n c0.data (j + 1))
      (execs (rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE]))
      (fun _ => Native.BitsRdAux.FixInv k n c0.data j) 11 (fun _ => B₀) := by
    intro j
    have hbit : ∀ {c : RAMCfg numRegs}, c.data.mem = c0.data.mem → c.data.regs rC = c0.data.regs rC →
        c.data.regs rSB = c0.data.regs rSB + (k - (j + 1)) → j + 1 ≤ k →
        (c.data.mem (c.data.regs rC + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) = n.testBit (k - (j + 1)) := by
      intro c hM hC hSB hj'; rw [hM, hC, hSB]
      simpa [fixBits] using hpre.bits (k - (j + 1)) (by rw [fixBits_length]; omega)
    have hBT := dbt_st (rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE])
      (o + 4) hbody (Native.BitsRdAux.FixInv k n c0.data (j + 1)) (fun _ => B₀)
      (fun c ⟨hj', hI, _, hN, hSB, hM, hR⟩ => by
        have h1 := (rd6 hR rONE).trans hpre.one; have hw' := (rd6 hR rWR).trans hpre.wr; have hC := rd6 hR rC
        rw [safeAll_append]
        refine ⟨rdBit_safe c hpre.wpos h1 hw' (by have := hpre.fit; rw [fixBits_length] at this; unfold Fits at this ⊢; rw [hC, hSB]; omega), ?_⟩
        obtain ⟨_, hT1, _, hR1⟩ := rdBit_data c h1 hw'
        have hp2 : 2 ^ (k - (j + 1) + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
        have hsh : Fits w ((if n.testBit (k - (j + 1)) then 1 else 0) <<< (k - (j + 1))) := by
          cases n.testBit (k - (j + 1))
          · simp [Fits]
          · simp only [ite_true, Nat.shiftLeft_eq, Nat.one_mul, Fits]
            exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) hp2
        have hadd : Fits w (n % 2 ^ (k - (j + 1)) + ((if n.testBit (k - (j + 1)) then 1 else 0) <<< (k - (j + 1)))) := by
          have hm := Nat.mod_lt n (Nat.two_pow_pos (k - (j + 1)))
          cases n.testBit (k - (j + 1)) <;> (simp only [ite_true, Nat.shiftLeft_eq, Nat.one_mul, Fits]; rw [Nat.pow_succ] at hp2; try simp; omega)
        simp only [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, Function.update_apply,
          show (rI = rT) = False by decide, show (rI = rN) = False by decide, show (rONE = rT) = False by decide,
          show (rONE = rN) = False by decide, show (rN = rT) = False by decide, ite_true, ite_false,
          hT1, hbit hM hC hSB hj', (rdb3 hR1 rI).trans hI, (rdb3 hR1 rN).trans hN, (rdb3 hR1 rONE).trans h1,
          hsh, hadd, fits_of_le_w (by omega : k - (j + 1) + 1 ≤ w), and_self])
      (fun _ _ ⟨hj', _, _, _, hSB, _, hR⟩ => by
        rw [instrsTouchedBelow_append]
        have := Nat.div_le_div_right (c := w) (by omega : c0.data.regs rSB + (k - (j + 1)) ≤ c0.data.regs rSB + k)
        exact ⟨rdBit_touched_rC ((rd6 hR rWR).trans hpre.wr) (by rw [rd6 hR rC, hSB]; omega), ⟨trivial, trivial, trivial, trivial⟩⟩)
    exact (hBT.mono (fun _ h => h) (fun c _ ⟨hj', hI, hD, hN, hSB, hM, hR⟩ _ => by
      have h1 := (rd6 hR rONE).trans hpre.one; have hw' := (rd6 hR rWR).trans hpre.wr; have hC := rd6 hR rC
      obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data c h1 hw'
      have hk1 : k - j = k - (j + 1) + 1 := by omega
      refine ⟨by omega, by simp [execs_append, exec, RAMBinOp.eval, rdb3 hR1 rI, rdb3 hR1 rONE, hI, h1, hk1],
        by simp [execs_append, exec, rdb3 hR1 rD, hD], ?_, by simp [execs_append, exec, hSB1, hSB, hk1]; omega,
        by simp [execs_append, exec, hM1, hM], fun i i1 i2 i3 i4 i5 i6 => by
          rw [execs_append]; simp only [execs, exec, set_regs, Function.update_apply, i3, i5, i2, ite_false]
          rw [hR1 i i1 i2 i6, hR i i1 i2 i3 i4 i5 i6]⟩
      rw [execs_append]; simp only [execs, exec, set_regs, RAMBinOp.eval, Function.update_apply,
        show (rI = rT) = False by decide, show (rN = rT) = False by decide, ite_true, ite_false,
        hT1, hbit hM hC hSB hj', rdb3 hR1 rI, rdb3 hR1 rN, hI, hN, Nat.shiftLeft_eq]
      rw [hk1, Native.BitsRdAux.mod_two_pow_succ']; cases n.testBit (k - (j + 1)) <;> simp)
      (fun _ _ _ => le_rfl) le_rfl).len_eq rfl
  obtain ⟨_, hL⟩ := dbt_lp (.eq rI rD) (Native.BitsRdAux.FixInv k n c0.data) hbr hj (fun _ _ _ h => h)
    (fun _ _ ⟨_, hI, hD, _, _, _, _⟩ => by simp [condHolds, hI, hD])
    (fun j _ _ ⟨hj', hI, hD, _, _, _, _⟩ => by simp [condHolds, hI, hD, show k - (j + 1) ≠ k by omega]) hB k
  have hAL := (detBT_seqC hA hL (fun _ _ hc _ => hc ▸ ⟨le_rfl, by simp [exec], by simp [exec],
    by simp [exec, Nat.mod_one], by simp [exec], by simp [exec], fun i _ _ i3 i4 i5 _ => by simp [exec, i3, i4, i5]⟩)).len_eq
    (l' := 16) (by simp)
  exact ⟨g0, detB_with_bt h0' hAL (fun _ hc => hc ▸ hpre) (fun _ h => h) (fun _ hc => hc ▸ le_rfl)⟩

private theorem allNoMem_natIte (q : Nat) :
    allNoMem (iteC (.lt rI rWR) q (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT])) = true := rfl

/-- **`rdNat` under `DetBT`**: reads `BitCodec.encode n` and touches `< rC + (rSB + |encode n|) / w + 1`. -/
theorem rdNat_detBT (n o : Nat) (hb : BlockAt p o (rdNat o)) :
    ∃ g, DetBT (spec := spec) w M p o 48 (RdPre w (BitCodec.encode n)) g
      (RdPost (BitCodec.encode n) (min n (2 ^ w - 1))) (rdNatT n)
      (fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1) := by
  have henc : (BitCodec.encode n : List Bool) = encR (natToBits n) := rfl
  have hencL : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by rw [henc, encR_length]
  have hb' : BlockAt p o ((maxCode ++ [RAMInstr.const rN 0, .const rI 0] ++ rdBit rC rSB) ++
      (loopC (.eq rT rZ) (o + 14) rdNatBody ++ rdBit rC rSB)) := by simpa [rdNat, maxCode, rdBit] using hb
  have hpreLen : (maxCode ++ [RAMInstr.const rN 0, .const rI 0] ++ rdBit rC rSB).length = 14 := rfl
  obtain ⟨hbr, hj, hbody⟩ := Native.BitsRdAux.loopC_parts hb'.right.left
  rw [hpreLen] at hbr hj hbody
  have hF : BlockAt p (o + 40) (rdBit rC rSB) := by
    have := hb'.right.right; simpa [loopC, rdNatBody_length, maxCode, rdBit] using this
  obtain ⟨g0, h0⟩ := rdNat_det (spec := spec) (w := w) (M := M) (p := p) n o hb
  have h0' : DetB (spec := spec) w M p o 48 (RdPre w (BitCodec.encode n)) g0
      (RdPost (BitCodec.encode n) (min n (2 ^ w - 1))) (rdNatT n) := rdNat_length o ▸ h0
  refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
  set B₀ := c0.data.regs rC + (c0.data.regs rSB + (BitCodec.encode n).length) / w + 1
  have hbits : BitsAt w c0.data.mem (c0.data.regs rC) (c0.data.regs rSB) (encR (natToBits n)) := henc ▸ hpre.bits
  have hfit : c0.data.regs rC + c0.data.regs rSB + (2 * (natToBits n).length + 2) < 2 ^ w := by
    have := hpre.fit; rw [hencL] at this; exact this
  obtain ⟨hPsafe, hM0, hD0, hN0, hI0, hR0⟩ := pre_data c0 hpre.wpos hpre.one hpre.wr
  have h1' := (pre3 hR0 rONE).trans hpre.one; have hw' := (pre3 hR0 rWR).trans hpre.wr
  obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data _ h1' hw'
  have hA := dbt_st (maxCode ++ [RAMInstr.const rN 0, .const rI 0] ++ rdBit rC rSB) o hb'.left
    (fun c => c = c0) (fun _ => B₀)
    (fun _ hc => hc ▸ by
      rw [safeAll_append]
      exact ⟨hPsafe, rdBit_safe _ hpre.wpos h1' hw' (by rw [pre3 hR0 rC, pre3 hR0 rSB]; unfold Fits; omega)⟩)
    (fun _ _ hc => hc ▸ by
      rw [instrsTouchedBelow_append]
      have := Nat.div_le_div_right (c := w) (by omega : c0.data.regs rSB ≤ c0.data.regs rSB + (BitCodec.encode n).length)
      exact ⟨instrsTouchedBelow_of_noMem B₀ _ (by decide) _, rdBit_touched_rC hw' (by rw [pre3 hR0 rC, pre3 hR0 rSB]; omega)⟩)
  let q := o + 15
  have hbBody : BlockAt p q (rdBit rC rSB ++ (iteC (.lt rI rWR) (q + 8)
      (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT]) ++ (.bin .add rI rI rONE :: rdBit rC rSB))) := by
    simpa [q, rdNatBody] using hbody
  obtain ⟨_, hIdet⟩ := natIte_det (spec := spec) (w := w) (M := M) (q + 8) hbBody.right.left
  have hIBT := detBT_noMem_block hbBody.right.left (allNoMem_natIte (q + 8)) hIdet (fun _ => B₀)
  have hB : ∀ k, ∃ gB, DetBT (spec := spec) w M p q 24 (Native.BitsRdAux.NatInv w (natToBits n) c0.data (k + 1)) gB
      (fun _ => Native.BitsRdAux.NatInv w (natToBits n) c0.data k) 24 (fun _ => B₀) := by
    intro k
    obtain ⟨gBk, hBk⟩ := Native.BitsRdAux.natBody_det (spec := spec) (w := w) (M := M) (p := p)
      (natToBits n) c0.data q k (by simpa [q] using hbody) hpre.wpos hbits hfit hpre.one hpre.zero hpre.wr
    have hBk' : DetB (spec := spec) w M p q 24 (Native.BitsRdAux.NatInv w (natToBits n) c0.data (k + 1)) gBk
        (fun _ => Native.BitsRdAux.NatInv w (natToBits n) c0.data k) 24 :=
      (rdNatBody_length q ▸ hBk).mono' (fun _ h => h) (fun _ _ _ hq => hq) (by decide)
    refine detBT_point _ _ _ (fun d0 _ hc0' => ?_)
    have ⟨hj', hI0', hSB0', _, hN0', _, hM0', hR0'⟩ := hc0'
    have h1d := (rd6 hR0' rONE).trans hpre.one; have hwd := (rd6 hR0' rWR).trans hpre.wr
    have hzd := (rd6 hR0' rZ).trans hpre.zero; have hCd := rd6 hR0' rC
    obtain ⟨_, hT1d, hSB1d, hR1d⟩ := rdBit_data d0 h1d hwd
    have hbit : (d0.data.mem (d0.data.regs rC + d0.data.regs rSB / w)).testBit (d0.data.regs rSB % w) =
        (natToBits n)[(natToBits n).length - (k + 1)] := by
      rw [hM0', hCd, hSB0', Nat.add_assoc (c0.data.regs rSB)]; exact bitsAt_get hbits (encR_odd _ _ (by omega))
    have hRd1 := dbt_st (rdBit rC rSB) q hbBody.left (fun c => c = d0) (fun _ => B₀)
      (fun _ hc => hc ▸ rdBit_safe d0 hpre.wpos h1d hwd (by rw [hCd, hSB0']; unfold Fits; omega))
      (fun _ _ hc => hc ▸ rdBit_touched_rC hwd (by
        have : d0.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
          rw [hSB0', hencL]; exact Nat.div_le_div_right (by omega)
        rw [hCd]; omega))
    have hAI := detBT_seqC hRd1 (hIBT.len_eq (l' := 7) (by simp [iteC])) (fun _ _ hc _ => by
      subst hc; refine ⟨by rw [rdb3 hR1d rZ, hzd], by rw [rdb3 hR1d rWR, hwd], fun hlt => ?_⟩
      rw [rdb3 hR1d rI, hI0'] at hlt ⊢; rw [rdb3 hR1d rN, hN0', hT1d, hbit]
      have hval := MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow ((natToBits n).take ((natToBits n).length - (k + 1)))
      rw [List.length_take, Nat.min_eq_left (by omega)] at hval
      have h2 : 2 ^ ((natToBits n).length - (k + 1) + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ] at h2
      have hbp : (if (natToBits n)[(natToBits n).length - (k + 1)] then 1 else 0) *
          2 ^ ((natToBits n).length - (k + 1)) ≤ 2 ^ ((natToBits n).length - (k + 1)) := by split <;> simp
      omega)
    have hTail := dbt_st (.bin .add rI rI rONE :: rdBit rC rSB) (q + 15) (by simpa [iteC] using hbBody.right.right)
      (fun c => c.data.regs rONE = 1 ∧ c.data.regs rWR = w ∧ c.data.regs rC = c0.data.regs rC ∧
        c.data.regs rI = (natToBits n).length - (k + 1) ∧
        c.data.regs rSB = c0.data.regs rSB + 2 * ((natToBits n).length - (k + 1)) + 2) (fun _ => B₀)
      (fun _ ⟨e1, e2, e3, e4, e5⟩ => ⟨by simp [Safe, RAMBinOp.eval, Fits, e1, e4]; omega,
        rdBit_safe _ hpre.wpos (by simp [exec, e1]) (by simp [exec, e2]) (by simp [exec, e3, e5, Fits]; omega)⟩)
      (fun c _ ⟨_, e2, e3, _, e5⟩ => by
        have : c.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
          rw [e5, hencL]; exact Nat.div_le_div_right (by omega)
        refine ⟨trivial, rdBit_touched_rC (w := w) (by simp [exec, e2]) ?_⟩
        simp only [exec, set_regs, Function.update_apply, show (rC = rI) = False by decide,
          show (rSB = rI) = False by decide, ite_false, e3]; omega)
    have hAllB := (detBT_seqC hAI hTail (fun _ _ hc ⟨_, _, hq2, _⟩ => by
      subst hc; exact ⟨by rw [hq2 rONE (by decide) (by decide), rdb3 hR1d rONE, h1d],
        by rw [hq2 rWR (by decide) (by decide), rdb3 hR1d rWR, hwd],
        by rw [hq2 rC (by decide) (by decide), rdb3 hR1d rC, hCd],
        by rw [hq2 rI (by decide) (by decide), rdb3 hR1d rI, hI0'],
        by rw [hq2 rSB (by decide) (by decide), hSB1d, hSB0']⟩)).len_eq (l' := 24) (by decide)
    exact ⟨gBk, detB_with_bt hBk' hAllB (fun _ hc => hc ▸ hc0') (fun _ h => h) (fun _ _ => le_rfl)⟩
  obtain ⟨_, hL⟩ := dbt_lpK (fun _ => 24) (.eq rT rZ) (Native.BitsRdAux.NatInv w (natToBits n) c0.data)
    (fun c => (natToBits n).length - c.data.regs rI) hbr hj (fun _ _ _ h => h)
    (fun _ _ ⟨_, _, _, hT, _, _, _, hR⟩ => by simp [condHolds, hT, rd6 hR rZ, hpre.zero])
    (fun _ _ _ ⟨_, _, _, hT, _, _, _, hR⟩ => by simp [condHolds, hT, rd6 hR rZ, hpre.zero])
    (fun _ _ ⟨hj', hI, _⟩ => by rw [hI]; omega) hB (natToBits n).length
  have hFin := dbt_st (rdBit rC rSB) (o + 40) hF (Native.BitsRdAux.NatInv w (natToBits n) c0.data 0) (fun _ => B₀)
    (fun d ⟨_, _, hSB, _, _, _, _, hR⟩ => rdBit_safe d hpre.wpos ((rd6 hR rONE).trans hpre.one)
      ((rd6 hR rWR).trans hpre.wr) (by rw [rd6 hR rC, hSB]; unfold Fits; omega))
    (fun d _ ⟨_, _, hSB, _, _, _, _, hR⟩ => by
      have : d.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
        rw [hSB, hencL]; exact Nat.div_le_div_right (by omega)
      exact rdBit_touched_rC ((rd6 hR rWR).trans hpre.wr) (by rw [rd6 hR rC]; omega))
  have hAL := (detBT_seqC (hA.len_eq hpreLen) (hL.len_eq (l' := 26) (by simp [rdNatBody_length]))
    (fun _ _ hc _ => by
      subst hc; rw [execs_append]
      refine ⟨le_rfl, by rw [rdb3 hR1 rI, hI0]; simp, by rw [hSB1, pre3 hR0 rSB]; simp, ?_,
        by rw [rdb3 hR1 rN, hN0]; simp [bitsToNat], by rw [rdb3 hR1 rD, hD0], by rw [hM1, hM0],
        fun i a b d e f g => by rw [hR1 i a b g, hR0 i e f d]⟩
      rw [hT1, hM0, pre3 hR0 rC, pre3 hR0 rSB]
      rcases Nat.eq_zero_or_pos (natToBits n).length with hm | hm
      · have := bitsAt_get hbits (encR_end (natToBits n)).1; rw [hm] at this; simp at this; simp [this, hm]
      · have := bitsAt_get hbits (encR_even (natToBits n) 0 hm); simp at this; simp [this, List.ne_nil_of_length_pos hm])).len_eq
    (l' := 40) (by decide)
  have hAll := (detBT_seqC hAL (hFin.len_eq (l' := 8) (by decide)) (fun _ _ _ h => h.2)).len_eq (l' := 48) (by decide)
  exact ⟨g0, detB_with_bt h0' hAll (fun _ hc => hc ▸ hpre) (fun _ h => h) (fun _ hc => hc ▸ le_rfl)⟩

/-! ### 2.3 Base-frame reader (`rdBase fr`) under `DetBT` -/

private theorem step_detBT {T : List Bool} {d : RAMData numRegs} (hE : Env w T d) (f : Bool)
    (n : Nat) (x : Bool) (hx : T[n]? = some x) (o o2 : Nat)
    (ho2 : o2 = o + 8 + (if f then 1 else 0)) (hb : BlockAt p o (rdBit rC rSB ++ (midL f ++ putD o2))) :
    ∃ g, DetBT (spec := spec) w M p o (rdBit rC rSB ++ (midL f ++ putD o2)).length (CpSt w T d n) g
      (fun c c' => CpSt w T d (n + 1) c' ∧ c'.data.regs rN = if f then (if x then 1 else 0) else c.data.regs rN)
      (8 + (if f then 1 else 0) + 12) (fun _ => d.regs regHp + 1 + wordsFor w T.length) := by
  subst ho2
  have hlt : n < T.length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
  have hlen : (rdBit rC rSB ++ midL f).length = 8 + (if f then 1 else 0) := by cases f <;> rfl
  have hb2 : BlockAt p o ((rdBit rC rSB ++ midL f) ++ putD (o + 8 + if f then 1 else 0)) := by rw [List.append_assoc]; exact hb
  have hP0 : BlockAt p (o + 8 + if f then 1 else 0) (putD (o + 8 + if f then 1 else 0)) := by
    have := hb2.right; rwa [hlen, ← Nat.add_assoc] at this
  have hr : PBRegs regHp rI := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨_, hP⟩ := putBit_detBT (spec := spec) (w := w) (M := M) (p := p) regHp rI true hr _ hP0
  have hP' := hP.len_eq (l' := 12) (by simp [putBit_length])
  rw [show o + 8 + (if f then 1 else 0) = o + (rdBit rC rSB ++ midL f).length by rw [hlen]; omega] at hP'
  have h12 := dbt_st (rdBit rC rSB ++ midL f) o hb2.left (CpSt w T d n) (fun _ => d.regs regHp + 1 + wordsFor w T.length)
    (fun _ hc => (rd_mid hE f hx hc).1)
    (fun _ _ hc => by
      obtain ⟨_, _, hwr', hC', _⟩ := cp_regs hE hc; rw [instrsTouchedBelow_append]
      have := Nat.div_le_div_right (c := w) (by omega : d.regs rSB + n ≤ d.regs rSB + T.length)
      exact ⟨rdBit_touched_rC hwr' (by rw [hC', hc.2.2.1]; have := hE.below; omega),
        by cases f <;> simp [midL, InstrsTouchedBelow, InstrTouchedBelow]⟩)
  have hAll := (detBT_seq h12 hP' (fun _ _ hc _ => ⟨T.take n, x, pb_pre hE f hx hc⟩) (fun _ _ _ => le_rfl)
    (fun c _ hc _ => by
      have hp := pb_pre hE f hx hc; obtain ⟨h1', _, hwr', _, hHp'⟩ := cp_regs hE hc
      have hhp1 : (execs (rdBit rC rSB ++ midL f) c).data.regs regHp = d.regs regHp := by
        rw [execs_append, ← hHp']
        have hr1 := rdb3 (rdBit_data c h1' hwr').2.2.2 regHp
        cases f <;> simp [midL, exec, hr1, show regHp ≠ rN by decide]
      have hlenN : (execs (rdBit rC rSB ++ midL f) c).data.regs rI = n := by
        have := hp.len; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hhp1, hlenN]; simp only [ite_true]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)).len_eq
    (l' := (rdBit rC rSB ++ (midL f ++ putD (o + 8 + if f then 1 else 0))).length)
    (by simp [List.length_append, putD, putBit_length]; omega)
  obtain ⟨g0, h0⟩ := step_det (spec := spec) (w := w) (M := M) (p := p) hE f n x hx o _ rfl hb
  exact ⟨g0, detB_with_bt h0 hAll (fun _ h => h) (fun _ h => h) (fun _ _ => le_rfl)⟩

private theorem cpN_detBT {T : List Bool} {d : RAMData numRegs} (hE : Env w T d) (n k : Nat)
    (hk : n + k ≤ T.length) (o : Nat) (hb : BlockAt p o (cpN o)) :
    ∃ g, DetBT (spec := spec) w M p o (cpN o).length
      (fun c => CpSt w T d n c ∧ c.data.regs rN = k) g (fun _ => CpSt w T d (n + k)) (k * 23 + 1)
      (fun _ => d.regs regHp + 1 + wordsFor w T.length) := by
  have hb' : BlockAt p o (loopC (.eq rN rZ) o (fun o' => cpBit o' ++ [RAMInstr.bin .sub rN rN rONE])) := hb
  obtain ⟨hbr, hj, hbody⟩ := Native.BitsRdAux.loopC_parts hb'
  have hB : ∀ j, ∃ gB, DetBT (spec := spec) w M p (o + 1) (cpBit (o + 1) ++ [RAMInstr.bin .sub rN rN rONE]).length
      (fun c => j + 1 ≤ k ∧ CpSt w T d (n + k - (j + 1)) c ∧ c.data.regs rN = j + 1) gB
      (fun _ c' => j ≤ k ∧ CpSt w T d (n + k - j) c' ∧ c'.data.regs rN = j) 21
      (fun _ => d.regs regHp + 1 + wordsFor w T.length) := by
    intro j; by_cases hjk : j + 1 ≤ k; swap
    · exact detBT_vac_of (fun _ h => hjk h.1)
    · have hidx : n + k - (j + 1) < T.length := by omega
      obtain ⟨_, hS⟩ := step_detBT (spec := spec) (w := w) (M := M) (p := p) hE false
        (n + k - (j + 1)) T[n + k - (j + 1)] (List.getElem?_eq_getElem hidx) (o + 1) _ rfl (by simpa [cpBit, midL] using hbody.left)
      have hSub := dbt_nm [RAMInstr.bin .sub rN rN rONE] (o + 1 + (cpBit (o + 1)).length) hbody.right rfl
        (fun c => CpSt w T d (n + k - (j + 1) + 1) c ∧ c.data.regs rN = j + 1) (fun _ => d.regs regHp + 1 + wordsFor w T.length)
        (fun _ ⟨hcp, hN⟩ => by
          simp only [SafeAll, Safe, RAMBinOp.eval, (cp_regs hE hcp).1, hN, Nat.add_sub_cancel, and_true]
          exact fits_mono hE.bfit (by omega))
      have hS' := (hS.len_eq (l' := (cpBit (o + 1)).length) (by simp [cpBit_length, midL, putBit_length])).mono
        (Pre' := fun c => j + 1 ≤ k ∧ CpSt w T d (n + k - (j + 1)) c ∧ c.data.regs rN = j + 1)
        (Q' := fun _ c' => CpSt w T d (n + k - (j + 1) + 1) c' ∧ c'.data.regs rN = j + 1)
        (B' := fun _ => d.regs regHp + 1 + wordsFor w T.length)
        (fun _ h => h.2.1) (fun _ _ h hq => ⟨hq.1, hq.2.trans h.2.2⟩) (fun _ _ _ => le_rfl) le_rfl
      have h12 := (detBT_seqC hS' hSub (fun _ _ _ hq => hq)).len_eq
        (l' := (cpBit (o + 1) ++ [RAMInstr.bin .sub rN rN rONE]).length) (by simp [cpBit_length])
      exact ⟨_, h12.mono (fun _ h => h) (fun _ _ _ ⟨hq1, _⟩ =>
        ⟨by omega, (show n + k - (j + 1) + 1 = n + k - j by omega) ▸
          cp_congr hq1.1 (by simp [exec]) (fun i hi => by simp [exec, hi]),
         by simp [exec, RAMBinOp.eval, (cp_regs hE hq1.1).1, hq1.2]⟩) (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hL⟩ := dbt_lpK (fun _ => 21) (.eq rN rZ) (fun j c => j ≤ k ∧ CpSt w T d (n + k - j) c ∧ c.data.regs rN = j)
    (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h)
    (fun _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
    (fun _ _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1]) (fun _ _ h => h.2.2) hB k
  exact ⟨_, (hL.mono (fun _ h => ⟨le_rfl, by simpa using h.1, h.2⟩) (fun _ _ _ h => by simpa using h.2.1)
    (fun _ _ _ => le_rfl) (le_of_eq (Native.BitsRdAux.loopT_const 21 k))).len_eq (by simp [cpN, loopC_length])⟩

private theorem cpFrame_detBT {T : List Bool} {d : RAMData numRegs} (hE : Env w T d) :
    ∀ (fr : Frame) (o n : Nat) (b S : List Bool),
      n ≤ T.length → fr.OK b → T.drop n = b ++ S → BlockAt p o (cpFrame fr o) →
      ∃ g, DetBT (spec := spec) w M p o (cpFrame fr o).length (CpSt w T d n) g
        (fun _ => CpSt w T d (n + b.length)) (64 * (b.length + Native.LeafSpec.Frame.size fr))
        (fun _ => d.regs regHp + 1 + wordsFor w T.length)
  | .fixed k, o, n, b, S, hn, hok, hT, hb => by
      have hk : b.length = k := hok; have hfit := hE.fit
      have hlen : n + k ≤ T.length := by have := congrArg List.length hT; simp at this; omega
      have hb' : BlockAt p o ([RAMInstr.const rN k] ++ cpN (o + 1)) := hb
      obtain ⟨_, hN⟩ := cpN_detBT (spec := spec) (w := w) (M := M) (p := p) hE n k hlen (o + 1) hb'.right
      have hA := dbt_nm [RAMInstr.const rN k] o hb'.left rfl (CpSt w T d n) (fun _ => d.regs regHp + 1 + wordsFor w T.length)
        (fun _ _ => by simp only [SafeAll, Safe, Fits, and_true]; omega)
      exact ⟨_, ((detBT_seqC hA hN (fun _ _ hc _ => ⟨cp_congr hc (by simp [exec]) (fun i hi => by simp [exec, hi]), by simp [exec]⟩)).mono
        (fun _ h => h) (fun _ _ _ hq => hk ▸ hq.2) (fun _ _ _ => le_rfl)
        (by simp [Native.LeafSpec.Frame.size]; omega)).len_eq (by simp [cpFrame]; omega)⟩
  | .listFixed k, o, n, b, S, hn, hok, hT, hb => by
      obtain ⟨cs, hcs, rfl⟩ := hok; have hfit := hE.fit; have hencl := encList_length k cs hcs
      have hTl : n + (encList id cs).length + S.length = T.length := by have := congrArg List.length hT; simp at this; omega
      have hb' : BlockAt p o ((rdBit rC rSB ++ (midL true ++ putD (o + 9))) ++ loopC (.eq rN rZ) (o + 21)
          (fun o' => ([RAMInstr.const rN k] ++ cpN (o' + 1)) ++ (rdBit rC rSB ++ (midL true ++ putD (o' + 1 + 23 + 9))))) := by
        simpa [cpFrame, midL, cpN_length, putBit_length] using hb
      have hfl0 : (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length = 21 := by simp [midL, putBit_length]
      obtain ⟨hT0x, _⟩ := drop_cons_step (by rw [hT, encList_split cs, List.cons_append] : T.drop n = (!cs.isEmpty) :: (tailEnc cs ++ S))
      obtain ⟨_, hF0⟩ := step_detBT (spec := spec) (w := w) (M := M) (p := p) hE true n (!cs.isEmpty) hT0x o (o + 9) rfl hb'.left
      obtain ⟨hbr, hj, hbody⟩ := Native.BitsRdAux.loopC_parts hb'.right; rw [hfl0] at hbr hj hbody
      let Inv : Nat → RAMCfg numRegs → Prop := fun j c =>
        j ≤ cs.length ∧ CpSt w T d (n + 1 + (cs.length - j) * (k + 1)) c ∧ c.data.regs rN = if j = 0 then 0 else 1
      have hB : ∀ j, ∃ gB, DetBT (spec := spec) w M p (o + 22)
          (([RAMInstr.const rN k] ++ cpN (o + 23)) ++ (rdBit rC rSB ++ (midL true ++ putD (o + 22 + 1 + 23 + 9)))).length
          (Inv (j + 1)) gB (fun _ => Inv j) (23 * k + 23) (fun _ => d.regs regHp + 1 + wordsFor w T.length) := by
        intro j; by_cases hjl : j + 1 ≤ cs.length; swap
        · exact detBT_vac_of (fun _ h => hjl h.1)
        · let idx := cs.length - (j + 1); have hidx : idx < cs.length := by omega
          have henc_split : encList id cs = ((cs.take idx).flatMap fun c => true :: c) ++ (true :: (cs[idx] ++ encList id (cs.drop (idx + 1)))) := by
            have hflat : ∀ l₁ l₂ : List (List Bool), encList id (l₁ ++ l₂) = (l₁.flatMap fun c => true :: c) ++ encList id l₂ := by
              intro l₁ l₂; induction l₁ with | nil => rfl | cons u tl ih => simp [encList, ih, List.append_assoc]
            conv_lhs => rw [show cs = cs.take idx ++ cs[idx] :: cs.drop (idx + 1) by
              conv_lhs => rw [← List.take_append_drop idx cs, List.drop_eq_getElem_cons hidx], hflat]
            rfl
          have hflL : ((cs.take idx).flatMap fun c => true :: c).length = idx * (k + 1) := by
            have : ∀ l : List (List Bool), (∀ u ∈ l, u.length = k) → (l.flatMap fun c => true :: c).length = l.length * (k + 1) := by
              intro l hl; induction l with
              | nil => simp
              | cons u tl ih => simp [List.flatMap_cons, hl u List.mem_cons_self, ih (fun x hx => hl x (List.mem_cons_of_mem u hx))]; ring
            rw [this _ (fun u hu => hcs u (List.mem_of_mem_take hu)), List.length_take, Nat.min_eq_left (by omega)]
          have hdrop1 : T.drop (n + 1 + idx * (k + 1)) = cs[idx] ++ encList id (cs.drop (idx + 1)) ++ S := by
            have hd := congrArg (List.drop (idx * (k + 1) + 1)) hT
            rw [List.drop_drop, show n + (idx * (k + 1) + 1) = n + 1 + idx * (k + 1) by omega, henc_split, List.append_assoc] at hd
            have h2 : ((cs.take idx).flatMap fun c => true :: c) ++ (true :: (cs[idx] ++ encList id (cs.drop (idx + 1))) ++ S) =
                (((cs.take idx).flatMap fun c => true :: c) ++ [true]) ++ (cs[idx] ++ encList id (cs.drop (idx + 1)) ++ S) := by
              simp [List.append_assoc]
            rw [h2, ← show (((cs.take idx).flatMap fun c => true :: c) ++ [true]).length = idx * (k + 1) + 1 by simp [hflL], List.drop_left] at hd
            exact hd
          have hck : cs[idx].length = k := hcs _ (List.getElem_mem hidx)
          obtain ⟨hTnext, _⟩ := drop_cons_step (by
            have hd := congrArg (List.drop cs[idx].length) hdrop1
            rwa [List.drop_drop, List.append_assoc, List.drop_left, hck, encList_split, List.cons_append] at hd)
          have hnk : n + 1 + idx * (k + 1) + k ≤ T.length := by
            have hmul : (idx + 1) * (k + 1) ≤ cs.length * (k + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul; omega
          have hA := dbt_nm [RAMInstr.const rN k] (o + 22) hbody.left.left rfl (Inv (j + 1))
            (fun _ => d.regs regHp + 1 + wordsFor w T.length) (fun _ _ => by simp only [SafeAll, Safe, Fits, and_true]; omega)
          obtain ⟨_, hN⟩ := cpN_detBT (spec := spec) (w := w) (M := M) (p := p) hE (n + 1 + idx * (k + 1)) k hnk (o + 23) hbody.left.right
          obtain ⟨_, hFl⟩ := step_detBT (spec := spec) (w := w) (M := M) (p := p) hE true (n + 1 + idx * (k + 1) + k)
            (!(cs.drop (idx + 1)).isEmpty) hTnext (o + 22 + 1 + 23) _ rfl (by simpa [cpN_length, Nat.add_assoc] using hbody.right)
          have h12 := detBT_seqC hA hN (fun _ _ ⟨_, hcp, _⟩ _ => ⟨cp_congr hcp (by simp [exec]) (fun i hi => by simp [exec, hi]), by simp [exec]⟩)
          have h123 := (detBT_seqC (h12.len_eq (l' := 24) (by simp [cpN_length]))
            (show DetBT (spec := spec) w M p (o + 22 + 24) _ _ _ _ _ _ from by rw [show o + 22 + 24 = o + 22 + 1 + 23 by omega]; exact hFl)
            (fun _ _ _ hq => hq.2)).len_eq (l' := (([RAMInstr.const rN k] ++ cpN (o + 23)) ++
              (rdBit rC rSB ++ (midL true ++ putD (o + 22 + 1 + 23 + 9)))).length) (by simp [cpN_length, midL, putBit_length])
          refine ⟨_, h123.mono (fun _ h => h) (fun _ _ _ ⟨_, hcp', hN'⟩ => ?_) (fun _ _ _ => le_rfl) (by simp; omega)⟩
          have hstep : n + 1 + idx * (k + 1) + k + 1 = n + 1 + (cs.length - j) * (k + 1) := by
            rw [show cs.length - j = idx + 1 by omega, Nat.succ_mul]; omega
          have hbool : (if (!(cs.drop (idx + 1)).isEmpty) = true then 1 else 0) = if j = 0 then 0 else 1 := by
            cases j with
            | zero => simp [List.drop_eq_nil_of_le (by omega : cs.length ≤ idx + 1)]
            | succ j' =>
                have hne : (cs.drop (idx + 1)).isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.2
                  ⟨cs[idx + 1]'(by omega), by rw [List.drop_eq_getElem_cons (by omega)]; exact List.mem_cons_self⟩
                simp [hne]
          exact ⟨by omega, hstep ▸ hcp', hN'.trans hbool⟩
      obtain ⟨_, hL'⟩ := dbt_lpK (fun _ => 23 * k + 23) (.eq rN rZ) Inv (fun c => cs.length - (c.data.regs rI - (n + 1)) / (k + 1))
        hbr hj (fun _ _ _ h => h) (fun _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
        (fun _ _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
        (fun j _ ⟨hjl, hcp, _⟩ => by rw [hcp.2.1, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (Nat.succ_pos k)]; omega) hB cs.length
      have hAll := (detBT_seqC (hF0.len_eq hfl0) hL' (fun _ _ _ ⟨hcp, hN⟩ =>
        ⟨le_rfl, by simpa using hcp, by cases cs <;> simpa using hN⟩)).len_eq
        (l' := (cpFrame (.listFixed k) o).length) (by simp [cpFrame, midL, cpN_length, putBit_length, loopC_length])
      have htime : 8 + 1 + 12 + loopT (fun _ => 23 * k + 23) cs.length ≤
          64 * ((encList id cs).length + Native.LeafSpec.Frame.size (.listFixed k)) := by
        rw [Native.BitsRdAux.loopT_const, hencl, Native.LeafSpec.Frame.size]
        have : cs.length * (23 * k + 23 + 2) ≤ 64 * (cs.length * (k + 1)) :=
          (Nat.mul_le_mul_left _ (by omega : 23 * k + 23 + 2 ≤ 64 * (k + 1))).trans_eq (by ring)
        omega
      exact ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ ⟨_, _, hcp, _⟩ => by rw [hencl]; simpa [Nat.add_assoc, Nat.add_comm 1] using hcp)
        (fun _ _ _ => le_rfl) htime⟩
  | .seq f g, o, n, b, S, hn, hok, hT, hb => by
      obtain ⟨b₁, b₂, rfl, h1, h2⟩ := hok
      have hT1 : T.drop n = b₁ ++ (b₂ ++ S) := by simpa [List.append_assoc] using hT
      have hT2 : T.drop (n + b₁.length) = b₂ ++ S := by
        have := congrArg (List.drop b₁.length) hT1; rwa [List.drop_drop, List.drop_left] at this
      have hn1 : n + b₁.length ≤ T.length := by have := congrArg List.length hT1; simp at this; omega
      obtain ⟨hb1, hb2⟩ := blockAt_app hb rfl
      obtain ⟨_, hF⟩ := cpFrame_detBT hE f o n b₁ (b₂ ++ S) hn h1 hT1 hb1
      obtain ⟨_, hG⟩ := cpFrame_detBT hE g (o + (cpFrame f o).length) (n + b₁.length) b₂ S hn1 h2 hT2 hb2
      have hFG := (detBT_seqC hF hG (fun _ _ _ h => h)).len_eq (l' := (cpFrame (f.seq g) o).length) (by simp [cpFrame])
      exact ⟨_, hFG.mono (fun _ h => h) (fun _ _ _ h => by simpa [List.length_append, Nat.add_assoc] using h.2)
        (fun _ _ _ => le_rfl) (by simp [Native.LeafSpec.Frame.size, List.length_append]; omega)⟩

/-- **`rdBase fr` under `DetBT`**: copies a `fr`-shaped payload `bs` to a fresh blob at `regHp`
and touches strictly `< regHp + 1 + wordsFor w bs.length`. -/
theorem rdBase_detBT (fr : Frame) (bs : List Bool) (o : Nat) (hok : fr.OK bs) (hb : BlockAt p o (rdBase fr o)) :
    ∃ g, DetBT (spec := spec) w M p o (rdBase fr o).length (fun c => RdPre w bs c ∧ BasePre w bs c) g
      (BasePost w bs) (64 * (bs.length + Native.LeafSpec.Frame.size fr) + 16)
      (fun c => c.data.regs regHp + 1 + wordsFor w bs.length) := by
  have hb' : BlockAt p o ([RAMInstr.const rI 0] ++ (cpFrame fr (o + 1) ++ baseFin)) := hb
  obtain ⟨hbF, hbFin⟩ := blockAt_app hb'.right rfl
  obtain ⟨g0, h0⟩ := rdBase_det (spec := spec) (w := w) (M := M) (p := p) fr bs o hok hb
  refine detBT_point _ _ _ (fun c0 _ ⟨hR, hB⟩ => ?_)
  set B₀ := c0.data.regs regHp + 1 + wordsFor w bs.length
  have hE : Env w bs c0.data := ⟨hR.wpos, hR.one, hR.zero, hR.wr, hR.bits, hR.fit, hB.below, hB.fit⟩
  have hA := dbt_nm [RAMInstr.const rI 0] o hb'.left rfl (fun c => c = c0) (fun _ => B₀) (fun _ hc => hc ▸ by simp [SafeAll, Safe, Fits])
  obtain ⟨_, hF⟩ := cpFrame_detBT (spec := spec) (w := w) (M := M) (p := p) hE fr (o + 1) 0 bs [] (Nat.zero_le _) hok (by simp) hbF
  have hFin := dbt_st baseFin (o + (1 + (cpFrame fr (o + 1)).length)) (by simpa [Nat.add_assoc] using hbFin)
    (CpSt w bs c0.data bs.length) (fun _ => B₀)
    (fun c hc => by
      obtain ⟨h1', _, hwr', _, hHp'⟩ := cp_regs hE hc
      have hfit := fin_fit (n := bs.length) (hp := c0.data.regs regHp) hE.wpos
        (by have := hE.below; have := Nat.div_le_div_right (c := w) (Nat.le_add_left bs.length (c0.data.regs rSB)); omega) hE.bfit
      exact (baseFin_data c hE.wpos h1' hwr' (by rw [hc.2.1]; exact hfit) (by rw [hc.2.1, hHp']; exact hE.bfit)).1)
    (fun _ _ hc => ⟨by simp [InstrTouchedBelow, (cp_regs hE hc).2.2.2.2, B₀]; omega, instrsTouchedBelow_of_noMem B₀ _ (by decide) _⟩)
  have hAF := detBT_seqC hA hF (fun _ _ hc _ => hc ▸ ⟨Nat.zero_le _, by simp [exec], by simp [exec],
    by simp [exec, Native.BitsRdBase.packBits_nil, Native.BitsRdBase.writeWords_nil], fun i _ _ i3 _ _ _ => by simp [exec, i3]⟩)
  have hAll := (detBT_seqC hAF hFin (fun _ _ _ hq => by simpa using hq.2)).len_eq
    (l' := (rdBase fr o).length) (by simp [rdBase, Nat.add_assoc]; omega)
  exact ⟨g0, detB_with_bt h0 hAll (fun _ hc => hc ▸ ⟨hR, hB⟩) (fun _ h => h) (fun _ hc => hc ▸ le_rfl)⟩

end LeafDetBT

/-- Upgrade ANY deterministic block `DetB` to `DetBT` given `BlockExitsTouched`. -/
theorem detB_with_blockExitsTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hD : DetB (spec := spec) w M p o len Pre g Q t)
    (hT : BlockExitsTouched (spec := spec) w M p o len Pre B) :
    DetBT (spec := spec) w M p o len Pre g Q t B :=
  hD.mono' (fun _ h => h) (fun c hpc hpre hq =>
    ⟨hq, (hT (c.time + t) c (g c) hpc hpre (by rw [hD.run c ⟨hpc, hpre⟩ (c.time + t) le_rfl]; simp)).2⟩) le_rfl

/-- Split `BlockAt p o (i :: is)` without unfolding `is`. -/
theorem blockAt_cons {r : Nat} {p : RAMProgram r} {o : Nat} {i : RAMInstr r}
    {is : List (RAMInstr r)} (h : BlockAt p o (i :: is)) :
    BlockAt p o [i] ∧ BlockAt p (o + 1) is :=
  ⟨fun k hk => by simp only [List.length_singleton, Nat.lt_one_iff] at hk; subst hk; simpa using h 0 (by simp),
   fun k hk => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (k + 1) (by simp; omega)⟩

end Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves
