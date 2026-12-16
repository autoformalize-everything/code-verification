/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Nav -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc

/-!
# Response-Clamped Two-Stage `KemShCr` Transducer Core & `SnapAgree` Lockstep Simulation (`ClampRespBase`)

Untrusted, proof-side only (`std3` axioms only, `0 sorry`). Core §§1–3 backing `ClampResp.lean`:
1. **§1. Deterministic Response-Clamp Transformation:** `clampPrefix`, `clampBody`, `clampEpilogue`,
   `clampPhase`, and `clampShcrTransducer`, modifying only `{regC, regT, rZ}` (overwritten by
   `desPrologueN` on instructions 0–3 of every subsequent non-init phase) and `mem[capAddr]`.
2. **§2. Tight `2 ^ 27` `RawStats2`, Program Bits, and Shifted Time Bounds.**
3. **§3. Shadow-Snapshot `SnapAgree` Lockstep `CoupPure` Simulation** (`plainPhase_agree_coup`,
   `clampPhase_agree_coup_query`, `clampPhase_agree_coup_resume`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampRespBase

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow TwoStageRAMTransducer GameWireCodec
  natFieldBits packBits ramInstrPreCost ramLinkFactor ramLoad ramProgramBits ramRunPhase
  ramRunWithin ramStep ramStepWithin ramWireMax stepFuel unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup primQueryBudget)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.Abstract (pqxdhAddrBudget pqxdhDescH pqxdhTimeH)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt (hybridShcrAnsBudget
  hybridShcrAnsBudget_ge_1024 keyIndQuery_hybridMasks)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideBits_le wideSum wideSum_cons)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rZ)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (keyInd_shcr_rawStats)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats2 countHalt countHalt_append
  countMacro countMacro_append countQuery countQuery_append linkProg12_ramProgramBits_le_tight)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (canonKeyIndHeadlineRedsT
  canonKeyIndHeadlineRedsT_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTSplit_2stage_le_ramTimeSplit pqCanonTUnif pqCanonTUnif_2stage_le_ramTime)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiShcrHNatRC2Of keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (unpackWords_getElem unpackWords_length
  wordsFor_le_self writeWords_cons writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (mkPrimLink2Params)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure Link2Params linkProg1 linkProg2)

/-! ## §1. Deterministic Response-Clamp Phase Transformation -/

/-- Scratch registers matching `desPrologueN` (`regC = 4`, `regT = 5`, `rZ = 8`). -/
@[expose] def rT1 : Fin numRegs := regC
@[expose] def rT2 : Fin numRegs := regT
@[expose] def rT3 : Fin numRegs := rZ

/-- Deterministic 15-instruction prefix (empty for `resumeP`) inspecting `mem[1]` and storing
the per-query output-bit cap into `mem[capAddr]`. -/
@[expose] def clampPrefix (capAddr : ℕ) (isPre isResume : Bool) : RAMProgram numRegs :=
  if isResume then []
  else
    let cSmall := if isPre then 2 ^ 10 + 1 else 2 ^ 10
    let cLarge := if isPre then 2 ^ 15 + 1 else 2 ^ 15
    [ .const rT2 1, .load rT1 rT2
    , .const rT2 63, .bin .and rT3 rT1 rT2, .const rT2 13, .branch (.eq rT3 rT2) 12
    , .const rT2 253, .bin .and rT3 rT1 rT2, .const rT2 53, .branch (.eq rT3 rT2) 12
    , .const rT1 cSmall, .jump 13
    , .const rT1 cLarge, .const rT2 capAddr, .store rT2 rT1 ]

/-- Expanded instruction length under `clampBody` (`4` for `.halt`, `1` otherwise). -/
@[expose] def clampInstrLen : RAMInstr numRegs → ℕ
  | .halt _ _ => 4
  | _ => 1

/-- Relocated PC inside `clampPhase` corresponding to PC `t` of `p`. -/
@[expose] def clampOffAux (pfxLen : ℕ) (p : RAMProgram numRegs) (t : ℕ) : ℕ :=
  pfxLen + ((p.take t).map clampInstrLen).sum

/-- Relocated jump/branch target (`clampPC + 100` when out of bounds). -/
@[expose] def clampTarget (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) (t : ℕ) : ℕ :=
  if t < p.length then clampOffAux pfxLen p t else clampPC + 100

/-- Per-instruction expansion for `clampBody`: redirects `.halt ptr len` into `(rT1, rT2)` + jump. -/
@[expose] def clampInstr (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) :
    RAMInstr numRegs → RAMProgram numRegs
  | .halt ptr len =>
      if len == rT3 then [.copy rT1 ptr, .copy rT2 len, .copy rT1 rT1, .jump clampPC]
      else [.copy rT3 ptr, .copy rT2 len, .copy rT1 rT3, .jump clampPC]
  | .jump t => [.jump (clampTarget pfxLen clampPC p t)]
  | .branch c t => [.branch c (clampTarget pfxLen clampPC p t)]
  | i => [i]

/-- Relocated body of `p` redirecting every `.halt` to `clampPC`. -/
@[expose] def clampBody (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) : RAMProgram numRegs :=
  (p.map (clampInstr pfxLen clampPC p)).flatten

/-- Deterministic epilogue at PC `clampPC`: receives `(ptr, len)` in `(rT1, rT2)`, passes through
when `rT2 ≤ capVal` (or on a `handlePreP` pause bit `1`), else clamps to zero bits at `capAddr`. -/
@[expose] def clampEpilogue (capAddr clampPC : ℕ) (isPre isResume : Bool) : RAMProgram numRegs :=
  if isResume then
    [ .const rT3 (2 ^ 15), .branch (.lt rT3 rT2) (clampPC + 3), .halt rT1 rT2
    , .const rT1 capAddr, .const rT3 0, .store rT1 rT3, .const rT2 2, .halt rT1 rT2 ]
  else if isPre then
    [ .const rT3 capAddr, .load rT3 rT3, .branch (.lt rT3 rT2) (clampPC + 4), .halt rT1 rT2
    , .const rT3 capAddr, .store rT3 rT2, .load rT3 rT1, .const rT2 1
    , .bin .and rT3 rT3 rT2, .branch (.eq rT3 rT2) (clampPC + 15)
    , .const rT1 capAddr, .const rT3 0, .store rT1 rT3, .const rT2 3, .halt rT1 rT2
    , .const rT3 capAddr, .load rT2 rT3, .halt rT1 rT2 ]
  else
    [ .const rT3 capAddr, .load rT3 rT3, .branch (.lt rT3 rT2) (clampPC + 4), .halt rT1 rT2
    , .const rT1 capAddr, .const rT3 0, .store rT1 rT3, .const rT2 2, .halt rT1 rT2 ]

/-- Full clamped phase program `clampPrefix ++ clampBody ++ clampEpilogue`. -/
@[expose] def clampPhase (capAddr : ℕ) (isPre isResume : Bool) (p : RAMProgram numRegs) :
    RAMProgram numRegs :=
  let pfx := clampPrefix capAddr isPre isResume
  let clampPC := clampOffAux pfx.length p p.length
  pfx ++ clampBody pfx.length clampPC p ++ clampEpilogue capAddr clampPC isPre isResume

/-- Clamped 2-stage `KemShCr` transducer wrapping `handlePreP`, `resumeP`, and `handlePostP`. -/
@[expose] def clampShcrTransducer (capAddr : ℕ) (R : TwoStageRAMTransducer) (hR : R.r = numRegs) :
    TwoStageRAMTransducer where
  r := numRegs
  initP := hR ▸ R.initP
  handlePreP := clampPhase capAddr true false (hR ▸ R.handlePreP)
  chDoneP := hR ▸ R.chDoneP
  resumeP := clampPhase capAddr false true (hR ▸ R.resumeP)
  handlePostP := clampPhase capAddr false false (hR ▸ R.handlePostP)
  finishP := hR ▸ R.finishP
  tInit := R.tInit
  tPre := R.tPre + 40
  tCD := R.tCD
  tRes := R.tRes + 40
  tPost := R.tPost + 40
  tFin := R.tFin
  tPreK := R.tPreK.map (· + 40)
  tPostK := R.tPostK.map (· + 40)

theorem castProg_field_eq {R₁ R₂ : TwoStageRAMTransducer} (h : R₁ = R₂)
    (h1 : R₁.r = numRegs) (h2 : R₂.r = numRegs)
    (f : (T : TwoStageRAMTransducer) → RAMProgram T.r) :
    (h1 ▸ f R₁ : RAMProgram numRegs) = (h2 ▸ f R₂ : RAMProgram numRegs) := by
  subst h; rfl

/-! ### Structural & Size Lemmas for `clampPhase` -/

private theorem sum_map_clampInstrLen (q : RAMProgram numRegs) :
    (q.map clampInstrLen).sum = q.length + 3 * countHalt q := by
  induction q with
  | nil => rfl
  | cons hd _ ih =>
      cases hd <;> simp only [List.map_cons, List.sum_cons, clampInstrLen, List.length_cons,
        countHalt, ih] <;> omega

private theorem clampInstr_length (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) (i : RAMInstr numRegs) :
    (clampInstr pfxLen clampPC p i).length = clampInstrLen i := by
  cases i with
  | halt _ _ => dsimp only [clampInstr, clampInstrLen]; split_ifs <;> rfl
  | _ => rfl

private theorem clampBody_length_gen (pfxLen clampPC : ℕ) (p q : RAMProgram numRegs) :
    ((q.map (clampInstr pfxLen clampPC p)).flatten).length = q.length + 3 * countHalt q := by
  induction q with
  | nil => rfl
  | cons hd _ ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, clampInstr_length, ih]
      cases hd <;> simp only [clampInstrLen, List.length_cons, countHalt] <;> omega

private theorem clampBody_length (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) :
    (clampBody pfxLen clampPC p).length = p.length + 3 * countHalt p :=
  clampBody_length_gen pfxLen clampPC p p

private theorem clampOffAux_end (pfxLen : ℕ) (p : RAMProgram numRegs) :
    clampOffAux pfxLen p p.length = pfxLen + p.length + 3 * countHalt p := by
  unfold clampOffAux; rw [List.take_length, sum_map_clampInstrLen]; omega

private theorem clampOffAux_le_end (pfxLen : ℕ) (p : RAMProgram numRegs) (t : ℕ) :
    clampOffAux pfxLen p t ≤ clampOffAux pfxLen p p.length := by
  unfold clampOffAux
  have h2 : ∀ (q : RAMProgram numRegs) (k : ℕ),
      ((q.take k).map clampInstrLen).sum ≤ (q.map clampInstrLen).sum := by
    intro q; induction q with
    | nil => intro _; simp
    | cons _ _ ih =>
        intro k; cases k with
        | zero => simp
        | succ k => simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := ih k; omega
  rw [List.take_length]; have := h2 p t; omega

private theorem clampOffAux_succ (pfxLen : ℕ) (p : RAMProgram numRegs) {t : ℕ} (ht : t < p.length) :
    clampOffAux pfxLen p (t + 1) = clampOffAux pfxLen p t + clampInstrLen p[t] := by
  unfold clampOffAux
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp [Nat.add_assoc]

private theorem clampPhase_length (capAddr : ℕ) (isPre isResume : Bool) (p : RAMProgram numRegs) :
    (clampPhase capAddr isPre isResume p).length =
      (clampPrefix capAddr isPre isResume).length + p.length + 3 * countHalt p +
        (clampEpilogue capAddr (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length)
          isPre isResume).length := by
  unfold clampPhase; simp only [List.length_append, clampBody_length]; omega

private theorem clampBody_counts (pfxLen clampPC : ℕ) (p q : RAMProgram numRegs) :
    countQuery ((q.map (clampInstr pfxLen clampPC p)).flatten) = countQuery q ∧
    countHalt ((q.map (clampInstr pfxLen clampPC p)).flatten) = 0 ∧
    countMacro ((q.map (clampInstr pfxLen clampPC p)).flatten) = countMacro q := by
  induction q with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons hd _ ih =>
      simp only [List.map_cons, List.flatten_cons, countQuery_append, countHalt_append,
        countMacro_append, ih.1, ih.2.1, ih.2.2]
      cases hd with
      | halt _ _ =>
          dsimp only [clampInstr]; split_ifs <;> simp [countQuery, countHalt, countMacro]
      | _ => simp [clampInstr, countQuery, countHalt, countMacro]; try omega

private theorem wideSum_append {r : ℕ} (N : ℕ) (p q : RAMProgram r) :
    wideSum N (p ++ q) = wideSum N p + wideSum N q := by
  induction p with
  | nil => simp [wideSum]
  | cons _ _ ih => simp only [List.cons_append, wideSum_cons, ih]; omega

private theorem wideBits_of_fmax_le {r N : ℕ} {i : RAMInstr r} (h : fmax i ≤ N) :
    wideBits N i = 0 := by
  unfold wideBits; simp [Nat.not_lt.2 h]

private theorem wideSum_clampBody_le (pfxLen clampPC : ℕ) (p q : RAMProgram numRegs)
    (hPC : clampPC + 100 ≤ 2 ^ 20) (hEnd : clampOffAux pfxLen p p.length ≤ clampPC) :
    wideSum (2 ^ 20) ((q.map (clampInstr pfxLen clampPC p)).flatten) ≤ wideSum (2 ^ 20) q := by
  have hTgt : ∀ t, clampTarget pfxLen clampPC p t ≤ 2 ^ 20 := fun t => by
    unfold clampTarget; split_ifs; exact le_trans (clampOffAux_le_end pfxLen p t) (by omega); omega
  have hCopy : ∀ a b : Fin numRegs, wideBits (2 ^ 20) (.copy a b : RAMInstr numRegs) = 0 := fun a b =>
    wideBits_of_fmax_le (by dsimp [fmax]; have := a.isLt; have := b.isLt; unfold numRegs at *; omega)
  have hJmpPC : wideBits (2 ^ 20) (.jump clampPC : RAMInstr numRegs) = 0 := wideBits_of_fmax_le (by dsimp [fmax]; omega)
  induction q with
  | nil => simp [wideSum]
  | cons hd _ ih =>
      simp only [List.map_cons, List.flatten_cons, wideSum_append, wideSum_cons]
      cases hd with
      | halt ptr len =>
          have h0 : wideSum (2 ^ 20) (clampInstr pfxLen clampPC p (.halt ptr len)) = 0 := by
            dsimp only [clampInstr]; split_ifs <;> (simp only [wideSum_cons, hCopy, hJmpPC]; rfl)
          omega
      | jump t =>
          have h0 : wideBits (2 ^ 20) (.jump (clampTarget pfxLen clampPC p t) : RAMInstr numRegs) = 0 :=
            wideBits_of_fmax_le (by dsimp [fmax]; exact hTgt t)
          simp only [clampInstr, wideSum_cons, h0]; rw [show wideSum (2 ^ 20) [] = 0 from rfl]; omega
      | branch c t =>
          have h0 : wideBits (2 ^ 20) (.branch c (clampTarget pfxLen clampPC p t) : RAMInstr numRegs) = 0 :=
            wideBits_of_fmax_le (by cases c <;> (dsimp [fmax]; have := hTgt t; unfold numRegs at *; omega))
          simp only [clampInstr, wideSum_cons, h0]; rw [show wideSum (2 ^ 20) [] = 0 from rfl]; omega
      | _ => simp only [clampInstr, wideSum_cons]; rw [show wideSum (2 ^ 20) [] = 0 from rfl]; omega

private theorem wideBits_const_capAddr_le {capAddr : ℕ} (hCap : capAddr < 2 ^ 192) (r : Fin numRegs) :
    wideBits (2 ^ 20) (.const r capAddr : RAMInstr numRegs) ≤ 386 := by
  refine le_trans (wideBits_le _ _) ?_
  have hlt : fmax (.const r capAddr : RAMInstr numRegs) < 2 ^ 192 := by
    dsimp [fmax]; have := r.isLt; unfold numRegs at *; omega
  exact le_trans (natFieldBits_le_of_lt_pow hlt) (by decide)

private theorem wideSum_clampPrefix_le {capAddr : ℕ} (hCap : capAddr < 2 ^ 192) (isPre : Bool) :
    wideSum (2 ^ 20) (clampPrefix capAddr isPre false) ≤ 386 := by
  have hCapBits := wideBits_const_capAddr_le hCap rT2
  cases isPre <;> (
    dsimp only [clampPrefix]
    simp only [Bool.false_eq_true, ↓reduceIte, wideSum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    generalize wideBits (2 ^ 20) (.const rT2 capAddr) = capB at hCapBits ⊢
    repeat rw [wideBits_of_fmax_le (by decide)]
    omega)

private theorem wideSum_clampEpilogue_le {capAddr clampPC : ℕ} (hCap : capAddr < 2 ^ 192)
    (hPC : clampPC + 100 ≤ 2 ^ 20) (isPre isResume : Bool) :
    wideSum (2 ^ 20) (clampEpilogue capAddr clampPC isPre isResume) ≤
      if isResume then 386 else if isPre then 1544 else 772 := by
  have hCap1 := wideBits_const_capAddr_le hCap rT1
  have hCap3 := wideBits_const_capAddr_le hCap rT3
  cases isResume <;> cases isPre <;> (
    dsimp only [clampEpilogue]
    simp only [Bool.false_eq_true, ↓reduceIte, wideSum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    try generalize wideBits (2 ^ 20) (.const rT1 capAddr) = c1 at hCap1 ⊢
    try generalize wideBits (2 ^ 20) (.const rT3 capAddr) = c3 at hCap3 ⊢
    repeat rw [wideBits_of_fmax_le (by dsimp [fmax, rT1, rT2, rT3, regC, regT, rZ]; omega)]
    omega)

private theorem wideSum_clampPhase_le {capAddr : ℕ} (hCap : capAddr < 2 ^ 192)
    (isPre isResume : Bool) (p : RAMProgram numRegs)
    (hPC : clampOffAux (clampPrefix capAddr isPre isResume).length p p.length + 100 ≤ 2 ^ 20) :
    wideSum (2 ^ 20) (clampPhase capAddr isPre isResume p) ≤
      wideSum (2 ^ 20) p + (if isResume then 386 else if isPre then 1930 else 1158) := by
  unfold clampPhase clampBody; dsimp only; simp only [wideSum_append]
  have hB := wideSum_clampBody_le _ _ p p hPC le_rfl
  have hE := wideSum_clampEpilogue_le hCap hPC isPre isResume
  cases isResume with
  | true =>
      have hP : wideSum (2 ^ 20) (clampPrefix capAddr isPre true) = 0 := by simp [clampPrefix, wideSum]
      simp only [↓reduceIte] at hE ⊢; omega
  | false =>
      have hP := wideSum_clampPrefix_le hCap isPre
      simp only [Bool.false_eq_true, ↓reduceIte] at hE ⊢; cases isPre <;> simp only [Bool.false_eq_true, ↓reduceIte] at hE ⊢ <;> omega

private theorem clampPhase_counts (capAddr : ℕ) (isPre isResume : Bool) (p : RAMProgram numRegs) :
    countQuery (clampPhase capAddr isPre isResume p) = countQuery p ∧
    countHalt (clampPhase capAddr isPre isResume p) = (if isResume then 2 else if isPre then 3 else 2) ∧
    countMacro (clampPhase capAddr isPre isResume p) = countMacro p := by
  unfold clampPhase clampBody; dsimp only
  obtain ⟨hQ, hH, hM⟩ := clampBody_counts _ _ p p
  rw [countQuery_append, countQuery_append, countHalt_append, countHalt_append,
    countMacro_append, countMacro_append, hQ, hH, hM]
  cases isResume <;> cases isPre <;>
    simp [clampPrefix, clampEpilogue, countQuery, countHalt, countMacro]

/-! ## §2. Tight `2 ^ 27` `RawStats2`, Program Bits, and Shifted Time Bounds -/

private theorem clampShcr_rawStats2_gen {capAddr : ℕ} (hCap : capAddr < 2 ^ 192)
    (R : TwoStageRAMTransducer) (hR : R.r = numRegs)
    (hRaw0 : RawStats2 (2 ^ 20) 14501 457001 12101 64001 408001 16001 42200000 172 168 175 171 0 R) :
    RawStats2 (2 ^ 20) 14501 458000 12101 65000 409000 16001 42204000 172 168 178 175 0
      (clampShcrTransducer capAddr R hR) := by
  cases R with
  | mk r initP handlePreP chDoneP resumeP handlePostP finishP _ _ _ _ _ _ _ _ =>
      dsimp only at hR hRaw0 ⊢; subst hR
      obtain ⟨-, hL1, hL2, hL3, hL4, hL5, hL6, hW, hQ1, hQ2, hH1, hH2, hM⟩ := hRaw0
      dsimp only at hL1 hL2 hL3 hL4 hL5 hL6 hW hQ1 hQ2 hH1 hH2 hM
      have hWPre := wideSum_clampPhase_le hCap true false handlePreP (by rw [clampOffAux_end]; dsimp [clampPrefix]; omega)
      have hWRes := wideSum_clampPhase_le hCap false true resumeP (by rw [clampOffAux_end]; dsimp [clampPrefix]; omega)
      have hWPost := wideSum_clampPhase_le hCap false false handlePostP (by rw [clampOffAux_end]; dsimp [clampPrefix]; omega)
      obtain ⟨hQPre, hHPre, hMPre⟩ := clampPhase_counts capAddr true false handlePreP
      obtain ⟨hQRes, hHRes, hMRes⟩ := clampPhase_counts capAddr false true resumeP
      obtain ⟨hQPost, hHPost, hMPost⟩ := clampPhase_counts capAddr false false handlePostP
      simp only [Bool.false_eq_true, ↓reduceIte] at hWPre hWRes hWPost hHPre hHRes hHPost
      refine ⟨rfl, hL1, ?_, hL3, ?_, ?_, hL6, by dsimp only [clampShcrTransducer]; omega,
        by dsimp only [clampShcrTransducer]; rw [hQPre]; exact hQ1,
        by dsimp only [clampShcrTransducer]; rw [hQRes, hQPost]; exact hQ2,
        by dsimp only [clampShcrTransducer]; rw [hHPre]; omega,
        by dsimp only [clampShcrTransducer]; rw [hHRes, hHPost]; omega,
        by dsimp only [clampShcrTransducer]; rw [hMPre, hMRes, hMPost]; exact hM⟩
      all_goals (dsimp only [clampShcrTransducer]; rw [clampPhase_length]; dsimp [clampPrefix, clampEpilogue]; omega)

theorem clampShcr_rawStats2 {S : Setup} {b : QueryBudget} {w n capAddr : ℕ}
    (hs : UnboundedSide S b w n) (hCap : capAddr < 2 ^ 192) :
    let R := (canonKeyIndHeadlineRedsT S b w n).shcr
    have hR : R.r = numRegs := by
      dsimp only [R]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]; rfl
    RawStats2 (2 ^ 20) 14501 458000 12101 65000 409000 16001 42204000 172 168 178 175 0
      (clampShcrTransducer capAddr R hR) := by
  intro R hR
  have hRaw0 := keyInd_shcr_rawStats hs (canonKeyIndHeadlineFuels S b n)
  have hReq : R = (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT.keyIndPqMFRedsTOf
      S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).shcr := by
    dsimp only [R]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  rw [← hReq] at hRaw0
  exact clampShcr_rawStats2_gen hCap R hR hRaw0

theorem ramWidthOK_mul_lt_local {w T nIO : ℕ} (hOK : RAMWidthOK w T nIO) :
    (T + nIO + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at hOK; exact Nat.lt_pow_of_log_lt (by decide) (by omega)

/-- Tight `2 ^ 27` 2-stage program-description bound specialized to `clampShcr_rawStats2`. -/
theorem mkPrimLink2Params_desc_le_tight_local
    {S : Setup} {D_A w n nIO T_A : ℕ} {b : QueryBudget} {r_A : ℕ} {p_A : RAMProgram r_A}
    {dAOut : Bool} {dAnsBits dChBits dOutBits : List Bool} {R : TwoStageRAMTransducer}
    (hRaw : RawStats2 (2 ^ 20) 14501 458000 12101 65000 409000 16001 42204000 172 168 178 175 0 R)
    (hw : RAMWordWindow w) (hnMax : n ≤ ramWireMax) (hnIO : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dAOut).length ≤ D_A)
    (hDef : dChBits.length ≤ 64 ∧ dOutBits.length ≤ 64 ∧ dAnsBits.length ≤ 64) :
    let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits dChBits dOutBits
    ramProgramBits (linkProg1 P_lk R p_A) + ramProgramBits (linkProg2 P_lk R p_A) +
      dChBits.length + dOutBits.length ≤ pqxdhDescH (2 ^ 27) D_A := by
  intro P_lk; obtain ⟨hw64, hw192⟩ := hw
  have hPowW : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hABits : ramProgramBits p_A < 2 ^ 192 := by unfold Fits at hDA; omega
  have hW_lt := ramWidthOK_mul_lt_local hOK
  have hQ_lt : b.q_total < 2 ^ 192 := by
    have hLO : b.q_total ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH _root_.MainSecurity.linkOverhead; dsimp only
      have : b.q_total ≤ (b.q_total + 1) * (nIO + 1) := by nlinarith
      clear hRaw hPowW hW_lt hABits; omega
    have : 16 * pqxdhAddrBudget S b T_A nIO < 2 ^ w := by nlinarith
    exact lt_of_lt_of_le (by clear hRaw hPowW hW_lt hABits; omega) hPowW
  have hnIO32 : nIO ≤ 2 ^ 21 := le_trans hnIO (Nat.max_le.2
    ⟨Nat.le_trans (Nat.add_le_add_right (show n ≤ 2 ^ 20 from hnMax) _) (by decide), by decide⟩)
  have hBS2 : 2 ≤ P_lk.bankSize := le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by omega))
  have hBankLt : 2 ^ (w - 4) ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  have hSaveLe : P_lk.saveWords ≤ nIO + 3 := by
    have := wordsFor_le_self w nIO; dsimp [P_lk, mkPrimLink2Params, Link2Params.saveWords]; omega
  have hMem192 : P_lk.memTop < 2 ^ 192 := by
    dsimp [P_lk, mkPrimLink2Params, Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
      Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase, Link2Params.ioOutBase, Link2Params.bankBase] at hSaveLe ⊢
    clear hRaw hPowW hW_lt hABits hQ_lt; omega
  obtain ⟨hReq, hL1, hL2, hL3, hL4, hL5, hL6, hW, hQ1, hQ2, hH1, hH2, hM⟩ := hRaw
  have hCore := linkProg12_ramProgramBits_le_tight P_lk R p_A (2 ^ 20) 20 20 (by decide) (by decide) (by decide)
    hReq hw64 hw192 hBS2 hMem192 (lt_of_le_of_lt hnIO32 (by decide))
    (lt_of_le_of_lt (Nat.add_le_add_right (show n ≤ 2 ^ 20 from hnMax) 1) (by decide))
    hQ_lt hQ_lt hDef hABits (by clear hPowW hW_lt hMem192 hQ_lt hBankLt hABits; omega)
    (by clear hPowW hW_lt hMem192 hQ_lt hBankLt hABits; omega)
  have hNfb : natFieldBits (2 ^ 20) ≤ 44 := le_trans (natFieldBits_le_of_lt_pow (by decide : 2 ^ 20 < 2 ^ 21)) (by decide)
  have hMac0 : countMacro R.initP + countMacro R.handlePreP + countMacro R.chDoneP +
      countMacro R.resumeP + countMacro R.handlePostP + countMacro R.finishP = 0 := Nat.eq_zero_of_le_zero hM
  dsimp only [P_lk, mkPrimLink2Params] at hCore; rw [hMac0, Nat.mul_zero] at hCore
  have hM1 := Nat.mul_le_mul (show max (max 76 (18 + natFieldBits (2 ^ 20))) (33 + (2 * 20 + 2)) ≤ 76 by omega)
    (show R.initP.length + R.handlePreP.length + R.chDoneP.length ≤ 484602 by omega)
  have hM2 := Nat.mul_le_mul (show max (max 76 (18 + natFieldBits (2 ^ 20))) (33 + (2 * 20 + 2)) ≤ 76 by omega)
    (show R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 490001 by omega)
  have hMQ1 := Nat.mul_le_mul (show 1500 + 2 * w + 15 * (2 * 20 + 2) ≤ 2514 by omega) hQ1
  have hMQ2 := Nat.mul_le_mul (show 1500 + 2 * w + 15 * (2 * 20 + 2) ≤ 2514 by omega) hQ2
  have hMH1 := Nat.mul_le_mul_left (140 + 2 * (2 * 20 + 2)) hH1
  have hMH2 := Nat.mul_le_mul_left (140 + 2 * (2 * 20 + 2)) hH2
  have hBA : 1024 * ramProgramBits p_A ≤ ramLinkFactor * D_A := Nat.mul_le_mul_left 1024 (le_trans (Nat.le_add_right _ _) hBitsA)
  unfold pqxdhDescH _root_.MainSecurity.ramComposeD; dsimp only [P_lk, mkPrimLink2Params]
  clear hPowW hW_lt hQ_lt hBankLt hMem192 hABits hBS2 hSaveLe; omega

private theorem mul_nIO_shift (q nIO : ℕ) (hn : 10 ≤ nIO) :
    (q + 1) * (nIO + 1) = (q + 1) * (nIO - 10 + 1) + 10 * (q + 1) := by
  have : nIO + 1 = (nIO - 10 + 1) + 10 := by omega
  rw [this, Nat.mul_add, Nat.mul_comm (q + 1) 10]

theorem pqCanonTUnif_shift_le_ramTime (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {nIO : ℕ} (hnIO : 2 ^ 18 + 10 ≤ nIO) :
    2 * (pqCanonTUnif S b nIO + 80 * (b.q_total + 1)) +
        16 * (pqCanonQFix S b q_off +
          b.q_total * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off + pqCanonQFix S b q_off +
          b.q_total * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off) + 64 ≤
      pqxdhRAMTime S b nIO := by
  have h0 := pqCanonTUnif_2stage_le_ramTime S b q_off (nIO := nIO - 10) (by omega)
  have h1 := mul_nIO_shift b.q_total nIO (by omega)
  have hTU : pqCanonTUnif S b nIO = pqCanonTUnif S b (nIO - 10) + 5000 * (b.q_total + 1) := by
    unfold pqCanonTUnif; omega
  have hRT : pqxdhRAMTime S b nIO = pqxdhRAMTime S b (nIO - 10) + 10240 * (b.q_total + 1) := by
    unfold pqxdhRAMTime _root_.MainSecurity.RAMBound.ramTime _root_.MainSecurity.RAMBound.ramQueryIOK
    omega
  omega

theorem pqCanonTSplit_shift_le_ramTimeSplit (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {nIO : ℕ} (hnIO : 2 ^ 18 + 10 ≤ nIO) {counts : Fin 2 → ℕ}
    (hc0 : counts 0 ≤ min b.q_on b.q_total) (hc1 : counts 1 ≤ min q_off b.q_total) :
    2 * (pqCanonTSplit S b q_off nIO + 80 * (b.q_total + 1)) +
        16 * (pqCanonQFix S b q_off +
          counts 0 * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 0) +
          counts 1 * max (pqCanonQKind S b q_off 1) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off + pqCanonQFix S b q_off + pqCanonQFix S b q_off) + 64 ≤
      pqxdhRAMTimeSplit S b q_off nIO := by
  have h0 := pqCanonTSplit_2stage_le_ramTimeSplit S b q_off (nIO := nIO - 10) (by omega) hc0 hc1
  have h1 := mul_nIO_shift b.q_total nIO (by omega)
  have hTS : pqCanonTSplit S b q_off nIO = pqCanonTSplit S b q_off (nIO - 10) + 5000 * (b.q_total + 1) := by
    unfold pqCanonTSplit; omega
  have hRT : pqxdhRAMTimeSplit S b q_off nIO =
      pqxdhRAMTimeSplit S b q_off (nIO - 10) + 10240 * (b.q_total + 1) := by
    unfold pqxdhRAMTimeSplit _root_.MainSecurity.RAMBound.ramTime _root_.MainSecurity.RAMBound.ramQueryIOK
    omega
  omega

theorem stepFuel_add_40 {ιG : Type} {G : OracleSpec ιG}
    (w tStep : ℕ) (tStepK : List ℕ) (game : GameWireCodec G) (t : G.Domain) :
    stepFuel w (tStep + 40) (tStepK.map (· + 40)) game t =
      stepFuel w tStep tStepK game t + 40 := by
  unfold stepFuel
  cases tStepK with
  | nil => rfl
  | cons a tl =>
      have hGet : ∀ (l : List ℕ) (k : ℕ), (l.map (· + 40)).getD k (tStep + 40) = l.getD k tStep + 40 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons _ _ _ => intro k; cases k <;> simp
      have hG := hGet (a :: tl) (game.kind t)
      simp only [List.map_cons] at hG ⊢; rw [hG]; omega

/-! ## §3. Shadow-Snapshot `SnapAgree` Lockstep `CoupPure` Simulation -/

/-- Snapshot agreement between clamped (`s_c`) and unmodified shadow (`s_o`) machines. -/
@[expose] def SnapAgree (capAddr : ℕ) (s_c s_o : RAMSnapshot numRegs) : Prop :=
  (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → s_c.data.regs r = s_o.data.regs r) ∧
  (∀ a < capAddr, s_c.data.mem a = s_o.data.mem a) ∧
  (∀ a ∈ s_c.touched, a < capAddr + 1)

theorem snapAgree_refl {capAddr : ℕ} {s : RAMSnapshot numRegs}
    (hT : ∀ a ∈ s.touched, a < capAddr) : SnapAgree capAddr s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun a ha => Nat.lt_succ_of_lt (hT a ha)⟩

/-- Every non-init compiled phase of `arm2T` starts with `desPrologueN`. -/
@[expose] def HasDesPrologue (p : RAMProgram numRegs) : Prop :=
  p[0]? = some (.const rT1 1) ∧ p[1]? = some (.const rT2 0) ∧
  p[2]? = some (.load rT2 rT2) ∧ p[3]? = some (.const rT3 0)

theorem kiShcr_arm2T_hasDesPrologue (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    let hw0 := kiShcr_hw0 hw
    let F := canonKeyIndHeadlineFuels S b n
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost
    HasDesPrologue T.chDoneP ∧ HasDesPrologue T.finishP ∧ HasDesPrologue T.resumeP ∧
    HasDesPrologue T.handlePreP ∧ HasDesPrologue T.handlePostP :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem clampBody_getElem {pfxLen clampPC : ℕ} (p : RAMProgram numRegs)
    {t : ℕ} (ht : t < p.length) {k : ℕ} (hk : k < (clampInstr pfxLen clampPC p p[t]).length) :
    (clampBody pfxLen clampPC p)[((p.take t).map clampInstrLen).sum + k]? =
      some (clampInstr pfxLen clampPC p p[t])[k] := by
  unfold clampBody
  have hSplit : p = p.take t ++ p[t] :: p.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have hLen : ((p.take t).map (clampInstr pfxLen clampPC p)).flatten.length =
      ((p.take t).map clampInstrLen).sum := by
    rw [clampBody_length_gen, ← sum_map_clampInstrLen]
  have hMap : (p.map (clampInstr pfxLen clampPC p)).flatten =
      ((p.take t).map (clampInstr pfxLen clampPC p)).flatten ++
        (clampInstr pfxLen clampPC p p[t] ++
          ((p.drop (t + 1)).map (clampInstr pfxLen clampPC p)).flatten) := by
    simpa only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] using
      congrArg (fun l => (l.map (clampInstr pfxLen clampPC p)).flatten) hSplit
  rw [hMap, List.getElem?_append_right (by rw [hLen]; omega), hLen, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

private theorem clampPhase_getElem_pfx {capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {k : ℕ} (hk : k < (clampPrefix capAddr isPre isResume).length) :
    (clampPhase capAddr isPre isResume p)[k]? = some (clampPrefix capAddr isPre isResume)[k] := by
  unfold clampPhase; dsimp only
  rw [List.append_assoc, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

private theorem clampPhase_getElem_body {capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {t : ℕ} (ht : t < p.length) {k : ℕ}
    (hk : k < (clampInstr (clampPrefix capAddr isPre isResume).length
      (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length) p p[t]).length) :
    (clampPhase capAddr isPre isResume p)[
        clampOffAux (clampPrefix capAddr isPre isResume).length p t + k]? =
      some (clampInstr (clampPrefix capAddr isPre isResume).length
        (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length) p p[t])[k] := by
  unfold clampPhase; dsimp only
  set pfx := clampPrefix capAddr isPre isResume
  set clampPC := clampOffAux pfx.length p p.length
  have hIdx : pfx.length + ((p.take t).map clampInstrLen).sum + k < (pfx ++ clampBody pfx.length clampPC p).length := by
    rw [List.length_append, clampBody_length]
    have h1 := clampOffAux_succ pfx.length p ht
    have h2 := clampOffAux_le_end pfx.length p (t + 1); rw [clampOffAux_end] at h2
    have h1' : clampOffAux pfx.length p t = pfx.length + ((p.take t).map clampInstrLen).sum := rfl
    have hk' : k < clampInstrLen p[t] := by rwa [clampInstr_length] at hk
    omega
  change (pfx ++ clampBody pfx.length clampPC p ++ clampEpilogue capAddr clampPC isPre isResume)[
      pfx.length + ((p.take t).map clampInstrLen).sum + k]? = some (clampInstr pfx.length clampPC p p[t])[k]
  rw [List.getElem?_append_left hIdx, List.getElem?_append_right (by omega),
    show pfx.length + ((p.take t).map clampInstrLen).sum + k - pfx.length = ((p.take t).map clampInstrLen).sum + k by omega]
  exact clampBody_getElem p ht hk

private theorem clampPhase_getElem_epi {capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {k : ℕ}
    (hk : k < (clampEpilogue capAddr
      (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length) isPre isResume).length) :
    (clampPhase capAddr isPre isResume p)[
        clampOffAux (clampPrefix capAddr isPre isResume).length p p.length + k]? =
      some (clampEpilogue capAddr
        (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length) isPre isResume)[k] := by
  unfold clampPhase; dsimp only
  set pfx := clampPrefix capAddr isPre isResume
  set clampPC := clampOffAux pfx.length p p.length
  have hLen : (pfx ++ clampBody pfx.length clampPC p).length = clampPC := by
    dsimp only [clampPC]; rw [List.length_append, clampBody_length, clampOffAux_end]; omega
  change (pfx ++ clampBody pfx.length clampPC p ++ clampEpilogue capAddr clampPC isPre isResume)[clampPC + k]? = _
  rw [List.getElem?_append_right (by rw [hLen]; omega), hLen, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]

private def StepTouchedOK {r : ℕ} (c : RAMCfg r) : RAMStep r → Prop
  | .fault => True
  | .next c' | .halt _ c' => c.touched ⊆ c'.touched

private theorem ramStep_touched_subset {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hst : st ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    StepTouchedOK c st := by
  unfold ramStep at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst; subst hst; trivial
  · simp only [hp] at hst
    cases instr with
    | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
        simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst
        repeat' split_ifs
        all_goals first | exact Finset.Subset.refl _ | exact Finset.subset_insert _ _ | trivial
    | rand _ _ =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hst
        obtain ⟨_, _, rfl⟩ := hst; split_ifs <;> first | exact Finset.Subset.refl _ | trivial
    | query ptr len _ _ =>
        dsimp only at hst; split_ifs at hst with hF
        · rcases hD : BitCodec.decode (α := spec.Domain)
              (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | qa
          · simp [hD] at hst; subst hst; trivial
          · simp only [hD, mem_support_bind_iff] at hst; obtain ⟨_, _, hst⟩ := hst
            split_ifs at hst <;> (simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst)
            · exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
            · trivial
        · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; trivial
    | «macro» _ _ _ _ _ =>
        dsimp only [RAMMacros.none] at hst
        split_ifs at hst <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst; trivial)
    | halt _ _ =>
        dsimp only at hst
        split_ifs at hst <;> (simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst)
        · exact Finset.subset_union_left
        · trivial

theorem mem_support_of_simulateQ {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) {α : Type} (oa : OracleComp spec α) {x : α}
    (hx : x ∈ support (simulateQ impl oa)) : x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simpa using hx
  | query_bind _ _ ih =>
      rw [simulateQ_bind, mem_support_bind_iff] at hx; obtain ⟨u, _, hxu⟩ := hx
      rw [mem_support_bind_iff]; exact ⟨u, by simp, ih u hxu⟩

theorem support_simulateQ_nonempty {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty) {α : Type} (oa : OracleComp spec α) :
    (support (simulateQ impl oa)).Nonempty := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind q _ ih =>
      obtain ⟨u, hu⟩ := hNE q; obtain ⟨y, hy⟩ := ih u
      exact ⟨y, by rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨u, by simpa using hu, hy⟩⟩

private theorem ramStepWithin_det {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r} {st : RAMStep r}
    (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure st) :
    simulateQ impl (ramStepWithin (spec := spec) w RAMMacros.none T p c) =
      pure (match st with
        | .next c' => if c'.time ≤ T then .next c' else .fault
        | .halt out c' => if c'.time ≤ T then .halt out c' else .fault
        | .fault => .fault) := by
  unfold ramStepWithin; rw [hp]; simp only [hpre, ↓reduceIte, hstep, pure_bind]
  cases st with
  | fault => simp
  | next _ | halt _ _ => dsimp only; split_ifs <;> simp

theorem ramRunWithin_det_step {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {r w T fuel : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure (.next c'))
    (htime : c'.time ≤ T) :
    simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c) =
      simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c') := by
  dsimp only [ramRunWithin]; rw [simulateQ_bind, ramStepWithin_det impl hp hpre hstep]
  simp only [htime, ↓reduceIte, pure_bind]

theorem ramRunWithin_det_halt {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {r w T fuel : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r} {out : List Bool}
    (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure (.halt out c'))
    (htime : c'.time ≤ T) :
    simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c) =
      pure (some (out, c')) := by
  dsimp only [ramRunWithin]; rw [simulateQ_bind, ramStepWithin_det impl hp hpre hstep]
  simp only [htime, ↓reduceIte, pure_bind, simulateQ_pure]

theorem encode_keyIndNoneResp :
    BitCodec.encode KeyIndResponse.noneResp = [false, false] := by
  simp [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits]

theorem coupPure_refl_mem {ι : Type} {S : OracleSpec ι} {α : Type} (c : OracleComp S α) :
    CoupPure (fun x y => x = y ∧ x ∈ support c) c c :=
  ⟨(fun x => (x, x)) <$> c, by simp [Functor.map_map], by simp [Functor.map_map], fun _ hp => by
    rw [support_map, Set.mem_image] at hp; obtain ⟨_, ha, rfl⟩ := hp; exact ⟨rfl, ha⟩⟩

/-- Postcondition relating a clamped phase's halting result `(out', c_end')` to the unmodified
shadow phase's halting result `(out, c_h)`. -/
@[expose] def ClampPostRel (T capAddr : ℕ) (isPre isResume : Bool) (capVal : ℕ)
    (out' : List Bool) (c_end' : RAMCfg numRegs) (out : List Bool) (c_h : RAMCfg numRegs) : Prop :=
  c_end'.time ≤ T + 40 ∧
  c_end'.queries = c_h.queries ∧
  SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩ ∧
  (out.length ≤ capVal → out' = out) ∧
  if isResume then
    out'.length ≤ capVal ∧ (capVal < out.length → out' = [false, false])
  else if isPre then
    match out with
    | true :: _ => out' = out
    | false :: _ => (out.length ≤ capVal → out' = out) ∧ (capVal < out.length → out' = [false, false, false])
    | [] => out' = []
  else
    out'.length ≤ capVal ∧ (capVal < out.length → out' = [false, false])

/-! ### Private Deterministic Step & Lockstep Simulation Helpers -/

private theorem reg_set_eq {r : ℕ} (d : RAMData r) (i : Fin r) (v : ℕ) : (d.set i v).regs i = v := by
  simp [RAMData.set]

private theorem reg_set_ne {r : ℕ} (d : RAMData r) {i j : Fin r} (h : i ≠ j) (v : ℕ) :
    (d.set i v).regs j = d.regs j := by
  simp [RAMData.set, Function.update_of_ne h.symm]

private theorem fits_and_le_right {w a b : ℕ} (hb : Fits w b) : Fits w (a &&& b) :=
  lt_of_le_of_lt Nat.and_le_right hb

private theorem unpackWords_congr_mem {w : ℕ} {mem₁ mem₂ : ℕ → ℕ} {ptr len : ℕ}
    (h : ∀ a, ptr ≤ a → a < ptr + wordsFor w len → mem₁ a = mem₂ a) :
    unpackWords w mem₁ ptr len = unpackWords w mem₂ ptr len := by
  by_cases hw : 0 < w
  · refine List.ext_getElem (by rw [unpackWords_length hw, unpackWords_length hw]) fun i hi1 _ => ?_
    rw [unpackWords_length hw] at hi1
    rw [unpackWords_getElem hw mem₁ ptr len i hi1, unpackWords_getElem hw mem₂ ptr len i hi1]
    have hlt : i / w < wordsFor w len := by
      unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
      rw [Nat.div_lt_iff_lt_mul hw]
      have hdm := Nat.div_add_mod (len + w - 1) w; have hmod := Nat.mod_lt (len + w - 1) hw
      rw [Nat.mul_comm] at hdm; omega
    rw [h (ptr + i / w) (Nat.le_add_right _ _) (Nat.add_lt_add_left hlt ptr)]
  · have hw0 : w = 0 := by omega
    subst hw0; simp [unpackWords, wordsFor]

private theorem unpackWords_zero_k {w k : ℕ} (hw : 64 ≤ w) (hk : k ≤ 3) (mem : ℕ → ℕ)
    (addr : ℕ) (h0 : mem addr = 0) :
    unpackWords w mem addr k = List.replicate k false := by
  have hw0 : 0 < w := by omega
  refine List.ext_getElem (by rw [unpackWords_length hw0, List.length_replicate]) fun i hi1 _ => ?_
  rw [unpackWords_length hw0] at hi1
  rw [unpackWords_getElem hw0 mem addr k i hi1, Nat.div_eq_of_lt (by omega), Nat.add_zero, h0,
    Nat.zero_testBit, List.getElem_replicate]

private theorem unpackWords_head_bit {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (ptr len : ℕ)
    (hlen : 0 < len) :
    (unpackWords w mem ptr len)[0]'(by rw [unpackWords_length hw]; exact hlen) =
      decide (mem ptr &&& 1 = 1) := by
  rw [unpackWords_getElem hw mem ptr len 0 hlen, Nat.zero_div, Nat.add_zero, Nat.zero_mod,
    Nat.testBit_zero, Nat.and_one_is_mod]

private theorem unpackWords_writeWords_zero_cons {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (bs : List Bool) :
    unpackWords w (writeWords mem 0 (bs.length :: packBits w bs)) 1 bs.length = bs := by
  rw [writeWords_cons]
  exact Computational.Proofs.WordRAM.Compile.QueryG.unpackWords_writeWords_packBits
    hw (Function.update mem 0 bs.length) 1 bs

private theorem desPrologue_regs_eq {r1 r2 : Fin numRegs → ℕ} {m1 m2 : ℕ → ℕ} {capAddr : ℕ}
    (h0 : 0 < capAddr) (hReg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r1 r = r2 r)
    (hMem : ∀ a < capAddr, m1 a = m2 a) :
    ((({ regs := r1, mem := m1 } : RAMData numRegs).set rT1 1).set rT2 0 |>.set rT2 (m1 0) |>.set rT3 0).regs =
    ((({ regs := r2, mem := m2 } : RAMData numRegs).set rT1 1).set rT2 0 |>.set rT2 (m2 0) |>.set rT3 0).regs := by
  funext r; simp only [RAMData.set, Function.update_apply]
  split_ifs with h3 h2 h1 <;> first | rfl | exact hMem 0 h0 | exact hReg r h1 h2 h3

private theorem tch_ins_lt {capAddr a : ℕ} {S : Finset ℕ} (ha : a < capAddr + 1)
    (hS : ∀ x ∈ S, x < capAddr + 1) : ∀ x ∈ insert a S, x < capAddr + 1 := fun x hx =>
  (Finset.mem_insert.1 hx).elim (fun h => h ▸ ha) (hS x)

private theorem reg_set_other3 {d : RAMData numRegs} {r₀ : Fin numRegs} {v : ℕ} {f : Fin numRegs → ℕ}
    (h : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → d.regs r = f r)
    (hr₀ : r₀ = rT1 ∨ r₀ = rT2 ∨ r₀ = rT3 := by decide) :
    ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → (d.set r₀ v).regs r = f r := fun r h1 h2 h3 => by
  rcases hr₀ with rfl | rfl | rfl <;> [rw [reg_set_ne _ h1.symm]; rw [reg_set_ne _ h2.symm]; rw [reg_set_ne _ h3.symm]]
  all_goals exact h r h1 h2 h3

section SyncHelpers

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))

private abbrev simR {r : ℕ} (w T fuel : ℕ) (p : RAMProgram r) (c : RAMCfg r) :=
  simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c)

private theorem ramRunWithin_touched_subset {r w T : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) {out : List Bool} {c_h : RAMCfg r},
      some (out, c_h) ∈ support (simR impl w T fuel p c) → c.touched ⊆ c_h.touched
  | 0, _, _, _, h => by simp [simR, ramRunWithin] at h
  | fuel + 1, c, _, _, h => by
      dsimp only [simR, ramRunWithin] at h; rw [simulateQ_bind, mem_support_bind_iff] at h
      obtain ⟨st, hst, hcont⟩ := h
      have hst' := mem_support_of_simulateQ impl _ hst
      have hSub : StepTouchedOK c st := by
        unfold ramStepWithin at hst'
        rcases hp : p[c.pc]? with _ | instr
        · simp [hp] at hst'; subst hst'; trivial
        · simp only [hp] at hst'; split_ifs at hst' with hPre
          · rw [mem_support_bind_iff] at hst'; obtain ⟨s0, hs0, hs1⟩ := hst'
            have htm := ramStep_touched_subset hs0
            cases s0 with
            | fault => simp at hs1; subst hs1; trivial
            | next _ | halt _ _ =>
                dsimp only at hs1; split_ifs at hs1 <;> (simp at hs1; subst hs1; first | exact htm | trivial)
          · simp at hst'; subst hst'; trivial
      cases st with
      | fault => simp at hcont
      | halt _ _ =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont
          obtain ⟨_, rfl⟩ := hcont; exact hSub
      | next c' => exact Finset.Subset.trans hSub (ramRunWithin_touched_subset fuel c' hcont)

section DetSteps

variable {r w T fuel pc tm qr : ℕ} {p : RAMProgram r} {d : RAMData r} {tch : Finset ℕ}

private theorem det_const {reg : Fin r} {v : ℕ} (hp : p[pc]? = some (.const reg v))
    (hFit : Fits w v) (ht : tm + 1 ≤ T) :
    simR impl w T (fuel + 1) p ⟨pc, d, tm, qr, tch⟩ = simR impl w T fuel p ⟨pc + 1, d.set reg v, tm + 1, qr, tch⟩ :=
  ramRunWithin_det_step impl hp (by dsimp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hp]; dsimp only; rw [ite_eq_left hFit]) ht

private theorem det_copy {reg s : Fin r} (hp : p[pc]? = some (.copy reg s)) (ht : tm + 1 ≤ T) :
    simR impl w T (fuel + 1) p ⟨pc, d, tm, qr, tch⟩ = simR impl w T fuel p ⟨pc + 1, d.set reg (d.regs s), tm + 1, qr, tch⟩ :=
  ramRunWithin_det_step impl hp (by dsimp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hp]) ht

private theorem det_bin_and {reg i j : Fin r} (hp : p[pc]? = some (.bin .and reg i j))
    (hFit : Fits w (d.regs i &&& d.regs j)) (ht : tm + 1 ≤ T) :
    simR impl w T (fuel + 1) p ⟨pc, d, tm, qr, tch⟩ = simR impl w T fuel p ⟨pc + 1, d.set reg (d.regs i &&& d.regs j), tm + 1, qr, tch⟩ :=
  ramRunWithin_det_step impl hp (by dsimp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hp]; dsimp only [RAMBinOp.eval]; rw [ite_eq_left hFit]) ht

private theorem det_load {reg a : Fin r} (hp : p[pc]? = some (.load reg a)) (ht : tm + 1 ≤ T) :
    simR impl w T (fuel + 1) p ⟨pc, d, tm, qr, tch⟩ =
      simR impl w T fuel p ⟨pc + 1, d.set reg (d.mem (d.regs a)), tm + 1, qr, insert (d.regs a) tch⟩ :=
  ramRunWithin_det_step impl hp (by dsimp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hp]) ht

private theorem det_store {a s : Fin r} (hp : p[pc]? = some (.store a s)) (ht : tm + 1 ≤ T) :
    simR impl w T (fuel + 1) p ⟨pc, d, tm, qr, tch⟩ =
      simR impl w T fuel p ⟨pc + 1, ⟨d.regs, Function.update d.mem (d.regs a) (d.regs s)⟩, tm + 1, qr, insert (d.regs a) tch⟩ :=
  ramRunWithin_det_step impl hp (by dsimp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hp]) ht

private theorem det_jump {t : ℕ} (hp : p[pc]? = some (.jump t)) (ht : tm + 1 ≤ T) :
    simR impl w T (fuel + 1) p ⟨pc, d, tm, qr, tch⟩ = simR impl w T fuel p ⟨t, d, tm + 1, qr, tch⟩ :=
  ramRunWithin_det_step impl hp (by dsimp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hp]) ht

private theorem det_branch_eq {i j : Fin r} {t : ℕ} (hp : p[pc]? = some (.branch (.eq i j) t)) (ht : tm + 1 ≤ T) :
    simR impl w T (fuel + 1) p ⟨pc, d, tm, qr, tch⟩ =
      simR impl w T fuel p ⟨if d.regs i = d.regs j then t else pc + 1, d, tm + 1, qr, tch⟩ :=
  ramRunWithin_det_step impl hp (by dsimp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hp]; dsimp only; simp only [decide_eq_true_eq]) ht

private theorem det_branch_lt {i j : Fin r} {t : ℕ} (hp : p[pc]? = some (.branch (.lt i j) t)) (ht : tm + 1 ≤ T) :
    simR impl w T (fuel + 1) p ⟨pc, d, tm, qr, tch⟩ =
      simR impl w T fuel p ⟨if d.regs i < d.regs j then t else pc + 1, d, tm + 1, qr, tch⟩ :=
  ramRunWithin_det_step impl hp (by dsimp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hp]; dsimp only; simp only [decide_eq_true_eq]) ht

end DetSteps

private abbrev RegAg3 (r₁ r₂ : Fin numRegs → ℕ) : Prop := ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r₁ r = r₂ r
private abbrev MemAg (capAddr : ℕ) (m₁ m₂ : ℕ → ℕ) : Prop := ∀ a < capAddr, m₁ a = m₂ a
private abbrev TchLt (capAddr : ℕ) (tch : Finset ℕ) : Prop := ∀ a ∈ tch, a < capAddr + 1
private abbrev HaltsLt (w T capAddr fuel : ℕ) (p : RAMProgram numRegs) (c : RAMCfg numRegs) : Prop :=
  ∀ o ∈ support (simR impl w T fuel p c), ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr

private theorem exec_halt_stub {w T capAddr : ℕ} {isPre isResume : Bool} (p : RAMProgram numRegs)
    {c_p : RAMCfg numRegs} {ptr len : Fin numRegs}
    (hPcLt : c_p.pc < p.length) (hInst : p[c_p.pc] = .halt ptr len)
    (hTimeH : c_p.time + 1 + wordsFor w (c_p.data.regs len) ≤ T)
    {fb pTime : ℕ} (hfb : 4 ≤ fb) (hPTime : pTime ≤ 14) (mem_b : ℕ → ℕ) (tch_b : Finset ℕ) :
    let pfx := clampPrefix capAddr isPre isResume
    let clampPC := clampOffAux pfx.length p p.length
    ∃ d1 : RAMData numRegs,
      d1.regs rT1 = c_p.data.regs ptr ∧ d1.regs rT2 = c_p.data.regs len ∧
      RegAg3 d1.regs c_p.data.regs ∧ d1.mem = mem_b ∧
      simR impl w (T + 40) fb (clampPhase capAddr isPre isResume p)
        ⟨clampOffAux pfx.length p c_p.pc, ⟨c_p.data.regs, mem_b⟩, c_p.time + pTime, c_p.queries, tch_b⟩ =
      simR impl w (T + 40) (fb - 4) (clampPhase capAddr isPre isResume p)
        ⟨clampPC, d1, c_p.time + pTime + 4, c_p.queries, tch_b⟩ := by
  intro pfx clampPC
  let tmp : Fin numRegs := if len = rT3 then rT1 else rT3
  have hStub := fun k (hk : k < 4) =>
    clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre) (isResume := isResume) p hPcLt
      (k := k) (by rw [clampInstr_length, hInst]; exact hk)
  have hTmpNe2 : tmp ≠ rT2 := by dsimp [tmp]; split_ifs <;> decide
  have hTmpNeLen : tmp ≠ len := by dsimp [tmp]; split_ifs with h <;> [rw [h]; exact Ne.symm h]; decide
  have hS0 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc]? = some (.copy tmp ptr) := by
    dsimp [tmp]; split_ifs with h <;> simpa [hInst, clampInstr, h] using hStub 0 (by decide)
  have hS1 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 1]? = some (.copy rT2 len) := by
    by_cases h : len = rT3 <;> simpa [hInst, clampInstr, h] using hStub 1 (by decide)
  have hS2 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 2]? = some (.copy rT1 tmp) := by
    dsimp [tmp]; split_ifs with h <;> simpa [hInst, clampInstr, h] using hStub 2 (by decide)
  have hS3 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 3]? = some (.jump clampPC) := by
    by_cases h : len = rT3 <;> simpa [hInst, clampInstr, h] using hStub 3 (by decide)
  set d0 : RAMData numRegs := ⟨c_p.data.regs, mem_b⟩
  set d1 := ((d0.set tmp (d0.regs ptr)).set rT2 ((d0.set tmp (d0.regs ptr)).regs len)).set rT1
    (((d0.set tmp (d0.regs ptr)).set rT2 ((d0.set tmp (d0.regs ptr)).regs len)).regs tmp)
  refine ⟨d1, by dsimp only [d1]; rw [reg_set_eq, reg_set_ne _ hTmpNe2.symm, reg_set_eq],
    by dsimp only [d1]; rw [reg_set_ne _ (by decide), reg_set_eq, reg_set_ne _ hTmpNeLen],
    reg_set_other3 (reg_set_other3 (reg_set_other3 (fun _ _ _ _ => rfl) (by dsimp [tmp]; split_ifs <;> simp))), rfl, ?_⟩
  rw [show fb = (fb - 4) + 1 + 1 + 1 + 1 by omega,
    det_copy impl hS0 (by omega), det_copy impl hS1 (by omega), det_copy impl hS2 (by omega), det_jump impl hS3 (by omega)]
  rfl

private theorem exec_epilogue_zero_halt {w T capAddr pc0 fb k tm qr : ℕ} {p : RAMProgram numRegs}
    {d : RAMData numRegs} {tch : Finset ℕ} {c_p : RAMCfg numRegs}
    (hw64 : 64 ≤ w) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hCapFit : Fits w (capAddr + 1))
    (hfb : 5 ≤ fb) (hTime : tm + 6 ≤ T + 40)
    (hI0 : p[pc0]? = some (.const rT1 capAddr)) (hI1 : p[pc0 + 1]? = some (.const rT3 0))
    (hI2 : p[pc0 + 2]? = some (.store rT1 rT3)) (hI3 : p[pc0 + 3]? = some (.const rT2 k))
    (hI4 : p[pc0 + 4]? = some (.halt rT1 rT2))
    (hReg : RegAg3 d.regs c_p.data.regs) (hMem : MemAg capAddr d.mem c_p.data.mem) (hTch : TchLt capAddr tch) :
    ∃ c_end',
      simR impl w (T + 40) fb p ⟨pc0, d, tm, qr, tch⟩ = pure (some (List.replicate k false, c_end')) ∧
      c_end'.time ≤ T + 40 ∧ c_end'.queries = qr ∧
      SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_p.data, c_p.touched⟩ := by
  have hFitSmall : ∀ v ≤ 3, Fits w v := fun _ hv =>
    lt_of_le_of_lt hv (lt_of_lt_of_le (by decide : 3 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64))
  have hWordsK : wordsFor w k = 1 := by
    unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [show fb = (fb - 5) + 1 + 1 + 1 + 1 + 1 by omega,
    det_const impl hI0 (lt_trans (Nat.lt_succ_self _) hCapFit) (by omega),
    det_const impl hI1 (hFitSmall 0 (by decide)) (by omega),
    det_store impl hI2 (by omega), det_const impl hI3 (hFitSmall k hk3) (by omega)]
  have hS1 : ((d.set rT1 capAddr).set rT3 0).regs rT1 = capAddr := by rw [reg_set_ne _ (by decide), reg_set_eq]
  simp only [hS1, reg_set_eq]
  set dEnd : RAMData numRegs :=
    (RAMData.mk ((d.set rT1 capAddr).set rT3 0).regs (Function.update d.mem capAddr 0)).set rT2 k
  set cEnd : RAMCfg numRegs :=
    ⟨pc0 + 4, dEnd, tm + 1 + 1 + 1 + 1 + 1 + wordsFor w k, qr, insert capAddr tch ∪ Finset.Ico capAddr (capAddr + 1)⟩
  have hHalt : ramStep (spec := spec) w RAMMacros.none p ⟨pc0 + 4, dEnd, tm + 1 + 1 + 1 + 1, qr, insert capAddr tch⟩ =
      pure (.halt (List.replicate k false) cEnd) := by
    unfold ramStep; rw [hI4]; dsimp only [cEnd, dEnd]; rw [reg_set_ne _ (by decide), hS1, reg_set_eq, hWordsK, ite_eq_left hCapFit]
    rw [unpackWords_zero_k hw64 hk3 _ capAddr (by dsimp [RAMData.set]; exact Function.update_self ..)]
  refine ⟨cEnd, ramRunWithin_det_halt impl hI4
    (by dsimp only [ramInstrPreCost]; rw [reg_set_eq, hWordsK]; omega) hHalt (by dsimp only [cEnd]; rw [hWordsK]; omega),
    by dsimp [cEnd]; rw [hWordsK]; omega, rfl, reg_set_other3 (reg_set_other3 (reg_set_other3 hReg)),
    fun a ha => by dsimp [cEnd, dEnd, RAMData.set]; rw [Function.update_of_ne (by omega), hMem a ha],
    fun a ha => (Finset.mem_union.1 ha).elim (tch_ins_lt (by omega) hTch a) fun h2 => by simp only [Finset.mem_Ico] at h2; omega⟩

private theorem exec_epilogue_pass_halt {w T capAddr fb pc tm qr : ℕ} {p : RAMProgram numRegs}
    {d : RAMData numRegs} {tch : Finset ℕ} {c_p : RAMCfg numRegs} {ptr len : Fin numRegs}
    (hfb : 1 ≤ fb) (hHaltI : p[pc]? = some (.halt rT1 rT2))
    (hR1 : d.regs rT1 = c_p.data.regs ptr) (hR2 : d.regs rT2 = c_p.data.regs len)
    (hFitH : Fits w (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)))
    (hTime : tm + 1 + wordsFor w (c_p.data.regs len) ≤ T + 40)
    (hReg : RegAg3 d.regs c_p.data.regs) (hMem : MemAg capAddr d.mem c_p.data.mem) (hTch : TchLt capAddr tch)
    (hTchOut : ∀ a ∈ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)), a < capAddr) :
    ∃ c_end',
      simR impl w (T + 40) fb p ⟨pc, d, tm, qr, tch⟩ =
        pure (some (unpackWords w c_p.data.mem (c_p.data.regs ptr) (c_p.data.regs len), c_end')) ∧
      c_end'.time ≤ T + 40 ∧ c_end'.queries = qr ∧
      SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_p.data, c_p.touched⟩ := by
  have hOutAg := unpackWords_congr_mem (w := w) (ptr := c_p.data.regs ptr) (len := c_p.data.regs len)
    fun a h1 h2 => hMem a (hTchOut a (Finset.mem_Ico.2 ⟨h1, h2⟩))
  set cEnd : RAMCfg numRegs := ⟨pc, d, tm + 1 + wordsFor w (c_p.data.regs len), qr,
    tch ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len))⟩
  rw [show fb = (fb - 1) + 1 by omega]
  exact ⟨cEnd, ramRunWithin_det_halt impl hHaltI (by dsimp [ramInstrPreCost]; rw [hR2]; omega)
    (by unfold ramStep; rw [hHaltI]; dsimp only [cEnd]; rw [hR1, hR2, ite_eq_left hFitH, hOutAg]) hTime,
    hTime, rfl, hReg, hMem, fun a ha => (Finset.mem_union.1 ha).elim (hTch a) fun h2 => Nat.lt_succ_of_lt (hTchOut a h2)⟩

local macro "cl_epi" h:ident n:num : tactic =>
  `(tactic| simpa [clampEpilogue] using $h $n (by simp [clampEpilogue]))

/-- Deterministic execution of the 4-instruction `.halt` stub + `clampEpilogue`. -/
private theorem clampEpilogue_exec {w T capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {capVal : ℕ}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hCapGe : 2 ^ 10 ≤ capVal)
    (hCapRes : isResume = true → capVal = 2 ^ 15)
    {c_p : RAMCfg numRegs} {ptr len : Fin numRegs}
    (hPcLt : c_p.pc < p.length) (hInst : p[c_p.pc] = .halt ptr len)
    (hFitH : Fits w (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)))
    (hTimeH : c_p.time + 1 + wordsFor w (c_p.data.regs len) ≤ T)
    {fb pTime : ℕ} (hfb : 26 ≤ fb) (hPTime : pTime ≤ 14)
    {mem_b : ℕ → ℕ} {tch_b : Finset ℕ}
    (hMemAg : MemAg capAddr mem_b c_p.data.mem) (hMemCap : isResume = false → mem_b capAddr = capVal) (hTchB : TchLt capAddr tch_b)
    (hTchOut : ∀ a ∈ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)), a < capAddr) :
    let pfx := clampPrefix capAddr isPre isResume
    let out := unpackWords w c_p.data.mem (c_p.data.regs ptr) (c_p.data.regs len)
    let c_h : RAMCfg numRegs :=
      ⟨c_p.pc, c_p.data, c_p.time + 1 + wordsFor w (c_p.data.regs len), c_p.queries,
        c_p.touched ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len))⟩
    ∃ out' c_end',
      simR impl w (T + 40) fb (clampPhase capAddr isPre isResume p)
        ⟨clampOffAux pfx.length p c_p.pc, ⟨c_p.data.regs, mem_b⟩, c_p.time + pTime, c_p.queries, tch_b⟩ =
        pure (some (out', c_end')) ∧
      ClampPostRel T capAddr isPre isResume capVal out' c_end' out c_h := by
  intro pfx out c_h
  let clampPC := clampOffAux pfx.length p p.length
  have hw0 : 0 < w := by omega
  have hFitSmall : ∀ k ≤ 2 ^ 15, Fits w k := fun _ hk =>
    lt_of_le_of_lt hk (lt_of_lt_of_le (by decide : 2 ^ 15 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64))
  have hOutLen : out.length = c_p.data.regs len := unpackWords_length hw0 _ _ _
  have hCapFit0 : Fits w capAddr := lt_trans (Nat.lt_succ_self _) hCapFit
  obtain ⟨d1, hd1Ptr, hd1Len, hd1Other, hd1Mem, hStubStep⟩ :=
    exec_halt_stub impl p hPcLt hInst hTimeH (fb := fb) (by omega) hPTime mem_b tch_b
  rw [hStubStep]; set fb1 := fb - 4; set ph := clampPhase capAddr isPre isResume p
  have hEpi := fun k (hk : k < (clampEpilogue capAddr clampPC isPre isResume).length) =>
    clampPhase_getElem_epi (capAddr := capAddr) (isPre := isPre) (isResume := isResume) p hk
  have hZero : ∀ (k fb' tm : ℕ) (d : RAMData numRegs) {pc0 : ℕ} {tch : Finset ℕ},
      1 ≤ k → k ≤ 3 → 5 ≤ fb' → tm + 6 ≤ T + 40 →
      ph[pc0]? = some (.const rT1 capAddr) → ph[pc0 + 1]? = some (.const rT3 0) →
      ph[pc0 + 2]? = some (.store rT1 rT3) → ph[pc0 + 3]? = some (.const rT2 k) →
      ph[pc0 + 4]? = some (.halt rT1 rT2) →
      RegAg3 d.regs c_p.data.regs → MemAg capAddr d.mem c_p.data.mem → TchLt capAddr tch →
      ∃ c_end', simR impl w (T + 40) fb' ph ⟨pc0, d, tm, c_p.queries, tch⟩ = pure (some (List.replicate k false, c_end')) ∧
        c_end'.time ≤ T + 40 ∧ c_end'.queries = c_p.queries ∧ SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_p.data, c_p.touched⟩ :=
    fun _ _ _ _ {_} {_} hk1 hk3 hfb' ht h0 h1 h2 h3 h4 hR hM hT =>
      exec_epilogue_zero_halt impl (T := T) (c_p := c_p) hw64 hk1 hk3 hCapFit hfb' ht h0 h1 h2 h3 h4 hR hM hT
  have hPass : ∀ (fb' tm : ℕ) (d : RAMData numRegs) {pc : ℕ} {tch : Finset ℕ},
      1 ≤ fb' → ph[pc]? = some (.halt rT1 rT2) → d.regs rT1 = c_p.data.regs ptr → d.regs rT2 = c_p.data.regs len →
      tm + 1 + wordsFor w (c_p.data.regs len) ≤ T + 40 →
      RegAg3 d.regs c_p.data.regs → MemAg capAddr d.mem c_p.data.mem → TchLt capAddr tch →
      ∃ c_end', simR impl w (T + 40) fb' ph ⟨pc, d, tm, c_p.queries, tch⟩ = pure (some (out, c_end')) ∧
        c_end'.time ≤ T + 40 ∧ c_end'.queries = c_p.queries ∧ SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_p.data, c_p.touched⟩ :=
    fun _ _ _ {_} {_} hfb' hH h1 h2 ht hR hM hT => exec_epilogue_pass_halt impl (T := T) (c_p := c_p) hfb' hH h1 h2 hFitH ht hR hM hT hTchOut
  cases isResume with
  | true =>
      have hCapEq : capVal = 2 ^ 15 := hCapRes rfl
      rw [show fb1 = (fb1 - 2) + 1 + 1 by omega,
        det_const impl (by cl_epi hEpi 0) (hFitSmall _ le_rfl) (by omega), det_branch_lt impl (by cl_epi hEpi 1) (by omega)]
      have hR2 : (d1.set rT3 (2 ^ 15)).regs rT2 = c_p.data.regs len := by rw [reg_set_ne _ (by decide), hd1Len]
      have hR1 : (d1.set rT3 (2 ^ 15)).regs rT1 = c_p.data.regs ptr := by rw [reg_set_ne _ (by decide), hd1Ptr]
      simp only [reg_set_eq, hR2]
      by_cases hGt : 2 ^ 15 < c_p.data.regs len
      · simp only [hGt, ↓reduceIte]
        obtain ⟨cEnd, hRun, hTm, hQ, hAg⟩ := hZero 2 (fb1 - 2) (c_p.time + pTime + 4 + 1 + 1) (d1.set rT3 (2 ^ 15))
          (by decide) (by decide) (by omega) (by omega)
          (by cl_epi hEpi 3) (by cl_epi hEpi 4) (by cl_epi hEpi 5) (by cl_epi hEpi 6) (by cl_epi hEpi 7)
          (reg_set_other3 hd1Other) (fun a ha => hd1Mem ▸ hMemAg a ha) hTchB
        exact ⟨[false, false], cEnd, hRun, hTm, hQ, hAg, fun _ => by omega,
          by change [false, false].length ≤ capVal ∧ _; exact ⟨by simp; omega, fun _ => rfl⟩⟩
      · simp only [hGt, ↓reduceIte]
        obtain ⟨cEnd, hRun, hTm, hQ, hAg⟩ := hPass (fb1 - 2) (c_p.time + pTime + 4 + 1 + 1) (d1.set rT3 (2 ^ 15))
          (by omega) (by cl_epi hEpi 2) hR1 hR2 (by omega)
          (reg_set_other3 hd1Other) (fun a ha => hd1Mem ▸ hMemAg a ha) hTchB
        exact ⟨out, cEnd, hRun, hTm, hQ, hAg, fun _ => rfl,
          by change out.length ≤ capVal ∧ _; exact ⟨by omega, fun _ => by omega⟩⟩
  | false =>
      have hCapM : mem_b capAddr = capVal := hMemCap rfl
      have hE : ph[clampPC]? = some (.const rT3 capAddr) ∧ ph[clampPC + 1]? = some (.load rT3 rT3) ∧
          ph[clampPC + 2]? = some (.branch (.lt rT3 rT2) (clampPC + 4)) ∧ ph[clampPC + 3]? = some (.halt rT1 rT2) := by
        cases isPre <;> refine ⟨by cl_epi hEpi 0, by cl_epi hEpi 1, by cl_epi hEpi 2, by cl_epi hEpi 3⟩
      rw [show fb1 = (fb1 - 3) + 1 + 1 + 1 by omega, det_const impl hE.1 hCapFit0 (by omega), det_load impl hE.2.1 (by omega)]
      simp only [reg_set_eq, show (d1.set rT3 capAddr).mem capAddr = capVal by dsimp [RAMData.set]; rw [hd1Mem, hCapM]]
      rw [det_branch_lt impl hE.2.2.1 (by omega)]
      set d2 := (d1.set rT3 capAddr).set rT3 capVal
      have hR2 : d2.regs rT2 = c_p.data.regs len := by dsimp only [d2]; rw [reg_set_ne _ (by decide), reg_set_ne _ (by decide), hd1Len]
      have hR1 : d2.regs rT1 = c_p.data.regs ptr := by dsimp only [d2]; rw [reg_set_ne _ (by decide), reg_set_ne _ (by decide), hd1Ptr]
      have hD2Other : RegAg3 d2.regs c_p.data.regs := reg_set_other3 (reg_set_other3 hd1Other)
      simp only [show d2.regs rT3 = capVal from reg_set_eq _ _ _, hR2]
      by_cases hGt : capVal < c_p.data.regs len
      · simp only [hGt, ↓reduceIte]
        cases isPre with
        | false =>
            obtain ⟨cEnd, hRun, hTm, hQ, hAg⟩ := hZero 2 (fb1 - 3) (c_p.time + pTime + 4 + 1 + 1 + 1) d2
              (by decide) (by decide) (by omega) (by omega)
              (by cl_epi hEpi 4) (by cl_epi hEpi 5) (by cl_epi hEpi 6) (by cl_epi hEpi 7) (by cl_epi hEpi 8)
              hD2Other (fun a ha => hd1Mem ▸ hMemAg a ha) (tch_ins_lt (Nat.lt_succ_self capAddr) hTchB)
            exact ⟨[false, false], cEnd, hRun, hTm, hQ, hAg, fun _ => by omega,
              by change [false, false].length ≤ capVal ∧ _; exact ⟨by simp; omega, fun _ => rfl⟩⟩
        | true =>
            have hWPos : 1 ≤ wordsFor w (c_p.data.regs len) := by
              unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
            have hPtrLtCap : c_p.data.regs ptr < capAddr := hTchOut _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
            rw [show fb1 - 3 = (fb1 - 9) + 1 + 1 + 1 + 1 + 1 + 1 by omega,
              det_const impl (by cl_epi hEpi 4) hCapFit0 (by omega), det_store impl (by cl_epi hEpi 5) (by omega)]
            have hC5b : (d2.set rT3 capAddr).regs rT2 = c_p.data.regs len := by rw [reg_set_ne _ (by decide), hR2]
            have hC5c : (d2.set rT3 capAddr).regs rT1 = c_p.data.regs ptr := by rw [reg_set_ne _ (by decide), hR1]
            simp only [reg_set_eq, hC5b]
            set d5 : RAMData numRegs := ⟨(d2.set rT3 capAddr).regs, Function.update mem_b capAddr (c_p.data.regs len)⟩
            rw [show RAMData.mk (d2.set rT3 capAddr).regs (Function.update (d2.set rT3 capAddr).mem capAddr (c_p.data.regs len)) = d5 by
                  dsimp [d5, d2, RAMData.set]; rw [hd1Mem],
                det_load impl (by cl_epi hEpi 6) (by omega)]
            have hD5MemPtr : d5.mem (c_p.data.regs ptr) = c_p.data.mem (c_p.data.regs ptr) := by
              dsimp [d5]; rw [Function.update_of_ne (by omega), hMemAg _ hPtrLtCap]
            simp only [show d5.regs rT1 = c_p.data.regs ptr from hC5c, hD5MemPtr]
            rw [det_const impl (by cl_epi hEpi 7) (hFitSmall 1 (by decide)) (by omega)]
            set d7 := (d5.set rT3 (c_p.data.mem (c_p.data.regs ptr))).set rT2 1
            have hD7R3 : d7.regs rT3 = c_p.data.mem (c_p.data.regs ptr) := by dsimp only [d7]; rw [reg_set_ne _ (by decide), reg_set_eq]
            have hD7R2 : d7.regs rT2 = 1 := reg_set_eq _ _ _
            rw [det_bin_and impl (by cl_epi hEpi 8) (by rw [hD7R3, hD7R2]; exact fits_and_le_right (hFitSmall 1 (by decide))) (by omega),
              hD7R3, hD7R2, det_branch_eq impl (by cl_epi hEpi 9) (by omega)]
            set d8 := d7.set rT3 (c_p.data.mem (c_p.data.regs ptr) &&& 1)
            have hD8Other : RegAg3 d8.regs c_p.data.regs :=
              reg_set_other3 (reg_set_other3 (reg_set_other3 (reg_set_other3 hD2Other)))
            have hD8MemAg : MemAg capAddr d8.mem c_p.data.mem := fun a ha => by
              dsimp [d8, d7, d5, RAMData.set]; rw [Function.update_of_ne (by omega), hMemAg a ha]
            have hTchMid := tch_ins_lt (by omega : c_p.data.regs ptr < capAddr + 1)
              (tch_ins_lt (Nat.lt_succ_self capAddr) (tch_ins_lt (Nat.lt_succ_self capAddr) hTchB))
            simp only [show d8.regs rT3 = c_p.data.mem (c_p.data.regs ptr) &&& 1 from reg_set_eq _ _ _,
              show d8.regs rT2 = 1 by dsimp only [d8]; rw [reg_set_ne _ (by decide), hD7R2]]
            have hHead := unpackWords_head_bit hw0 c_p.data.mem (c_p.data.regs ptr) (c_p.data.regs len) (by omega)
            by_cases hBit : c_p.data.mem (c_p.data.regs ptr) &&& 1 = 1
            · simp only [hBit, ↓reduceIte]
              rw [show fb1 - 9 = (fb1 - 11) + 1 + 1 by omega,
                det_const impl (by cl_epi hEpi 15) hCapFit0 (by omega), det_load impl (by cl_epi hEpi 16) (by omega)]
              simp only [reg_set_eq, show (d8.set rT3 capAddr).mem capAddr = c_p.data.regs len from Function.update_self ..]
              obtain ⟨cEnd, hRun, hTm, hQ, hAg⟩ := hPass (fb1 - 11) (c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
                ((d8.set rT3 capAddr).set rT2 (c_p.data.regs len)) (by omega) (by cl_epi hEpi 17)
                (by dsimp only [d8, d7]; rw [reg_set_ne _ (by decide), reg_set_ne _ (by decide), reg_set_ne _ (by decide),
                      reg_set_ne _ (by decide), reg_set_ne _ (by decide), hC5c])
                (reg_set_eq _ _ _) (by omega) (reg_set_other3 (reg_set_other3 hD8Other))
                hD8MemAg (tch_ins_lt (Nat.lt_succ_self capAddr) hTchMid)
              refine ⟨out, cEnd, hRun, hTm, hQ, hAg, fun _ => rfl, ?_⟩
              rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
              cases hOut : out with
              | nil => rfl
              | cons b0 _ => have hb0 : b0 = true := by simp only [hBit, decide_true] at hHead; simpa [out, hOut] using hHead
                             subst hb0; rfl
            · simp only [hBit, ↓reduceIte]
              obtain ⟨cEnd, hRun, hTm, hQ, hAg⟩ := hZero 3 (fb1 - 9) (c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) d8
                (by decide) (by decide) (by omega) (by omega)
                (by cl_epi hEpi 10) (by cl_epi hEpi 11) (by cl_epi hEpi 12) (by cl_epi hEpi 13) (by cl_epi hEpi 14) hD8Other hD8MemAg hTchMid
              refine ⟨[false, false, false], cEnd, hRun, hTm, hQ, hAg, fun _ => by omega, ?_⟩
              rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
              cases hOut : out with
              | nil => exfalso; rw [hOut] at hOutLen; simp at hOutLen; omega
              | cons b0 _ =>
                  have hb0 : b0 = false := by simp only [hBit, decide_false] at hHead; simpa [out, hOut] using hHead
                  subst hb0; rw [hOut] at hOutLen; exact ⟨fun _ => by omega, fun _ => rfl⟩
      · simp only [hGt, ↓reduceIte]
        obtain ⟨cEnd, hRun, hTm, hQ, hAg⟩ := hPass (fb1 - 3) (c_p.time + pTime + 4 + 1 + 1 + 1) d2
          (by omega) hE.2.2.2 hR1 hR2 (by omega) hD2Other
          (fun a ha => hd1Mem ▸ hMemAg a ha) (tch_ins_lt (Nat.lt_succ_self capAddr) hTchB)
        refine ⟨out, cEnd, hRun, hTm, hQ, hAg, fun _ => rfl, ?_⟩
        cases isPre with
        | false => change out.length ≤ capVal ∧ _; exact ⟨by omega, fun _ => by omega⟩
        | true =>
            rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
            cases hOut : out with
            | nil => rfl
            | cons b0 _ => rw [hOut] at hOutLen; cases b0 <;> [exact ⟨fun _ => rfl, fun _ => by omega⟩; rfl]

/-- Deterministic execution of the 15-instruction `clampPrefix` (`isResume = false`). -/
private theorem clampPrefix_exec {S : Setup} {w T capAddr : ℕ} {isPre : Bool}
    (p : RAMProgram numRegs) (t : KeyIndQuery S) (d₀ : RAMData numRegs) (tch₀ : Finset ℕ)
    (hw64 : 64 ≤ w) (hCapFit0 : Fits w capAddr)
    (hUnp : unpackWords w d₀.mem 1 (BitCodec.encode t).length = BitCodec.encode t) :
    let capVal := if isPre then hybridShcrAnsBudget S t + 1 else hybridShcrAnsBudget S t
    ∃ (pTime : ℕ) (regs₁ : Fin numRegs → ℕ), pTime ≤ 14 ∧ RegAg3 regs₁ d₀.regs ∧
      ∀ f : ℕ, simR impl w (T + 40) (f + pTime) (clampPhase capAddr isPre false p) ⟨0, d₀, 0, 0, tch₀⟩ =
        simR impl w (T + 40) f (clampPhase capAddr isPre false p)
          ⟨15, ⟨regs₁, Function.update d₀.mem capAddr capVal⟩, pTime, 0, insert capAddr (insert 1 tch₀)⟩ := by
  intro capVal
  have hFit : ∀ k ≤ 2 ^ 15 + 1, Fits w k := fun _ hk =>
    lt_of_le_of_lt hk (lt_of_lt_of_le (by decide : 2 ^ 15 + 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64))
  have hP := fun k (hk : k < 15) => clampPhase_getElem_pfx (capAddr := capAddr) (isPre := isPre) (isResume := false) p hk
  set ph := clampPhase capAddr isPre false p; set w0 := d₀.mem 1
  have hMask := keyIndQuery_hybridMasks (by omega) t hUnp
  have hMask4 : ∀ (pc0 tm m v : ℕ) (d : RAMData numRegs), m ≤ 253 → v ≤ 53 → tm + 4 ≤ T + 40 → d.regs rT1 = w0 →
      ph[pc0]? = some (.const rT2 m) → ph[pc0 + 1]? = some (.bin .and rT3 rT1 rT2) →
      ph[pc0 + 2]? = some (.const rT2 v) → ph[pc0 + 3]? = some (.branch (.eq rT3 rT2) 12) →
      ∀ f : ℕ, simR impl w (T + 40) (f + 4) ph ⟨pc0, d, tm, 0, insert 1 tch₀⟩ =
        simR impl w (T + 40) f ph ⟨if w0 &&& m = v then 12 else pc0 + 4, ((d.set rT2 m).set rT3 (w0 &&& m)).set rT2 v, tm + 4, 0, insert 1 tch₀⟩ := by
    intro pc0 tm m v d hm hv htm hd1 hI0 hI1 hI2 hI3 f
    have hA1 : (d.set rT2 m).regs rT1 = w0 := by rw [reg_set_ne _ (by decide), hd1]
    rw [show f + 4 = f + 1 + 1 + 1 + 1 by omega, det_const impl hI0 (hFit m (by omega)) (by omega),
      det_bin_and impl hI1 (by rw [hA1, reg_set_eq]; exact fits_and_le_right (hFit m (by omega))) (by omega),
      hA1, reg_set_eq, det_const impl hI2 (hFit v (by omega)) (by omega), det_branch_eq impl hI3 (by omega)]
    simp only [show (((d.set rT2 m).set rT3 (w0 &&& m)).set rT2 v).regs rT3 = w0 &&& m by rw [reg_set_ne _ (by decide), reg_set_eq], reg_set_eq]
  have hFinish13 : ∀ (tm : ℕ) (d : RAMData numRegs), tm ≤ 12 → d.mem = d₀.mem → RegAg3 d.regs d₀.regs →
      (∀ f, simR impl w (T + 40) (f + tm) ph ⟨0, d₀, 0, 0, tch₀⟩ = simR impl w (T + 40) f ph ⟨13, d.set rT1 capVal, tm, 0, insert 1 tch₀⟩) →
      ∃ (pTime : ℕ) (regs₁ : Fin numRegs → ℕ), pTime ≤ 14 ∧ RegAg3 regs₁ d₀.regs ∧
        ∀ f, simR impl w (T + 40) (f + pTime) ph ⟨0, d₀, 0, 0, tch₀⟩ =
          simR impl w (T + 40) f ph ⟨15, ⟨regs₁, Function.update d₀.mem capAddr capVal⟩, pTime, 0, insert capAddr (insert 1 tch₀)⟩ :=
    fun tm d htm hdM hOth hTo13 => ⟨tm + 2, ((d.set rT1 capVal).set rT2 capAddr).regs, by omega,
      reg_set_other3 (reg_set_other3 hOth), fun f => by
        rw [show f + (tm + 2) = (f + 2) + tm by omega, hTo13, show f + 2 = f + 1 + 1 by omega,
          det_const impl (hP 13 (by decide)) hCapFit0 (by omega), det_store impl (hP 14 (by decide)) (by omega)]
        simp only [reg_set_eq, show ((d.set rT1 capVal).set rT2 capAddr).regs rT1 = capVal by rw [reg_set_ne _ (by decide), reg_set_eq],
          show ((d.set rT1 capVal).set rT2 capAddr).mem = d₀.mem from hdM]⟩
  set d1 := (d₀.set rT2 1).set rT1 w0; set d5 := ((d1.set rT2 63).set rT3 (w0 &&& 63)).set rT2 13
  have hd5Other : RegAg3 d5.regs d₀.regs :=
    reg_set_other3 (reg_set_other3 (reg_set_other3 (reg_set_other3 (reg_set_other3 (fun _ _ _ _ => rfl)))))
  have hFirst6 : ∀ f : ℕ, simR impl w (T + 40) (f + 6) ph ⟨0, d₀, 0, 0, tch₀⟩ =
      simR impl w (T + 40) f ph ⟨if w0 &&& 63 = 13 then 12 else 6, d5, 6, 0, insert 1 tch₀⟩ := fun f => by
    rw [show f + 6 = (f + 4) + 1 + 1 by omega,
      det_const impl (hP 0 (by decide)) (hFit 1 (by decide)) (by omega), det_load impl (hP 1 (by decide)) (by omega)]
    simp only [reg_set_eq]
    exact hMask4 2 2 63 13 d1 (by decide) (by decide) (by omega) (reg_set_eq _ _ _)
      (hP 2 (by decide)) (hP 3 (by decide)) (hP 4 (by decide)) (hP 5 (by decide)) f
  have hTo13Of12 : ∀ (tm : ℕ) (d : RAMData numRegs), tm ≤ 10 → capVal = (if isPre then 2 ^ 15 + 1 else 2 ^ 15) →
      (∀ f, simR impl w (T + 40) (f + tm) ph ⟨0, d₀, 0, 0, tch₀⟩ = simR impl w (T + 40) f ph ⟨12, d, tm, 0, insert 1 tch₀⟩) →
      ∀ f, simR impl w (T + 40) (f + (tm + 1)) ph ⟨0, d₀, 0, 0, tch₀⟩ = simR impl w (T + 40) f ph ⟨13, d.set rT1 capVal, tm + 1, 0, insert 1 tch₀⟩ :=
    fun tm d htm hVal hTo12 f => by
      rw [show f + (tm + 1) = (f + 1) + tm by omega, hTo12,
        det_const impl (hP 12 (by decide)) (hFit _ (by cases isPre <;> decide)) (by omega), ← hVal]
  by_cases hM1 : w0 &&& 63 = 13
  · exact hFinish13 7 d5 (by decide) rfl hd5Other (hTo13Of12 6 d5 (by decide)
      (by cases t <;> simp only [hybridShcrAnsBudget, capVal] at hMask ⊢; all_goals first | rfl | exact absurd hM1 hMask.1)
      fun f => by rw [hFirst6]; simp only [hM1, ↓reduceIte])
  · set d9 := ((d5.set rT2 253).set rT3 (w0 &&& 253)).set rT2 53
    have hd9Other : RegAg3 d9.regs d₀.regs := reg_set_other3 (reg_set_other3 (reg_set_other3 hd5Other))
    have hNext4 : ∀ f : ℕ, simR impl w (T + 40) (f + 10) ph ⟨0, d₀, 0, 0, tch₀⟩ =
        simR impl w (T + 40) f ph ⟨if w0 &&& 253 = 53 then 12 else 10, d9, 10, 0, insert 1 tch₀⟩ := fun f => by
      rw [show f + 10 = (f + 4) + 6 by omega, hFirst6]; simp only [hM1, ↓reduceIte]
      exact hMask4 6 6 253 53 d5 (by decide) (by decide) (by omega)
        (by dsimp only [d5, d1]; rw [reg_set_ne _ (by decide), reg_set_ne _ (by decide), reg_set_ne _ (by decide), reg_set_eq])
        (hP 6 (by decide)) (hP 7 (by decide)) (hP 8 (by decide)) (hP 9 (by decide)) f
    by_cases hM2 : w0 &&& 253 = 53
    · exact hFinish13 11 d9 (by decide) rfl hd9Other (hTo13Of12 10 d9 (by decide)
        (by cases t <;> simp only [hybridShcrAnsBudget, capVal] at hMask ⊢; all_goals first | rfl | exact absurd hM2 hMask.2)
        fun f => by rw [hNext4]; simp only [hM2, ↓reduceIte])
    · have hVal : capVal = if isPre then 2 ^ 10 + 1 else 2 ^ 10 := by
        cases t <;> simp only [hybridShcrAnsBudget, capVal] at hMask ⊢
        all_goals first | rfl | exact absurd hMask hM1 | exact absurd hMask.2 hM2
      exact hFinish13 12 d9 (by decide) rfl hd9Other fun f => by
        rw [show f + 12 = (f + 2) + 10 by omega, hNext4]; simp only [hM2, ↓reduceIte]
        rw [show f + 2 = f + 1 + 1 by omega, det_const impl (hP 10 (by decide)) (hFit _ (by cases isPre <;> decide)) (by omega),
          det_jump impl (hP 11 (by decide)) (by omega), ← hVal]

private theorem exec_desPrologue_4 {w T pc0 fuel tm qr : ℕ} {p : RAMProgram numRegs}
    {d : RAMData numRegs} {tch : Finset ℕ}
    (hw64 : 64 ≤ w) (hfb : 4 ≤ fuel) (hTime : tm + 4 ≤ T)
    (h0 : p[pc0]? = some (.const rT1 1)) (h1 : p[pc0 + 1]? = some (.const rT2 0))
    (h2 : p[pc0 + 2]? = some (.load rT2 rT2)) (h3 : p[pc0 + 3]? = some (.const rT3 0)) :
    simR impl w T fuel p ⟨pc0, d, tm, qr, tch⟩ =
      simR impl w T (fuel - 4) p
        ⟨pc0 + 4, (((d.set rT1 1).set rT2 0).set rT2 (d.mem 0)).set rT3 0, tm + 4, qr, insert 0 tch⟩ := by
  have hFit0 : Fits w 0 := lt_of_lt_of_le (by decide : 0 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  rw [show fuel = (fuel - 4) + 1 + 1 + 1 + 1 by omega,
    det_const impl h0 hFit1 (by omega), det_const impl h1 hFit0 (by omega), det_load impl h2 (by omega)]
  have h0r : ((d.set rT1 1).set rT2 0).regs rT2 = 0 := reg_set_eq _ _ _
  simp only [h0r]; dsimp only [RAMData.set]
  rw [det_const impl h3 hFit0 (by omega)]; rfl

private theorem desPrologue_T_ge4 {w T capAddr qr : ℕ} {p : RAMProgram numRegs}
    {d : RAMData numRegs} {tch : Finset ℕ} (hw64 : 64 ≤ w) (hDes : HasDesPrologue p)
    (hH : HaltsLt impl w T capAddr T p ⟨0, d, 0, qr, tch⟩) : 4 ≤ T := by
  have hFit0 : Fits w 0 := lt_of_lt_of_le (by decide : 0 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  obtain ⟨hD0, hD1, hD2, _⟩ := hDes
  by_contra hLt
  have hNone : none ∈ support (simR impl w T T p ⟨0, d, 0, qr, tch⟩) := by
    rcases (by omega : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3) with rfl | rfl | rfl | rfl
    · simp [simR, ramRunWithin]
    · rw [det_const impl hD0 hFit1 (by omega)]; simp [simR, ramRunWithin]
    · rw [det_const impl hD0 hFit1 (by omega), det_const impl hD1 hFit0 (by omega)]; simp [simR, ramRunWithin]
    · rw [det_const impl hD0 hFit1 (by omega), det_const impl hD1 hFit0 (by omega),
        det_load impl hD2 (by omega)]; simp [simR, ramRunWithin]
  obtain ⟨_, _, hEq, _⟩ := hH none hNone; cases hEq

private theorem ramLoad_agree_setup (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} (p : RAMProgram numRegs) (bs : List Bool)
    {snap_c snap_o : RAMSnapshot numRegs} (hAg : SnapAgree capAddr snap_c snap_o)
    (hH : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) :
    ∃ (d_c0 d_o0 : RAMData numRegs) (tch_c0 tch_o0 : Finset ℕ),
      ramLoad w snap_c bs = some ⟨0, d_c0, 0, 0, tch_c0⟩ ∧
      ramLoad w snap_o bs = some ⟨0, d_o0, 0, 0, tch_o0⟩ ∧
      d_c0.regs = snap_c.data.regs ∧ d_o0.regs = snap_o.data.regs ∧
      (1 ≤ w → unpackWords w d_c0.mem 1 bs.length = bs) ∧
      TchLt capAddr tch_c0 ∧ MemAg capAddr d_c0.mem d_o0.mem ∧
      HaltsLt impl w T capAddr T p ⟨0, d_o0, 0, 0, tch_o0⟩ := by
  let ws := packBits w bs
  let d_c0 : RAMData numRegs := ⟨snap_c.data.regs, writeWords snap_c.data.mem 0 (bs.length :: ws)⟩
  let d_o0 : RAMData numRegs := ⟨snap_o.data.regs, writeWords snap_o.data.mem 0 (bs.length :: ws)⟩
  let tch_c0 := snap_c.touched ∪ Finset.range (ws.length + 1)
  let tch_o0 := snap_o.touched ∪ Finset.range (ws.length + 1)
  have hNoNoneP : none ∉ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)) :=
    fun h => by obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
  have hFitLoad : Fits w bs.length ∧ Fits w (ws.length + 1) := by
    by_contra hNF; apply hNoNoneP; simp [ramRunPhase, ramLoad, ws, hNF]
  have hLoadC : ramLoad w snap_c bs = some ⟨0, d_c0, 0, 0, tch_c0⟩ := by simp [ramLoad, d_c0, tch_c0, ws, hFitLoad]
  have hLoadO : ramLoad w snap_o bs = some ⟨0, d_o0, 0, 0, tch_o0⟩ := by simp [ramLoad, d_o0, tch_o0, ws, hFitLoad]
  have hHO : HaltsLt impl w T capAddr T p ⟨0, d_o0, 0, 0, tch_o0⟩ := by simpa [HaltsLt, simR, ramRunPhase, hLoadO] using hH
  have hRangeLt : ∀ a ∈ Finset.range (ws.length + 1), a < capAddr := by
    obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T T ⟨0, d_o0, 0, 0, tch_o0⟩)
    obtain ⟨_, c_h, rfl, hTh⟩ := hHO o ho
    intro a ha; exact hTh a (ramRunWithin_touched_subset impl T _ ho (Finset.mem_union_right _ ha))
  refine ⟨d_c0, d_o0, tch_c0, tch_o0, hLoadC, hLoadO, rfl, rfl,
    fun hw => unpackWords_writeWords_zero_cons hw snap_c.data.mem bs, fun a ha => ?_, fun a ha => ?_, hHO⟩
  · rcases Finset.mem_union.1 ha with h1 | h2
    · exact hAg.2.2 a h1
    · exact Nat.lt_succ_of_lt (hRangeLt a h2)
  · dsimp only [d_c0, d_o0]
    by_cases hin : a < (bs.length :: ws).length
    · rw [show a = 0 + a by omega, writeWords_in _ _ _ _ (by omega), writeWords_in _ _ _ _ (by omega)]
    · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), writeWords_out _ _ _ _ (Or.inr (by omega)), hAg.2.1 a ha]

/-- Parameter record unifying `plainPhase_agree_coup` and `clampPhase_desSync_coup`. -/
private structure SyncReloc (w T capAddr : ℕ) (p : RAMProgram numRegs) where
  p' : RAMProgram numRegs
  pcMap : ℕ → ℕ
  tOff : ℕ
  tSlack : ℕ
  fbSlack : ℕ
  MemInv : (ℕ → ℕ) → Prop
  Post : Option (List Bool × RAMCfg numRegs) → Option (List Bool × RAMCfg numRegs) → Prop
  hOffLe : tOff ≤ tSlack
  instr_other : ∀ {t : ℕ} (ht : t < p.length),
    (∀ ptr len, p[t] ≠ .halt ptr len) → (∀ tgt, p[t] ≠ .jump tgt) → (∀ cnd tgt, p[t] ≠ .branch cnd tgt) →
    p'[pcMap t]? = some p[t] ∧ pcMap t + 1 = pcMap (t + 1)
  instr_jump : ∀ {t tgt : ℕ} (ht : t < p.length), p[t] = .jump tgt →
    ∃ tgt', p'[pcMap t]? = some (.jump tgt') ∧ (tgt < p.length → tgt' = pcMap tgt)
  instr_branch : ∀ {t tgt : ℕ} {cnd : RAMCond numRegs} (ht : t < p.length), p[t] = .branch cnd tgt →
    ∃ tgt', p'[pcMap t]? = some (.branch cnd tgt') ∧ (tgt < p.length → tgt' = pcMap tgt) ∧ pcMap t + 1 = pcMap (t + 1)
  memInv_upd : ∀ {m : ℕ → ℕ} {a v : ℕ}, MemInv m → a < capAddr → MemInv (Function.update m a v)
  memInv_writeWords : ∀ {m : ℕ → ℕ} {out : ℕ} {ws : List ℕ},
    MemInv m → (∀ a ∈ Finset.Ico out (out + ws.length), a < capAddr) → MemInv (writeWords m out ws)
  on_halt : ∀ {fuel_b : ℕ} {c_o : RAMCfg numRegs} {ptr len : Fin numRegs}
      {mem_c : ℕ → ℕ} {tch_c : Finset ℕ},
    1 + fbSlack ≤ fuel_b → (hPcLt : c_o.pc < p.length) → p[c_o.pc] = .halt ptr len →
    Fits w (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) →
    c_o.time + 1 + wordsFor w (c_o.data.regs len) ≤ T →
    MemAg capAddr mem_c c_o.data.mem → MemInv mem_c → TchLt capAddr tch_c →
    (∀ a ∈ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)), a < capAddr) →
    CoupPure Post
      (simR impl w (T + tSlack) fuel_b p' ⟨pcMap c_o.pc, ⟨c_o.data.regs, mem_c⟩, c_o.time + tOff, c_o.queries, tch_c⟩)
      (pure (some (unpackWords w c_o.data.mem (c_o.data.regs ptr) (c_o.data.regs len),
        ⟨c_o.pc, c_o.data, c_o.time + 1 + wordsFor w (c_o.data.regs len), c_o.queries,
          c_o.touched ∪ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len))⟩)))

private theorem query_step_ok (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr fuel : ℕ} {p : RAMProgram numRegs} {c : RAMCfg numRegs}
    {ptr len out outLen : Fin numRegs} {q : spec.Domain} {tail : List Bool}
    (hp : p[c.pc]? = some (.query ptr len out outLen))
    (hPre : c.time + ramInstrPreCost w RAMMacros.none (.query ptr len out outLen) c.data.regs ≤ T)
    (hFQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, tail))
    (hH : HaltsLt impl w T capAddr (fuel + 1) p c) {ans : spec.Range q} (hans : ans ∈ support (impl (.inr q))) :
    let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
    let ws := packBits w bits
    let c' : RAMCfg numRegs :=
      ⟨c.pc + 1, ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs out) ws⟩,
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length, c.queries + 1,
        c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
          Finset.Ico (c.data.regs out) (c.data.regs out + ws.length)⟩
    Fits w bits.length ∧ Fits w (c.data.regs out + ws.length) ∧ c'.time ≤ T ∧ HaltsLt impl w T capAddr fuel p c' ∧
    (∀ a ∈ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)), a < capAddr) ∧
    (∀ a ∈ Finset.Ico (c.data.regs out) (c.data.regs out + ws.length), a < capAddr) := by
  intro bits ws c'
  have hNoNone : none ∉ support (simR impl w T (fuel + 1) p c) := fun h => by obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
  have hFO : Fits w bits.length ∧ Fits w (c.data.regs out + ws.length) := by
    by_contra hNF; apply hNoNone
    simp only [simR, ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
      bind_assoc, simulateQ_bind, mem_support_bind_iff]
    exact ⟨ans, by simpa using hans, by simp [bits, ws, hNF]⟩
  have hTO : c'.time ≤ T := by
    by_contra hGt; apply hNoNone
    simp only [simR, ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
      bind_assoc, simulateQ_bind, mem_support_bind_iff]
    exact ⟨ans, by simpa using hans, by simp [bits, ws, hFO, show ¬ (c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T) from hGt]⟩
  have hH' : HaltsLt impl w T capAddr fuel p c' := fun o ho =>
    hH o (by
      simp only [simR, ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
        bind_assoc, simulateQ_bind, mem_support_bind_iff]
      exact ⟨ans, by simpa using hans, by simpa [simR, bits, ws, hFO, show c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T from hTO, c'] using ho⟩)
  obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c')
  obtain ⟨_, c_h, rfl, hTh⟩ := hH' o ho
  exact ⟨hFO.1, hFO.2, hTO, hH',
    fun a ha => hTh a (ramRunWithin_touched_subset impl fuel c' ho (Finset.mem_union_left _ (Finset.mem_union_right _ ha))),
    fun a ha => hTh a (ramRunWithin_touched_subset impl fuel c' ho (Finset.mem_union_right _ ha))⟩

/-- Unified lockstep `CoupPure` simulation for both unwrapped `p` and `clampPhase ... p`. -/
private theorem ramRunWithin_sync_coup (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} {p : RAMProgram numRegs} (R : SyncReloc impl w T capAddr p) :
    ∀ (fuel fuel_b : ℕ), fuel + R.fbSlack ≤ fuel_b →
      ∀ (c_o : RAMCfg numRegs) (mem_c : ℕ → ℕ) (tch_c : Finset ℕ),
        MemAg capAddr mem_c c_o.data.mem → R.MemInv mem_c → TchLt capAddr tch_c → HaltsLt impl w T capAddr fuel p c_o →
        CoupPure R.Post
          (simR impl w (T + R.tSlack) fuel_b R.p' ⟨R.pcMap c_o.pc, ⟨c_o.data.regs, mem_c⟩, c_o.time + R.tOff, c_o.queries, tch_c⟩)
          (simR impl w T fuel p c_o)
  | 0, _, _, _, _, _, _, _, _, hH => by
      exfalso; obtain ⟨_, _, hEq, _⟩ := hH none (by simp [simR, ramRunWithin]); cases hEq
  | fuel + 1, fuel_b, hFuelB, c_o, mem_c, tch_c, hMemAg, hMemInv, hTchC, hH => by
      have hOffLe := R.hOffLe
      have hNoNone : none ∉ support (simR impl w T (fuel + 1) p c_o) := fun h => by
        obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
      have hPcLt : c_o.pc < p.length := by
        by_contra hGe; apply hNoNone
        have hNone : p[c_o.pc]? = none := List.getElem?_eq_none (by omega)
        simp [simR, ramRunWithin, ramStepWithin, hNone]
      have hp : p[c_o.pc]? = some p[c_o.pc] := List.getElem?_eq_getElem hPcLt
      have hPre : c_o.time + ramInstrPreCost w RAMMacros.none p[c_o.pc] c_o.data.regs ≤ T := by
        by_contra hGt; apply hNoNone; simp [simR, ramRunWithin, ramStepWithin, hp, hGt]
      have hTchStep : ∀ {c_next : RAMCfg numRegs} {instr : RAMInstr numRegs},
          p[c_o.pc]? = some instr → c_o.time + ramInstrPreCost w RAMMacros.none instr c_o.data.regs ≤ T →
          ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_next) → c_next.time ≤ T →
          HaltsLt impl w T capAddr fuel p c_next ∧ ∀ a ∈ c_next.touched, a < capAddr := by
        intro c_next instr hpi hprei hsi hti
        have hEq := ramRunWithin_det_step impl (fuel := fuel) hpi hprei hsi hti
        have hH' : HaltsLt impl w T capAddr fuel p c_next := fun o ho => hH o (by rwa [simR, hEq])
        refine ⟨hH', fun a ha => ?_⟩
        obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_next)
        obtain ⟨_, c_h, rfl, hTh⟩ := hH' o ho
        exact hTh a (ramRunWithin_touched_subset impl fuel c_next ho ha)
      have hNextInBounds : ∀ {c_next : RAMCfg numRegs}, HaltsLt impl w T capAddr fuel p c_next → c_next.pc < p.length := by
        intro c_next hH'; by_contra hGe
        rcases fuel with _ | _
        · obtain ⟨_, _, hEq, _⟩ := hH' none (by simp [simR, ramRunWithin]); cases hEq
        · have hNone : p[c_next.pc]? = none := List.getElem?_eq_none (by omega)
          obtain ⟨_, _, hEq, _⟩ := hH' none (by simp [simR, ramRunWithin, ramStepWithin, hNone]); cases hEq
      have hPureDet : ∀ {pc' : ℕ} {regs' : Fin numRegs → ℕ} {instr instr' : RAMInstr numRegs},
          p[c_o.pc]? = some instr → R.p'[R.pcMap c_o.pc]? = some instr' →
          c_o.time + ramInstrPreCost w RAMMacros.none instr c_o.data.regs ≤ T →
          ramInstrPreCost w RAMMacros.none instr c_o.data.regs = 1 →
          ramInstrPreCost w RAMMacros.none instr' c_o.data.regs = 1 →
          ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next ⟨pc', ⟨regs', c_o.data.mem⟩, c_o.time + 1, c_o.queries, c_o.touched⟩) →
          ramStep (spec := spec) w RAMMacros.none R.p' ⟨R.pcMap c_o.pc, ⟨c_o.data.regs, mem_c⟩, c_o.time + R.tOff, c_o.queries, tch_c⟩ =
            pure (.next ⟨R.pcMap pc', ⟨regs', mem_c⟩, c_o.time + 1 + R.tOff, c_o.queries, tch_c⟩) →
          CoupPure R.Post
            (simR impl w (T + R.tSlack) fuel_b R.p' ⟨R.pcMap c_o.pc, ⟨c_o.data.regs, mem_c⟩, c_o.time + R.tOff, c_o.queries, tch_c⟩)
            (simR impl w T (fuel + 1) p c_o) := by
        intro pc' regs' instr instr' hpi hp' hprei hpc0 hpc1 hSo hSc
        obtain ⟨fb', rfl⟩ : ∃ fb', fuel_b = fb' + 1 := ⟨fuel_b - 1, by omega⟩
        have hT1 : c_o.time + 1 ≤ T := by rw [hpc0] at hprei; omega
        dsimp only [simR]
        rw [ramRunWithin_det_step impl hpi hprei hSo hT1,
          ramRunWithin_det_step impl hp' (by dsimp only; rw [hpc1]; omega) hSc (by dsimp only; omega)]
        exact ramRunWithin_sync_coup hNE R fuel fb' (by omega)
          ⟨pc', ⟨regs', c_o.data.mem⟩, c_o.time + 1, c_o.queries, c_o.touched⟩ mem_c tch_c hMemAg hMemInv hTchC (hTchStep hpi hprei hSo hT1).1
      have hTm1 : c_o.time + R.tOff + 1 = c_o.time + 1 + R.tOff := by omega
      have hOth : ∀ {ins}, p[c_o.pc] = ins → (∀ a b, ins ≠ .halt a b) → (∀ a, ins ≠ .jump a) →
          (∀ a b, ins ≠ .branch a b) → R.p'[R.pcMap c_o.pc]? = some ins ∧ R.pcMap c_o.pc + 1 = R.pcMap (c_o.pc + 1) :=
        fun hEq h1 h2 h3 => by have := R.instr_other hPcLt (hEq ▸ h1) (hEq ▸ h2) (hEq ▸ h3); rwa [hEq] at this
      cases hI : p[c_o.pc] with
      | halt ptr len =>
          rw [hI] at hp hPre
          have hFitH : Fits w (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) := by
            by_contra h; apply hNoNone; simp [simR, ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          have hTimeH : c_o.time + 1 + wordsFor w (c_o.data.regs len) ≤ T := by
            by_contra h; apply hNoNone; simp [simR, ramRunWithin, ramStepWithin, hp, hPre, ramStep, hFitH, h]
          set out0 := unpackWords w c_o.data.mem (c_o.data.regs ptr) (c_o.data.regs len)
          set c_h0 : RAMCfg numRegs := ⟨c_o.pc, c_o.data, c_o.time + 1 + wordsFor w (c_o.data.regs len), c_o.queries,
            c_o.touched ∪ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len))⟩
          have hEqO := ramRunWithin_det_halt impl (fuel := fuel) hp hPre
            (by unfold ramStep; rw [hp]; dsimp only [out0, c_h0]; rw [ite_eq_left hFitH]) hTimeH
          obtain ⟨_, _, hEqS, hTh⟩ := hH (some (out0, c_h0)) (by dsimp only [simR]; rw [hEqO]; simp [out0, c_h0])
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEqS); dsimp only [simR]; rw [hEqO]
          exact R.on_halt (by omega) hPcLt hI hFitH hTimeH hMemAg hMemInv hTchC (fun a ha => hTh a (Finset.mem_union_right _ ha))
      | «macro» _ _ _ _ _ =>
          rw [hI] at hp; exfalso; apply hNoNone; simp [simR, ramRunWithin, ramStepWithin, hp, ramStep, RAMMacros.none]
      | const d v =>
          rw [hI] at hp hPre; obtain ⟨hp', hPc'⟩ := hOth hI (by simp) (by simp) (by simp)
          have hFit : Fits w v := by by_contra h; apply hNoNone; simp [simR, ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          exact hPureDet (pc' := c_o.pc + 1) (regs' := Function.update c_o.data.regs d v) hp hp' hPre rfl rfl
            (by unfold ramStep; rw [hp]; simp [hFit, RAMData.set])
            (by unfold ramStep; rw [hp']; simp [hFit, hPc', hTm1, RAMData.set])
      | copy d s =>
          rw [hI] at hp hPre; obtain ⟨hp', hPc'⟩ := hOth hI (by simp) (by simp) (by simp)
          exact hPureDet hp hp' hPre rfl rfl (by unfold ramStep; rw [hp]; rfl)
            (by unfold ramStep; rw [hp']; simp [hPc', hTm1, RAMData.set])
      | bin f d i j =>
          rw [hI] at hp hPre; obtain ⟨hp', hPc'⟩ := hOth hI (by simp) (by simp) (by simp)
          have hFit : Fits w (f.eval (c_o.data.regs i) (c_o.data.regs j)) := by
            by_contra h; apply hNoNone; simp [simR, ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          exact hPureDet (pc' := c_o.pc + 1) (regs' := Function.update c_o.data.regs d (f.eval (c_o.data.regs i) (c_o.data.regs j)))
            hp hp' hPre rfl rfl (by unfold ramStep; rw [hp]; simp [hFit, RAMData.set])
            (by unfold ramStep; rw [hp']; simp [hFit, hPc', hTm1, RAMData.set])
      | load d a =>
          obtain ⟨fb', rfl⟩ : ∃ fb', fuel_b = fb' + 1 := ⟨fuel_b - 1, by omega⟩
          rw [hI] at hp hPre; obtain ⟨hp', hPc'⟩ := hOth hI (by simp) (by simp) (by simp)
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_o' : RAMCfg numRegs := ⟨c_o.pc + 1, c_o.data.set d (c_o.data.mem (c_o.data.regs a)), c_o.time + 1, c_o.queries, insert (c_o.data.regs a) c_o.touched⟩
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by unfold ramStep; rw [hp]
          obtain ⟨hH', hTchNext⟩ := hTchStep hp hPre hSo hT1; have haLt := hTchNext _ (Finset.mem_insert_self _ _)
          dsimp only [simR]; rw [ramRunWithin_det_step impl hp hPre hSo hT1]; change CoupPure _ (simR _ _ _ _ _ _) _
          rw [det_load impl hp' (by omega)]
          simpa [c_o', hPc', hTm1, hMemAg _ haLt, RAMData.set] using
            ramRunWithin_sync_coup hNE R fuel fb' (by omega) c_o' mem_c (insert (c_o.data.regs a) tch_c) hMemAg hMemInv (tch_ins_lt (by omega) hTchC) hH'
      | store a s =>
          obtain ⟨fb', rfl⟩ : ∃ fb', fuel_b = fb' + 1 := ⟨fuel_b - 1, by omega⟩
          rw [hI] at hp hPre; obtain ⟨hp', hPc'⟩ := hOth hI (by simp) (by simp) (by simp)
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_o' : RAMCfg numRegs := ⟨c_o.pc + 1, ⟨c_o.data.regs, Function.update c_o.data.mem (c_o.data.regs a) (c_o.data.regs s)⟩, c_o.time + 1, c_o.queries, insert (c_o.data.regs a) c_o.touched⟩
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by unfold ramStep; rw [hp]
          obtain ⟨hH', hTchNext⟩ := hTchStep hp hPre hSo hT1; have haLt := hTchNext _ (Finset.mem_insert_self _ _)
          dsimp only [simR]; rw [ramRunWithin_det_step impl hp hPre hSo hT1]; change CoupPure _ (simR _ _ _ _ _ _) _
          rw [det_store impl hp' (by omega)]
          simpa [c_o', hPc', hTm1] using ramRunWithin_sync_coup hNE R fuel fb' (by omega) c_o'
            (Function.update mem_c (c_o.data.regs a) (c_o.data.regs s)) (insert (c_o.data.regs a) tch_c)
            (fun x hx => by by_cases hxa : x = c_o.data.regs a; subst hxa; simp [c_o']; simp [c_o', Function.update_of_ne hxa, hMemAg x hx])
            (R.memInv_upd hMemInv haLt) (tch_ins_lt (by omega) hTchC) hH'
      | jump t =>
          rw [hI] at hp hPre; obtain ⟨tgt', hp', hTgt⟩ := R.instr_jump hPcLt hI
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next ⟨t, c_o.data, c_o.time + 1, c_o.queries, c_o.touched⟩) := by unfold ramStep; rw [hp]
          exact hPureDet hp hp' hPre rfl rfl hSo
            (by unfold ramStep; rw [hp']; simp [hTgt (hNextInBounds (hTchStep hp hPre hSo hT1).1), hTm1])
      | branch cnd t =>
          rw [hI] at hp hPre; obtain ⟨tgt', hp', hTgt, hPc'⟩ := R.instr_branch hPcLt hI
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set holds := match cnd with | .eq i j => decide (c_o.data.regs i = c_o.data.regs j) | .lt i j => decide (c_o.data.regs i < c_o.data.regs j)
          set pcNext := if holds = true then t else c_o.pc + 1
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next ⟨pcNext, c_o.data, c_o.time + 1, c_o.queries, c_o.touched⟩) := by
            unfold ramStep; rw [hp]; dsimp only [pcNext, holds]
            cases cnd with | eq i j => by_cases hC : c_o.data.regs i = c_o.data.regs j <;> simp [hC] | lt i j => by_cases hC : c_o.data.regs i < c_o.data.regs j <;> simp [hC]
          have hPcNext : (if holds = true then tgt' else R.pcMap c_o.pc + 1) = R.pcMap pcNext := by
            by_cases hh : holds = true
            · simp only [pcNext, hh, ↓reduceIte]; exact hTgt (by simpa [pcNext, hh] using hNextInBounds (hTchStep hp hPre hSo hT1).1)
            · dsimp only [pcNext]; rw [ite_eq_right hh, ite_eq_right hh]; exact hPc'
          exact hPureDet hp hp' hPre rfl rfl hSo (by
            unfold ramStep; rw [hp']; dsimp only; rw [← hPcNext, hTm1]
            cases cnd with | eq i j => by_cases hC : c_o.data.regs i = c_o.data.regs j <;> simp [holds, hC] | lt i j => by_cases hC : c_o.data.regs i < c_o.data.regs j <;> simp [holds, hC])
      | rand d s =>
          obtain ⟨fb', rfl⟩ : ∃ fb', fuel_b = fb' + 1 := ⟨fuel_b - 1, by omega⟩
          rw [hI] at hp hPre; obtain ⟨hp', hPc'⟩ := hOth hI (by simp) (by simp) (by simp)
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          have hPreB : c_o.time + R.tOff + ramInstrPreCost w RAMMacros.none (.rand d s) c_o.data.regs ≤ T + R.tSlack := by dsimp [ramInstrPreCost]; omega
          dsimp only [simR, ramRunWithin]; rw [simulateQ_bind, simulateQ_bind]
          unfold ramStepWithin; rw [hp, hp']; simp only [hPre, hPreB, ↓reduceIte]; unfold ramStep; rw [hp, hp']; simp only [bind_assoc, simulateQ_bind]
          refine CoupPure.bind (coupPure_refl_mem _) fun v _ ⟨rfl, hv⟩ => ?_
          have hFitV : Fits w v.val := by
            by_contra hNF; apply hNoNone
            simp only [simR, ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, bind_assoc, simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, hv, by simp [hNF]⟩
          simp only [hFitV, ↓reduceIte, hT1, show c_o.time + R.tOff + 1 ≤ T + R.tSlack by omega, pure_bind, simulateQ_pure]
          simpa [simR, hPc', RAMData.set, Nat.add_right_comm] using ramRunWithin_sync_coup hNE R fuel fb' (by omega)
            ⟨c_o.pc + 1, c_o.data.set d v.val, c_o.time + 1, c_o.queries, c_o.touched⟩ mem_c tch_c hMemAg hMemInv hTchC
            (fun o ho => hH o (by
              simp only [simR, ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨v, hv, by simpa [hFitV, hT1] using ho⟩))
      | query ptr len out outLen =>
          obtain ⟨fb', rfl⟩ : ∃ fb', fuel_b = fb' + 1 := ⟨fuel_b - 1, by omega⟩
          rw [hI] at hp hPre; obtain ⟨hp', hPc'⟩ := hOth hI (by simp) (by simp) (by simp)
          have hFQ : Fits w (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) := by
            by_contra hNF; apply hNoNone; simp [simR, ramRunWithin, ramStepWithin, hp, hPre, ramStep, hNF]
          rcases hDec : BitCodec.decode (α := spec.Domain)
              (unpackWords w c_o.data.mem (c_o.data.regs ptr) (c_o.data.regs len)) with _ | ⟨q, tail⟩
          · exfalso; apply hNoNone; simp [simR, ramRunWithin, ramStepWithin, hp, hPre, ramStep, hFQ, hDec]
          · obtain ⟨ans₀, hans₀⟩ := hNE (.inr q)
            have hPtrIco := (query_step_ok impl hNE hp hPre hFQ hDec hH hans₀).2.2.2.2.1
            have hQMemAg := unpackWords_congr_mem (w := w) (ptr := c_o.data.regs ptr) (len := c_o.data.regs len)
              fun a h1 h2 => hMemAg a (hPtrIco a (Finset.mem_Ico.2 ⟨h1, h2⟩))
            have hPreB : c_o.time + R.tOff + ramInstrPreCost w RAMMacros.none (.query ptr len out outLen) c_o.data.regs ≤ T + R.tSlack := by
              simp only [ramInstrPreCost] at hPre ⊢; omega
            dsimp only [simR, ramRunWithin]; rw [simulateQ_bind, simulateQ_bind]
            unfold ramStepWithin; rw [hp, hp']; simp only [hPre, hPreB, ↓reduceIte]
            unfold ramStep; rw [hp, hp']; simp only [hFQ, hQMemAg, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
            refine CoupPure.bind (coupPure_refl_mem _) fun ans _ ⟨rfl, hans⟩ => ?_
            obtain ⟨hF1, hF2, hTO, hH', _, hOutIco⟩ := query_step_ok impl hNE hp hPre hFQ hDec hH (by simpa using hans)
            set bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'); set ws := packBits w bits
            set qIco := Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len))
            set oIco := Finset.Ico (c_o.data.regs out) (c_o.data.regs out + ws.length)
            simp only [hF1, hF2, show c_o.time + 1 + wordsFor w (c_o.data.regs len) + ws.length ≤ T from hTO,
              show c_o.time + R.tOff + 1 + wordsFor w (c_o.data.regs len) + ws.length ≤ T + R.tSlack by dsimp only at hTO; omega,
              and_self, ↓reduceIte, pure_bind, simulateQ_pure]
            set c_o' : RAMCfg numRegs := ⟨c_o.pc + 1,
              ⟨Function.update c_o.data.regs outLen bits.length, writeWords c_o.data.mem (c_o.data.regs out) ws⟩,
              c_o.time + 1 + wordsFor w (c_o.data.regs len) + ws.length, c_o.queries + 1, c_o.touched ∪ qIco ∪ oIco⟩
            rw [show (⟨R.pcMap c_o.pc + 1, ⟨Function.update c_o.data.regs outLen bits.length, writeWords mem_c (c_o.data.regs out) ws⟩,
                  c_o.time + R.tOff + 1 + wordsFor w (c_o.data.regs len) + ws.length, c_o.queries + 1, tch_c ∪ qIco ∪ oIco⟩ : RAMCfg numRegs) =
                ⟨R.pcMap c_o'.pc, ⟨c_o'.data.regs, writeWords mem_c (c_o.data.regs out) ws⟩, c_o'.time + R.tOff, c_o'.queries,
                  tch_c ∪ qIco ∪ oIco⟩ by dsimp [c_o']; rw [hPc']; congr 1; omega]
            exact ramRunWithin_sync_coup hNE R fuel fb' (by omega) c_o' (writeWords mem_c (c_o.data.regs out) ws) _
              (fun a ha => by
                dsimp only [c_o']
                by_cases hin : c_o.data.regs out ≤ a ∧ a < c_o.data.regs out + ws.length
                · obtain ⟨j, rfl⟩ : ∃ j, a = c_o.data.regs out + j := ⟨a - c_o.data.regs out, by omega⟩
                  rw [writeWords_in _ _ _ _ (by omega), writeWords_in _ _ _ _ (by omega)]
                · rw [writeWords_out _ _ _ _ (by omega), writeWords_out _ _ _ _ (by omega), hMemAg a ha])
              (R.memInv_writeWords hMemInv hOutIco)
              (fun a ha => (Finset.mem_union.1 ha).elim
                (fun h12 => (Finset.mem_union.1 h12).elim (hTchC a) (fun h2 => Nat.lt_succ_of_lt (hPtrIco a h2)))
                (fun h3 => Nat.lt_succ_of_lt (hOutIco a h3))) hH'

private theorem desSync_of_reloc (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} {p : RAMProgram numRegs} (R : SyncReloc impl w T capAddr p)
    (hw64 : 64 ≤ w) (hCapPos : 1 < capAddr) (hDes : HasDesPrologue p)
    {d_o0 : RAMData numRegs} {tch_o0 : Finset ℕ} {regs_b : Fin numRegs → ℕ}
    {mem_b : ℕ → ℕ} {tch_b : Finset ℕ} {fb : ℕ} (hfb : T + R.fbSlack ≤ fb)
    (hRegAg : RegAg3 regs_b d_o0.regs) (hMemAg : MemAg capAddr mem_b d_o0.mem) (hMemInv : R.MemInv mem_b)
    (hTchB : TchLt capAddr tch_b) (hH : HaltsLt impl w T capAddr T p ⟨0, d_o0, 0, 0, tch_o0⟩) :
    CoupPure R.Post
      (simR impl w (T + R.tSlack) fb R.p' ⟨R.pcMap 0, ⟨regs_b, mem_b⟩, R.tOff, 0, tch_b⟩)
      (simR impl w T T p ⟨0, d_o0, 0, 0, tch_o0⟩) := by
  have hTge4 := desPrologue_T_ge4 impl hw64 hDes hH; obtain ⟨hD0, hD1, hD2, hD3⟩ := hDes
  have hLen4 : 4 ≤ p.length := by by_contra hLt; have := List.getElem?_eq_none (l := p) (i := 3) (by omega); rw [hD3] at this; cases this
  have hStep : ∀ k (hk : k < p.length) {instr}, p[k]? = some instr →
      (∀ a b, instr ≠ .halt a b) → (∀ a, instr ≠ .jump a) → (∀ a b, instr ≠ .branch a b) →
      R.p'[R.pcMap k]? = some instr ∧ R.pcMap (k + 1) = R.pcMap k + 1 := fun k hk instr hpk hNH hNJ hNB => by
    have hEq : p[k] = instr := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hpk)
    have ⟨hp', hpc'⟩ := R.instr_other hk (hEq ▸ hNH) (hEq ▸ hNJ) (hEq ▸ hNB); rw [hEq] at hp'; exact ⟨hp', hpc'.symm⟩
  obtain ⟨hB0, hPc1⟩ := hStep 0 (by omega) hD0 (by simp) (by simp) (by simp)
  obtain ⟨hB1, hPc2⟩ := hStep 1 (by omega) hD1 (by simp) (by simp) (by simp)
  obtain ⟨hB2, hPc3⟩ := hStep 2 (by omega) hD2 (by simp) (by simp) (by simp)
  obtain ⟨hB3, hPc4⟩ := hStep 3 (by omega) hD3 (by simp) (by simp) (by simp)
  rw [hPc1] at hB1 hPc2; rw [hPc2] at hB2 hPc3; rw [hPc3] at hB3 hPc4; have hOffLe := R.hOffLe
  rw [exec_desPrologue_4 impl hw64 hTge4 (by omega) hD0 hD1 hD2 hD3,
    exec_desPrologue_4 impl hw64 (by omega) (by omega) hB0 hB1 hB2 hB3]
  dsimp only [HaltsLt] at hH; rw [exec_desPrologue_4 impl hw64 hTge4 (by omega) hD0 hD1 hD2 hD3] at hH
  have hRegsEq := desPrologue_regs_eq (by omega) hRegAg hMemAg
  set c_p4 : RAMCfg numRegs := ⟨4, (((d_o0.set rT1 1).set rT2 0).set rT2 (d_o0.mem 0)).set rT3 0, 4, 0, insert 0 tch_o0⟩
  rw [show (⟨R.pcMap 0 + 4, (((({ regs := regs_b, mem := mem_b } : RAMData numRegs).set rT1 1).set rT2 0).set rT2 (mem_b 0)).set rT3 0,
        R.tOff + 4, 0, insert 0 tch_b⟩ : RAMCfg numRegs) =
      ⟨R.pcMap c_p4.pc, ⟨c_p4.data.regs, mem_b⟩, c_p4.time + R.tOff, c_p4.queries, insert 0 tch_b⟩ by
    dsimp only [c_p4]; rw [show R.pcMap 4 = R.pcMap 0 + 4 by omega, Nat.add_comm R.tOff 4]
    congr 1; dsimp only [RAMData.set] at hRegsEq ⊢; congr 1]
  exact ramRunWithin_sync_coup impl hNE R (T - 4) (fb - 4) (by omega) c_p4 mem_b (insert 0 tch_b) hMemAg hMemInv (tch_ins_lt (by omega) hTchB) hH

private theorem clampPhase_desSync_coup (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {capVal pTime : ℕ}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hCapPos : 1 < capAddr)
    (hPTime : pTime ≤ 14) (hCapGe : 2 ^ 10 ≤ capVal) (hCapRes : isResume = true → capVal = 2 ^ 15)
    (hDes : HasDesPrologue p)
    {d_o0 : RAMData numRegs} {tch_o0 : Finset ℕ} {regs_b : Fin numRegs → ℕ} {mem_b : ℕ → ℕ} {tch_b : Finset ℕ}
    (hRegAg : RegAg3 regs_b d_o0.regs) (hMemAg : MemAg capAddr mem_b d_o0.mem)
    (hMemCap : isResume = false → mem_b capAddr = capVal) (hTchB : TchLt capAddr tch_b)
    (hH : HaltsLt impl w T capAddr T p ⟨0, d_o0, 0, 0, tch_o0⟩) :
    CoupPure (fun o' o => ∃ out' c_end' out c_h, o' = some (out', c_end') ∧ o = some (out, c_h) ∧
        ClampPostRel T capAddr isPre isResume capVal out' c_end' out c_h)
      (simR impl w (T + 40) (T + 40 - pTime) (clampPhase capAddr isPre isResume p)
        ⟨(clampPrefix capAddr isPre isResume).length, ⟨regs_b, mem_b⟩, pTime, 0, tch_b⟩)
      (simR impl w T T p ⟨0, d_o0, 0, 0, tch_o0⟩) := by
  set pfxLen := (clampPrefix capAddr isPre isResume).length
  have hBody0 := fun {t : ℕ} (ht : t < p.length) (h0 : 0 < (clampInstr pfxLen (clampOffAux pfxLen p p.length) p p[t]).length) =>
    clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre) (isResume := isResume) p ht (k := 0) h0
  let R : SyncReloc impl w T capAddr p :=
    { p' := clampPhase capAddr isPre isResume p, pcMap := clampOffAux pfxLen p,
      tOff := pTime, tSlack := 40, fbSlack := 25, MemInv := fun m => isResume = false → m capAddr = capVal,
      Post := fun o' o => ∃ out' c_end' out c_h, o' = some (out', c_end') ∧ o = some (out, c_h) ∧
        ClampPostRel T capAddr isPre isResume capVal out' c_end' out c_h,
      hOffLe := by omega,
      instr_other := fun {t} ht hNH hNJ hNB => by
        have hCL : clampInstr pfxLen (clampOffAux pfxLen p p.length) p p[t] = [p[t]] := by
          cases hIt : p[t] with
          | halt ptr len => exact absurd hIt (hNH ptr len) | jump tgt => exact absurd hIt (hNJ tgt)
          | branch cnd tgt => exact absurd hIt (hNB cnd tgt) | _ => rfl
        have hIL : clampInstrLen p[t] = 1 := by cases hIt : p[t] with | halt ptr len => exact absurd hIt (hNH ptr len) | _ => rfl
        exact ⟨by simpa [pfxLen, hCL] using hBody0 ht (by rw [hCL]; simp), by rw [clampOffAux_succ pfxLen p ht, hIL]⟩,
      instr_jump := fun {t tgt} ht hI =>
        ⟨clampTarget pfxLen (clampOffAux pfxLen p p.length) p tgt,
          by simpa [pfxLen, hI, clampInstr] using hBody0 ht (by rw [hI]; simp [clampInstr]), fun hLt => by simp [clampTarget, hLt]⟩,
      instr_branch := fun {t tgt cnd} ht hI =>
        ⟨clampTarget pfxLen (clampOffAux pfxLen p p.length) p tgt,
          by simpa [pfxLen, hI, clampInstr] using hBody0 ht (by rw [hI]; simp [clampInstr]),
          fun hLt => by simp [clampTarget, hLt], by rw [clampOffAux_succ pfxLen p ht, hI]; rfl⟩,
      memInv_upd := fun hM haLt hRes => by rw [Function.update_of_ne (by omega)]; exact hM hRes,
      memInv_writeWords := fun {m out ws} hM hIco hRes => (writeWords_out _ _ _ _ (by
        by_cases hIn : out ≤ capAddr ∧ capAddr < out + ws.length
        · exfalso; have := hIco capAddr (Finset.mem_Ico.2 hIn); omega
        · omega)).trans (hM hRes),
      on_halt := fun hfb hPcLt hI hFitH hTimeH hMA hMC hTC hTOut => by
        obtain ⟨out', c_end', hExecEpi, hPost⟩ := clampEpilogue_exec impl (isPre := isPre) (isResume := isResume) p hw64 hCapFit hCapGe hCapRes
          hPcLt hI hFitH hTimeH hfb hPTime hMA hMC hTC hTOut
        rw [hExecEpi]; exact CoupPure.pure ⟨out', c_end', _, _, rfl, rfl, hPost⟩ }
  exact desSync_of_reloc impl hNE R hw64 hCapPos hDes (by dsimp [R]; omega) hRegAg hMemAg hMemCap hTchB hH

end SyncHelpers

/-- End-to-end `CoupPure` simulation for any unwrapped phase `p` with `HasDesPrologue p`. -/
theorem plainPhase_agree_coup {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} (p : RAMProgram numRegs) (bs : List Bool)
    {snap_c snap_o : RAMSnapshot numRegs}
    (hw64 : 64 ≤ w) (hCapPos : 1 < capAddr) (hDes : HasDesPrologue p)
    (hAg : SnapAgree capAddr snap_c snap_o)
    (hH : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) :
    CoupPure
      (fun o' o => ∃ out c_end' c_h,
        o' = some (out, c_end') ∧ o = some (out, c_h) ∧
        c_end'.time = c_h.time ∧ c_end'.queries = c_h.queries ∧
        SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩)
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_c bs))
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)) := by
  obtain ⟨d_c0, d_o0, tch_c0, tch_o0, hLoadC, hLoadO, hRegC, hRegO, _, hTchC0, hMemAg0, hHO⟩ :=
    ramLoad_agree_setup impl hNE p bs hAg hH
  simp only [ramRunPhase, hLoadC, hLoadO]
  let R : SyncReloc impl w T capAddr p :=
    { p' := p, pcMap := id, tOff := 0, tSlack := 0, fbSlack := 0, MemInv := fun _ => True,
      Post := fun o' o => ∃ out c_end' c_h, o' = some (out, c_end') ∧ o = some (out, c_h) ∧
        c_end'.time = c_h.time ∧ c_end'.queries = c_h.queries ∧
        SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩,
      hOffLe := le_rfl,
      instr_other := fun ht _ _ _ => ⟨List.getElem?_eq_getElem ht, rfl⟩,
      instr_jump := fun ht hI => ⟨_, hI ▸ List.getElem?_eq_getElem ht, fun _ => rfl⟩,
      instr_branch := fun ht hI => ⟨_, hI ▸ List.getElem?_eq_getElem ht, fun _ => rfl, rfl⟩,
      memInv_upd := fun _ _ => trivial, memInv_writeWords := fun _ _ => trivial,
      on_halt := fun {fb c_o ptr len mem_c tch_c} hfb hPcLt hI hFitH hTimeH hMA _ hTC hTOut => by
        have hOutAg := unpackWords_congr_mem (w := w) (ptr := c_o.data.regs ptr) (len := c_o.data.regs len)
          fun a h1 h2 => hMA a (hTOut a (Finset.mem_Ico.2 ⟨h1, h2⟩))
        have hp : p[c_o.pc]? = some (.halt ptr len) := hI ▸ List.getElem?_eq_getElem hPcLt
        simp only [id_eq, Nat.add_zero]; rw [show fb = (fb - 1) + 1 by omega]
        set c_c0 : RAMCfg numRegs := ⟨c_o.pc, ⟨c_o.data.regs, mem_c⟩, c_o.time, c_o.queries, tch_c⟩
        dsimp only [simR]; rw [ramRunWithin_det_halt impl (c := c_c0) hp (by dsimp [c_c0, ramInstrPreCost]; omega)
          (by unfold ramStep; dsimp only [c_c0]; rw [hp]; dsimp only; rw [ite_eq_left hFitH, hOutAg]) (by dsimp [c_c0]; omega)]
        exact CoupPure.pure ⟨_, _, _, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, hMA, fun a ha =>
          (Finset.mem_union.1 ha).elim (hTC a) fun h2 => Nat.lt_succ_of_lt (hTOut a h2)⟩ }
  exact desSync_of_reloc impl hNE R hw64 hCapPos hDes (by dsimp [R]; omega)
    (fun r h1 h2 h3 => by rw [hRegC, hRegO]; exact hAg.1 r h1 h2 h3) hMemAg0 trivial hTchC0 hHO

/-- End-to-end `CoupPure` simulation of `clampPhase capAddr isPre false p` (`handlePreP` /
`handlePostP`) on `snap_c` against unmodified `p` on shadow `snap_o`. -/
theorem clampPhase_agree_coup_query {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {S : Setup} {w T capAddr : ℕ} {isPre : Bool}
    (p : RAMProgram numRegs) (t : KeyIndQuery S) {snap_c snap_o : RAMSnapshot numRegs}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hCapPos : 1 < capAddr)
    (hDes : HasDesPrologue p) (hAg : SnapAgree capAddr snap_c snap_o)
    (hH : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o (BitCodec.encode t))),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) :
    let capVal := if isPre then hybridShcrAnsBudget S t + 1 else hybridShcrAnsBudget S t
    CoupPure
      (fun o' o => ∃ out' c_end' out c_h,
        o' = some (out', c_end') ∧ o = some (out, c_h) ∧
        ClampPostRel T capAddr isPre false capVal out' c_end' out c_h)
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none
        (clampPhase capAddr isPre false p) (T + 40) snap_c (BitCodec.encode t)))
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o (BitCodec.encode t))) := by
  intro capVal
  obtain ⟨d_c0, d_o0, tch_c0, tch_o0, hLoadC, hLoadO, hRegC, hRegO, hUnpC, hTchC0, hMemAg0, hHO⟩ :=
    ramLoad_agree_setup impl hNE p (BitCodec.encode t) hAg hH
  simp only [ramRunPhase, hLoadC, hLoadO]
  obtain ⟨pTime, regs₁, hpTime, hReg₁, hExecPfx⟩ :=
    clampPrefix_exec impl (isPre := isPre) (T := T) p t d_c0 tch_c0 hw64
      (lt_trans (Nat.lt_succ_self _) hCapFit) (hUnpC (by omega))
  have hExec := hExecPfx (T + 40 - pTime)
  rw [show T + 40 - pTime + pTime = T + 40 by omega] at hExec
  dsimp only [simR] at hExec; rw [hExec]
  have hPfxLen : (clampPrefix capAddr isPre false).length = 15 := by cases isPre <;> rfl
  have hCapGe : 2 ^ 10 ≤ capVal := by
    have := hybridShcrAnsBudget_ge_1024 S t; dsimp only [capVal]; split_ifs <;> omega
  have hC := clampPhase_desSync_coup impl hNE (isPre := isPre) (isResume := false)
    (capVal := capVal) (pTime := pTime) (d_o0 := d_o0) (tch_o0 := tch_o0)
    (regs_b := regs₁) (mem_b := Function.update d_c0.mem capAddr capVal)
    (tch_b := insert capAddr (insert 1 tch_c0))
    p hw64 hCapFit hCapPos hpTime hCapGe (fun h => by cases h) hDes
    (fun r h1 h2 h3 => by rw [hReg₁ r h1 h2 h3, hRegC, hRegO]; exact hAg.1 r h1 h2 h3)
    (fun a ha => by rw [Function.update_of_ne (by omega)]; exact hMemAg0 a ha)
    (fun _ => Function.update_self ..)
    (fun a ha => by simp only [Finset.mem_insert] at ha; rcases ha with rfl | rfl | hs <;> [omega; omega; exact hTchC0 a hs]) hHO
  rwa [hPfxLen] at hC

/-- End-to-end `CoupPure` simulation of `clampPhase capAddr false true p` (`resumeP`) on `snap_c`
against unmodified `p` on shadow `snap_o`. -/
theorem clampPhase_agree_coup_resume {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} (p : RAMProgram numRegs) (bs : List Bool)
    {snap_c snap_o : RAMSnapshot numRegs}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hCapPos : 1 < capAddr)
    (hDes : HasDesPrologue p) (hAg : SnapAgree capAddr snap_c snap_o)
    (hH : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) :
    CoupPure
      (fun o' o => ∃ out' c_end' out c_h,
        o' = some (out', c_end') ∧ o = some (out, c_h) ∧
        ClampPostRel T capAddr false true (2 ^ 15) out' c_end' out c_h)
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none
        (clampPhase capAddr false true p) (T + 40) snap_c bs))
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)) := by
  obtain ⟨d_c0, d_o0, tch_c0, tch_o0, hLoadC, hLoadO, hRegC, hRegO, _, hTchC0, hMemAg0, hHO⟩ :=
    ramLoad_agree_setup impl hNE p bs hAg hH
  simp only [ramRunPhase, hLoadC, hLoadO]
  have hPfxLen : (clampPrefix capAddr false true).length = 0 := rfl
  have hC := clampPhase_desSync_coup impl hNE (isPre := false)
    (isResume := true) (capVal := 2 ^ 15) (pTime := 0) (d_o0 := d_o0) (tch_o0 := tch_o0)
    (regs_b := d_c0.regs) (mem_b := d_c0.mem) (tch_b := tch_c0)
    p hw64 hCapFit hCapPos (by decide)
    (by decide) (fun _ => rfl) hDes
    (fun r h1 h2 h3 => by rw [hRegC, hRegO]; exact hAg.1 r h1 h2 h3)
    hMemAg0 (fun h => by cases h) hTchC0 hHO
  rwa [hPfxLen, Nat.sub_zero] at hC

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampRespBase
