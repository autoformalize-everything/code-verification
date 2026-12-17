/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import compileRedB appears in the exported generic static-cap theorem
public import Computational.Proofs.WordRAM.Compile.CodeSizeComp  -- proof-setup: allow-public-import ExtLC / ExtWC appear in exported premises
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExtWOp / CompOps appear in exported premises
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import RedCode / PhaseCode appear in exported premises

/-!
# Generic `SessStaticOK` for `compileRedB` (`Session/SessStaticOKGeneric`)

**Not trusted.** Proof-side only. Derives `SessStaticOK (compileRedB B w E EC R rc)` from
extension-code caps, phase-code caps, node/literal bounds, and numeric side conditions.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (OracleRAMTransducer RAMInstr ramProgramBits)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty bits)

namespace Computational.Proofs.WordRAM.Session.SessStaticOKGeneric

open Compile.CodeSize (compLitW compNodes exprNodes fmax wideBits wideSum wideSum_append
  wideSum_cons)
open Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Compile.CodeSizeCompile (ExtL)
open Compile.CodeSizeDepth (CompOps ExprOps ExtWOp compOpW compileComp_genW_op exprOpW)
open Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Compile.CompCompile (ExtCodeC compLen compReq)
open Compile.CompileRed (PhaseCode RedCode compilePhase compilePhase_length phaseProg
  ramProgramBits_le_caps)
open Compile.CompileSim (compileRedB)
open Compile.ExprCompile (ExtCode)
open Compile.Interface (numRegs)
open Compile.Transducer (mkTransducer)

/-- 1-stage static premise (`SessAdv1Spec.hProgBits` / `.hProgLen`). -/
@[expose] def SessStaticOK (T : OracleRAMTransducer) : Prop :=
  ramProgramBits T.initP + ramProgramBits T.handleP + ramProgramBits T.finishP ≤ 2 ^ 55 ∧
    T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42

theorem exprOpW_le_mul_nodes {S : Sig} {O : Ops S} {opW : O.Op → ℕ} {W₀ : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => opW o ≤ W₀) e → exprOpW opW e ≤ W₀ * exprNodes e := by
  intro Γ t e h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact Nat.zero_le _
  | op _ _ ih =>
      have := h.1; have := ih h.2; dsimp only [exprOpW, exprNodes]; rw [Nat.mul_add, Nat.mul_one]
      omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      have := ih h; dsimp only [exprOpW, exprNodes]; rw [Nat.mul_add]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      have := iha h.1; have := ihb h.2; dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add, Nat.mul_add]; omega
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      have := iha h.1; have := ihb h.2.1; have := ihc h.2.2; dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega

theorem compOpW_le_mul_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {opW : O.Op → ℕ} {W₀ : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => opW o ≤ W₀) c → compOpW opW c ≤ W₀ * compNodes c := by
  intro Γ t c h
  induction c with
  | ret e | sample _ e | query _ e =>
      have := exprOpW_le_mul_nodes e h; dsimp only [compOpW, compNodes]; rw [Nat.mul_add]; omega
  | bind _ _ ihc ihk =>
      have := ihc h.1; have := ihk h.2; dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have := exprOpW_le_mul_nodes b h.1; have := ihc h.2.1; have := ihd h.2.2
      dsimp only [compOpW, compNodes]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      have := exprOpW_le_mul_nodes e h.1; have := ihb h.2; dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add]; omega
  | consumeFirstM _ l _ mk ihp =>
      have := exprOpW_le_mul_nodes l h.1; have := ihp h.2.1
      have := exprOpW_le_mul_nodes mk h.2.2; dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
  | foldM _ l z _ ihf =>
      have := exprOpW_le_mul_nodes l h.1; have := exprOpW_le_mul_nodes z h.2.1
      have := ihf h.2.2; dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega

theorem compilePhase_caps_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w C : ℕ} {opW : O.Op → ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length ≤ pc.pre.length + pc.suf.length + C * compNodes cm + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + compLitW cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho
    hd hl
  have h4 := compLen_le_nodes E EC hC52 hEL hECL cm
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have : pc.ptr.val < 16 := pc.ptr.isLt; have : pc.len.val < 16 := pc.len.isLt
    unfold wideBits; exact ite_eq_left (by simp only [fmax]; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨by rw [compilePhase_length]; omega, ?_⟩
  simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; omega

/-- **Generic `SessStaticOK` for `compileRedB`.** -/
theorem compileRedB_sessStaticOK_of {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {B w N C cP D Qr Nn Lw Wop : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (rc : RedCode)
    (hN15 : 15 ≤ N) (hNb : 2 ^ 42 + 16 + N < 2 ^ 193) (hwN : w ≤ N) (hC52 : 52 ≤ C)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hpc : ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hdst : rc.init.dst ≤ D ∧ rc.step.dst ≤ D ∧ rc.fin.dst ≤ D)
    (hReq : compReq E EC R.init ≤ Qr * compNodes R.init ∧
      compReq E EC R.handle ≤ Qr * compNodes R.handle ∧
      compReq E EC R.finish ≤ Qr * compNodes R.finish)
    (hOps : CompOps (fun o => opW o ≤ Wop) R.init ∧ CompOps (fun o => opW o ≤ Wop) R.handle ∧
      CompOps (fun o => opW o ≤ Wop) R.finish)
    (hNodes : compNodes R.init + compNodes R.handle + compNodes R.finish ≤ Nn)
    (hLit : compLitW R.init + compLitW R.handle + compLitW R.finish ≤ Lw)
    (hNumReq : D + Qr * Nn ≤ N) (hNumLen : cP + C * Nn ≤ N)
    (hNumProg : 3 * (cP + 1) + C * Nn ≤ 2 ^ 42)
    (hNumBits : 28 * (3 * (cP + 1) + C * Nn + 6) * 193 + 5 * (Lw + Wop * Nn) ≤ 2 ^ 55) :
    SessStaticOK (compileRedB B w E EC R rc) := by
  have hMulSum : ∀ K : ℕ, K * compNodes R.init + K * compNodes R.handle + K * compNodes R.finish ≤
      K * Nn := fun K => by rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hNodes
  have hCsum := hMulSum C; have hQsum := hMulSum Qr; have hWsum := hMulSum Wop
  have hPhase : ∀ {Γ t} (pc : PhaseCode) (cm : Comp O I Γ t),
      pc ∈ [rc.init, rc.step, rc.fin] → pc.dst ≤ D →
      compReq E EC cm ≤ Qr * compNodes cm → CompOps (fun o => opW o ≤ Wop) cm →
      compNodes cm ≤ Nn →
      (compilePhase w E EC pc cm).length ≤ cP + C * compNodes cm + 1 ∧
      ramProgramBits (compilePhase w E EC pc cm) ≤
        28 * (cP + C * compNodes cm + 1 + 2) * 193 + 5 * (compLitW cm + Wop * compNodes cm) := by
    intro Γ t pc cm hmem hd hq ho hcm
    obtain ⟨h1, h2, h3⟩ := hpc pc hmem
    have hL := compLen_le_nodes E EC hC52 hEL hECL cm
    have hQC : Qr * compNodes cm ≤ Qr * Nn := Nat.mul_le_mul_left _ hcm
    have hCC : C * compNodes cm ≤ C * Nn := Nat.mul_le_mul_left _ hcm
    obtain ⟨c1, c2⟩ := compilePhase_caps_nodes E EC hN15 hwN hC52 hEW hECW hEL hECL pc cm h3
      (by omega) (by omega)
    have hW := compOpW_le_mul_nodes cm ho
    have hp : (compilePhase w E EC pc cm).length ≤ cP + C * compNodes cm + 1 := by omega
    have hb := ramProgramBits_le_caps hp (show wideSum N (compilePhase w E EC pc cm) ≤
      compLitW cm + compOpW opW cm by omega)
    have hb193 : bits (cP + C * compNodes cm + 1 + numRegs + N) ≤ 193 :=
      bits_le_of_lt_two_pow (by decide) (by dsimp only [numRegs]; omega)
    have hm := Nat.mul_le_mul_left (28 * (cP + C * compNodes cm + 1 + 2)) hb193
    exact ⟨hp, by linarith⟩
  obtain ⟨hpI, hbI⟩ := hPhase rc.init R.init (by simp) hdst.1 hReq.1 hOps.1 (by omega)
  obtain ⟨hpS, hbS⟩ := hPhase rc.step R.handle (by simp) hdst.2.1 hReq.2.1 hOps.2.1 (by omega)
  obtain ⟨hpF, hbF⟩ := hPhase rc.fin R.finish (by simp) hdst.2.2 hReq.2.2 hOps.2.2 (by omega)
  dsimp only [SessStaticOK, compileRedB, mkTransducer]
  exact ⟨by linarith, by omega⟩

end Computational.Proofs.WordRAM.Session.SessStaticOKGeneric
