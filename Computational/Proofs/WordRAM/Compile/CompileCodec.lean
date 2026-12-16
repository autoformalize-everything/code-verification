/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import

/-!
# Concrete codec phases for the compiled transducer

Untrusted. Concrete prefix / suffix code for `CompileRed.PhaseCode`, built from a deserializer /
serializer code family `CodecCode` (H7) and the glue blocks of `Phase`:

* init:   `[const regHp HB] ++ des ++ stStoreCode FB ‖ body ‖ pairLoadCode dst ++ serPreCode ++
  ser ++ serPostCode w ‖ halt`;
* handle: `des ++ stStoreCode FB ‖ body ‖ pairLoadCode dst ++ serPreCode ++ ser ++ serPostCode w ‖
  halt`;
* finish: `des ++ stStoreCode FB ‖ body ‖ finLoadCode dst ++ serPreCode ++ ser ++ serPostCode w ‖
  halt`.

`desSerOK_init` / `desSerOK_handle` / `desSerOK_finish` discharge the codec obligation
`CompileRed.DesSerOK` from the codec block hypotheses `Phase.DesOK` / `Phase.SerOK`, the layout
(`LayoutOK`, `WidthOK`, `InOK`) and the persistent-heap invariant `Phase.InvN`. Closed-form fuel:
`tPre = tD + 5` (init: `tD + 6`), `tSuf = tS + 12` (finish: `tS + 8`), so a phase takes
`tD + tB + tS + 18` (init `19`, finish `14`) with `tB = 28 * cost + xMax`.

`compileCodec` is the compiled transducer with these phases; `compileCodec_eval_eq` (`compile_sim`)
states that it computes `R.eval`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileCodec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr ramLoad
  OracleRAMTransducer TransducerWireSpec Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp FrameRepr Repr
  FrameDiscipline EnvFitsW wireSpec wireBridge AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll straight_spec AgreeOn
  Repr_transfer Repr_stable)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Phase (regX regSt regOut regLen DesOK DesPre SerOK
  SerHaltPre serPreCode serPostCode stStoreCode pairLoadCode finLoadCode pairLoadCode_exec
  pairLoadCode_safe finLoadCode_exec finLoadCode_safe desStore_spec desStore_facts det_post
  serHalt_spec InvN Hmax WidthOK LayoutOK InOK fits_mono loadCfg ramLoad_eq writeWords_input_lt
  writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg DesSerOK RedCode
  compileRed)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC ExtOKC compLen compReq CompXB
  compileComp_ok)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open OracleComp OracleSpec

/-! ## 1. Codec code and the concrete phase codes -/

/-- **Codec code family** (H7): per type, the deserializer and serializer programs at offset `o`
(jump targets are absolute), with offset-independent lengths. -/
structure CodecCode (S : Sig) where
  des : Ty S → Nat → RAMProgram numRegs
  ser : Ty S → Nat → RAMProgram numRegs
  desLen : Ty S → Nat
  serLen : Ty S → Nat
  tD : Nat
  tS : Nat
  des_length : ∀ t o, (des t o).length = desLen t
  ser_length : ∀ t o, (ser t o).length = serLen t

section Codes

variable {S : Sig}

/-- **Handle phase code** for input type `Qt`, response type `Rt`, body length `lB`. -/
@[expose] def handlePC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Qt Rt : Ty S) : PhaseCode where
  pre := cc.des Qt 0 ++ stStoreCode FB
  suf := pairLoadCode dst ++ (serPreCode ++ (cc.ser Rt (cc.desLen Qt + 5 + lB + 7 + 2) ++
    serPostCode w))
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := cc.tD + 5
  tSuf := 7 + (cc.tS + 5)
  xMax := xMax

/-- **Finish phase code** for input type `Bt`, result type `Ot`, body length `lB`. -/
@[expose] def finishPC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Bt Ot : Ty S) : PhaseCode where
  pre := cc.des Bt 0 ++ stStoreCode FB
  suf := finLoadCode dst ++ (serPreCode ++ (cc.ser Ot (cc.desLen Bt + 5 + lB + 3 + 2) ++
    serPostCode w))
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := cc.tD + 5
  tSuf := 3 + (cc.tS + 5)
  xMax := xMax

/-- **Init phase code** for input type `Xt`, output type `At`, body length `lB`. -/
@[expose] def initPC (cc : CodecCode S) (w FB HB dst room xMax lB : Nat) (Xt At : Ty S) : PhaseCode where
  pre := [.const regHp HB] ++ (cc.des Xt 1 ++ stStoreCode FB)
  suf := pairLoadCode dst ++ (serPreCode ++ (cc.ser At (1 + cc.desLen Xt + 5 + lB + 7 + 2) ++
    serPostCode w))
  ptr := regOut
  len := regLen
  offs := [1]
  dst := dst
  room := room
  tPre := 1 + (cc.tD + 5)
  tSuf := 7 + (cc.tS + 5)
  xMax := xMax

end Codes

/-! ## 2. Helpers -/

section Helpers

variable {S : Sig}

/-- `FrameDiscipline` is monotone in the time head. -/
theorem frameDiscipline_mono {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {hb dst room T T' : Nat} {c : RAMCfg numRegs} {v : t.denote} {c' : RAMCfg numRegs}
    (h : FrameDiscipline w enc t hb dst room T c v c') (hT : T ≤ T') :
    FrameDiscipline w enc t hb dst room T' c v c' := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := h
  exact ⟨d1, d2, by omega, d4, d5⟩

/-- Peel a prefix off a `BlockAt` of an append. -/
theorem blockAt_cons_right {p : RAMProgram numRegs} {o : Nat} {b₁ b₂ : RAMProgram numRegs}
    (h : BlockAt p o (b₁ ++ b₂)) {o' : Nat} (ho : o' = o + b₁.length) : BlockAt p o' b₂ := by
  subst ho; exact h.right

theorem blockAt_whole (p : RAMProgram numRegs) : BlockAt p 0 p := by
  intro i _; simp

end Helpers

/-! ## 3. Codec obligations -/

section DesSer

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Shared predicate-guarded `DesSerOK` core (`G = fun _ => True` gives `DesSerOK`;
`G = fun v => v ∈ gsupp ...` is definitionally `CompileSim.DesSerOKG`). -/
@[expose] def DesSerOKP (I : Iface S T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (pc : PhaseCode)
    (p : RAMProgram numRegs) (lB tB : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ) (G : t.denote → Prop) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
  ∃ (c0 : RAMCfg numRegs) (tP tS hw : Nat) (gP gS : RAMCfg numRegs → RAMCfg numRegs) (hb : Nat)
    (PreS : RAMCfg numRegs → Prop),
    ramLoad w snap bs = some c0 ∧ tP ≤ pc.tPre ∧ tS + hw ≤ pc.tSuf ∧
    BlockSpec (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ _ => True) tP
      (fun c => pure (some (gP c))) ∧
    FramePre w enc ρ pc.offs hb pc.dst pc.room tB (gP c0) ∧
    BlockSpec (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS
      (fun _ _ => True) tS (fun c => pure (some (gS c))) ∧
    ∀ tm, tm ≤ tB → ∀ v c', c'.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room tm (gP c0) v c' → G v →
      PreS c' ∧
      MainSecurity.Fits w ((gS c').data.regs pc.ptr +
        MainSecurity.wordsFor w ((gS c').data.regs pc.len)) ∧
      MainSecurity.wordsFor w ((gS c').data.regs pc.len) ≤ hw ∧
      Rel (Computational.Proofs.WordRAM.Compile.PhaseSim.haltOut w pc.ptr pc.len (gS c'),
        haltSnap w pc.ptr pc.len (gS c')) (m v)

theorem desStore_framePre2 (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (P : RAMProgram numRegs) (lD tD FB HB dst room tB H_in H_cap Hm : Nat) {σ Qt : Ty S}
    (InD : List Bool → Qt.denote → Prop)
    (hL : LayoutOK FB HB dst room)
    (hFm : Fits w Hm) (hCap : H_cap ≤ Hm) (hStep : H_in + tD + tB ≤ H_cap)
    (hst : BlockAt P lD (stStoreCode FB))
    (hDes : DesOK (spec := wireSpec I) w M enc P 0 lD HB tD Qt InD)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv1 : HB ≤ snap.data.regs regHp) (hinv2 : snap.data.regs regHp ≤ H_in)
    (hinv3 : Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (bs : List Bool) (q : Qt.denote) (hin : InOK w HB bs) (hq : InD bs q) :
    ∃ (gD : RAMCfg numRegs → RAMCfg numRegs),
      let c0 := loadCfg w snap bs
      let c1 := execs (stStoreCode FB) (gD c0)
      ramLoad w snap bs = some c0 ∧
      BlockSpec (spec := wireSpec I) w M P 0 (lD + 5) (fun c => c = c0) (fun _ _ => True) (tD + 5)
        (fun c => pure (some (execs (stStoreCode FB) (gD c)))) ∧
      FramePre w enc (.cons s (.cons q .nil) : Env [σ, Qt]) [0, 1] HB dst room tB c1 ∧
      c1.data.regs regFp = FB ∧ HB ≤ c1.data.regs regHp ∧ c1.data.regs regHp ≤ H_in + tD := by
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  have hload := ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm)
  set c0 := loadCfg w snap bs
  have hhp0 : c0.data.regs regHp = snap.data.regs regHp := rfl
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hP := desStore_spec w M enc P 0 lD FB HB tD Qt bs q hD (by simpa using hst)
    (fits_mono (by omega) hFm)
  have hDpre : DesPre w HB tD bs c0 :=
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, fits_mono (by omega) hFm⟩
  obtain ⟨-, hPpost, -⟩ := det_post hP (c := c0) rfl hDpre
  set cD := gD c0
  set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, -, f6, f7, f8⟩ := desStore_facts w enc FB HB tD Qt q c0 hPpost (by omega)
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w enc hagree (by omega) σ s _ hinv3
  refine ⟨gD, hload,
    block_mono hP (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ _ => trivial) le_rfl,
    ?_, f1, by rw [f2]; omega, by rw [f2]; omega⟩
  show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
      (.cons s (.cons q .nil)) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
    c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
    Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons q .nil))
  rw [f1, f2]
  refine ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
    fits_mono (by omega) hFm,
    ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ σ s _ hs,
     Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ Qt q _ f7, trivial⟩⟩

/-- Shared `pairLoadCode dst ++ serPreCode ++ ser ++ serPostCode w` suffix assembly for both
`init` and `handle` phases (parametric in exit guard `G`, serializer guard `P_out`, and `H_out`). -/
theorem pairSuf_spec (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (P : RAMProgram numRegs) (o lS FB HB dst room tB tS H_out Hm : Nat) {σ Rt : Ty S}
    (c1 : RAMCfg numRegs)
    (G : (Rt.prod σ).denote → Prop) (P_out : Rt.denote → Prop) (Out : List Bool → Rt.denote → Prop)
    (hG : ∀ v, G v → P_out v.1)
    (hL : LayoutOK FB HB dst room) (hFm : Fits w Hm) (hWH : Fits w (Hm + tS))
    (hWS : Fits w (tS * w)) (hHout : H_out ≤ Hm)
    (hc1Fp : c1.data.regs regFp = FB) (hc1HB : HB ≤ c1.data.regs regHp)
    (hc1Bound : c1.data.regs regHp + tB ≤ H_out)
    (hld : BlockAt P o (pairLoadCode dst))
    {tSH hw' : Nat} {gH : RAMCfg numRegs → RAMCfg numRegs}
    (hH : BlockSpec (spec := wireSpec I) w M P (o + 7) (2 + lS + 3)
      (fun c => ∃ r, P_out r ∧ SerHaltPre w enc HB Hm tS Rt r c)
      (fun c c' => ∀ r, P_out r → SerHaltPre w enc HB Hm tS Rt r c →
        Computational.Proofs.WordRAM.Compile.Phase.SerHaltPost w hw' Out r c c')
      tSH (fun c => pure (some (gH c)))) :
    let FDG : (Rt.prod σ).denote → RAMCfg numRegs → Prop := fun v c' =>
      FrameDiscipline w enc (Rt.prod σ) HB dst room tB c1 v c' ∧ G v
    BlockSpec (spec := wireSpec I) w M P o (7 + (2 + lS + 3)) (fun c => ∃ v, FDG v c)
      (fun _ _ => True) (7 + tSH) (fun c => pure (some (gH (execs (pairLoadCode dst) c)))) ∧
    ∀ tm, tm ≤ tB → ∀ v c', c'.pc = o →
      FrameDiscipline w enc (Rt.prod σ) HB dst room tm c1 v c' → G v →
      (∃ u, FDG u c') ∧
      Fits w ((gH (execs (pairLoadCode dst) c')).data.regs regOut +
        MainSecurity.wordsFor w ((gH (execs (pairLoadCode dst) c')).data.regs regLen)) ∧
      MainSecurity.wordsFor w ((gH (execs (pairLoadCode dst) c')).data.regs regLen) ≤ hw' ∧
      Out (Computational.Proofs.WordRAM.Compile.PhaseSim.haltOut w regOut regLen
        (gH (execs (pairLoadCode dst) c'))) v.1 ∧
      HB ≤ (haltSnap w regOut regLen (gH (execs (pairLoadCode dst) c'))).data.regs regHp ∧
      (haltSnap w regOut regLen (gH (execs (pairLoadCode dst) c'))).data.regs regHp ≤ H_out ∧
      Repr w enc HB ((haltSnap w regOut regLen (gH (execs (pairLoadCode dst) c'))).data.regs regHp)
        (haltSnap w regOut regLen (gH (execs (pairLoadCode dst) c'))).data.mem σ v.2
        ((haltSnap w regOut regLen (gH (execs (pairLoadCode dst) c'))).data.regs regSt) := by
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  have hL1 : BlockSpec (spec := wireSpec I) w M P o 7 (SafeAll w (pairLoadCode dst))
      (fun c c' => c' = execs (pairLoadCode dst) c) 7
      (fun c => pure (some (execs (pairLoadCode dst) c))) :=
    straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) o hld
  let FDG : (Rt.prod σ).denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc (Rt.prod σ) HB dst room tB c1 v c' ∧ G v
  have hFD : ∀ v c', FrameDiscipline w enc (Rt.prod σ) HB dst room tB c1 v c' →
      c'.data.regs regHp ≤ H_out ∧ SafeAll w (pairLoadCode dst) c' ∧
      SerHaltPre w enc HB Hm tS Rt v.1 (execs (pairLoadCode dst) c') ∧
      Repr w enc HB (c'.data.regs regHp) c'.data.mem σ v.2
        ((execs (pairLoadCode dst) c').data.regs regSt) ∧ HB ≤ c'.data.regs regHp := by
    rintro v c' ⟨d1, d2, d3, d4, -⟩
    simp only [hc1Fp] at d1 d4
    obtain ⟨_, _, _, x3, x4⟩ := d4
    obtain ⟨e1, e2, e3, _, e5⟩ := pairLoadCode_exec dst c'
    refine ⟨by omega,
      pairLoadCode_safe w dst c' (fits_mono (by omega) hFm)
        (by rw [d1]; exact fits_mono (by omega) hFm) (by rw [d1]; exact fits_mono (by omega) hFm),
      ⟨by rw [e1, e3, e5, d1]; exact x3, by rw [e3]; omega, by rw [e3]; omega,
        fits_mono (by omega) hWH, hWS⟩,
      by rw [e2, d1]; exact x4, by omega⟩
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1).2.1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    exact ⟨v.1, hG v hvG, (hFD v c hvD).2.2.1⟩)
  refine ⟨block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, ?_⟩
  intro tm htm v c' hpc hvD hvG
  have hvD' := frameDiscipline_mono hvD htm
  obtain ⟨hbound, -, hSH, hSt, hHB⟩ := hFD v c' hvD'
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hvD', hvG⟩).2
  obtain ⟨o1, o2, o3, _, o5, o6, o7⟩ := hHpost v.1 (hG v hvG) hSH
  obtain ⟨_, _, e3, _, e5⟩ := pairLoadCode_exec dst c'
  refine ⟨⟨v, hvD', hvG⟩, o2, o7, o1, by simp only [haltSnap]; rw [o3, e3]; exact hHB,
    by simp only [haltSnap]; rw [o3, e3]; exact hbound, ?_⟩
  simp only [haltSnap]; rw [o3, e3, o5]
  exact Repr_stable w enc (fun a _ ha => by rw [o6 a (by rw [e3]; exact ha), e5]) σ v.2 _ hSt

/-- Unified predicate-guarded handle codec obligation (discharges both `desSerOK_handle` and
`CompileSim.desSerOK_handle_gsupp`). -/
theorem desSerOK_handle_gen (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Qt Rt : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Qt.denote → Prop) {β : Type} (m : (Rt.prod σ).denote → β)
    (G : (Rt.prod σ).denote → Prop) (P_out : Rt.denote → Prop) (Out : List Bool → Rt.denote → Prop)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hW : WidthOK w HB Δ qFuel cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (handlePC cc w FB dst room xMax lB Qt Rt) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    (n : Nat) (hn : n < qFuel) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ qFuel σ (n + 1) snap s)
    (bs : List Bool) (q : Qt.denote) (hin : InOK w HB bs) (hq : InD bs q)
    (hG : ∀ v, G v → P_out v.1)
    {tSH hw' : Nat} {gH : RAMCfg numRegs → RAMCfg numRegs}
    (hSH_le : tSH + hw' ≤ cc.tS + 5)
    (hH : BlockSpec (spec := wireSpec I) w M
      (phaseProg (handlePC cc w FB dst room xMax lB Qt Rt) body)
      (cc.desLen Qt + 5 + lB + 7) (2 + cc.serLen Rt + 3)
      (fun c => ∃ r, P_out r ∧ SerHaltPre w enc HB (Hmax HB Δ qFuel) cc.tS Rt r c)
      (fun c c' => ∀ r, P_out r → SerHaltPre w enc HB (Hmax HB Δ qFuel) cc.tS Rt r c →
        Computational.Proofs.WordRAM.Compile.Phase.SerHaltPost w hw' Out r c c')
      tSH (fun c => pure (some (gH c))))
    (hOut : ∀ bs' snap' v, G v → Out bs' v.1 → InvN w enc HB Δ qFuel σ n snap' v.2 →
      Rel (bs', snap') (m v)) :
    DesSerOKP I w M enc (handlePC cc w FB dst room xMax lB Qt Rt)
      (phaseProg (handlePC cc w FB dst room xMax lB Qt Rt) body) lB tB snap bs (.prod Rt σ)
      (.cons s (.cons q .nil) : Env [σ, Qt]) G m Rel := by
  set P := phaseProg (handlePC cc w FB dst room xMax lB Qt Rt) body
  set lD := cc.desLen Qt
  set lS := cc.serLen Rt
  have h0 : BlockAt P 0 (cc.des Qt 0 ++ (stStoreCode FB ++ (body ++ (pairLoadCode dst ++
      (serPreCode ++ (cc.ser Rt (lD + 5 + lB + 7 + 2) ++ (serPostCode w ++
        [.halt regOut regLen]))))))) := by
    simp only [P, phaseProg, handlePC, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [lD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := lD + 5 + lB) (by simp [hlB])
  obtain ⟨_, hWH, hWS⟩ := hW
  set Hm := Hmax HB Δ qFuel
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hk1 : (qFuel - (n + 1) + 1) * Δ + Δ = (qFuel - n + 1) * Δ := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hk2 : (qFuel - n + 1) * Δ ≤ (qFuel + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (qFuel + 2) * Δ := rfl
  obtain ⟨gD, hload, hP, hframe, hfFp, hfHB, hfLe⟩ := desStore_framePre2 (I := I) w M enc P lD cc.tD
    FB HB dst room tB (HB + (qFuel - (n + 1) + 1) * Δ) (HB + (qFuel - n + 1) * Δ) Hm InD hL hFm
    (by omega) (by omega) h1.left hDes snap s hinv.1 hinv.2.1 hinv.2.2 bs q hin hq
  obtain ⟨hSfx, hsuf⟩ := pairSuf_spec (I := I) w M enc P (lD + 5 + lB) lS FB HB dst room tB cc.tS
    (HB + (qFuel - n + 1) * Δ) Hm (execs (stStoreCode FB) (gD (loadCfg w snap bs))) G P_out Out hG
    hL hFm hWH hWS (by omega) hfFp hfHB (by omega) h3.left hH
  have hpl : (handlePC cc w FB dst room xMax lB Qt Rt).pre.length = lD + 5 := by
    simp [handlePC, lD, cc.des_length, stStoreCode]
  have hsl : (handlePC cc w FB dst room xMax lB Qt Rt).suf.length = 7 + (2 + lS + 3) := by
    simp [handlePC, lS, cc.ser_length, pairLoadCode, serPreCode, serPostCode]; omega
  refine ⟨loadCfg w snap bs, cc.tD + 5, 7 + tSH, hw', fun c => execs (stStoreCode FB) (gD c),
    fun c => gH (execs (pairLoadCode dst) c), HB, _, hload, le_rfl, by simp [handlePC]; omega,
    by rw [hpl]; exact hP, hframe, by rw [hpl, hsl]; exact hSfx, ?_⟩
  intro tm htm v c' hpc hvD hvG
  rw [hpl] at hpc
  obtain ⟨hpre, hfit, hhw, ho, hh1, hh2, hh3⟩ := hsuf tm htm v c' hpc hvD hvG
  exact ⟨hpre, hfit, hhw, hOut _ _ v hvG ho ⟨hh1, hh2, hh3⟩⟩

theorem desSerOK_finish_gen (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Bt Ot : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Bt.denote → Prop)
    (G : Ot.denote → Prop) (P_out : Ot.denote → Prop) (Out : List Bool → Ot.denote → Prop)
    (RelO : List Bool → Ot.denote → Prop)
    (hW : WidthOK w HB Δ qFuel cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    (n : Nat) (hn : n ≤ qFuel) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ qFuel σ n snap s)
    (bs : List Bool) (b : Bt.denote) (hin : InOK w HB bs) (hb : InD bs b)
    (hG : ∀ v, G v → P_out v)
    {tSH hw' : Nat} {gH : RAMCfg numRegs → RAMCfg numRegs}
    (hSH_le : tSH + hw' ≤ cc.tS + 5)
    (hH : BlockSpec (spec := wireSpec I) w M
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 3) (2 + cc.serLen Ot + 3)
      (fun c => ∃ r, P_out r ∧ SerHaltPre w enc HB (Hmax HB Δ qFuel) cc.tS Ot r c)
      (fun c c' => ∀ r, P_out r → SerHaltPre w enc HB (Hmax HB Δ qFuel) cc.tS Ot r c →
        Computational.Proofs.WordRAM.Compile.Phase.SerHaltPost w hw' Out r c c')
      tSH (fun c => pure (some (gH c))))
    (hOut : ∀ bs' v, G v → Out bs' v → RelO bs' v) :
    DesSerOKP I w M enc (finishPC cc w FB dst room xMax lB Bt Ot)
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body) lB tB snap bs Ot
      (.cons s (.cons b .nil) : Env [σ, Bt]) G id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) := by
  set P := phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body
  set lD := cc.desLen Bt
  set lS := cc.serLen Ot
  have h0 : BlockAt P 0 (cc.des Bt 0 ++ (stStoreCode FB ++ (body ++ (finLoadCode dst ++
      (serPreCode ++ (cc.ser Ot (lD + 5 + lB + 3 + 2) ++ (serPostCode w ++
        [.halt regOut regLen]))))))) := by
    simp only [P, phaseProg, finishPC, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [lD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := lD + 5 + lB) (by simp [hlB])
  obtain ⟨_, hWH, hWS⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  set Hm := Hmax HB Δ qFuel
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hk3 : (qFuel - n + 1) * Δ + Δ ≤ (qFuel + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (qFuel + 2) * Δ := rfl
  obtain ⟨gD, hload, hP, hframe, hfFp, hfHB, hfLe⟩ := desStore_framePre2 (I := I) w M enc P lD cc.tD
    FB HB dst room tB (HB + (qFuel - n + 1) * Δ) Hm Hm InD ⟨hdst, hHB0, hFB⟩ hFm
    le_rfl (by omega) h1.left hDes snap s hinv.1 hinv.2.1 hinv.2.2 bs b hin hb
  set c0 := loadCfg w snap bs
  set c1 := execs (stStoreCode FB) (gD c0)
  have hL1 : BlockSpec (spec := wireSpec I) w M P (lD + 5 + lB) 3 (SafeAll w (finLoadCode dst))
      (fun c c' => c' = execs (finLoadCode dst) c) 3
      (fun c => pure (some (execs (finLoadCode dst) c))) :=
    straight_spec (spec := wireSpec I) w M P (finLoadCode dst) (lD + 5 + lB) h3.left
  let FDG : Ot.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc Ot HB dst room tB c1 v c' ∧ G v
  have hFD : ∀ v c', FrameDiscipline w enc Ot HB dst room tB c1 v c' →
      SafeAll w (finLoadCode dst) c' ∧
      SerHaltPre w enc HB Hm cc.tS Ot v (execs (finLoadCode dst) c') := by
    rintro v c' ⟨d1, d2, d3, d4, -⟩
    simp only [hfFp] at d1 d4
    obtain ⟨e1, _, e3, _, e5⟩ := finLoadCode_exec dst c'
    refine ⟨finLoadCode_safe w dst c' (fits_mono (by omega) hFm)
        (by rw [d1]; exact fits_mono (by omega) hFm),
      by rw [e1, e3, e5, d1]; exact d4, by rw [e3]; omega, by rw [e3]; omega,
      fits_mono (by omega) hWH, hWS⟩
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1).1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    exact ⟨v, hG v hvG, (hFD v c hvD).2⟩)
  have hpl : (finishPC cc w FB dst room xMax lB Bt Ot).pre.length = lD + 5 := by
    simp [finishPC, lD, cc.des_length, stStoreCode]
  have hsl : (finishPC cc w FB dst room xMax lB Bt Ot).suf.length = 3 + (2 + lS + 3) := by
    simp [finishPC, lS, cc.ser_length, finLoadCode, serPreCode, serPostCode]; omega
  refine ⟨c0, cc.tD + 5, 3 + tSH, hw', fun c => execs (stStoreCode FB) (gD c),
    fun c => gH (execs (finLoadCode dst) c), HB, fun c => ∃ v, FDG v c, hload, le_rfl,
    by simp [finishPC]; omega, by rw [hpl]; exact hP, hframe,
    by rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, ?_⟩
  intro tm htm v c' hpc hvD hvG
  rw [hpl] at hpc
  have hvD' := frameDiscipline_mono hvD htm
  obtain ⟨-, hSH⟩ := hFD v c' hvD'
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hvD', hvG⟩).2
  obtain ⟨o1, o2, -, -, -, -, o7⟩ := hHpost v (hG v hvG) hSH
  exact ⟨⟨v, hvD', hvG⟩, o2, o7, hOut _ v hvG o1⟩

theorem desSerOK_init (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Xt At : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Xt.denote → Prop) {β : Type} (dec : List Bool → β) (ra : At.denote → β)
    (Out : List Bool → At.denote → Prop)
    (hW : WidthOK w HB Δ qFuel cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (initPC cc w FB HB dst room xMax lB Xt At) body) 1 (cc.desLen Xt) HB cc.tD Xt InD)
    (hser : SerOK (spec := wireSpec I) w M enc
      (phaseProg (initPC cc w FB HB dst room xMax lB Xt At) body)
      (1 + cc.desLen Xt + 5 + lB + 7 + 2) (cc.serLen At) HB (Hmax HB Δ qFuel) cc.tS At Out)
    (hOut : ∀ bs r, Out bs r → dec bs = ra r)
    (bs : List Bool) (x : Xt.denote) (hin : InOK w HB bs) (hx : InD bs x) :
    DesSerOK I w M enc (initPC cc w FB HB dst room xMax lB Xt At)
      (phaseProg (initPC cc w FB HB dst room xMax lB Xt At) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt])
      (fun v => (ra v.1, v.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) =>
        dec p.1 = z.1 ∧ InvN w enc HB Δ qFuel σ qFuel p.2 z.2) := by
  set P := phaseProg (initPC cc w FB HB dst room xMax lB Xt At) body
  set lD := cc.desLen Xt; set lS := cc.serLen At
  have h0 : BlockAt P 0 ([.const regHp HB] ++ (cc.des Xt 1 ++ (stStoreCode FB ++ (body ++
      (pairLoadCode dst ++ (serPreCode ++ (cc.ser At (1 + lD + 5 + lB + 7 + 2) ++
        (serPostCode w ++ [.halt regOut regLen])))))))) := by
    simp only [P, phaseProg, initPC, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right (blockAt_cons_right h0 (o' := 1) (by simp))
    (o' := 1 + lD) (by simp [lD, cc.des_length])
  have h3 := blockAt_cons_right (blockAt_cons_right h1 (o' := 1 + lD + 5) (by simp [stStoreCode]))
    (o' := 1 + lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := 1 + lD + 5 + lB + 7) (by simp [pairLoadCode])
  have h6 := blockAt_cons_right (blockAt_cons_right h4 (o' := 1 + lD + 5 + lB + 7 + 2)
    (by simp [serPreCode])) (o' := 1 + lD + 5 + lB + 7 + (2 + lS))
    (by simp [lS, cc.ser_length]; omega)
  obtain ⟨hw, hWH, hWS⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  set Hm := Hmax HB Δ qFuel
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hk3 : Δ ≤ (qFuel + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  have hHm' : Hm = HB + (qFuel + 2) * Δ := rfl
  have hHBf : Fits w HB := fits_mono (by omega) hFm
  have hload := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf
  set c0 := loadCfg w (RAMSnapshot.empty numRegs) bs
  obtain ⟨gD, hD⟩ := hDes bs x hx
  have hP2 := desStore_spec w M enc P 1 lD FB HB cc.tD Xt bs x hD h1.left (fits_mono (by omega) hFm)
  have hP1' : BlockSpec (spec := wireSpec I) w M P 0 1 (fun c => c = c0)
      (fun c c' => c' = execs [.const regHp HB] c) 1
      (fun c => pure (some (execs [.const regHp HB] c))) :=
    block_mono (straight_spec (spec := wireSpec I) w M P [.const regHp HB] 0 h0.left)
      (fun _ _ _ => ⟨hHBf, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  set cA := execs [RAMInstr.const regHp HB] c0
  have hA1 : cA.data.regs regHp = HB := by simp [cA, exec, MainSecurity.RAMData.set, Function.update]
  have hA2 : cA.data.mem = c0.data.mem := by simp [cA, exec, MainSecurity.RAMData.set]
  have hDpre : DesPre w HB cc.tD bs cA :=
    ⟨fun i hi => by rw [hA2]; exact writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega,
      by rw [hA1]; exact fits_mono (by omega) hWH⟩
  have hP0 := det_seq (o := 0) (la := 1) hP1' hP2 (by rintro c - rfl - -; exact hDpre)
  rw [show 1 + (lD + 5) = 1 + lD + 5 by omega] at hP0
  obtain ⟨-, -, -, hPpost, -⟩ := det_post hP0 (c := c0) rfl rfl
  set cD := gD cA; set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, -, -, f7, -⟩ := desStore_facts w enc FB HB cc.tD Xt x cA hPpost (by omega)
  rw [hA1] at f3 f4
  have hframe : FramePre w enc (.cons x .nil : Env [Xt]) [1] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons x .nil) [1] ∧ (∀ o ∈ [1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons x .nil)
    rw [f1, f2]
    exact ⟨⟨f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      fits_mono (by omega) hFm,
      ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ Xt x _ f7, trivial⟩⟩
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHalt_spec (spec := wireSpec I) w hw M enc P
    (1 + lD + 5 + lB + 7) lS HB Hm cc.tS At Out h4.left hser h6.left
  obtain ⟨hSfx, hsuf⟩ := pairSuf_spec (I := I) w M enc P (1 + lD + 5 + lB) lS FB HB dst room tB
    cc.tS (HB + Δ) Hm c1 (fun _ => True) (fun _ => True) Out (fun _ _ => trivial) ⟨hdst, hHB0, hFB⟩
    hFm hWH hWS (by omega) f1 (by rw [f2]; omega) (by rw [f2]; omega) h3.left
    (block_mono hH (fun _ _ ⟨r, _, hr⟩ => ⟨r, hr⟩) (fun _ _ _ _ _ hp r _ hr => hp r hr) le_rfl)
  have hpl : (initPC cc w FB HB dst room xMax lB Xt At).pre.length = 1 + lD + 5 := by
    simp [initPC, lD, cc.des_length, stStoreCode]; omega
  have hsl : (initPC cc w FB HB dst room xMax lB Xt At).suf.length = 7 + (2 + lS + 3) := by
    simp [initPC, lS, cc.ser_length, pairLoadCode, serPreCode, serPostCode]; omega
  refine ⟨c0, 1 + (cc.tD + 5), 7 + tSH, hw',
    fun c => execs (stStoreCode FB) (gD (execs [.const regHp HB] c)),
    fun c => gH (execs (pairLoadCode dst) c), HB, _, hload, le_rfl, by simp [initPC]; omega,
    by rw [hpl]; exact block_mono hP0 (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, hframe,
    by rw [hpl, hsl]; exact hSfx, ?_⟩
  intro tm htm v c' hpc hv
  rw [hpl] at hpc
  obtain ⟨hpre, hfit, hhw, ho, hh1, hh2, hh3⟩ := hsuf tm htm v c' hpc hv trivial
  refine ⟨hpre, hfit, hhw, hOut _ _ ho, ?_⟩
  simp only [InvN, Nat.sub_self, Nat.zero_add, Nat.one_mul]
  exact ⟨hh1, hh2, hh3⟩

end DesSer

/-! ## 4. The compiled transducer with concrete codec phases (`compile_sim`) -/

section Codec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Codec phase codes of `R`: each phase's frame window is its body's `compReq`, the body length
is `compLen`. -/
@[expose] def codecRC (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    RedCode where
  init := initPC cc w FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  step := handlePC cc w FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R
  fin := finishPC cc w FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out

/-- **The compiled transducer** `compile R` with codec `cc`, frame base `FB`, heap base `HB`,
result slot `dst` and extra-time caps `xI`, `xS`, `xF`. -/
@[expose] def compileCodec (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    OracleRAMTransducer :=
  compileRed w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)

end Codec

end Computational.Proofs.WordRAM.Compile.CompileCodec
