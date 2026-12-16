/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordCodecIface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves

/-!
# Touched-address sidecar for MacroWord codecs and phase/query wrappers

Untrusted, strictly additive sidecar (`Compile/Touched/MacroWord.lean`). Bridges canonical `DetBT`
combinators and `navCode` bounds from `Compile/CodecSchema/Leaves.lean`, and defines the shared
codec/phase touched contracts (`SerFOKT`, `DesFOKT`, `DesOKT`, `SerOKPT`, `SerOKT`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.MacroWord

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rONE navStep navSteps navCode NavIn)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre SerFOK DesFPre DesFOK)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP serOKP_of_serOK)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  InstrsTouchedBelow BlockTouched BlockExitsTouched touchedBelow_of_det)

/-! ## 1. `DetBT` combinators (bridged from `CodecSchema.Leaves`) -/

section DetBT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- Deterministic straight-line block carrying both postcondition `Q` and exit touched bound `B`. -/
abbrev DetBT (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat) (Pre : RAMCfg r → Prop)
    (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop) (t : Nat)
    (B : RAMCfg r → Nat) : Prop :=
  DetB (spec := spec) w M p o len Pre g (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') t

theorem DetBT.toDetB {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) : DetB (spec := spec) w M p o len Pre g Q t :=
  CodecSchema.Leaves.DetBT.toDetB h

theorem DetBT.touched {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) {c : RAMCfg r} (hpc : c.pc = o)
    (hc : Pre c) : TouchedBelow (B c) c (g c) :=
  (h.facts hpc hc).2.1.2

theorem DetBT.toBlockExitsTouched {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  CodecSchema.Leaves.DetBT.toBlockExitsTouched h

theorem DetBT.toBlockTouched {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  CodecSchema.Leaves.DetBT.toBlockTouched h

/-- Combine any black-box `DetB` with a model-free `BlockTouched` proof into a `DetBT`. -/
theorem DetBT.of_detB_blockTouched {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hD : DetB (spec := spec) w M p o len Pre g Q t)
    (hT : BlockTouched (spec := spec) w M p o len Pre B) :
    DetBT (spec := spec) w M p o len Pre g Q t B :=
  hD.mono' (fun _ hc => hc) (fun _ hpc hc hq => ⟨hq, touchedBelow_of_det hD hT hpc hc⟩) le_rfl

theorem DetBT.mono {o len t t' : Nat} {Pre Pre' : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q Q' : RAMCfg r → RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) (ht : t ≤ t') :
    DetBT (spec := spec) w M p o len Pre' g Q' t' B' :=
  CodecSchema.Leaves.DetBT.mono h hPre hQ hB ht

theorem DetBT.len_eq {o len len' t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) (e : len = len') :
    DetBT (spec := spec) w M p o len' Pre g Q t B :=
  e ▸ h

theorem detBT_vac (o len t : Nat) (g : RAMCfg r → RAMCfg r)
    (Q : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat) :
    DetBT (spec := spec) w M p o len (fun _ => False) g Q t B :=
  CodecSchema.Leaves.detBT_vac o len t g Q B

theorem detBT_straight (is : List (RAMInstr r)) (o : Nat) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is) (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) (fun _ _ => True) is.length B :=
  CodecSchema.Leaves.detBT_straight is o hb Pre B hsafe (fun c _ hc => htch c hc)

theorem detBT_seq {o la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop}
    {gA gB : RAMCfg r → RAMCfg r} {QA QB : RAMCfg r → RAMCfg r → Prop} {BA BB B : RAMCfg r → Nat}
    (hA : DetBT (spec := spec) w M p o la PreA gA QA tA BA)
    (hB : DetBT (spec := spec) w M p (o + la) lb PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c) :
    DetBT (spec := spec) w M p o (la + lb) PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) B :=
  CodecSchema.Leaves.detBT_seq hA hB hmid hBA hBB

theorem detBT_ite_true {o le lt tT : Nat} (cnd : RAMCond r) {Pre PreT : RAMCfg r → Prop}
    {gT : RAMCfg r → RAMCfg r} {QT : RAMCfg r → RAMCfg r → Prop} {BT B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : DetBT (spec := spec) w M p (o + le + 2) lt PreT gT QT tT BT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2)))
    (hBT : ∀ c, c.pc = o → Pre c → BT (goto c (o + le + 2)) ≤ B c) :
    DetBT (spec := spec) w M p o (le + 2 + lt) Pre (fun c => gT (goto c (o + le + 2)))
      (fun c c' => QT (goto c (o + le + 2)) c') (tT + 2) B :=
  CodecSchema.Leaves.detBT_ite_true cnd hbr hj hT hc hPT hBT

theorem detBT_ite_false {o le lt tE : Nat} (cnd : RAMCond r) {Pre PreE : RAMCfg r → Prop}
    {gE : RAMCfg r → RAMCfg r} {QE : RAMCfg r → RAMCfg r → Prop} {BE B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hE : DetBT (spec := spec) w M p (o + 1) le PreE gE QE tE BE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hBE : ∀ c, c.pc = o → Pre c → BE (goto c (o + 1)) ≤ B c) :
    DetBT (spec := spec) w M p o (le + 2 + lt) Pre
      (fun c => goto (gE (goto c (o + 1))) (o + (le + 2 + lt)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) B :=
  CodecSchema.Leaves.detBT_ite_false cnd hbr hj hE hc hPE hBE

theorem detBT_param {A : Type} {o len t : Nat} (Pre : RAMCfg r → Prop) (φ : RAMCfg r → A)
    (Pa : A → RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetBT (spec := spec) w M p o len (Pa a) g (fun c c' => φ c = a → Q c c') t B) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B :=
  det_param (spec := spec) Pre φ Pa (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') hPa fun a =>
    let ⟨g, hg⟩ := h a
    ⟨g, hg.mono' (fun _ hc => hc) (fun _ _ _ ⟨hq, htb⟩ he => ⟨hq he, htb⟩) le_rfl⟩

theorem detBT_point {o len t : Nat} (Pre : RAMCfg r → Prop)
    (Q : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (h : ∀ c0, c0.pc = o → Pre c0 →
      ∃ g, DetBT (spec := spec) w M p o len (fun c => c = c0) g
        (fun c c' => c = c0 → Q c c') t (fun _ => B c0)) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B :=
  CodecSchema.Leaves.detBT_point Pre Q B fun c0 hpc hc0 =>
    let ⟨g, hg⟩ := h c0 hpc hc0
    ⟨g, hg.mono (fun _ hc => hc) (fun _ _ hc hq => hq hc) (fun _ _ hc => hc ▸ le_rfl) le_rfl⟩

theorem detBT_loop {o lb tB : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop) (B₀ : Nat)
    {gB : RAMCfg r → RAMCfg r} (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o)) (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB
      (fun _ c' => Inv k c') tB (fun _ => B₀)) (K : Nat) :
    ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) (fun _ => B₀) :=
  CodecSchema.Leaves.detBT_loop cnd Inv hbr hj hInv hcnd0 hcndS hB K

theorem detBT_loopK {o lb : Nat} (tB : Nat → Nat) (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop) (κ : RAMCfg r → Nat) (B₀ : Nat)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hB : ∀ k, ∃ g, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k) (fun _ => B₀)) (K : Nat) :
    ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (loopT tB K) (fun _ => B₀) :=
  CodecSchema.Leaves.detBT_loopK tB cnd Inv κ hbr hj hInv hcnd0 hcndS hκ hB K

end DetBT

/-! ## 2. Navigation helpers (`MacroWord.Nav`) -/

section Nav

private theorem navSteps_isSimpleAll : ∀ π : List Bool, isSimpleAll (navSteps π) = true
  | [] => rfl
  | b :: π => by
      rw [show navSteps (b :: π) = navStep b ++ navSteps π from rfl, Basic.isSimpleAll_append]
      cases b <;> simp [navStep, isSimpleAll, isSimple, navSteps_isSimpleAll π]

@[simp] theorem navCode_isSimpleAll (π : List Bool) : isSimpleAll (navCode π) = true := by
  simp [navCode, navSteps_isSimpleAll, isSimple]

theorem navCode_instrsTouchedBelow {H B : Nat} (π : List Bool) {c : RAMCfg numRegs}
    (h1 : c.data.regs rONE = 1) (hn : NavIn c.data.mem H (c.data.regs rR) π) (hHB : H ≤ B) :
    InstrsTouchedBelow B (navCode π) c :=
  CodecSchema.Leaves.navCode_touched π h1 hn hHB

end Nav

/-! ## 3. Shared codec/phase contracts -/

section Wrappers

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Frame/register-parametric serializer block contract paired with `BlockTouched`. -/
@[expose] def SerFOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (src cur lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  SerFOK (spec := spec) w M enc p o len hb src cur lenR Keep t tS Out ∧
  ∀ v : t.denote, BlockTouched (spec := spec) w M p o len
    (SerFPre w enc hb src cur (tS v) t v) (fun c => c.data.regs cur + tS v)

/-- Frame/register-parametric deserializer block contract paired with `BlockTouched`. -/
@[expose] def DesFOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (inp inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  DesFOK (spec := spec) w M enc p o len hb inp inLen dstR Keep t tD In ∧
  ∀ bs v, In bs v → BlockTouched (spec := spec) w M p o len
    (DesFPre w hb inp inLen (tD bs.length) bs) (fun c => c.data.regs regHp + tD bs.length)

/-- Phase deserializer contract paired with `BlockTouched` (`< c.data.regs regHp + tD`). -/
@[expose] def DesOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB tD : Nat) (t : Ty S)
    (In : List Bool → t.denote → Prop) : Prop :=
  Phase.DesOK (spec := spec) w M enc p o len HB tD t In ∧
  ∀ bs v, In bs v → BlockTouched (spec := spec) w M p o len
    (Phase.DesPre w HB tD bs) (fun c => c.data.regs regHp + tD)

/-- Predicate-guarded phase serializer contract paired with `BlockTouched`. -/
@[expose] def SerOKPT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Out : List Bool → t.denote → Prop) : Prop :=
  SerOKP (spec := spec) w M enc p o len HB Hmax tS t P Out ∧
  ∀ v : t.denote, P v → BlockTouched (spec := spec) w M p o len
    (Phase.SerPre w enc HB Hmax tS t v) (fun c => c.data.regs regHp + tS)

/-- Unguarded phase serializer contract paired with `BlockTouched`. -/
@[expose] def SerOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (Out : List Bool → t.denote → Prop) : Prop :=
  Phase.SerOK (spec := spec) w M enc p o len HB Hmax tS t Out ∧
  ∀ v : t.denote, BlockTouched (spec := spec) w M p o len
    (Phase.SerPre w enc HB Hmax tS t v) (fun c => c.data.regs regHp + tS)

theorem SerOKT.toSerOKPT {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB Hmax tS : Nat} {t : Ty S}
    {P : t.denote → Prop} {Out : List Bool → t.denote → Prop}
    (h : SerOKT (spec := spec) w M enc p o len HB Hmax tS t Out) :
    SerOKPT (spec := spec) w M enc p o len HB Hmax tS t P Out :=
  ⟨serOKP_of_serOK h.1, fun v _ => h.2 v⟩

end Wrappers

end Computational.Proofs.WordRAM.Compile.Touched.MacroWord
