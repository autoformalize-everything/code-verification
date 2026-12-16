/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SimpleComp` in exported statements)
public import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
-- proof-setup: allow-public-import (`PrimCanonC`, `QueryCodeCanonOn` in exported statements)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
-- proof-setup: allow-public-import (`DesSerOKG`, `DesSerOK` in exported statements)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (`PrimOKCHT`, `CompOKGHT` in exported statements)
public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
-- proof-setup: allow-public-import (`compInitPC`, `compFinishPC` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
-- proof-setup: allow-public-import (`NSerS`, `NSerST`, `codeQueryNS`, `zeroLenGuardBlk` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`costAtS` in exported statements)
public import Computational.Proofs.WordRAM.Form1.GenOKCAt
-- proof-setup: allow-public-import (`RightQueriesWithin` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
-- proof-setup: allow-public-import (`RAMPhaseHaltsAt` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
-- proof-setup: allow-public-import (`NatInvAt`, `NatWidthAt` in exported statements)
public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
-- proof-setup: allow-public-import (`WireIso` in exported statements)
public import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.NatInvAt
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWrAux
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# Total Clamped Query Compilation & `NatInvAt` Phase Closers (`Form1/AutoV3/TotalPhase`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL `(S₀, O, I)` and
clamped query codec.

Provides:
1. **§1. Clamped Native `query` 3-in-1 Combinator (`TotalCompOKG`, `TotalGenOKCF`, `TotalPrimOKC`,
   `queryPrimAll_stk_clamped`)**: simultaneously proves `TotalPrimOKC P` (totality + 1-query bound
   under `S_ans` without `P ⇒ A`), `PrimOKCHT P` (touched-address tracking), and `PrimCanonC P Q
   qBufOK` (canonical query buffer invariant).
2. **§2. `SimpleComp` Total Compilation & `RAMPhaseHaltsAt` Closer (`simpleComp_totalGenOKCF`,
   `desSerOKG_totalGenOKCF_halts_wireIso`)**: lifts `TotalPrimOKC` across any `SimpleComp`
   (reusing `Auto.StaticCaps.SimpleComp`) and closes `RAMPhaseHaltsAt` across any `WireIso`.
3. **§3. Generic `compInitPC` / `compFinishPC` `NatInvAt` Wrappers (`compInitPC_desSerOK_at`,
   `compFinishPC_desSerOKG_at`, `compInitPC_touched_where_at`, `compFinishPC_touched_where_at`)**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot
  RAMStep ShortAnsAt WireCodec nativeWire packBits ramInstrPreCost ramRunPhase ramStep
  ramStepWithin unpackWords wordsFor writeWords)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicSig)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (SimpleComp)
open Computational.Proofs.WordRAM.Compile.CanonQueries (PrimCanonC WireQDom runCanonWhere_det_seq
  runCanonWhere_out)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast codeCaseOpt
  codeCaseSum codeIte codeLet compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Slots ansGuard
  guardRun gsupp numRegs regFp regHp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_seq det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regC regT regX)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Prims (execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPost TailPre envHead envHead_cons
  framePre_head mem_gsupp_query qEnc qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen
  regD regQ runIn_none_of_block unpackWords_writeWords_take)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits CompOKGAt CompOKG_ret_of JSpec WordsAt)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (caseOptArm caseSumArm iteHead_length
  payloadCopy_length sumHead_length)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_bind_of CompOKG_caseOpt_of
  CompOKG_caseSum_of CompOKG_ite_of armBindModel bindModel caseGenModel caseOptModel caseSumModel
  iteModel)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow
  TouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase (boolSerA_t unitSerA_t)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched
  detBT_param)
open Computational.Proofs.WordRAM.Compile.Touched.NatInvAt (natFinishPC_touched_where_at
  natInitPC_touched_where_at)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (mem_supportWhere_query_inr
  queryCfg_touchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompOKGHT PrimOKCHT PrimOKCHT.of_primOKC
  blockExitsHaltTouchedWhere_of_det blockExitsHaltTouchedWhere_seq mem_supportWhere_obind
  runInOrHaltK runInOrHalt_out runInOrHalt_step runInOrHalt_sub simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (boolLayA boolLayA_layEnc
  boolLayA_layOK boolSerA boolSerA_bits boolSerA_time compFinishPC compInitPC unitLayA
  unitLayA_layEnc unitLayA_layOK unitSerA unitSerA_time)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (AGuardOKAt NSerS NSerST
  SerFSPost SerFSPre codeQueryNS codeQueryNS_length mem_eq_writeWords_self nwSerCodeS
  nwSerCodeS_length nwSerCodeS_touched nwSer_serFSOK_of qSeg1S qSeg1S_exec
  qSeg1S_instrsTouchedBelow qSeg1S_length qSeg1S_safe zeroLenGuardAtHT zeroLenGuardBlk
  zeroLenGuardBlk_length zeroLenGuardOKAt)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost
  eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  ramPhaseHaltsAt_wireIso ramRunPhase_where_queries_le rightQueriesWithin_bind
  rightQueriesWithin_map_iff rightQueriesWithin_query_inr touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere mem_supportWhere_bind specWhere
  supportWhere supportWhere_eq_support_simulateQ supportWhere_pure)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.BitsWrAux (wordsAt_writeWords)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt natDesSerOKG_fin_at
  natDesSerOK_init_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK ramStep_query)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton BlockSpec BlockSpec.seq
  blockAt_append)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Unified Clamped `query` Combinator (`TotalCompOKG`, `TotalPrimOKC`, `queryPrimAll_stk_clamped`) -/

section ClampedQueryCombinator

/-- Strengthened `CompOKG` witness `F` that is ALSO total (`none ∉ support`) and query-bounded
(`RightQueriesWithin _ Q`) under `simulateQ (implWhere P)`, without requiring `P ⇒ A`. -/
abbrev TotalCompOKG {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S₀)} {t : Ty S₀} (p : RAMProgram numRegs) (o len : ℕ) (cm : Comp O I Γ t)
    (offs : Slots) (dst room : ℕ) (time : Env Γ → ℕ) (Q : ℕ) : Prop :=
  ∀ (ρ : Env Γ) (hb : ℕ),
  ∃ F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)),
    CompOKGAt w RAMMacros.none enc A p o len cm offs dst room time ρ hb F ∧
    (∀ c, none ∉ support (simulateQ (implWhere P) (F c))) ∧
    (∀ c, RightQueriesWithin (simulateQ (implWhere P) (F c)) Q)

/-- Generator-level wrapper for `TotalCompOKG`. -/
@[expose] def TotalGenOKCF {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S₀)} {t : Ty S₀} (g : Gen) (len req : ℕ) (F_time : Env Γ → ℕ)
    (cm : Comp O I Γ t) (Q : ℕ) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ F_time ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) →
      TotalCompOKG P w enc A p o len cm offs dst room time Q

/-- Primitive-level wrapper for `TotalCompOKG` (`Q = 1`). -/
@[expose] def TotalPrimOKC {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I)
    (g : Gen) (len req : ℕ) {d u : Ty S₀}
    (cmP : (Δ : List (Ty S₀)) → Comp O I (d :: Δ) u) (Y : d.denote → ℕ) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S₀), ∃ time : Env (d :: Δ) → ℕ,
    (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) →
      TotalCompOKG P w enc A p o len (cmP Δ) offs dst room time 1

theorem TotalPrimOKC.mono_time {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {g : Gen} {len req : ℕ} {d u : Ty S₀}
    {cmP : (Δ : List (Ty S₀)) → Comp O I (d :: Δ) u} {Y₁ Y₂ : d.denote → ℕ}
    (h : TotalPrimOKC P w enc A g len req cmP Y₁) (hle : ∀ x, Y₁ x ≤ Y₂ x) :
    TotalPrimOKC P w enc A g len req cmP Y₂ :=
  ⟨h.1, fun Δ =>
    let ⟨t, htb, hok⟩ := h.2 Δ
    ⟨t, fun x ρ => (htb x ρ).trans (hle x), hok⟩⟩

theorem TotalPrimOKC.toPrimOKC {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {g : Gen} {len req : ℕ} {d u : Ty S₀}
    {cmP : (Δ : List (Ty S₀)) → Comp O I (d :: Δ) u} {Y : d.denote → ℕ}
    (h : TotalPrimOKC P w enc A g len req cmP Y) :
    PrimOKC w RAMMacros.none enc A g len req cmP Y :=
  ⟨h.1, fun Δ =>
    let ⟨t, htb, hok⟩ := h.2 Δ
    ⟨t, htb, fun p offs dst room o hr hblk ρ hb =>
      let ⟨F, hAt, _, _⟩ := hok p offs dst room o hr hblk ρ hb
      ⟨F, hAt.1, hAt.2⟩⟩⟩

private theorem rightQueriesWithin_pure {ι : Type} {spec : OracleSpec ι} {α : Type}
    (a : α) (rem : ℕ) :
    RightQueriesWithin (spec := spec) (pure a) rem := by
  simp [RightQueriesWithin]

private theorem supportWhere_ramStepWithin_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : ∀ q : spec.Domain, spec.Range q → Prop}
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) {c c' : RAMCfg r}
    {ptr len o ol : Fin r} (hp : p[c.pc]? = some (.query ptr len o ol))
    {q : spec.Domain} {rest : List Bool}
    (hdec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest))
    (hst : RAMStep.next c' ∈ supportWhere P (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ a : spec.Range q, P q a ∧
      queryOK (spec := spec) w c o q a ∧
      c' = queryCfg (spec := spec) w c ptr len o ol q a := by
  have hstep : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c =
      (if c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ maxTime then
        ramStep (spec := spec) w RAMMacros.none p c >>= fun s => match s with
          | .next c'' => if c''.time ≤ maxTime then pure (.next c'') else pure .fault
          | .halt out c'' => if c''.time ≤ maxTime then pure (.halt out c'') else pure .fault
          | .fault => pure .fault
       else pure .fault) := by
    unfold ramStepWithin; rw [hp]; rfl
  rw [hstep] at hst
  by_cases hpre : c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ maxTime
  · simp only [hpre, ↓reduceIte] at hst
    have hraw : ramStep (spec := spec) w RAMMacros.none p c =
        (if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
          liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inr q)) >>= fun a =>
            if Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
                Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
            then pure (RAMStep.next (queryCfg (spec := spec) w c ptr len o ol q a))
            else pure .fault
         else pure .fault) := by
      simp only [ramStep, hp]; split_ifs with hfit <;> [simp only [hdec]; skip] <;> rfl
    rw [hraw] at hst
    by_cases hfit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
    · simp only [hfit, ↓reduceIte, bind_assoc] at hst
      obtain ⟨a, haQ, ha⟩ := (mem_supportWhere_bind P).1 hst
      have hP : P q a := (mem_supportWhere_query_inr P q a).1 haQ
      by_cases hok : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
          Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
      · simp only [hok.1, hok.2, and_self, ↓reduceIte, pure_bind] at ha
        by_cases htm : (queryCfg (spec := spec) w c ptr len o ol q a).time ≤ maxTime
        · have ha' : RAMStep.next c' ∈ supportWhere P (pure (RAMStep.next
              (queryCfg (spec := spec) w c ptr len o ol q a))) := by
            simpa only [htm, ↓reduceIte] using ha
          rw [supportWhere_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at ha'
          exact ⟨a, hP, hok, ha'⟩
        · have ha' : RAMStep.next c' ∈ supportWhere P (pure (RAMStep.fault : RAMStep r)) := by
            simpa only [htm, ↓reduceIte] using ha
          rw [supportWhere_pure, Set.mem_singleton_iff] at ha'; cases ha'
      · have hnot : ¬ (Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
            Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)) := hok
        simp only [hnot, ↓reduceIte, pure_bind, supportWhere_pure, Set.mem_singleton_iff] at ha
        cases ha
    · simp only [hfit, ↓reduceIte, pure_bind, supportWhere_pure, Set.mem_singleton_iff] at hst; cases hst
  · simp only [hpre, ↓reduceIte, supportWhere_pure, Set.mem_singleton_iff] at hst; cases hst

open Classical in
private theorem guardRun_queryThen_clamp {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T} (S_ans A : AnsPred I) (g : I.Tag) (x : (I.dom g).denote)
    (clamp : (I.cod g).denote → (I.cod g).denote)
    (hAS : ∀ y, A g x y → S_ans g x y)
    (hId : ∀ y, A g x y → clamp y = y)
    {σ : Type} (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if S_ans g x a then pure (some (clamp a, G a)) else pure none) =
      (simulateQ (ansGuard I A) (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run := by
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr (fun a => ?_)
  by_cases h : A g x a <;> [simp [h, hAS a h, hId a h]; simp [h]] <;> rfl

/-- Shared head deterministic serialization spec for `qSeg1S 0 ++ nwSerCodeS S0 regX`. -/
private theorem queryHeadDet {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} (hw : 0 < w) (g : I.Tag)
    (S0 : NSerS w enc regQ 0 (I.dom g) []) {Δ : List (Ty S₀)} (p : RAMProgram numRegs)
    (offs : Slots) (dst room o hb Yx : ℕ) (x : (I.dom g).denote) (ρ' : Env Δ)
    (hB1 : BlockAt p o (qSeg1S 0 (offs.headD 0)))
    (hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6)))
    (hLe : 5 + S0.time x + 5 ≤ Yx) :
    let tS := 5 + S0.time x + 5
    let OutS : ℕ → List ℕ → (I.dom g).denote → Prop :=
      fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
    ∃ gHead : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w RAMMacros.none p o (6 + (5 + S0.len + 5))
        (FramePre w enc (.cons x ρ') offs hb dst room Yx)
        (fun c c' => c' = gHead c ∧
          FramePre w enc (.cons x ρ') offs hb dst room Yx c ∧
          SerFSPost regQ 0 (SerKeepN regQ) tS OutS x (execs (qSeg1S 0 (offs.headD 0)) c) c')
        (6 + tS) (fun c => pure (some (gHead c))) := by
  intro tS OutS
  have h13Q : 13 ≤ regQ.val := by decide
  have hH1d : DetB (spec := wireSpec I) w RAMMacros.none p o 6
      (FramePre w enc (.cons x ρ') offs hb dst room Yx)
      (execs (qSeg1S 0 (offs.headD 0)))
      (fun c _ => FramePre w enc (.cons x ρ') offs hb dst room Yx c) 6 :=
    DetB.len_eq ((det_straight (spec := wireSpec I) (w := w) (M := RAMMacros.none) (p := p)
      (qSeg1S 0 (offs.headD 0)) o hB1).mono'
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Yx)
      (Q' := fun c _ => FramePre w enc (.cons x ρ') offs hb dst room Yx c)
      (fun c hc => by
        obtain ⟨-, _⟩ := framePre_head hc
        obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
        exact qSeg1S_safe 0 _ c (fits_mono hfit (by omega)) (fits_mono hfit (by omega)))
      (fun _ _ hc _ => hc) le_rfl) (qSeg1S_length _ _)
  obtain ⟨gS, hSd⟩ := Computational.Proofs.WordRAM.Compile.MacroWord.Ser.det_param
    (spec := wireSpec I) (w := w) (M := RAMMacros.none) (p := p)
    (o := o + 6) (len := 5 + S0.len + 5) (t := tS)
    (fun d => ∃ H0, d.data.regs regHp = H0 + 0 ∧
      SerFSPre w enc 0 hb H0 regX tS (I.dom g) x d)
    (fun d => d.data.regs regHp)
    (fun H0 d => d.data.regs regHp = H0 + 0 ∧
      SerFSPre w enc 0 hb H0 regX tS (I.dom g) x d)
    (SerFSPost regQ 0 (SerKeepN regQ) tS OutS x)
    (fun d ⟨H0, h1, h2⟩ => ⟨by omega, by rw [show d.data.regs regHp = H0 by omega]; exact h2⟩)
    (fun H0 => by
      obtain ⟨g1, hg1⟩ := nwSer_serFSOK_of (spec := wireSpec I) hw h13Q S0 RAMMacros.none p
        (o + 6) hb H0 regX (Keep := SerKeepN regQ) (tS := fun v => 5 + S0.time v + 5) (Out := OutS)
        (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hBS x
      exact ⟨g1, (det_of hg1).mono' (fun _ h => h.2) (fun _ _ _ hq _ => hq) le_rfl⟩)
  have hBoth := det_seq hH1d hSd (fun c _ hc _ => by
    obtain ⟨hR, _⟩ := framePre_head hc
    obtain ⟨_, _, _, _, _, hfit, _⟩ := hc
    obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec 0 (offs.headD 0) c
    exact ⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, by rw [hC],
      by rw [hC]; exact fits_mono hfit (by omega)⟩)
  exact ⟨_, hBoth⟩

/-- Shared deterministic post-query tail (`zeroLenGuardBlk ++ qSeg3N ++ desC ++ storeSlot`). -/
private theorem queryTailDet {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w cap : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} (S_ans : AnsPred I) (hw : 0 < w)
    (g : I.Tag) (clamp : (I.cod g).denote → (I.cod g).denote)
    {lD : ℕ} {tD : ℕ → ℕ}
    {In : List Bool → (I.cod g).denote → Prop}
    (p : RAMProgram numRegs) (oQ hb dst : ℕ) (x : (I.dom g).denote) (a : (I.cod g).denote)
    (bs : List Bool) (ha : S_ans g x a) (hIn : In bs (clamp a))
    (hsp : @Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T I _ g x a = qEnc I g x ++ bs)
    (hGuardS : AGuardOKAt w RAMMacros.none cap S_ans g p (oQ + 1) 6 regQ regC regT (fun _ => 5))
    (hB3 : BlockAt p (oQ + 1 + 6) qSeg3N)
    (hB4 : BlockAt p (oQ + 1 + (6 + 4 + lD)) (storeSlot regX regD dst))
    (hD : DesFOKNT (spec := wireSpec I) w RAMMacros.none enc p (oQ + 1 + (6 + 4)) lD hb regC regQ
      regT regX (· = regFp) (I.cod g) tD In) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w RAMMacros.none p (oQ + 1) (6 + 4 + lD + 3)
        (fun c => TailPre w (@Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T I _ g x a)
          (qEnc I g x) hb dst (tD bs.length) c ∧
          Fits w (c.data.regs regC + (qEnc I g x).length + cap))
        (fun c c' => c' = gK c ∧
          TailPost w enc (I.cod g) (clamp a)
            (@Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T I _ g x a)
            hb dst (tD bs.length) c c')
        (5 + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : (@Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T I _ g x a).length =
      (qEnc I g x).length + bs.length := by
    rw [hsp, List.length_append]
  obtain ⟨gG, hGB⟩ := hGuardS x a (spec := wireSpec I)
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [ha]))
    (Pre' := fun c => TailPre w (@Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T I _ g x a)
      (qEnc I g x) hb dst (tD bs.length) c ∧
      Fits w (c.data.regs regC + (qEnc I g x).length + cap))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧
      TailPre w (@Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T I _ g x a)
        (qEnc I g x) hb dst (tD bs.length) c)
    (fun c _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩)
    (fun _ _ _ ⟨hc, _⟩ _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h3 := straight_spec (spec := wireSpec I) w RAMMacros.none p qSeg3N _ hB3
  have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hG1 h3
    (fun _ _ _ _ h => by
      obtain ⟨⟨-, _, _, _, hC, hT, _⟩, ⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩ := h
      exact qSeg3N_safe _ (by omega) (fits_mono hFit (by omega)))
  obtain ⟨gD, hDB⟩ := hD.1 (qEnc I g x) bs (clamp a) hIn
  have h123 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12 hDB
    (fun d _ _ _ h => by
      obtain ⟨⟨⟨-, hm, _, _, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG d)
      have hpkA := packBits_length_le hw (@Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T I _ g x a)
      refine ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hTl, hQ0, hlen]; omega,
        by rw [hM3, hm, hC3, hC, ← hsp]; exact hW,
        by rw [hC3, hC, hHp3, hT, hTl, ← hsp]; omega,
        hb0, by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩)
  have h4 := straight_spec (spec := wireSpec I) w RAMMacros.none p (storeSlot regX regD dst) _ hB4
  have h1234 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h123 h4
    (fun d _ _ _ h => by
      obtain ⟨⟨⟨⟨-, _, hfp, _, _, _, _⟩, _, _, _, _, _, _, hFit⟩, -⟩, -, -, -, -, -, -, hK⟩ := h
      obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG d)
      have hfp_eq : (gD (execs qSeg3N (gG d))).data.regs regFp = d.data.regs regFp := by
        rw [hK regFp rfl, hFp3, hfp]
      exact qSeg4_safe dst _ (by rw [hfp_eq]; exact fits_mono hFit (by omega)))
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [qSeg3N, storeSlot])⟩
  rintro c c' - ⟨⟨⟨hTl, _, _⟩, _, _, _, _, _, _⟩, _⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, _, hC, hT, _⟩, -⟩, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, _, _, -, hFp3, hM3⟩ := qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
    rw [hK regFp rfl, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], by rw [hHp4]; rw [hHp3, hC, hT] at hle; omega,
    by rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega,
    by rw [hHp4, hM4, hfp3, Function.update_self]
       exact Computational.Proofs.WordRAM.Compile.Prims.Repr_update w enc (Or.inl (by omega)) _ _ _ hR,
    fun i hi hne => by
      rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]⟩

open Classical in
/-- **Unified clamped native `query` primitive (`codeQueryNS 0 ... (zeroLenGuardBlk cap)`):**
simultaneously discharges:
1. `TotalPrimOKC P` (giving `CompOKGAt` on `A`, `PrimOKC` on `A`, `none ∉ support`, and
   `RightQueriesWithin _ 1` on `implWhere P`),
2. `PrimOKCHT P` on `A` (touched-address tracking under `P ⇒ S_ans`), and
3. `PrimCanonC P Q qBufOK` on `A` (canonical query buffer invariant, zero `P ⇒ A` needed!). -/
theorem queryPrimAll_stk_clamped {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    {w cap : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (S_ans A : AnsPred I) (hw : 0 < w) (g : I.Tag)
    (clamp : (I.cod g).denote → (I.cod g).denote)
    (S0 : NSerS w enc regQ 0 (I.dom g) [])
    (hS0 : NSerST S0)
    {desC : ℕ → List (RAMInstr numRegs)} {lD : ℕ}
    (hlD : ∀ o, (desC o).length = lD)
    {L : (I.dom g).denote → ℕ} {tD : ℕ → ℕ}
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ)
    (hS_iff : ∀ x y, S_ans g x y ↔ ansLen x y ≤ cap)
    (hAS : ∀ x y, A g x y → S_ans g x y)
    (hId : ∀ x y, A g x y → clamp y = y)
    (hClampA : ∀ x y, S_ans g x y → A g x (clamp y))
    (hPS : ∀ x y, P ⟨g, x⟩ y → S_ans g x y)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKNT (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX
        (· = regFp) (I.cod g) tD In)
    (hsplitS : ∀ x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + ansLen x y)
    (hInS : ∀ x y, S_ans g x y → ∃ bs, In bs (clamp y) ∧ bs.length ≤ cap ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hLS : ∀ x y, S_ans g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmD : Monotone tD)
    (hBuf : ∀ x, Q g x →
      qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    let gen := codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk cap) desC lS 6
    let len := lS + 6 + lD + 14
    let Y := fun x => 0 + 2 * tS x + L x + cap + 5 + tD cap + 14
    TotalPrimOKC (O := O) P w enc A gen len 1 (fun _ => Comp.query g (.var .zero)) Y ∧
    PrimOKCHT (O := O) P w RAMMacros.none enc A gen len 1
      (fun _ => Comp.query g (.var .zero)) Y ∧
    PrimCanonC (O := O) P Q qBufOK w enc A gen len 1
      (fun _ => Comp.query g (.var .zero)) Y := by
  intro lS tS gen len Y
  let aEncI := @Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T
  have hlS : ∀ o, (nwSerCodeS S0 regX o).length = lS := nwSerCodeS_length S0 regX
  have hlG : ∀ o, (zeroLenGuardBlk cap o).length = 6 := zeroLenGuardBlk_length cap
  have h13Q : 13 ≤ regQ.val := by decide
  have hKeepFp : SerKeepN regQ regFp :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  let OutS : ℕ → List ℕ → (I.dom g).denote → Prop :=
    fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
  have hOut : ∀ n ws v, OutS n ws v →
      ws.length = (packBits w (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote))).length ∧
      n = (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, v⟩, rest) := by
    intro n ws v ⟨hws, hn⟩
    rw [hbits v] at hws hn
    refine ⟨by rw [hws], hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote))
    rw [he]; simpa using hdec v
  -- Step 1: `TotalPrimOKC`
  have hTotComp : ∀ (Δ : List (Ty S₀)) (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ),
      1 ≤ room → BlockAt p o (gen offs dst o) →
      TotalCompOKG (O := O) P w enc A p o len (Comp.query g (.var .zero)) offs dst room
        (fun ρ : Env (_ :: Δ) => Y (envHead ρ)) 1 := by
    intro Δ p offs dst room o hroom hblk ρ hb
    cases ρ with
    | cons x ρ' =>
    dsimp only [envHead]
    have hoG : o + 6 + lS + 1 = o + (6 + lS) + 1 := by omega
    dsimp only [gen] at hblk; simp only [codeQueryNS] at hblk; rw [hoG] at hblk
    have hB1 : BlockAt p o (qSeg1S 0 (offs.headD 0)) := hblk.left.left.left.left.left.left
    have hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1S, loadSlot])
    have hBQ : BlockAt p (o + (6 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
      hblk.left.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
    have hBG : BlockAt p (o + (6 + lS) + 1) (zeroLenGuardBlk cap (o + (6 + lS) + 1)) :=
      blockAt_cast _ hblk.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
    have hB3 : BlockAt p (o + (6 + lS) + 1 + 6) qSeg3N := blockAt_cast _
      hblk.left.left.right (by simp [qSeg1S, loadSlot, hlS, hlG]; omega)
    have hBD : BlockAt p (o + (6 + lS) + 1 + (6 + 4)) (desC (o + (6 + lS) + 1 + (6 + 4))) := by
      have h0 := blockAt_cast (o + (6 + lS) + 1 + (6 + 4)) hblk.left.right
        (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG]; omega)
      rwa [show o + (6 + lS) + 1 + 6 + 4 = o + (6 + lS) + 1 + (6 + 4) by omega] at h0
    have hB4 : BlockAt p (o + (6 + lS) + 1 + (6 + 4 + lD)) (storeSlot regX regD dst) :=
      blockAt_cast _ hblk.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
    have hIQ : p[o + (6 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
    let Y1 := 2 * tS x + L x + cap + 5 + tD cap + 14
    have hY_eq : Y x = Y1 := by dsimp only [Y, Y1]; omega
    have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, S_ans g x a → In bs (clamp a) ∧
        bs.length ≤ cap ∧ aEncI I g x a = qEnc I g x ++ bs := fun a =>
      if ha : S_ans g x a then let ⟨bs, h⟩ := hInS x a ha; ⟨bs, fun _ => h⟩
      else ⟨[], fun h => absurd h ha⟩
    choose bsf hbsf using key
    have hGuardS : AGuardOKAt w RAMMacros.none cap S_ans g p (o + (6 + lS) + 1) 6 regQ regC regT
        (fun _ => 5) := zeroLenGuardOKAt g ansLen hS_iff hsplitS le_rfl hBG
    have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, S_ans g x a →
        BlockSpec (spec := wireSpec I) w RAMMacros.none p (o + (6 + lS) + 1) (6 + 4 + lD + 3)
          (fun c => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) c ∧
            Fits w (c.data.regs regC + (qEnc I g x).length + cap))
          (fun c c' => c' = gK c ∧
            TailPost w enc (I.cod g) (clamp a) (aEncI I g x a) hb dst (tD (bsf a).length) c c')
          (5 + 4 + tD (bsf a).length + 3) (fun c => pure (some (gK c))) := fun a =>
      if ha : S_ans g x a then
        let ⟨hIn, _, hsp⟩ := hbsf a ha
        let ⟨gK, hgK⟩ := queryTailDet S_ans hw g clamp p (o + (6 + lS)) hb dst x a (bsf a) ha hIn
          hsp hGuardS hB3 hB4 (hD p _ hb hBD)
        ⟨gK, fun _ => hgK⟩
      else ⟨id, fun h => absurd h ha⟩
    choose gK hgK using keyK
    have hLa : ∀ a, S_ans g x a → (aEncI I g x a).length ≤ L x := fun a ha => hLS x a ha
    have hbsL : ∀ a, S_ans g x a → (bsf a).length ≤ cap := fun a ha => (hbsf a ha).2.1
    obtain ⟨gHead, hHeadB⟩ := queryHeadDet hw g S0 p offs dst room o hb (Y x) x ρ' hB1 hBS
      (by rw [hY_eq]; dsimp only [Y1, tS]; omega)
    have hHead := JSpec.ofDet x gHead hHeadB
    let PreQ : RAMCfg numRegs → Prop := fun c =>
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
        c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = (qEnc I g x).length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
      (qEnc I g x).length ≤ tS x ∧
      (packBits w (qEnc I g x)).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y1)
    have hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
      rintro c ⟨-, hQ, -, -, hle, -, -, -, hF⟩
      rw [hQ, ← packBits_length hw]; exact fits_mono hF (by dsimp only [Y1]; omega)
    have hin : ∀ c, PreQ c → ∃ rest,
        queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
      rintro c ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩
      obtain ⟨hwsl, _, rest, hdec'⟩ := hOut _ _ _ hO
      have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
        rw [hQ, ← packBits_length hw, hwsl]
      exact ⟨rest, by unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec'⟩
    have hok : ∀ c a, PreQ c → S_ans g x a →
        queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
      rintro c a ⟨-, -, hC, -, hle, -, -, -, hF⟩ ha
      have h1 := hLS x a ha
      have h2 := packBits_length_le hw
        (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q))
      exact ⟨fits_mono hF (by dsimp only [Y1]; omega),
        by rw [hC]; exact fits_mono hF (by dsimp only [Y1]; omega)⟩
    have hK : ∀ a, S_ans g x a → JSpec (spec := wireSpec I) w RAMMacros.none p
        (o + (6 + lS) + 1) (6 + 4 + lD + 3)
        (fun c => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) c ∧
          Fits w (c.data.regs regC + (qEnc I g x).length + cap))
        (fun qc v c' => v = clamp a ∧ c' = gK a qc ∧
          TailPost w enc (I.cod g) (clamp a) (aEncI I g x a) hb dst (tD (bsf a).length) qc c')
        (5 + 4 + tD cap + 3) (fun c => pure (some (clamp a, gK a c))) := fun a ha =>
      (JSpec.ofDet (clamp a) (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h)
        (by have := hmD (hbsL a ha); omega)
    have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
    have hpre : ∀ c a, c.pc = o + (6 + lS) → PreQ c → S_ans g x a →
        TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length)
          (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) ∧
        Fits w ((queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs regC +
          (qEnc I g x).length + cap) := by
      rintro c a _ ⟨-, hQ, hC, hqle, hle, h0, hbhp, hfd, hF⟩ ha
      have h1 := hLa a ha; have h2 := packBits_length_le hw (aEncI I g x a)
      have h3 := hmD (hbsL a ha)
      refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]; exact fits_mono hF (by dsimp only [Y1]; omega)
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
      · rw [hne c a regHp (by decide)]; exact hbhp
      · rw [hne c a regFp (by decide)]; exact hfd
      · rw [hne c a regC (by decide)]; exact fits_mono hF (by dsimp only [Y1]; omega)
      · rw [hne c a regC (by decide)]; exact fits_mono hF (by dsimp only [Y1]; omega)
    have hbad : ∀ c a, c.pc = o + (6 + lS) → PreQ c → ¬ S_ans g x a →
        queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ Tm,
        Computational.Proofs.WordRAM.RamLib.Run.runIn (spec := wireSpec I) w RAMMacros.none p
          (o + (6 + lS) + 1) (o + (6 + lS) + 1 + (6 + 4 + lD + 3)) Tm
          (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
      rintro c a hpc ⟨-, hQ, hC, hqle, hle, -, -, -, hF⟩ ha hok' Tm
      obtain ⟨gG, hGB⟩ := hGuardS x a (spec := wireSpec I)
      refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha]))
        (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_⟩ Tm
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]; exact hok'.2
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regQ (by decide), hQ]
        exact fits_mono hF (by dsimp only [Y1]; omega)
    have ht : ∀ c a, PreQ c → S_ans g x a → 1 + wordsFor w (c.data.regs regQ) +
        (packBits w (aEncI I g x a)).length + (5 + 4 + tD cap + 3) ≤
          1 + tS x + L x + (5 + 4 + tD cap + 3) := by
      rintro c a ⟨-, hQ, -, -, hle, -⟩ ha
      rw [hQ, ← packBits_length hw]
      have := packBits_length_le hw (aEncI I g x a)
      have := hLa a ha
      omega
    have hQT := Computational.Proofs.WordRAM.Compile.QueryG.JSpec.queryThen (spec := wireSpec I)
      (o := o + (6 + lS)) (lK := 6 + 4 + lD + 3)
      (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => S_ans g x a) hok
      hK hpre hbad
      (fun c ⟨_, hQ, _, _, hle, _⟩ => by rw [hQ, ← packBits_length hw]; omega)
      ht
    have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD' => by
      obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hW1, _, hcur, hhp, -, hKp⟩ := hD'
      obtain ⟨-, -, h0, _, hbhp, hfit0, -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec 0 (offs.headD 0) c
      obtain ⟨hwslen, hn, -⟩ := hOut _ _ _ hO
      subst hc₁
      have hfp : (gHead c).data.regs regFp = c.data.regs regFp := by rw [hKp _ hKeepFp, hFp1]
      have hhp' : (gHead c).data.regs regHp = c.data.regs regHp + 0 := by rw [hhp, hHp1]
      have hqle : (qEnc I g x).length ≤ tS x := by
        have := S0.bits_le_time x; unfold qEnc; rw [← hbits x]; dsimp only [tS]; omega
      refine ⟨⟨(gHead c).data.mem, ws, hO, by rw [hhp', ← hC1]; exact mem_eq_writeWords_self hW1⟩,
        hn, by rw [hcur, hC1, hhp', hwslen], hqle, by rw [← hwslen]; exact hwsl,
        h0, by rw [hhp']; omega, by rw [hfp]; omega,
        by rw [hhp']; exact fits_mono hfit0 (by rw [hY_eq]; omega)⟩)
    have hlen_eq : len = (6 + lS) + (1 + (6 + 4 + lD + 3)) := by dsimp only [len]; omega
    rw [hlen_eq]
    refine ⟨_, ⟨fun c => ?_, hAll.mono (fun _ h => h.1) ?_ ?_⟩, fun c => ?_, fun c => ?_⟩
    · simp only [obind_pure_some]
      exact guardRun_queryThen_clamp S_ans A g x clamp (hAS x) (hId x)
        (fun a => gK a (queryCfg (spec := wireSpec I) w (gHead c) regHp regQ regC regT ⟨g, x⟩ a))
    · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -,
        ⟨-, hc₁, _, ws, hO, hwsl, -, hBelow, hcur, hhp, -, hKp⟩, -,
        a, ha, -, hva, hc₂, hTP⟩
      subst v
      obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
      obtain ⟨hwslen, _, -⟩ := hOut _ _ _ hO
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1S_exec 0 (offs.headD 0) c
      subst hc₁
      have hfp : (gHead c).data.regs regFp = c.data.regs regFp := by rw [hKp _ hKeepFp, hFp1]
      have hhp' : (gHead c).data.regs regHp = c.data.regs regHp + 0 := by rw [hhp, hHp1]
      have hcC : (gHead c).data.regs regC =
          c.data.regs regHp + 0 + (packBits w (qEnc I g x)).length := by rw [hcur, hC1, hwslen]
      have hqfp := hne (gHead c) a regFp (by decide)
      have hqhp := hne (gHead c) a regHp (by decide)
      have hqC := hne (gHead c) a regC (by decide)
      have h1 := hLa a ha; have h2 := hbsL a ha; have h3 := hmD h2
      have h4 : (packBits w (qEnc I g x)).length ≤ tS x := by rw [← hwslen]; exact hwsl
      refine ⟨⟨by rw [hTfp, hqfp, hfp],
        by rw [hqhp, hhp'] at hTle; omega,
        by change c₂.data.regs regHp ≤ c.data.regs regHp + Y x
           rw [hqC, hcC] at hTle'; rw [hY_eq]; dsimp only [Y1]; omega,
        by rw [hqfp, hfp] at hTR; exact hTR,
        fun i hi hne' => by
          have hi' : i ≠ c.data.regs regFp + dst := by omega
          rw [hTbelow i (by rw [hqC, hcC]; omega) (by rw [hqfp, hfp]; exact hi')]
          show writeWords _ _ _ i = _
          rw [Computational.Proofs.WordRAM.Compile.QueryG.writeWords_below _ _ _
            (by rw [hcC]; omega), hBelow i (by rw [hC1]; omega), hM1]⟩,
        mem_gsupp_query A g x (clamp a) (hClampA x a ha)⟩
    · change _ ≤ Y x; rw [hY_eq]; dsimp only [Y1, tS]; omega
    · rw [← supportWhere_eq_support_simulateQ]; simp only [obind_pure_some]
      rintro hnone
      obtain ⟨a, haQ, hcont⟩ := (mem_supportWhere_bind P).1 hnone
      have hPa : P ⟨g, x⟩ a := (mem_supportWhere_query_inr P ⟨g, x⟩ a).1 haQ
      simp only [hPS x a hPa, ↓reduceIte, supportWhere_pure, Set.mem_singleton_iff,
        reduceCtorEq] at hcont
    · rw [obind_pure_some]
      change RightQueriesWithin
        (simulateQ (implWhere P)
          ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
              OracleComp (unifSpec + wireSpec I) ((wireSpec I).Range ⟨g, x⟩)) >>= fun a =>
            if S_ans g x a then
              pure (some (clamp a,
                gK a (queryCfg (spec := wireSpec I) w (gHead c) regHp regQ regC regT ⟨g, x⟩ a)))
            else pure none)) (1 + 0)
      rw [simulateQ_bind]
      have hqSim : simulateQ (implWhere P)
          (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
            OracleComp (unifSpec + wireSpec I) ((wireSpec I).Range ⟨g, x⟩)) =
          Subtype.val <$> (query (spec := unifSpec + specWhere (wireSpec I) P) (.inr ⟨g, x⟩) :
            OracleComp (unifSpec + specWhere (wireSpec I) P) _) := by simp [implWhere]
      rw [hqSim]
      refine rightQueriesWithin_bind
        ((rightQueriesWithin_map_iff Subtype.val _ 1).2
          (rightQueriesWithin_query_inr (spec := specWhere (wireSpec I) P) ⟨g, x⟩ 0))
        fun a ha => ?_
      rw [support_map] at ha; obtain ⟨⟨a', hPa⟩, -, rfl⟩ := ha
      simp only [hPS x a' hPa, ↓reduceIte, simulateQ_pure]; simp [RightQueriesWithin]
  have hTot : TotalPrimOKC (O := O) P w enc A gen len 1 (fun _ => Comp.query g (.var .zero)) Y :=
    ⟨codeQueryNS_length hlS hlG hlD,
      fun Δ => ⟨fun ρ => Y (envHead ρ), fun _ _ => le_rfl, hTotComp Δ⟩⟩
  -- Step 2: `PrimOKCHT P` on `A`
  have hHT : PrimOKCHT (O := O) P w RAMMacros.none enc A gen len 1
      (fun _ => Comp.query g (.var .zero)) Y := by
    refine PrimOKCHT.of_primOKC hTot.toPrimOKC
      (fun Δ => ⟨fun ρ => Y (envHead ρ), fun _ _ => le_rfl, ?_⟩)
    intro p offs dst room o hroom hblk
    change ∀ (ρ : Env (_ :: Δ)) (hb : ℕ), _
    intro ρ hb
    cases ρ with
    | cons x ρ' =>
    simp only [envHead_cons]
    have hoG : o + 6 + lS + 1 = o + (6 + lS) + 1 := by omega
    dsimp only [gen] at hblk; simp only [codeQueryNS] at hblk; rw [hoG] at hblk
    have hB1 : BlockAt p o (qSeg1S 0 (offs.headD 0)) := hblk.left.left.left.left.left.left
    have hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1S, loadSlot])
    have hBQ : BlockAt p (o + (6 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
      hblk.left.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
    have hBG : BlockAt p (o + (6 + lS) + 1) (zeroLenGuardBlk cap (o + (6 + lS) + 1)) :=
      blockAt_cast _ hblk.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
    have hB3 : BlockAt p (o + (6 + lS) + 1 + 6) qSeg3N := blockAt_cast _
      hblk.left.left.right (by simp [qSeg1S, loadSlot, hlS, hlG]; omega)
    have hBD : BlockAt p (o + (6 + lS) + 1 + (6 + 4)) (desC (o + (6 + lS) + 1 + (6 + 4))) := by
      have h0 := blockAt_cast (o + (6 + lS) + 1 + (6 + 4)) hblk.left.right
        (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG]; omega)
      rwa [show o + (6 + lS) + 1 + 6 + 4 = o + (6 + lS) + 1 + (6 + 4) by omega] at h0
    have hB4 : BlockAt p (o + (6 + lS) + 1 + (6 + 4 + lD)) (storeSlot regX regD dst) :=
      blockAt_cast _ hblk.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
    have hIQ : p[o + (6 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
    let Y1 := 2 * tS x + L x + cap + 5 + tD cap + 14
    have hY_eq : Y x = 0 + Y1 := by dsimp only [Y, Y1]; omega
    rw [hY_eq]
    have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, S_ans g x a → In bs (clamp a) ∧
        bs.length ≤ cap ∧ aEncI I g x a = qEnc I g x ++ bs := fun a =>
      if ha : S_ans g x a then let ⟨bs, h⟩ := hInS x a ha; ⟨bs, fun _ => h⟩
      else ⟨[], fun h => absurd h ha⟩
    choose bsf hbsf using key
    have hH1d : DetB (spec := wireSpec I) w RAMMacros.none p o 6
        (FramePre w enc (Env.cons x ρ') offs hb dst room (0 + Y1))
        (execs (qSeg1S 0 (offs.headD 0)))
        (fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room (0 + Y1) c) 6 :=
      DetB.len_eq ((det_straight (spec := wireSpec I) (w := w) (M := RAMMacros.none) (p := p)
        (qSeg1S 0 (offs.headD 0)) o hB1).mono'
        (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room (0 + Y1))
        (Q' := fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room (0 + Y1) c)
        (fun c hc => by
          obtain ⟨-, _⟩ := framePre_head hc
          obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
          exact qSeg1S_safe 0 _ c (fits_mono hfit (by omega)) (fits_mono hfit (by omega)))
        (fun _ _ hc _ => hc) le_rfl) (qSeg1S_length _ _)
    have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w)
      (M := RAMMacros.none) (p := p) (qSeg1S 0 (offs.headD 0))
      (Pre := FramePre w enc (.cons x ρ') offs hb dst room (0 + Y1))
      (B := fun c => c.data.regs regHp + (0 + Y1)) hB1 rfl
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
        dsimp only [List.headD] at hk ⊢
        refine qSeg1S_instrsTouchedBelow 0 (offs.headD 0) ?_
        simp [List.headD] at hk hwin hbhp ⊢; omega)
    obtain ⟨gS, hSd⟩ := detBT_param (spec := wireSpec I) (w := w) (M := RAMMacros.none) (p := p)
      (o := o + 6) (len := lS) (t := tS x)
      (fun d => ∃ H0, d.data.regs regHp = H0 + 0 ∧ SerFSPre w enc 0 hb H0 regX (tS x) (I.dom g) x d)
      (fun d => d.data.regs regHp - 0)
      (fun H0 d => d.data.regs regHp = H0 + 0 ∧ SerFSPre w enc 0 hb H0 regX (tS x) (I.dom g) x d)
      (SerFSPost regQ 0 (SerKeepN regQ) (tS x) OutS x)
      (fun d => d.data.regs regC + wordsFor w (S0.bits x).length)
      (fun d ⟨H0, h1, h2⟩ => ⟨by omega, by rw [show d.data.regs regHp - 0 = H0 by omega]; exact h2⟩)
      (fun H0 => by
        obtain ⟨g1, hg1⟩ := nwSer_serFSOK_of (spec := wireSpec I) hw h13Q S0 RAMMacros.none p
          (o + 6) hb H0 regX (Keep := SerKeepN regQ) (tS := tS) (Out := OutS)
          (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hBS x
        have hT1 := nwSerCodeS_touched (spec := wireSpec I) hw h13Q S0 hS0 RAMMacros.none p
          (o + 6) hb H0 regX (tS := tS) (fun _ => le_rfl) hBS x
        exact ⟨g1, (DetBT.of_detB_blockTouched (det_of hg1) hT1).mono
          (fun _ h => h.2) (fun _ _ _ hq _ => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
    have hBS_tch := blockExitsHaltTouchedWhere_of_det (P := P) hSd.toDetB hSd.toBlockTouched
      (fun _ _ h => h)
    have hHead_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hH1d hSd.toDetB
      (fun c _ _ _ hc => by
        obtain ⟨hR, _⟩ := framePre_head hc.2
        obtain ⟨-, -, -, -, -, hfit, -⟩ := hc.2
        obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec 0 (offs.headD 0) c
        exact ⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, by rw [hC],
          by rw [hC]; exact fits_mono hfit (by dsimp only [Y1]; omega)⟩)
    have hHead_tch := blockExitsHaltTouchedWhere_seq hH1d hB1_tch.toBlockHaltTouchedWhere hBS_tch
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c c₁ _ _ _ _ ⟨e1, hc⟩ => by
        subst c₁
        obtain ⟨hR, _⟩ := framePre_head hc; obtain ⟨_, _, _, _, _, hfit, _⟩ := hc
        obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec 0 (offs.headD 0) c
        have hbt := S0.bits_le_time x; have hwf := wordsFor_le_self hw (S0.bits x).length
        exact ⟨⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, by rw [hC],
          by rw [hC]; exact fits_mono hfit (by dsimp only [Y1]; omega)⟩,
          by rw [hC]; dsimp only [Y1, tS]; omega⟩)
    let oQ := o + (6 + lS)
    let lK := 6 + 4 + lD + 3
    let PreQ : RAMCfg numRegs → Prop := fun c =>
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
        c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = (qEnc I g x).length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
      (packBits w (qEnc I g x)).length ≤ tS x ∧
      0 < hb ∧ hb + 0 ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y1)
    have hGuard := zeroLenGuardAtHT (w := w) (M := RAMMacros.none) P g ansLen hS_iff hsplitS le_rfl
      hBG hPS
    have hDes := hD p (oQ + 1 + (6 + 4)) hb hBD
    have hTailGood : ∀ a, P ⟨g, x⟩ a → S_ans g x a →
        BlockExitsHaltTouchedWhere (spec := wireSpec I) P w RAMMacros.none p (oQ + 1) lK
          (fun qc => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧
            Fits w (qc.data.regs regC + (qEnc I g x).length + cap))
          (fun qc => qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length) := by
      intro a hPa ha
      obtain ⟨hIn, _, hsp⟩ := hbsf a ha
      have hlen : (aEncI I g x a).length = (qEnc I g x).length + (bsf a).length := by
        rw [hsp, List.length_append]
      obtain ⟨gG, hGB⟩ := hGuard.1 x a (spec := wireSpec I)
      let PreT : RAMCfg numRegs → Prop := fun qc =>
        TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧
          Fits w (qc.data.regs regC + (qEnc I g x).length + cap)
      have hGS := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [ha]))
        (Pre' := PreT)
        (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
          c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
          c'.data.regs regQ = c.data.regs regQ) ∧ PreT c)
        (fun c _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩)
        (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
      have hGT : BlockHaltTouchedWhere (spec := wireSpec I) P w RAMMacros.none p (oQ + 1) 6 PreT
          (fun qc => qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length) :=
        (((hGuard.2 x a hPa).1 ha).mono
          (fun _ _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩)
          (fun _ _ _ => Nat.le_add_right _ _)).toBlockHaltTouchedWhere
      have hS3_spec := straight_spec (spec := wireSpec I) w RAMMacros.none p qSeg3N (oQ + 1 + 6) hB3
      have hS3_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w)
        (M := RAMMacros.none) (p := p) qSeg3N (Pre := fun _ => True) (B := fun _ => 0) hB3 rfl
        (fun _ _ _ => by simp [qSeg3N, InstrsTouchedBelow, InstrTouchedBelow])
      have h12_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hGS hS3_spec
        (fun _ _ _ _ h => by
          obtain ⟨⟨-, _, _, _, hC, hT, _⟩, ⟨⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩, _⟩ := h
          exact qSeg3N_safe _ (by omega) (fits_mono hFit (by omega)))
      have h12_tch := blockExitsHaltTouchedWhere_seq hGS hGT hS3_tch
        (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ => ⟨trivial, Nat.zero_le _⟩)
      obtain ⟨gD, hDB⟩ := hDes.1 (qEnc I g x) (bsf a) (clamp a) hIn
      have hDT := blockExitsHaltTouchedWhere_of_det (P := P) hDB
        (hDes.2 (qEnc I g x) (bsf a) (clamp a) hIn) (fun _ _ hc => hc)
      have h123_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12_spec hDB
        (fun c _ _ _ h => by
          obtain ⟨⟨⟨-, hm, _, _, hC, hT, hQ⟩, ⟨⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, _⟩, -⟩ := h
          obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
          have hpkA := packBits_length_le hw (aEncI I g x a)
          refine ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl, hlen]; omega,
            by rw [hM3, hC3, hm, hC, ← hsp]; exact hW,
            by rw [hC3, hHp3, hC, hT, hTl, ← hsp]; omega, hb0,
            by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩)
      have h123_tch := blockExitsHaltTouchedWhere_seq h12_spec h12_tch.toBlockHaltTouchedWhere hDT
        (fun _ _ h => h) (fun _ _ _ => le_rfl)
        (fun c _ _ _ _ _ h => by
          obtain ⟨⟨⟨-, hm, _, _, hC, hT, hQ⟩, ⟨⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, _⟩, rfl, -⟩ := h
          obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
          have hpkA := packBits_length_le hw (aEncI I g x a)
          exact ⟨⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl, hlen]; omega,
            by rw [hM3, hC3, hm, hC, ← hsp]; exact hW,
            by rw [hC3, hHp3, hC, hT, hTl, ← hsp]; omega, hb0,
            by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩,
            by rw [hHp3, hC, hT, hTl]⟩)
      have hS4_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w)
        (M := RAMMacros.none) (p := p) (storeSlot regX regD dst)
        (Pre := fun c₃ => c₃.data.regs regFp + dst < c₃.data.regs regHp)
        (B := fun c₃ => c₃.data.regs regHp) hB4 rfl
        (fun _ _ hlt => by
          simp [storeSlot, InstrsTouchedBelow, InstrTouchedBelow,
            Computational.Proofs.WordRAM.Compile.Prims.exec, MainSecurity.RAMData.set,
            RAMBinOp.eval, Function.update, regD, regFp, regHp] at hlt ⊢; omega)
      have h1234 := blockExitsHaltTouchedWhere_seq h123_spec h123_tch.toBlockHaltTouchedWhere hS4_tch
        (fun _ _ h => h) (fun _ _ _ => le_rfl)
        (fun c _ _ _ _ _ h => by
          obtain ⟨⟨⟨⟨-, _, hfp, _, hC, hT, _⟩, ⟨⟨hTl, _, _⟩, _, _, _, hbhp, hfd, _⟩, _⟩, -⟩,
            rfl, _, hle, hle', _, _, hK⟩ := h
          obtain ⟨hHp3, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
          have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
            rw [hK regFp rfl, hFp3, hfp]
          exact ⟨by rw [hfp3]; rw [hHp3, hC, hT] at hle; omega,
            by rw [hHp3, hC, hT, hTl] at hle'; exact hle'⟩)
      rw [show lK = ((6 + 4) + lD) + 3 from rfl]; exact h1234
    have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
    have hQH : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w RAMMacros.none p oQ (1 + lK) PreQ
        (fun c => c.data.regs regHp + Y1) := by
      intro Td c res hpc hc hres
      obtain ⟨⟨_, ws, ⟨hws, hn⟩, hm⟩, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := hc
      have hR : InR oQ (oQ + (1 + lK)) c.pc := by simp only [InR]; omega
      by_cases hTd : c.time < Td
      · rw [runInOrHalt_step w RAMMacros.none p oQ (oQ + (1 + lK)) Td c hR hTd] at hres
        unfold ramStepWithin at hres
        rw [show p[c.pc]? = some (.query regHp regQ regC regT) from hpc ▸ hIQ] at hres
        dsimp only at hres
        split_ifs at hres with hpreT
        · have hfitQ : Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
            rw [hQ, ← packBits_length hw]; exact fits_mono hF (by dsimp only [Y1]; omega)
          have hinQ : queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, []) := by
            have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
              rw [hQ, ← packBits_length hw, hws, hbits x]
            unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf, hws, hn, hbits x]
            obtain ⟨_, -, he⟩ := packBits_spec hw (qEnc I g x); rw [he]; simpa using hdec x
          rw [ramStep_query w RAMMacros.none c regHp regQ regC regT p (hpc ▸ hIQ),
            ite_eq_left hfitQ, hinQ] at hres
          simp only [bind_assoc] at hres
          obtain ⟨a, haQ, hk⟩ := (mem_supportWhere_bind P).1 hres
          have hPa : P ⟨g, x⟩ a := (mem_supportWhere_query_inr P ⟨g, x⟩ a).1 haQ
          have ha : S_ans g x a := hPS x a hPa
          have hLaP : (aEncI I g x a).length ≤ L x := hLS x a ha
          have hPkA : (packBits w (aEncI I g x a)).length ≤ (aEncI I g x a).length :=
            packBits_length_le hw _
          split_ifs at hk with hok'
          · rw [pure_bind] at hk; dsimp only at hk
            set qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
            split_ifs at hk with hqcT
            · rw [pure_bind] at hk; simp only [runInOrHaltK] at hk
              split_ifs at hk with htt
              · have hpc1 : qc.pc = oQ + 1 := by simp [qc, queryCfg, hpc]
                have tQ : TouchedBelow (c.data.regs regHp + Y1) c qc := by
                  refine queryCfg_touchedBelow ?_ ?_
                  · rw [hQ, ← packBits_length hw]; dsimp only [Y1]; omega
                  · change c.data.regs regC + (packBits w (aEncI I g x a)).length ≤ c.data.regs regHp + Y1
                    rw [hC]; dsimp only [Y1]; omega
                have hAns : AnsBits w regC regT qc (aEncI I g x a) :=
                  ⟨queryCfg_regs_outLen,
                   by rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _,
                   by rw [hne c a regC (by decide)]; exact hok'.2⟩
                have hql : qc.data.regs regQ = (qEnc I g x).length := by
                  rw [hne c a regQ (by decide)]; exact hQ
                have hFext : Fits w (qc.data.regs regC + qc.data.regs regQ + cap) := by
                  rw [hne c a regC (by decide), hne c a regQ (by decide), hC, hQ]
                  exact fits_mono hF (by
                    have hb_time := S0.bits_le_time x; rw [hbits x] at hb_time
                    change (qEnc I g x).length ≤ S0.time x at hb_time
                    dsimp only [Y1, tS] at *; omega)
                have hbsL : (bsf a).length ≤ cap := (hbsf a ha).2.1
                have hmDa : tD (bsf a).length ≤ tD cap := hmD hbsL
                have hPK : TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧
                    Fits w (qc.data.regs regC + (qEnc I g x).length + cap) := by
                  refine ⟨⟨hAns, hql, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
                  · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
                  · rw [hne c a regHp (by decide)]; omega
                  · rw [hne c a regFp (by decide)]; exact hfd
                  · rw [hne c a regC (by decide), hC]; exact fits_mono hF (by dsimp only [Y1]; omega)
                  · rwa [← hql]
                have hBK : qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length ≤
                    c.data.regs regHp + Y1 := by
                  rw [hne c a regC (by decide), hC]; dsimp only [Y1]; omega
                rw [runInOrHalt_sub (spec := wireSpec I) w RAMMacros.none p
                  (a := oQ + 1) (b := oQ + 1 + lK) Td ⟨by omega, by omega⟩ qc] at hk
                obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hk
                obtain ⟨hex₁, tK⟩ := hTailGood a hPa ha Td qc r₁ hpc1 hPK hr₁
                cases r₁ with
                | inr oc =>
                    simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont
                    cases hcont; exact ⟨(fun _ h => nomatch h), tQ.trans (tK.mono hBK)⟩
                | inl c₃ =>
                    dsimp only at hcont tK
                    have hpc₃ := hex₁ c₃ rfl
                    rw [runInOrHalt_out w RAMMacros.none p oQ (oQ + (1 + lK)) Td c₃
                      (by simp only [InR]; omega)] at hcont
                    simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont
                    cases hcont; exact ⟨(by intro _ h; cases h; omega), tQ.trans (tK.mono hBK)⟩
              · simp at hk
            · simp [runInOrHaltK] at hk
          · rw [pure_bind] at hk; simp [runInOrHaltK] at hk
        · simp [runInOrHaltK] at hres
      · rw [Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.runInOrHalt_deadline w
          RAMMacros.none p oQ (oQ + (1 + lK)) Td c hR hTd] at hres
        simp at hres
    let PreAll : RAMCfg numRegs → Prop := fun c =>
      FramePre w enc (.cons x ρ') offs hb dst room (0 + Y1) c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
    have hFull := blockExitsHaltTouchedWhere_seq
      (PreA := PreAll) (B := fun c => c.data.regs regHp + (0 + Y1))
      hHead_spec
      (hHead_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
      hQH (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
      (fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, _, ws, ⟨hws, hn⟩, hwsl, hW1, _, hcur, hhp, _, hKp⟩ => by
        subst e2
        obtain ⟨-, -, h0, _, hbhp, hfit0, -⟩ := hFP
        obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec 0 (offs.headD 0) c
        have hfp : (gS (execs (qSeg1S 0 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
          rw [hKp _ hKeepFp, hFp1]
        have hhp' : (gS (execs (qSeg1S 0 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp + 0 := by
          rw [hhp, hHp1]
        have hws' : ws = packBits w (qEnc I g x) := by rw [hws, hbits x]
        have hn' : (gS (execs (qSeg1S 0 (offs.headD 0)) c)).data.regs regQ = (qEnc I g x).length := by
          rw [hn, hbits x]
        refine ⟨⟨⟨(gS (execs (qSeg1S 0 (offs.headD 0)) c)).data.mem, ws, ⟨hws, hn⟩,
          by rw [hhp', ← hC1]; exact mem_eq_writeWords_self hW1⟩,
          hn', by rw [hcur, hC1, hhp', hws'], by rw [← hws']; exact hwsl,
          h0, by rw [hhp']; omega, by rw [hfp]; omega,
          by rw [hhp']; exact fits_mono hfit0 (by omega)⟩, by rw [hhp']; omega⟩)
    rw [show len = (6 + lS) + (1 + lK) by dsimp only [len, lK]; omega]
    exact hFull.toBlockHaltTouchedWhere
  -- Step 3: `PrimCanonC P Q qBufOK` on `A` (reusing `queryHeadDet` & `queryTailDet`!)
  have hCan : PrimCanonC (O := O) P Q qBufOK w enc A gen len 1
      (fun _ => Comp.query g (.var .zero)) Y := by
    refine ⟨codeQueryNS_length hlS hlG hlD, fun Δ => ?_⟩
    refine ⟨fun ρ => Y (envHead ρ), fun _ _ => le_rfl,
      fun p offs dst room o hroom hblk =>
        ⟨fun ρ hb => let ⟨F, hF, _, _⟩ := hTotComp Δ p offs dst room o hroom hblk ρ hb; ⟨F, hF⟩, ?_⟩⟩
    intro ρ hb maxTime c hpc hpre hfits hWQ
    cases ρ with
    | cons x ρ' =>
    simp only [wireEval, Expr.eval, WireQDom] at hWQ
    have hQx : Q g x := hWQ.1
    have hpreY : FramePre w enc (.cons x ρ') offs hb dst room (Y x) c := hpre
    have hoG : o + 6 + lS + 1 = o + (6 + lS) + 1 := by omega
    dsimp only [gen] at hblk; simp only [codeQueryNS] at hblk; rw [hoG] at hblk
    have hB1 : BlockAt p o (qSeg1S 0 (offs.headD 0)) := hblk.left.left.left.left.left.left
    have hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1S, loadSlot])
    have hBQ : BlockAt p (o + (6 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
      hblk.left.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
    have hBG : BlockAt p (o + (6 + lS) + 1) (zeroLenGuardBlk cap (o + (6 + lS) + 1)) :=
      blockAt_cast _ hblk.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
    have hB3 : BlockAt p (o + (6 + lS) + 1 + 6) qSeg3N := blockAt_cast _
      hblk.left.left.right (by simp [qSeg1S, loadSlot, hlS, hlG]; omega)
    have hBD : BlockAt p (o + (6 + lS) + 1 + (6 + 4)) (desC (o + (6 + lS) + 1 + (6 + 4))) := by
      have h0 := blockAt_cast (o + (6 + lS) + 1 + (6 + 4)) hblk.left.right
        (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG]; omega)
      rwa [show o + (6 + lS) + 1 + 6 + 4 = o + (6 + lS) + 1 + (6 + 4) by omega] at h0
    have hB4 : BlockAt p (o + (6 + lS) + 1 + (6 + 4 + lD)) (storeSlot regX regD dst) :=
      blockAt_cast _ hblk.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
    have hIQ : p[o + (6 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
    let Y1 := 2 * tS x + L x + cap + 5 + tD cap + 14
    have hY_eq : Y x = Y1 := by dsimp only [Y, Y1]; omega
    obtain ⟨gHead, hHeadB⟩ := queryHeadDet hw g S0 p offs dst room o hb (Y x) x ρ' hB1 hBS
      (by rw [hY_eq]; dsimp only [Y1, tS]; omega)
    refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by dsimp only [len]; omega⟩
      maxTime hHeadB c hpc hpreY fun hpc1 hpost1 => ?_
    set c₁ := gHead c
    obtain ⟨-, hFP, ws, ⟨hws, hregQ⟩, _, hW1, _, hcur, hhp, -, hKp⟩ := hpost1
    obtain ⟨-, -, h0, _, hbhp, hfit0, -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec 0 (offs.headD 0) c
    have hQ_eq : c₁.data.regs regQ = (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length := by
      rw [hregQ, hbits x]
    have hws_eq : ws = packBits w (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)) := by
      rw [hws, hbits x]
    have hbuf_eq : unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ) =
        BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain) := by
      have hwf : wordsFor w (c₁.data.regs regQ) = ws.length := by
        rw [hQ_eq, hws_eq, ← packBits_length hw]
      have hhp' : c₁.data.regs regHp = c.data.regs regHp + 0 := by rw [hhp, hHp1]
      have hmem : c₁.data.mem = writeWords c₁.data.mem (c₁.data.regs regHp) ws := by
        rw [hhp', ← hC1]; exact mem_eq_writeWords_self hW1
      conv_lhs => rw [hmem]
      rw [unpackWords_writeWords_take _ _ _ hwf, hws_eq, hQ_eq]
      obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))
      rw [he]; exact List.take_left
    have hdec_buf : BitCodec.decode (α := (wireSpec I).Domain)
        (unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ)) = some (⟨g, x⟩, []) := by
      rw [hbuf_eq]; exact hdec x
    have hqle : (qEnc I g x).length ≤ tS x := by
      have := S0.bits_le_time x; unfold qEnc; rw [← hbits x]; dsimp only [tS]; omega
    have hplen_le : (packBits w (qEnc I g x)).length ≤ tS x := (packBits_length_le hw _).trans hqle
    have hfp_eq : c₁.data.regs regFp = c.data.regs regFp := by rw [hKp _ hKeepFp, hFp1]
    have hhp_eq : c₁.data.regs regHp = c.data.regs regHp + 0 := by rw [hhp, hHp1]
    have hC_eq : c₁.data.regs regC = c₁.data.regs regHp + (packBits w (qEnc I g x)).length := by
      rw [hcur, hC1, hhp_eq, hws_eq]
    have hF_c1 : Fits w (c₁.data.regs regHp + Y1) := by
      rw [hhp_eq]; exact fits_mono hfit0 (by rw [hY_eq]; omega)
    have hne : ∀ (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
        (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          c₁.data.regs i := fun _ _ hi => queryCfg_regs_ne hi
    have hGuardS : AGuardOKAt w RAMMacros.none cap S_ans g p (o + (6 + lS) + 1) 6 regQ regC regT
        (fun _ => 5) := zeroLenGuardOKAt g ansLen hS_iff hsplitS le_rfl hBG
    intro fuel
    cases fuel with
    | zero => trivial
    | succ f =>
      intro _
      refine ⟨?_, fun st hst => ?_⟩
      · rw [hpc1, hIQ]; intro _; rw [hbuf_eq, hQ_eq]; exact hBuf x hQx
      · cases st with
        | halt _ _ => trivial
        | fault => trivial
        | next c₂ =>
          obtain ⟨a, hP_a, _, rfl⟩ := supportWhere_ramStepWithin_query w maxTime p
            (by rw [hpc1]; exact hIQ) hdec_buf hst
          have ha : S_ans g x a := hPS x a hP_a
          obtain ⟨bs, hIn, hbsL, hsp⟩ := hInS x a ha
          obtain ⟨gK, hKB0⟩ := queryTailDet S_ans hw g clamp p (o + (6 + lS)) hb dst x a bs ha hIn
            hsp hGuardS hB3 hB4 (hD p _ hb hBD)
          have hKB : BlockSpec (spec := wireSpec I) w RAMMacros.none p (o + (6 + lS) + 1)
              (6 + 4 + lD + 3)
              (fun d => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD bs.length) d ∧
                Fits w (d.data.regs regC + (qEnc I g x).length + cap))
              (fun _ _ => True) (5 + 4 + tD bs.length + 3) (fun d => pure (some (gK d))) :=
            block_mono hKB0 (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
          have hLa : (aEncI I g x a).length ≤ L x := hLS x a ha
          have hpk : (packBits w (aEncI I g x a)).length ≤ L x := (packBits_length_le hw _).trans hLa
          have hdm := hmD hbsL
          have hTpre : TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD bs.length)
                (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) ∧
              Fits w ((queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a).data.regs
                regC + (qEnc I g x).length + cap) := by
            refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
            · rw [hne a regC (by decide)]; exact wordsAt_writeWords _ _ _
            · rw [hne a regC (by decide), hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)
            · rw [hne a regQ (by decide)]; exact hQ_eq
            · rw [hne a regC (by decide), hne a regHp (by decide)]; exact hC_eq
            · rw [hne a regHp (by decide), hhp_eq]; omega
            · rw [hne a regFp (by decide), hfp_eq]; omega
            · rw [hne a regC (by decide), hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)
            · rw [hne a regC (by decide), hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)
          exact (runCanonWhere_det_seq (wireSpec I) P w qBufOK p
            ⟨by omega, by dsimp only [len]; omega⟩ maxTime hKB
            (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a)
            (by simp [queryCfg, hpc1, lS]) hTpre fun hpcE _ =>
              runCanonWhere_out (wireSpec I) P w qBufOK p o (o + len) maxTime _
                (by unfold InR; rw [hpcE]; dsimp only [len]; omega)) f
  exact ⟨hTot, hHT, hCan⟩

end ClampedQueryCombinator

/-! ## §2. `SimpleComp` Total Compilation & `DesSerOKG` → `RAMPhaseHaltsAt` Bridge -/

section SimpleCompPhaseHalts

private theorem none_notMem_sim_obind {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {k : α → OracleComp spec₁ (Option β)}
    (hm : none ∉ support (simulateQ impl m))
    (hk : ∀ x, none ∉ support (simulateQ impl (k x))) :
    none ∉ support (simulateQ impl (obind m k)) := by
  unfold obind; rw [simulateQ_bind, mem_support_bind_iff]
  rintro ⟨o, ho, hcont⟩
  rcases o with _ | x <;> [exact hm ho; exact hk x hcont]

private theorem rightQueriesWithin_mono {ι₂ : Type} {S₂ : OracleSpec ι₂}
    {α : Type} {oa : OracleComp (unifSpec + S₂) α} {m n : ℕ} (hle : m ≤ n)
    (h : RightQueriesWithin oa m) : RightQueriesWithin oa n := by
  induction oa using OracleComp.inductionOn generalizing m n with
  | pure _ => exact rightQueriesWithin_pure _ n
  | query_bind q mx ih =>
      rcases q with u | t
      · simp only [RightQueriesWithin, construct_query_bind] at h ⊢
        exact fun r => ih r hle (h r)
      · simp only [RightQueriesWithin, construct_query_bind] at h ⊢
        exact ⟨by omega, fun r => ih r (by omega) (h.2 r)⟩

private theorem rightQueriesWithin_sim_obind {ι₁ ι₃ : Type} {spec₁ : OracleSpec ι₁}
    {S₂ : OracleSpec ι₃}
    (impl : QueryImpl spec₁ (OracleComp (unifSpec + S₂))) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {k : α → OracleComp spec₁ (Option β)} {q₁ q₂ : ℕ}
    (hm : RightQueriesWithin (simulateQ impl m) q₁)
    (hk : ∀ x, RightQueriesWithin (simulateQ impl (k x)) q₂) :
    RightQueriesWithin (simulateQ impl (obind m k)) (q₁ + q₂) := by
  unfold obind; rw [simulateQ_bind]
  refine rightQueriesWithin_bind hm fun o _ => ?_
  rcases o with _ | x
  · rw [simulateQ_pure]; exact rightQueriesWithin_pure _ q₂
  · exact hk x

private theorem TotalGenOKCF.mono {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : Gen} {len req : ℕ} {F₁ F₂ : Env Γ → ℕ}
    {cm : Comp O I Γ t} {Q₁ Q₂ : ℕ}
    (h : TotalGenOKCF P w enc A g len req F₁ cm Q₁) (hF : ∀ ρ, F₁ ρ ≤ F₂ ρ) (hQ : Q₁ ≤ Q₂) :
    TotalGenOKCF P w enc A g len req F₂ cm Q₂ := by
  obtain ⟨hl, time, htb, hok⟩ := h
  exact ⟨hl, time, fun ρ => (htb ρ).trans (hF ρ), fun p offs dst room o hr hblk ρ hb =>
    let ⟨F, hAt, hnn, hRQ⟩ := hok p offs dst room o hr hblk ρ hb
    ⟨F, hAt, hnn, fun c => rightQueriesWithin_mono hQ (hRQ c)⟩⟩

private theorem totalGenCF_ret {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ}
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re
      Xe e) :
    TotalGenOKCF P w enc A ge le re (fun ρ => B * e.cost + Xe ρ) (Comp.ret e : Comp O I Γ t) 0 := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  refine ⟨hlE, tE, hbE, fun p offs dst room o hr hblk ρ hb => ?_⟩
  obtain ⟨gE, hgE⟩ := okE p offs dst room o hr hblk ρ hb (spec := wireSpec I)
  exact ⟨fun c => pure (some (e.eval ρ, gE c)), CompOKG_ret_of e ρ hb hgE,
    fun _ => by simp, fun _ => by rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0⟩

private theorem totalGenCF_bind {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    {gc gk : Gen} {lc lk rc rk qc qk : ℕ} {Fc : Env Γ → ℕ} {Fk : Env (t :: Γ) → ℕ}
    (Y : Env Γ → ℕ)
    (hC : TotalGenOKCF P w enc A gc lc rc Fc c qc)
    (hK : TotalGenOKCF P w enc A gk lk rk Fk k qk)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    TotalGenOKCF P w enc A (codeLet gc gk lc lk) (lc + lk + 6) (max 3 (max (rc + 1) (rk + 2)))
      (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) (qc + qk) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC
  obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; omega,
    fun ρ => tc ρ + Y ρ + 6, fun ρ => by have := hbC ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk ρ hb
  simp only [codeLet] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have h3 := blockAt_cast (o + lc + lk) hblk.right (by simp only [List.length_append, hlC, hlK]; omega)
  obtain ⟨Fc_m, hcAt, hcNN, hcRQ⟩ := okC p offs (dst + 1) (room - 1) o (by omega) h1 ρ hb
  choose Fk_m hkAll using fun x : t.denote =>
    okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) h2 (.cons x ρ) hb
  refine ⟨bindModel dst Fc_m Fk_m,
    CompOKG_bind_of c k offs dst room o lc lk tc tk Y (by omega)
      (fun ρ' x hx => (hbK (.cons x ρ')).trans (hY ρ' x hx)) ρ hb hcAt (fun x => (hkAll x).1) h3,
    fun c₀ => none_notMem_sim_obind (implWhere P) (hcNN c₀) (fun ac =>
      none_notMem_sim_obind (implWhere P) ((hkAll ac.1).2.1 ac.2) (fun _ => by simp)),
    fun c₀ => rightQueriesWithin_mono (by omega : qc + (qk + 0) ≤ qc + qk)
      (rightQueriesWithin_sim_obind (implWhere P) (hcRQ c₀) (fun ac =>
        rightQueriesWithin_sim_obind (implWhere P) ((hkAll ac.1).2.2 ac.2) (fun _ => by
          rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0)))⟩

private theorem totalGenCF_ite {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd qc qd : ℕ} {Xb : Env Γ → ℕ} {Fc Fd : Env Γ → ℕ}
    (hBc : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B gb lb rb
      Xb b)
    (hC : TotalGenOKCF P w enc A gc lc rc Fc c qc)
    (hD : TotalGenOKCF P w enc A gd ld rd Fd d qd) (hB6 : 6 ≤ B) :
    TotalGenOKCF P w enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B)
      (Comp.ite b c d) (max qc qd) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> omega, ?_⟩
  intro p offs dst room o hr hblk ρ hb
  simp only [codeIte] at hblk
  have hB' := hblk.left.left.left.left.left
  have hH := blockAt_cast (o + lb) hblk.left.left.left.left.right (by rw [hlB])
  have hbr := BlockAt.singleton (blockAt_cast (o + (lb + 4)) hblk.left.left.left.right
    (by simp only [List.length_append, hlB, iteHead_length]))
  have hD' := blockAt_cast (o + (lb + 4) + 1) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (lb + 4) + 1 + ld) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD, iteHead_length]; omega))
  have hC' := blockAt_cast (o + (lb + 4) + ld + 2) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD, iteHead_length]; omega)
  obtain ⟨gX, hgX⟩ := okB p offs (dst + 1) (room - 1) o (by omega) hB' ρ hb (spec := wireSpec I)
  obtain ⟨FC, hCAt, hCNN, hCRQ⟩ := okC p offs dst room _ (by omega) hC' ρ hb
  obtain ⟨FD, hDAt, hDNN, hDRQ⟩ := okD p offs dst room _ (by omega) hD' ρ hb
  refine ⟨iteModel dst o lb lc ld (b.eval ρ) gX FC FD,
    CompOKG_ite_of b c d offs dst room o lb lc ld tB tC tD (by omega) ρ hb hgX hH hbr hDAt hj hCAt,
    fun c₀ => by
      unfold iteModel; cases b.eval ρ
      · exact none_notMem_sim_obind (implWhere P) (hDNN _) (fun _ => by simp)
      · exact hCNN _,
    fun c₀ => by
      unfold iteModel; cases b.eval ρ
      · exact rightQueriesWithin_mono (le_max_right qc qd)
          (rightQueriesWithin_mono (by omega : qd + 0 ≤ qd)
            (rightQueriesWithin_sim_obind (implWhere P) (hDRQ _) (fun _ => by
              rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0)))
      · exact rightQueriesWithin_mono (le_max_left qc qd) (hCRQ _)⟩

private theorem totalGenCF_caseOpt {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) {ge gn gs : Gen} {le ln ls re rn rs qn qs : ℕ} {Xe Fn : Env Γ → ℕ}
    {Fs : Env (t :: Γ) → ℕ}
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re
      Xe e)
    (hN : TotalGenOKCF P w enc A gn ln rn Fn n qn)
    (hS : TotalGenOKCF P w enc A gs ls rs Fs s qs) (hB21 : 21 ≤ B) :
    TotalGenOKCF P w enc A (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s) (max qn qs) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => by
      have harm : caseOptArm e tN tS ρ ≤
          Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
        unfold caseOptArm
        cases e.eval ρ with
        | none => have := hbN ρ; simp only [Option.elim]; omega
        | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega
      have := hbE ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk ρ hb
  simp only [codeCaseOpt] at hblk
  have hE' := hblk.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, iteHead_length]))
  have hN' := blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, iteHead_length]; omega))
  have hpc := blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, iteHead_length]; omega)
  have hS' := blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length, payloadCopy_length]; omega)
  have hfin := blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS,
      iteHead_length, payloadCopy_length]; omega)
  obtain ⟨gS, hgS⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
  obtain ⟨FN, hNAt, hNNN, hNRQ⟩ := okN p offs dst room _ (by omega) hN' ρ hb
  choose FB hSAll using fun v : t.denote =>
    okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS' (.cons v ρ) hb
  refine ⟨caseOptModel dst o le ln ls (e.eval ρ) gS FN FB,
    CompOKG_caseOpt_of e n s offs dst room o le ln ls tE tN tS (by omega) ρ hb hgS hH hbr hNAt hj
      hpc (fun v => (hSAll v).1) hfin,
    fun c₀ => by
      unfold caseOptModel caseGenModel armBindModel
      cases e.eval ρ with
      | none => exact none_notMem_sim_obind (implWhere P) (hNNN _) (fun _ => by simp)
      | some v => exact none_notMem_sim_obind (implWhere P) ((hSAll v).2.1 _) (fun _ => by simp),
    fun c₀ => by
      unfold caseOptModel caseGenModel armBindModel
      cases e.eval ρ with
      | none =>
        exact rightQueriesWithin_mono (le_max_left qn qs)
          (rightQueriesWithin_mono (by omega : qn + 0 ≤ qn)
            (rightQueriesWithin_sim_obind (implWhere P) (hNRQ _) (fun _ => by
              rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0)))
      | some v =>
        exact rightQueriesWithin_mono (le_max_right qn qs)
          (rightQueriesWithin_mono (by omega : qs + 0 ≤ qs)
            (rightQueriesWithin_sim_obind (implWhere P) ((hSAll v).2.2 _) (fun _ => by
              rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0)))⟩

private theorem totalGenCF_caseSum {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr ql qr : ℕ} {Xe : Env Γ → ℕ}
    {Fl : Env (t :: Γ) → ℕ} {Fr : Env (u :: Γ) → ℕ}
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re
      Xe e)
    (hL : TotalGenOKCF P w enc A gl ll rl Fl l ql)
    (hR : TotalGenOKCF P w enc A gr lr rr Fr r qr) (hB24 : 24 ≤ B) :
    TotalGenOKCF P w enc A (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => B * e.cost + Xe ρ +
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r) (max ql qr) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => by
      have harm : caseSumArm e tL tR ρ ≤
          Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
        unfold caseSumArm
        cases e.eval ρ with
        | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
        | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega
      have := hbE ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk ρ hb
  simp only [codeCaseSum] at hblk
  have hE' := hblk.left.left.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 7))
    hblk.left.left.left.left.left.left.left.right (by simp only [List.length_append, hlE, sumHead_length]))
  have hpcL := blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length]; omega)
  have hL' := blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length,
      payloadCopy_length]; omega)
  have hfinL := blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6))
    hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega))
  have hpcR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hR' := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hfinR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  obtain ⟨gS, hgS⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
  choose FL hLAll using fun a : t.denote =>
    okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL' (.cons a ρ) hb
  choose FR hRAll using fun b : u.denote =>
    okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR' (.cons b ρ) hb
  refine ⟨caseSumModel dst o le ll lr (e.eval ρ) gS FL FR,
    CompOKG_caseSum_of e l r offs dst room o le ll lr tE tL tR (by omega) ρ hb hgS hH hbr hpcL
      (fun a => (hLAll a).1) hfinL hj hpcR (fun b => (hRAll b).1) hfinR,
    fun c₀ => by
      unfold caseSumModel caseGenModel armBindModel
      cases e.eval ρ with
      | inl a =>
        exact none_notMem_sim_obind (implWhere P)
          (none_notMem_sim_obind (implWhere P) ((hLAll a).2.1 _) (fun _ => by simp)) (fun _ => by simp)
      | inr b => exact none_notMem_sim_obind (implWhere P) ((hRAll b).2.1 _) (fun _ => by simp),
    fun c₀ => by
      unfold caseSumModel caseGenModel armBindModel
      cases e.eval ρ with
      | inl a =>
        exact rightQueriesWithin_mono (le_max_left ql qr)
          (rightQueriesWithin_mono (by omega : (ql + 0) + 0 ≤ ql)
            (rightQueriesWithin_sim_obind (implWhere P)
              (rightQueriesWithin_sim_obind (implWhere P) ((hLAll a).2.2 _) (fun _ => by
                rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0))
              (fun _ => by rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0)))
      | inr b =>
        exact rightQueriesWithin_mono (le_max_right ql qr)
          (rightQueriesWithin_mono (by omega : qr + 0 ≤ qr)
            (rightQueriesWithin_sim_obind (implWhere P) ((hRAll b).2.2 _) (fun _ => by
              rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0)))⟩

private theorem totalGenCF_query {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {ge gQ : Gen} {le re lQ rQ : ℕ} {Xe : Env Γ → ℕ} {XQ : (I.dom g).denote → ℕ}
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re
      Xe e)
    (hQ : TotalPrimOKC (O := O) P w enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x)) :
    TotalGenOKCF P w enc A (codePrim ge le gQ) (le + lQ + 6) (max 3 (max (re + 1) (rQ + 2)))
      (fun ρ => B * (Comp.query g e).cost + (Xe ρ + (XQ (e.eval ρ) + 6)))
      (Comp.query g e) 1 := by
  have hRet := totalGenCF_ret (P := P) (A := A) e hE
  obtain ⟨hlQ, hQΓ⟩ := hQ; obtain ⟨tQ, hbQ, okQ⟩ := hQΓ Γ
  have hPrimGen : TotalGenOKCF P w enc A (fun offs dst o => gQ offs dst o) lQ rQ
      (fun ρ' => B * I.qCost g + XQ (envHead ρ')) (Comp.query g (.var .zero) : Comp O I (_ :: Γ) _) 1 :=
    ⟨hlQ, tQ, fun ρ' => by cases ρ' with | cons x ρ'' => exact hbQ x ρ'', okQ⟩
  obtain ⟨hlB, timeB, htbB, okB⟩ := totalGenCF_bind (Comp.ret e) (Comp.query g (.var .zero))
    (fun ρ => B * I.qCost g + XQ (e.eval ρ)) hRet hPrimGen (fun ρ x hx => by
      obtain rfl := eq_of_mem_gsupp_ret hx; exact le_rfl)
  refine ⟨hlB, timeB, fun ρ => (htbB ρ).trans (by simp only [Comp.cost, Nat.mul_add]; omega),
    fun p offs dst room o hr hblk ρ hb => ?_⟩
  obtain ⟨F, ⟨hEq, hJ⟩, hnn, hRQ⟩ := okB p offs dst room o hr hblk ρ hb
  have hWE : wireEval (Comp.bind (Comp.ret e) (Comp.query g (.var .zero))) ρ =
      wireEval (Comp.query g e) ρ := by simp only [wireEval, Expr.eval]; rfl
  have hWA : wireEvalA I A (Comp.bind (Comp.ret e) (Comp.query g (.var .zero))) ρ =
      wireEvalA I A (Comp.query g e) ρ := by unfold wireEvalA; rw [hWE]
  refine ⟨F, ⟨fun c => (hEq c).trans hWA, hJ.mono ?_ ?_ le_rfl⟩, hnn,
    fun c => rightQueriesWithin_mono (by omega : 0 + 1 ≤ 1) (hRQ c)⟩
  · intro c ⟨hFP, hfit⟩
    refine ⟨hFP, ⟨hfit.1, fun x hx => ?_⟩⟩
    obtain rfl := eq_of_mem_gsupp_ret hx
    exact ⟨exprFitsW_val w enc e ρ hFP.2.2.2.2.2.2 hfit.1, trivial, hfit.2⟩
  · rintro c v c' - ⟨hd, hv⟩; rw [hWE] at hv; exact ⟨hd, hv⟩

/-- **Total compilation of `SimpleComp`** (both static `B * cm.cost + X ρ` and input-specialized
`B * costAtS cm ρ + X ρ`): produces `TotalGenOKCF P` with `Q = cm.queries (fun _ => 1) (fun _ => 0)`. -/
theorem simpleComp_totalGenOKCF {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {U_op : {_ : O.Op} → Prop} (U_tag : I.Tag → Prop)
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn (@U_op) w RAMMacros.none enc B E)
    (hB : 28 ≤ B) (hwB : 23 * w + 30 ≤ 128 * B)
    (hQTot : ∀ g, U_tag g →
      TotalPrimOKC (O := O) P w enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
        (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x))
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hSimple : SimpleComp cm)
    (hX : CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hO : CompOps (@U_op) cm)
    (hQ : QueriesIn U_tag cm) :
    let EC := asmExtCodeC (O := O) sc qc concreteCompMapCfmCode
    TotalGenOKCF P w enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * cm.cost + X ρ) cm (cm.queries (fun _ => 1) (fun _ => 0)) ∧
    TotalGenOKCF P w enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm (cm.queries (fun _ => 1) (fun _ => 0)) := by
  intro EC
  have hExpr : ∀ {Γ' : List (Ty S₀)} {t' : Ty S₀} (e : Expr O Γ' t'), ExprOps (@U_op) e →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B
        (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e :=
    fun e he => compileExpr_okOn E hE hB hwB e he
  induction hX with
  | ret e X h =>
      have hR := (totalGenCF_ret (P := P) (A := A) e (hExpr e hO)).mono
        (F₂ := fun ρ => B * (Comp.ret (I := I) e).cost + X ρ)
        (fun ρ => by have := h ρ; dsimp only [Comp.cost]; simp only [Nat.mul_add, Nat.mul_one]; omega)
        le_rfl
      exact ⟨hR, hR⟩
  | bind c k Xc Xk X _ _ h ihc ihk =>
      obtain ⟨ihcS, ihcA⟩ := ihc hSimple.1 hO.1 hQ.1
      obtain ⟨ihkS, ihkA⟩ := ihk hSimple.2 hO.2 hQ.2
      refine ⟨?_, ?_⟩
      · refine (totalGenCF_bind c k (fun ρ => B * k.cost + (X ρ - Xc ρ)) ihcS ihkS
          (fun ρ x hx => by have h2 := (h ρ).2 x hx; omega)).mono
          (fun ρ => by have h1 := (h ρ).1; dsimp only [Comp.cost]; simp only [Nat.mul_add, Nat.mul_one]; omega)
          le_rfl
      · refine (totalGenCF_bind c k (fun ρ => B * (match c.pureEval? ρ with
            | some x => costAtS k (.cons x ρ) | none => k.cost) + (X ρ - Xc ρ)) ihcA ihkA
          (fun ρ x hx => by
            have h2 := (h ρ).2 x hx
            rcases hp : c.pureEval? ρ with _ | x0
            · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ)); dsimp only; omega
            · have hxx := eq_of_mem_gsupp_of_pureEval? A hp hx; subst hxx; dsimp only; omega)).mono
          (fun ρ => by
            have h1 := (h ρ).1; dsimp only [costAtS]
            rcases c.pureEval? ρ with _ | x0 <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega)
          le_rfl
  | ite b c d Xc Xd X _ _ h ihc ihd =>
      obtain ⟨ihcS, ihcA⟩ := ihc hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihdS, ihdA⟩ := ihd hSimple.2 hO.2.2 hQ.2
      refine ⟨(totalGenCF_ite b c d (hExpr b hO.1) ihcS ihdS (by omega)).mono (fun ρ => by
          have h1 := h ρ
          have hcM := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
          have hdM := Nat.mul_le_mul_left B (le_max_right c.cost d.cost)
          dsimp only [Comp.cost]; split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl,
        (totalGenCF_ite b c d (hExpr b hO.1) ihcA ihdA (by omega)).mono (fun ρ => by
          have h1 := h ρ; dsimp only [costAtS]
          split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl⟩
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
      obtain ⟨ihnS, ihnA⟩ := ihn hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihsS, ihsA⟩ := ihs hSimple.2 hO.2.2 hQ.2
      refine ⟨(totalGenCF_caseOpt e n s (hExpr e hO.1) ihnS ihsS (by omega)).mono (fun ρ => by
          have h1 := h ρ
          have hnM := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
          have hsM := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
          dsimp only [Comp.cost]
          rcases he : e.eval ρ with _ | v <;> simp only [he, Option.elim] at h1 ⊢ <;>
            simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl,
        (totalGenCF_caseOpt e n s (hExpr e hO.1) ihnA ihsA (by omega)).mono (fun ρ => by
          have h1 := h ρ; dsimp only [costAtS]
          rcases he : e.eval ρ with _ | v <;> simp only [he, Option.elim] at h1 ⊢ <;>
            simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl⟩
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
      obtain ⟨ihlS, ihlA⟩ := ihl hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihrS, ihrA⟩ := ihr hSimple.2 hO.2.2 hQ.2
      refine ⟨(totalGenCF_caseSum e l r (hExpr e hO.1) ihlS ihrS (by omega)).mono (fun ρ => by
          have h1 := h ρ
          have hlM := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
          have hrM := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
          dsimp only [Comp.cost]
          rcases he : e.eval ρ with vl | vr <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
            simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl,
        (totalGenCF_caseSum e l r (hExpr e hO.1) ihlA ihrA (by omega)).mono (fun ρ => by
          have h1 := h ρ; dsimp only [costAtS]
          rcases he : e.eval ρ with vl | vr <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
            simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl⟩
  | query g e X h =>
      have hQ1 := (totalGenCF_query g e (hExpr e hO) (hQTot g hQ)).mono
        (F₂ := fun ρ => B * (Comp.query (I := I) g e).cost + X ρ) (fun ρ => by
        have h1 := h ρ
        simp only [asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC] at h1
        dsimp only [Comp.cost]; simp only [Nat.mul_add]; omega) le_rfl
      exact ⟨hQ1, hQ1⟩
  | sample _ _ _ _ | iter _ _ _ _ _ _ _ _ | findM _ _ _ _ _ _ _ _ | anyM _ _ _ _ _ _ _ _
  | mapM _ _ _ _ _ _ _ _ | consumeFirstM _ _ _ _ _ _ _ _ _ | foldM _ _ _ _ _ _ _ _ _ _ _ =>
      exact False.elim hSimple

private theorem phase3_sim_eq {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {r : ℕ} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    {c0 : RAMCfg r} (hload : _root_.MainSecurity.ramLoad w snap bs = some c0)
    {lP lB lS tP tB tS hw : ℕ} {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    {V : Type} (Fz : OracleComp (unifSpec + wireSpec I) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop)
    (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
    (hS : BlockSpec (spec := wireSpec I) w M p (lP + lB) lS PreS PostS tS
      (fun c => pure (some (gS c))))
    (ptr len : Fin r) (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hF : tP + tB + tS + 1 + hw ≤ fuel)
    (hnn : none ∉ support (simulateQ impl Fz))
    (hfit : ∀ z, some z ∈ support Fz →
      Fits w ((gS z.2).data.regs ptr + wordsFor w ((gS z.2).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → wordsFor w ((gS z.2).data.regs len) ≤ hw) :
    simulateQ impl (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
      Option.map (fun z : V × RAMCfg r => (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2))) <$>
        simulateQ impl Fz := by
  have hP' := blockSpec_supp hP
  have hB0 : BlockSpec (spec := wireSpec I) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by rw [Nat.zero_add]; exact blockSpec_supp hB
  have hPB' := blockSpec_supp (BlockSpec.seq hP' hB0 (by rintro c c' - rfl - ⟨-, hs⟩; simpa [eq_comm] using hs))
  have hS0 : BlockSpec (spec := wireSpec I) w M p (0 + (lP + lB)) lS PreS PostS tS
      (fun c => pure (some (gS c))) := by rw [Nat.zero_add]; exact hS
  have hPBS := BlockSpec.seq hPB' hS0 (by
    rintro c c' - rfl hc' ⟨-, hsupp⟩
    simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    obtain ⟨o, ho, he⟩ := hsupp
    rcases o with _ | z <;> [cases he; (cases he; exact hPreS z ho (by simpa using hc'))])
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz) (by
    rintro c ⟨-, rfl⟩; simp only [obind_pure_some]; exact obind_map_det Fz Prod.snd gS)
  have hsim : ∀ c', some c' ∈ support (simulateQ impl (Option.map (gS ∘ Prod.snd) <$> Fz)) →
      ∃ z, some z ∈ support (simulateQ impl Fz) ∧ gS z.2 = c' := fun c' hc' =>
    (mem_support_sim_map_some impl _ Fz c').mp hc'
  rw [ramRunPhase_sim_eq impl w M p fuel snap bs hload hBlk (c0 := c0) rfl ptr len hhalt
    ((none_mem_support_sim_map impl _ Fz).not.mpr hnn)
    (fun c' hc' => let ⟨z, hz, h⟩ := hsim c' hc'; h ▸ hfit z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz))
    (fun c' hc' => let ⟨z, hz, h⟩ := hsim c' hc'; h ▸ hwords z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz))
    (hw := hw) (by omega)]
  rw [simulateQ_map, simulateQ_map, Functor.map_map]; congr 1; funext o; cases o <;> rfl

/-- **`DesSerOKG` + `TotalGenOKCF` + `supportWhere` touched bound → `RAMPhaseHaltsAt` across `WireIso`**
(without `P ⇒ A`). -/
theorem desSerOKG_totalGenOKCF_halts_wireIso {S₀ : Sig} {O : Ops S₀} {ι₀ : Type}
    {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    {g : Gen} {lB req Q B Sp : ℕ} {F_time : Env Γ → ℕ}
    (hTot : TotalGenOKCF (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w enc Ans g lB req F_time cm Q)
    (hroom : req ≤ pc.room) (tB fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : F_time ρ ≤ tB) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (hBSp : B ≤ Sp)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc Ans cm ρ)
    (hDS : DesSerOKG I w RAMMacros.none enc Ans pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    (Post : List Bool → RAMSnapshot numRegs → Prop)
    (hPost : ∀ out snap' v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, snap') (m v) →
      Post out snap') :
    RAMPhaseHaltsAt W w RAMMacros.none (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      fuel Q Sp ansW (fun out snap' => (∀ a ∈ snap'.touched, a < B) ∧ Post out snap') snap bs := by
  let P := ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)
  let p := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  obtain ⟨hl, time, htb, ok⟩ := hTot
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have hblk : BlockAt p pc.pre.length (g pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  have ht : time ρ ≤ tB := (htb ρ).trans hFB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hDS
  obtain ⟨Fz, ⟨_, hJ⟩, hnn0, hRQ0⟩ := ok p pc.offs pc.dst pc.room pc.pre.length hroom hblk ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = pc.pre.length := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hpreT : FramePre w enc ρ pc.offs hb pc.dst pc.room (time ρ) (gP c0) :=
    FramePre.mono_head hpre ht
  have hB1 : BlockSpec (spec := wireSpec I) w RAMMacros.none p pc.pre.length lB
      (fun c => c = gP c0) (fun _ _ => True) (time ρ) (fun _ => Option.map Prod.snd <$> Fz (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpreT, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (Fz (gP c0)) → z.2.pc = pc.pre.length + lB ∧
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpreT, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hsufz := fun z (hz : some z ∈ support (Fz (gP c0))) =>
    hsuf (time ρ) ht z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hhalt : p[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0 by omega]
  have hPhaseEq := phase3_sim_eq (implWhere P) w RAMMacros.none p fuel snap bs hload hP
    (Fz (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS pc.ptr pc.len hhalt (by omega)
    (hnn0 (gP c0)) (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs)) Q := by
    rw [hPhaseEq, rightQueriesWithin_map_iff]; exact hRQ0 (gP c0)
  refine ramPhaseHaltsAt_wireIso e (ansW := ansW) (by
    intro o ho
    rw [supportAnsAt_eq_supportWhere] at ho
    have ho_sim : o ∈ support (simulateQ (implWhere P)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs)) := by
      rwa [← supportWhere_eq_support_simulateQ]
    obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts (implWhere P) w RAMMacros.none p fuel snap bs
      hload hP (Fz (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS pc.ptr pc.len hhalt
      (by omega) (hnn0 (gP c0)) (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
      o ho_sim
    have hzr := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz
    have hq_le := ramRunPhase_where_queries_le P w RAMMacros.none p fuel snap bs Q hRQ_phase ho
    have hlt := hTch ho
    exact ⟨_, _, rfl, by omega, hq_le, touched_card_le_of_lt hlt hBSp,
      hlt, hPost _ _ z.1 (hexit z hzr).2.2 (hsufz z hzr).2.2.2⟩)

end SimpleCompPhaseHalts

/-! ## §3. Generic `compInitPC` & `compFinishPC` `NatInvAt` Wrappers -/

section InitAndFinishAt

/-- **`compInitPC` `DesSerOK` at explicit `(hp_init, Hm)`**. -/
theorem compInitPC_desSerOK_at {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros)
    (FB HB dst room hp_init Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cIn cAIn : WireCodec Unit) (hcIn : cIn = nativeWire ()) (hcAIn : cAIn = nativeWire ())
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    (htD : w + 25 ≤ tD) (htS : 10 ≤ tS) :
    DesSerOK I w M (aEnc ℓ Pt) (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst)
      (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body) lB tB
      (RAMSnapshot.empty numRegs) (cIn.encode ()) (.prod .unit σ) (.cons () .nil : Env [.unit]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × σ.denote) =>
        cAIn.decodeOut p.1 = z.1 ∧ NatInvAt w (aEnc ℓ Pt) HB hp_init Hm σ p.2 z.2) := by
  subst hcIn; subst hcAIn
  have hHB0 : 0 < HB := hL.2.1
  have hbs0 : (nativeWire ()).encode () = [] := rfl
  have hin : InOK w HB ((nativeWire ()).encode ()) := by
    refine ⟨fits_mono hW.2 (by rw [hbs0]; exact Nat.zero_le _), ?_⟩
    change (packBits w ([] : List Bool)).length + 1 ≤ HB
    rw [packBits_length hw]
    have h0 : wordsFor w 0 = 0 := by
      simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
    simp only [List.length_nil, h0]; omega
  exact natDesSerOK_init_at hw M (aEnc ℓ Pt) FB HB dst room hp_init Hm xMax lB tB tD tS
    (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (unitSerA (ℓ := ℓ) (Pt := Pt) w []) body hlB
    (nativeWire ()).decodeOut hW hL hΔ hHm _ hin (unitLayA_layEnc ()).symm (unitLayA_layOK ())
    trivial (by rw [hbs0]; simp [unitLayA, ndesSlopeTD, laySlope, layConst]; omega)
    (fun _ => by rw [unitSerA_time]; omega) (fun _ => rfl)

/-- **`compFinishPC` `DesSerOKG` at explicit `(hp_cur, Hm)`**. -/
theorem compFinishPC_desSerOKG_at {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool)
    (cAOut cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b : Bool} {snap : RAMSnapshot numRegs}
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB (cAOut.encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cAOut.encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => cOut.decodeOut p.1 = o) := by
  subst hcAOut; subst hcOut
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  exact natDesSerOKG_fin_at hw M (aEnc ℓ Pt) A FB HB dst room hp_cur Hm xMax lB tB tD tS
    (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w []) body hlB cm
    (nativeWire false).decodeOut (fun _ => True) (fun _ _ => trivial) hW hL hΔ
    (fun o _ => by rw [boolSerA_time]; omega)
    (fun o _ => by rw [boolSerA_bits]; exact nativeWire_decodeOut_encode lawfulBitCodec_bool _ o)
    hinv hin (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega)

/-- **`compInitPC` phase touched bound at explicit `(hp_init, Hm)`**. -/
theorem compInitPC_touched_where_at {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room hp_init Hm xMax lB tB tD tS : ℕ) (hB : Hm + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [.unit] (.prod .unit σ))
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    (htD : w + 25 ≤ tD) (htS : 10 ≤ tS) (bs : List Bool) (hbs : bs = [])
    {time : Env [.unit] → ℕ} (htime : time (.cons () .nil) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons () .nil))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body)
      (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst).pre.length lB cm [1] dst room time)
    (fuel : ℕ) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body)
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end
  have hHB0 : 0 < HB := hL.2.1
  have hin : InOK w HB [] := by
    refine ⟨fits_mono hW.2 (Nat.zero_le _), ?_⟩
    rw [packBits_length hw]
    have h0 : wordsFor w 0 = 0 := by
      simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
    simp [h0]; omega
  exact natInitPC_touched_where_at P hw M (aEnc ℓ Pt) Ans FB HB dst room hp_init Hm xMax lB tB tD
    tS hB (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (unitSerA (ℓ := ℓ) (Pt := Pt) w [])
    (unitSerA_t w []) body hlB cm (x := ()) (fun _ => True) (fun _ _ => trivial) hW hL hΔ hHm
    (fun _ _ => by rw [unitSerA_time]; omega) [] hin (unitLayA_layEnc ()).symm
    (unitLayA_layOK ()) trivial (by simp [unitLayA, ndesSlopeTD, laySlope, layConst]; omega)
    htime hfits hok fuel

/-- **`compFinishPC` phase touched bound at explicit `(hp_cur, Hm)`**. -/
theorem compFinishPC_touched_where_at {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : ℕ) (hB : Hm + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool) {s : σ.denote} {b : Bool}
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (bs : List Bool) (hbs : bs = (nativeWire false).encode b) (hin : InOK w HB bs)
    {time : Env [σ, .bool] → ℕ} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body)
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : ℕ) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  exact natFinishPC_touched_where_at P hw M (aEnc ℓ Pt) Ans FB HB dst room hp_cur Hm xMax lB tB tD
    tS hB (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w [])
    (boolSerA_t w []) body hlB cm (s := s) (b := b) (fun _ => True) (fun _ _ => trivial) hW hL hΔ
    (fun o _ => by rw [boolSerA_time]; omega) snap hsnap_tch hinv _ hin
    (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega)
    htime hfits hok fuel

end InitAndFinishAt

end Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
