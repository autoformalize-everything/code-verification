/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V5.MidProg.Tactics
public import ProofLib.Arm64.V4.Arm64V4Arch
public import ProofLib.Arm64.V4.Arm64Raw
public import ProofLib.Arm64.V4.Arm64RawSimd

/-!
# `progArch`-Polymorphic AArch64 `Op.isaRaw` & NEON SIMD Steppers (`Arm64RawStep`)

- **Layer / Role**: AArch64 V5 proof infrastructure (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Exports**:
  - `HasArm64Raw A`: typeclass satisfied by `arm64V4Arch`, `arm64V4ArchNoTpidr`, `midArch A _`,
    and `progArch A _ _ _ _ _`, enabling one uniform set of `Op.isaRaw` steppers across standalone
    `wpOps` and multi-function `MidProg` (`progArch`) goals with concrete `AtomSep.Entails` (`⊢`).
  - Named `@[prog_isa_raw <id>]` deterministic steppers for scalar FP, `FMOV`, `SMULH`/`UMULH`,
    and 8B/16B NEON SIMD ops (`dupGpr8b`, `dupGpr16b`, `scalarToV128`, `v128ToScalar`, `cmeq8b`,
    `cmeq16b`, `umaxv8b`, `umaxv16b`, `and8b`, `and16b`, `orr8b`, `orr16b`, `eor8b`, `eor16b`,
    `cmltZero8b`, `cmgeZero{8b,16b,4s,2d}` / `cmgeZero`, `cmge{8b,16b,4h,8h,2s,4s,2d}` / `cmge`,
    `fmovWFromS`, `fmovXFromD`, `fmovXFromVD1`, `fmovSFromW`,
    `fmovDFromX`, `fmovVD1FromX`, `fmovSFromS`, `fmovDFromD`, `fmovZero`, `fdivF64`, `fsqrtF64`,
    `fmulF32`, `fmulF64`, `faddF64`, `fsubF64`, `fnegF32`, `fnegF64`, `fmovF32`, `fmovF64`,
    `ucvtf*`, `scvtf*`, `fcvta` / `fcvtas` / `fcvtau` (`0x188..0x18f`), `smulh`, `umulh`,
    plus parameterized `acrossLanes` / `addv`, `umov`,
    `dupGpr`, `immShift` / `shrn`, `modImmRmw` / `movi`, scalar `rbit`/`clz`, and `DMB`/barrier
    no-op notes (`execInstPure_dmb_barrier`, `execInstPure_dmb`).
  - Universal `@[prog_isa_raw]` fallback `wpOps_isaRaw_arm64_simd_eval` covering every
    deterministic `RawId ≥ 0x100` (`≠ 0x118`) evaluated by `arm64RawSimdEval`, automatically wired
    into `prog_isa_raw`, `prog_steps`, and `prog_steps_block`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V5

public section

open _root_.Arm64 AtomSep ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5

/-! ## 1. `HasArm64Raw` Polymorphism Over `arm64V4Arch`, `midArch`, & `progArch` -/

/-- Any `V4Arch SepProp` sharing `arm64V4Arch`'s logic, `arm64RawTable`, and `arm64RawRel`
    (automatically satisfied by `arm64V4Arch`, `arm64V4ArchNoTpidr`, `midArch`, and `progArch`). -/
class HasArm64Raw (A : V4Arch SepProp) : Prop where
  logic_eq : A.logic = arm64V4Arch.logic
  rawTable_eq : ∀ r : RawId, A.rawTable r = arm64RawTable r
  rawRel_imp : ∀ (cfg : A.CallCfg) (r : RawId) (ins outs : List Val),
    A.rawRel cfg r ins outs → ∃ c : Arm64CallCfg, arm64RawRel c r ins outs

instance : HasArm64Raw arm64V4Arch where
  logic_eq := rfl
  rawTable_eq _ := by simp [arm64V4Arch_rawTable]
  rawRel_imp cfg _ _ _ h := ⟨cfg, by rwa [arm64V4Arch_rawRel] at h⟩

instance : HasArm64Raw arm64V4ArchNoTpidr where
  logic_eq := rfl
  rawTable_eq _ := by simp [arm64V4ArchNoTpidr_rawTable]
  rawRel_imp cfg _ _ _ h := ⟨cfg, by rwa [arm64V4ArchNoTpidr_rawRel] at h⟩

instance instHasArm64RawMidArch {A : V4Arch SepProp} [h : HasArm64Raw A]
    (callRec : CallHandler SepProp) : HasArm64Raw (midArch A callRec) where
  logic_eq := h.logic_eq
  rawTable_eq := h.rawTable_eq
  rawRel_imp := h.rawRel_imp

instance instHasArm64RawProgArch {A : V4Arch SepProp} [h : HasArm64Raw A]
    (lm : LeakModel) (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    HasArm64Raw (progArch A lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

-- Concrete `arm64V4Arch` / `arm64V4ArchNoTpidr` instances so typeclass synthesis matches
-- `Arm64EnvCtx` / `Arm64CallCfg` / `RegWidth` at `.reducible` transparency without unfolding `arm64V4Arch`.
instance instHasArm64RawProgArchArm64 (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    HasArm64Raw (progArch arm64V4Arch lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64Mix (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) :
    HasArm64Raw (progArch arm64V4Arch lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64Proj (lm : LeakModel) (P : MidProg)
    (ext : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) :
    HasArm64Raw (progArch arm64V4Arch lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64NoTpidr (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    HasArm64Raw (progArch arm64V4ArchNoTpidr lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64NoTpidrMix (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4ArchNoTpidr.DivW) → Prop) :
    HasArm64Raw (progArch arm64V4ArchNoTpidr lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64NoTpidrProj (lm : LeakModel) (P : MidProg)
    (ext : arm64V4ArchNoTpidr.EnvCtx) (cfg : arm64V4ArchNoTpidr.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4ArchNoTpidr.DivW) → Prop) :
    HasArm64Raw (progArch arm64V4ArchNoTpidr lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

/-! ## 2. Core Deterministic Arm64 `Op.isaRaw` Step Combinators -/

section CoreSteppers

variable {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
  {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

private theorem wpOps_isaRaw_arm64_det
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins outs : List Val}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ c outs', arm64RawRel c id ins outs' → outs' = outs)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k := by
  have hL : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k) :=
    wpOps_isaRaw_det_erased (A := A)
      (hTab := by rw [hRaw.rawTable_eq]; exact hTab)
      (hIns := hIns)
      (hDet := fun outs' hRel =>
        let ⟨c, hc⟩ := hRaw.rawRel_imp cfg id ins outs' hRel
        hDet c outs' hc)
      (hCont := by rw [hRaw.logic_eq]; exact hCont)
  rw [hRaw.logic_eq] at hL
  exact hL

private theorem wpOps_isaRaw_arm64_det1
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins : List Val} {out : Val}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ c outs', arm64RawRel c id ins outs' → outs' = [out])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (out :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det hTab hIns hDet hCont

/-- Universal deterministic stepper for ANY AArch64 SIMD / scalar-FP `Op.isaRaw` (`r ≥ 0x100`,
    `r ≠ 0x118`) evaluated by `arm64RawSimdEval`. Registered as the `@[prog_isa_raw]` fallback so
    `prog_isa_raw` / `prog_steps` handle all remaining deterministic `SimdRawKey` ops cleanly. -/
@[prog_isa_raw]
theorem wpOps_isaRaw_arm64_simd_eval
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins outs : List Val}
    (hGe : 0x100 ≤ id) (hNe : id ≠ 0x118)
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hEv : arm64RawSimdEval id ins = some outs)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det hTab hIns
    (fun c _ hRel => arm64RawRel_simd_eq_of_eval c hGe hRel hEv)
    (by have _ := hNe; exact hCont)

/-! ## 3. Scalar Conversion & `FMOV` GPR ↔ SIMD Steppers (`0x100..0x117`, `0x127`) -/

@[prog_isa_raw 0x100]
theorem wpOps_isaRaw_scalarToV128_w8 {x : BitVec 8}
    (hIns : envGetList env argVars = [.int .w8 x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x100 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scalarToV128 c .w8 [.int .w8 x] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x101]
theorem wpOps_isaRaw_scalarToV128_w16 {x : BitVec 16}
    (hIns : envGetList env argVars = [.int .w16 x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x101 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scalarToV128 c .w16 [.int .w16 x] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x102]
theorem wpOps_isaRaw_scalarToV128_w32 {x : BitVec 32}
    (hIns : envGetList env argVars = [.int .w32 x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x102 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scalarToV128 c .w32 [.int .w32 x] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x103]
theorem wpOps_isaRaw_scalarToV128_w64 {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x103 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scalarToV128 c .w64 [.int .w64 x] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

theorem wpOps_isaRaw_scalarToV128 (w : W) {x : BitVec w.bits}
    (hIns : envGetList env argVars = [.int w x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.scalarToV128 w).toRawId argVars :: rest) env k := by
  cases w with
  | w8  => exact wpOps_isaRaw_scalarToV128_w8 hIns hCont
  | w16 => exact wpOps_isaRaw_scalarToV128_w16 hIns hCont
  | w32 => exact wpOps_isaRaw_scalarToV128_w32 hIns hCont
  | w64 => exact wpOps_isaRaw_scalarToV128_w64 hIns hCont

@[prog_isa_raw 0x104]
theorem wpOps_isaRaw_v128ToScalar_w8 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w8 (vn.truncate 8) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x104 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_v128ToScalar c .w8 [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x105]
theorem wpOps_isaRaw_v128ToScalar_w16 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w16 (vn.truncate 16) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x105 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_v128ToScalar c .w16 [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x106]
theorem wpOps_isaRaw_v128ToScalar_w32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w32 (vn.truncate 32) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x106 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_v128ToScalar c .w32 [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x107]
theorem wpOps_isaRaw_v128ToScalar_w64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w64 (vn.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x107 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_v128ToScalar c .w64 [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x110]
theorem wpOps_isaRaw_fmovWFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((vn.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x110 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovWFromS c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x111]
theorem wpOps_isaRaw_fmovXFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w64 (vn.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x111 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovXFromD c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x112]
theorem wpOps_isaRaw_fmovXFromVD1 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (vn.extractLsb' 64 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x112 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovXFromVD1 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x113]
theorem wpOps_isaRaw_fmovSFromW {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((xn.truncate 32).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x113 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovSFromW c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x114]
theorem wpOps_isaRaw_fmovDFromX {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (xn.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x114 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovDFromX c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x115]
theorem wpOps_isaRaw_fmovVD1FromX {vd : BitVec 128} {xn : BitVec 64}
    (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (xn ++ vd.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x115 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovVD1FromX c [.v128 vd, .int .w64 xn] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x116]
theorem wpOps_isaRaw_fmovSFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((vn.truncate 32).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x116 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovS32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x117]
theorem wpOps_isaRaw_fmovDFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((vn.truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x117 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovD64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x127]
theorem wpOps_isaRaw_fmovZero
    (hIns : envGetList env argVars = [])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 0#128 :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x127 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns
    (fun c _ hRel => arm64RawRel_simd_eq_of_eval c (by decide) hRel rfl) hCont

/-! ## 4. NEON 8B / 16B Vector Steppers (`dupGpr`, `cmeq`, `umaxv`, `addv`, `and`, `orr`, `eor`, `umov`, `shrn`, `movi`) -/

@[prog_isa_raw 0x1011]
theorem wpOps_isaRaw_dupGpr8b {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 0#128 (fun _ => xn.zeroExtend 128 &&& 0xff#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1011 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_dupGpr8b c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x1411]
theorem wpOps_isaRaw_dupGpr16b {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 8 0#128 (fun _ => xn.zeroExtend 128 &&& 0xff#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1411 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.int .w64 xn] outs').mp h
    change arm64RawSimdRel (SimdRawKey.insDup true false 0b00001#5 0b0001#4).toRawId [.int .w64 xn] outs' at h0
    rw [arm64RawSimdRel_insDup_dupGpr_iff (by decide)] at h0
    simpa [simdInsDupEsize] using h0) hCont

@[prog_isa_raw 0x291]
theorem wpOps_isaRaw_cmeq8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x291 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_cmeq8b c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x391]
theorem wpOps_isaRaw_cmeq16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x391 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b10001#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; simpa [beq_iff_eq] using hOut) hCont

@[prog_isa_raw 0x68a]
theorem wpOps_isaRaw_umaxv8b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((List.range 8).foldl (fun cur i =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then lane else cur) 0#128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x68a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_umaxv8b c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x78a]
theorem wpOps_isaRaw_umaxv16b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((List.range 16).foldl (fun cur i =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then lane else cur) 0#128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x78a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn] outs').mp h
    change arm64RawSimdRel (SimdRawKey.acrossLanes true true 0#2 0b01010#5).toRawId [.v128 vn] outs' at h0
    rw [arm64RawSimdRel_acrossLanes_iff (by decide) vn outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    have hForIn : ∀ (f : Nat → BitVec 128) (xs : List Nat) (init : BitVec 128),
        Id.run (forIn xs init fun i s =>
          if BitVec.ult s (f i) then pure (ForInStep.yield (f i)) else pure (ForInStep.yield s)) =
        xs.foldl (fun cur i => if BitVec.ult cur (f i) then f i else cur) init := by
      intro f xs; induction xs with
      | nil => intro init; rfl
      | cons x xs ih => intro init; cases hC : BitVec.ult init (f x) <;> simp [hC, ih]
    have hMask : (1#128 <<< 8) - 1#128 = 0xff#128 := by decide
    have hCond : (true && 10#5 == 10#5 && !(0#2 == 2#2 && !true) && 0#2 != 3#2) = true := by decide
    simp only [evalSimdAcrossLanesVal, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.shiftLeft_zero, Nat.reduceDiv, Nat.reducePow, hCond, ↓reduceIte,
      hMask, Option.some.injEq, bind_pure] at hv
    have h1 :
        Id.run (do
          let __s ← forIn (m := Id) [:16] 0#128 fun i __s =>
            if __s.ult (vn >>> (i * 8) &&& 255#128) = true then
              Pure.pure (ForInStep.yield (vn >>> (i * 8) &&& 255#128))
            else Pure.pure (ForInStep.yield __s)
          Pure.pure __s) =
        Id.run (forIn (m := Id) (List.range' 0 16) 0#128 fun i s =>
          if BitVec.ult s ((vn >>> (i * 8)) &&& 0xff#128) then
            pure (ForInStep.yield ((vn >>> (i * 8)) &&& 0xff#128))
          else pure (ForInStep.yield s)) := by simp [Id.run]
    have hR : List.range' 0 16 = List.range 16 := rfl
    rw [h1, hR, hForIn (fun i => (vn >>> (i * 8)) &&& 0xff#128) (List.range 16) 0#128] at hv
    subst hv; exact hOut) hCont

@[prog_isa_raw 0x203]
theorem wpOps_isaRaw_and8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (((vn &&& vm).truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x203 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame false false 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; rw [hOut]; congr 2
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getElem_and, BitVec.getElem_setWidth]
    by_cases h64 : i < 64 <;> simp [h64]) hCont

@[prog_isa_raw 0x303]
theorem wpOps_isaRaw_and16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vn &&& vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x303 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; exact hOut) hCont

@[prog_isa_raw 0x243]
theorem wpOps_isaRaw_orr8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (((vn ||| vm).truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x243 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_orr8b c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x343]
theorem wpOps_isaRaw_orr16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vn ||| vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x343 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 2#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; exact hOut) hCont

@[prog_isa_raw 0x283]
theorem wpOps_isaRaw_eor8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (((vn ^^^ vm).truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x283 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame false true 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; rw [hOut]; congr 2
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getElem_xor, BitVec.getElem_setWidth]
    by_cases h64 : i < 64 <;> simp [h64]) hCont

@[prog_isa_raw 0x383]
theorem wpOps_isaRaw_eor16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vn ^^^ vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x383 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; exact hOut) hCont

@[prog_isa_raw 0x40a]
theorem wpOps_isaRaw_cmltZero8b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x40a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_cmltZero8b c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

/-- Stepper for `CMGE Vd.8B, Vn.8B, #0` (`0x488`, `simdTwoRegMisc`, `opc = 0b01000`). -/
@[prog_isa_raw 0x488]
theorem wpOps_isaRaw_cmgeZero8b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x488 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_cmgeZero8b c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

/-- Parameterized stepper for `CMGE Vd.<T>, Vn.<T>, #0` (`simdTwoRegMisc`, `u = true`,
    `opc = 0b01000`) across all valid arrangements (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
theorem wpOps_isaRaw_cmgeZero (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (let esize := 8 <<< size.toNat
        let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
        mapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) then laneMask else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.twoRegMisc q true size 0b01000#5).toRawId argVars :: rest) env k := by
  have hv : simdTwoRegMiscValid q true size 0b01000#5 = true := by
    simp [simdTwoRegMiscValid]; simpa using hValid
  have hTab : arm64RawTable (SimdRawKey.twoRegMisc q true size 0b01000#5).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, simdTwoRegMiscTiming]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_cmgeZero c q size hValid [.v128 vn] outs').mp h with ⟨v, hv', hOut⟩
  cases hv'; exact hOut

/-- Stepper for `CMGE Vd.16B, Vn.16B, #0` (`0x588`, `simdTwoRegMisc`, `opc = 0b01000`). -/
@[prog_isa_raw 0x588]
theorem wpOps_isaRaw_cmgeZero16b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x588 argVars :: rest) env k :=
  wpOps_isaRaw_cmgeZero true 0#2 (by decide) hIns hCont

/-- Stepper for `CMGE Vd.4S, Vn.4S, #0` (`0x5c8`, `simdTwoRegMisc`, `opc = 0b01000`). -/
@[prog_isa_raw 0x5c8]
theorem wpOps_isaRaw_cmgeZero4s {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 32 vn (fun a => if !a.getLsbD 31 then 0xffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5c8 argVars :: rest) env k :=
  wpOps_isaRaw_cmgeZero true 2#2 (by decide) hIns hCont

/-- Stepper for `CMGE Vd.2D, Vn.2D, #0` (`0x5e8`, `simdTwoRegMisc`, `opc = 0b01000`). -/
@[prog_isa_raw 0x5e8]
theorem wpOps_isaRaw_cmgeZero2d {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 64 vn (fun a =>
        if !a.getLsbD 63 then 0xffffffffffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5e8 argVars :: rest) env k :=
  wpOps_isaRaw_cmgeZero true 3#2 (by decide) hIns hCont

/-- Parameterized stepper for 3-register signed `CMGE Vd.<T>, Vn.<T>, Vm.<T>`
    (`simdThreeSame`, `u = false`, `opc = 0b00111`) across all valid arrangements
    (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
theorem wpOps_isaRaw_cmge (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (let esize := 8 <<< size.toNat
        let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
        let signBit : BitVec 128 := 1#128 <<< (esize - 1)
        zipSimdLanes q esize vn vm (fun a b =>
          if BitVec.ule (b ^^^ signBit) (a ^^^ signBit) then laneMask else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.threeSame q false size 0b00111#5).toRawId argVars :: rest) env k := by
  have hv : simdThreeSameValid q false size 0b00111#5 = true := by
    simp [simdThreeSameValid]; simpa using hValid
  have hTab : arm64RawTable (SimdRawKey.threeSame q false size 0b00111#5).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv, simdThreeSameTiming]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_cmge c q size hValid [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv', hOut⟩
  cases hv'; exact hOut

/-- Stepper for 3-register signed `CMGE Vd.8B, Vn.8B, Vm.8B` (`0x207`). -/
@[prog_isa_raw 0x207]
theorem wpOps_isaRaw_cmge8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 8 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x207 argVars :: rest) env k :=
  wpOps_isaRaw_cmge false 0#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.16B, Vn.16B, Vm.16B` (`0x307`). -/
@[prog_isa_raw 0x307]
theorem wpOps_isaRaw_cmge16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x307 argVars :: rest) env k :=
  wpOps_isaRaw_cmge true 0#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.4H, Vn.4H, Vm.4H` (`0x227`). -/
@[prog_isa_raw 0x227]
theorem wpOps_isaRaw_cmge4h {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 16 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x8000#128) (a ^^^ 0x8000#128) then 0xffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x227 argVars :: rest) env k :=
  wpOps_isaRaw_cmge false 1#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.8H, Vn.8H, Vm.8H` (`0x327`). -/
@[prog_isa_raw 0x327]
theorem wpOps_isaRaw_cmge8h {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 16 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x8000#128) (a ^^^ 0x8000#128) then 0xffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x327 argVars :: rest) env k :=
  wpOps_isaRaw_cmge true 1#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.2S, Vn.2S, Vm.2S` (`0x247`). -/
@[prog_isa_raw 0x247]
theorem wpOps_isaRaw_cmge2s {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 32 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x80000000#128) (a ^^^ 0x80000000#128)
        then 0xffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x247 argVars :: rest) env k :=
  wpOps_isaRaw_cmge false 2#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.4S, Vn.4S, Vm.4S` (`0x347`). -/
@[prog_isa_raw 0x347]
theorem wpOps_isaRaw_cmge4s {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 32 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x80000000#128) (a ^^^ 0x80000000#128)
        then 0xffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x347 argVars :: rest) env k :=
  wpOps_isaRaw_cmge true 2#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.2D, Vn.2D, Vm.2D` (`0x367`). -/
@[prog_isa_raw 0x367]
theorem wpOps_isaRaw_cmge2d {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 64 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x8000000000000000#128) (a ^^^ 0x8000000000000000#128)
        then 0xffffffffffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x367 argVars :: rest) env k :=
  wpOps_isaRaw_cmge true 3#2 (by decide) hIns hCont

/-- Parameterized `ADDV` / across-lanes stepper (`addv8b` = `0x61b`, `addv16b` = `0x71b`, etc.). -/
theorem wpOps_isaRaw_acrossLanes (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    {vn res : BitVec 128}
    (hValid : simdAcrossLanesValid q u size opcode = true)
    (hIns : envGetList env argVars = [.v128 vn])
    (hEval : evalSimdAcrossLanesVal q u size opcode vn = some res)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.acrossLanes q u size opcode).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.acrossLanes q u size opcode).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hValid]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_acrossLanes c q u size opcode [.v128 vn] outs').mp h with ⟨_, v, r, hv, hr, hOut⟩
  cases hv; rw [hEval] at hr; cases hr; exact hOut

/-- Parameterized `UMOV Rd, Vn.<T>[idx]` stepper for any valid `(q, op, imm5, imm4)`. -/
theorem wpOps_isaRaw_umov (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) {vn : BitVec 128}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .umov)
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (let elem := (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64
        if q then elem else (elem.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.insDup q op imm5 imm4).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.insDup q op imm5 imm4).toRawId =
      some (.pureDet, .ditSafe, [.int .w64]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hKind]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.v128 vn] outs').mp h
  exact (arm64RawSimdRel_insDup_umov_iff hKind vn outs').mp h0

/-- Parameterized `DUP Vd.<T>, Rn` stepper for any valid `(q, op, imm5, imm4)`. -/
theorem wpOps_isaRaw_dupGpr (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) {xn : BitVec 64}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .dupGpr)
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128
        (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< simdInsDupEsize imm5) - 1#128))) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.insDup q op imm5 imm4).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.insDup q op imm5 imm4).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hKind]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.int .w64 xn] outs').mp h
  exact (arm64RawSimdRel_insDup_dupGpr_iff hKind xn outs').mp h0

/-- Parameterized NEON immediate-shift (`SHRN`, `SHL`, `USHR`, `SSHLL`, ...) stepper (non-RMW). -/
theorem wpOps_isaRaw_immShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    {vn res : BitVec 128}
    (hValid : simdImmShiftValid q op immh opc = true)
    (hNoRd : simdImmShiftReadsRd q op opc = false)
    (hIns : envGetList env argVars = [.v128 vn])
    (hEval : evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.immShift q op immh immb opc).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.immShift q op immh immb opc).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hValid]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.v128 vn] outs').mp h
  rcases (arm64RawSimdRel_immShift_iff hValid hNoRd vn outs').mp h0 with ⟨v, hv, hOut⟩
  rw [hEval] at hv; cases hv; exact hOut

/-- Parameterized NEON modified-immediate RMW (`ORR`/`BIC` vector immediate / `movi` RMW) stepper. -/
theorem wpOps_isaRaw_modImmRmw (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8)
    {vd : BitVec 128}
    (hValid : simdModImmRmwValid cmode = true)
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (evalSimdModImmRmwVal q op cmode imm8 vd) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.modImmRmw q op cmode imm8).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.modImmRmw q op cmode imm8).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hValid]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_modImmRmw c q op cmode imm8 [.v128 vd] outs').mp h with ⟨_, v, hv, hOut⟩
  cases hv; exact hOut

/-! ## 5. Scalar FP (`f32`/`f64`) & High-Multiply (`SMULH`/`UMULH`) Steppers -/

@[prog_isa_raw 7]
theorem wpOps_isaRaw_fdivF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0001#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 7 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fdivF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 8]
theorem wpOps_isaRaw_fsqrtF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000011#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 8 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fsqrtF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 9]
theorem wpOps_isaRaw_smulh {vn vm : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 vn, .int .w64 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.signExtend 128 * vm.signExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 9 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_smulh c [.int .w64 vn, .int .w64 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 10]
theorem wpOps_isaRaw_umulh {vn vm : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 vn, .int .w64 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 10 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_umulh c [.int .w64 vn, .int .w64 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x119]
theorem wpOps_isaRaw_fnegF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000010#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x119 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fnegF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11a]
theorem wpOps_isaRaw_fmovF32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((vn.truncate 32).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovF32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11b]
theorem wpOps_isaRaw_fmovF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((vn.truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11b argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x120]
theorem wpOps_isaRaw_fmulF32 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op32 0b0000#4 (vn.truncate 32) (vm.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x120 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmulF32 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x121]
theorem wpOps_isaRaw_fmulF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0000#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x121 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmulF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x122]
theorem wpOps_isaRaw_fnegF32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000010#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x122 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fnegF32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x123]
theorem wpOps_isaRaw_faddF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0010#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x123 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_faddF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x124]
theorem wpOps_isaRaw_fsubF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0011#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x124 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fsubF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11c]
theorem wpOps_isaRaw_ucvtfF32U32 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_32 true (xn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11c argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_ucvtfF32U32 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11d]
theorem wpOps_isaRaw_ucvtfF32U64 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_64 true xn).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11d argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_ucvtfF32U64 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11e]
theorem wpOps_isaRaw_ucvtfF64U32 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_32 true (xn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11e argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_ucvtfF64U32 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11f]
theorem wpOps_isaRaw_ucvtfF64U64 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_64 true xn).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11f argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_ucvtfF64U64 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x125]
theorem wpOps_isaRaw_scvtfF64S32 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_32 false (xn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x125 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scvtfF64S32 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x126]
theorem wpOps_isaRaw_scvtfF64S64 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_64 false xn).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x126 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scvtfF64S64 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x128]
theorem wpOps_isaRaw_fmovVD1Zero {vd : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (0#64 ++ vd.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x128 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovVD1Zero c [.v128 vd] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x129]
theorem wpOps_isaRaw_fabsF32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000001#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x129 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fabsF32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12a]
theorem wpOps_isaRaw_fabsF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000001#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fabsF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12b]
theorem wpOps_isaRaw_fsqrtF32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000011#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12b argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fsqrtF32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12c]
theorem wpOps_isaRaw_fcvt32To64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFpCvt32To64 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12c argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fcvt32To64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12d]
theorem wpOps_isaRaw_fcvt64To32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFpCvt64To32 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12d argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fcvt64To32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12e]
theorem wpOps_isaRaw_scvtfF32S32 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_32 false (xn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12e argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scvtfF32S32 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12f]
theorem wpOps_isaRaw_scvtfF32S64 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_64 false xn).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12f argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scvtfF32S64 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x1ac]
theorem wpOps_isaRaw_fabdF32 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((fpAbs32 (fpSub32 (vn.truncate 32) (vm.truncate 32))).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1ac argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fabdF32 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x1ad]
theorem wpOps_isaRaw_fabdF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((fpAbs64 (fpSub64 (vn.truncate 64) (vm.truncate 64))).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1ad argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fabdF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

/-- Parameterized stepper for `FCVTAS` (`unsigned = false`, `fcvtas`) and `FCVTAU`
    (`unsigned = true`, `fcvtau`) — floating-point to integer conversion with round-to-nearest
    ties away from zero (`.RNA`, raw IDs `0x188..0x18f` across `f32`/`f64` and `W`/`X`). -/
theorem wpOps_isaRaw_fcvta (isF64 sf unsigned : Bool) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64
        (if isF64 then
           if sf then evalFpToIntRound64_64 unsigned .RNA 0 (vn.truncate 64)
           else (evalFpToIntRound32_64 unsigned .RNA 0 (vn.truncate 64)).zeroExtend 64
         else
           if sf then evalFpToIntRound64_32 unsigned .RNA 0 (vn.truncate 32)
           else (evalFpToIntRound32_32 unsigned .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.fcvta isF64 sf unsigned).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.fcvta isF64 sf unsigned).toRawId =
      some (.pureDet, .varTime, [.int .w64]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_fcvta c isF64 sf unsigned [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
  cases hv; exact hOut

/-- Parameterized stepper for signed `FCVTAS Rd, {Sn,Dn}` (`fcvtas`, `.RNA`, `0x188`/`0x18a`/`0x18c`/`0x18e`). -/
theorem wpOps_isaRaw_fcvtas (isF64 sf : Bool) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64
        (if isF64 then
           if sf then evalFpToIntRound64_64 false .RNA 0 (vn.truncate 64)
           else (evalFpToIntRound32_64 false .RNA 0 (vn.truncate 64)).zeroExtend 64
         else
           if sf then evalFpToIntRound64_32 false .RNA 0 (vn.truncate 32)
           else (evalFpToIntRound32_32 false .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.fcvta isF64 sf false).toRawId argVars :: rest) env k :=
  wpOps_isaRaw_fcvta isF64 sf false hIns hCont

/-- Parameterized stepper for unsigned `FCVTAU Rd, {Sn,Dn}` (`fcvtau`, `.RNA`, `0x189`/`0x18b`/`0x18d`/`0x18f`). -/
theorem wpOps_isaRaw_fcvtau (isF64 sf : Bool) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64
        (if isF64 then
           if sf then evalFpToIntRound64_64 true .RNA 0 (vn.truncate 64)
           else (evalFpToIntRound32_64 true .RNA 0 (vn.truncate 64)).zeroExtend 64
         else
           if sf then evalFpToIntRound64_32 true .RNA 0 (vn.truncate 32)
           else (evalFpToIntRound32_32 true .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.fcvta isF64 sf true).toRawId argVars :: rest) env k :=
  wpOps_isaRaw_fcvta isF64 sf true hIns hCont

/-- Stepper for `FCVTAS Wd, Sn` (`0x188`, signed f32 → i32 round-to-nearest ties-away). -/
@[prog_isa_raw 0x188]
theorem wpOps_isaRaw_fcvtasWFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((evalFpToIntRound32_32 false .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x188 argVars :: rest) env k :=
  wpOps_isaRaw_fcvta false false false hIns hCont

/-- Stepper for `FCVTAU Wd, Sn` (`0x189`, unsigned f32 → u32 round-to-nearest ties-away). -/
@[prog_isa_raw 0x189]
theorem wpOps_isaRaw_fcvtauWFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((evalFpToIntRound32_32 true .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x189 argVars :: rest) env k :=
  wpOps_isaRaw_fcvta false false true hIns hCont

/-- Stepper for `FCVTAS Xd, Sn` (`0x18a`, signed f32 → i64 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18a]
theorem wpOps_isaRaw_fcvtasXFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (evalFpToIntRound64_32 false .RNA 0 (vn.truncate 32)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18a argVars :: rest) env k :=
  wpOps_isaRaw_fcvta false true false hIns hCont

/-- Stepper for `FCVTAU Xd, Sn` (`0x18b`, unsigned f32 → u64 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18b]
theorem wpOps_isaRaw_fcvtauXFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (evalFpToIntRound64_32 true .RNA 0 (vn.truncate 32)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18b argVars :: rest) env k :=
  wpOps_isaRaw_fcvta false true true hIns hCont

/-- Stepper for `FCVTAS Wd, Dn` (`0x18c`, signed f64 → i32 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18c]
theorem wpOps_isaRaw_fcvtasWFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((evalFpToIntRound32_64 false .RNA 0 (vn.truncate 64)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18c argVars :: rest) env k :=
  wpOps_isaRaw_fcvta true false false hIns hCont

/-- Stepper for `FCVTAU Wd, Dn` (`0x18d`, unsigned f64 → u32 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18d]
theorem wpOps_isaRaw_fcvtauWFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((evalFpToIntRound32_64 true .RNA 0 (vn.truncate 64)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18d argVars :: rest) env k :=
  wpOps_isaRaw_fcvta true false true hIns hCont

/-- Stepper for `FCVTAS Xd, Dn` (`0x18e`, signed f64 → i64 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18e]
theorem wpOps_isaRaw_fcvtasXFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (evalFpToIntRound64_64 false .RNA 0 (vn.truncate 64)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18e argVars :: rest) env k :=
  wpOps_isaRaw_fcvta true true false hIns hCont

/-- Stepper for `FCVTAU Xd, Dn` (`0x18f`, unsigned f64 → u64 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18f]
theorem wpOps_isaRaw_fcvtauXFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (evalFpToIntRound64_64 true .RNA 0 (vn.truncate 64)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18f argVars :: rest) env k :=
  wpOps_isaRaw_fcvta true true true hIns hCont

/-! ## 6. Scalar `RBIT` / `CLZ` Direct Steppers (`CorePureOp.un`) -/

/-- Direct concrete-`⊢` stepper for `Op.pure (.un .rbit w) [v]` over any `HasArm64Raw A`
    (also stepped automatically by `prog_steps` via `CorePureEval`). -/
theorem wpOps_pure_rbit_erased {w : W} {v : VarId} {a : BitVec w.bits}
    (hArg : envGet env v = .int w a)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int w (bvRbit a) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.pure (.un .rbit w) [v] :: rest) env k := by
  have hL : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.pure (.un .rbit w) [v] :: rest) env k) :=
    wpOps_pure_erased_step_val (A := A)
      (hVal := by simp only [envGetList, List.map, hArg]; exact evalCorePureOp_un_rbit _ _ _ w a)
      (by rw [hRaw.logic_eq]; exact hCont)
  rw [hRaw.logic_eq] at hL; exact hL

/-- Direct concrete-`⊢` stepper for `Op.pure (.un .clz w) [v]` over any `HasArm64Raw A`
    (also stepped automatically by `prog_steps` via `CorePureEval`). -/
theorem wpOps_pure_clz_erased {w : W} {v : VarId} {a : BitVec w.bits}
    (hArg : envGet env v = .int w a)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int w (BitVec.ofNat w.bits (bvClz a)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.pure (.un .clz w) [v] :: rest) env k := by
  have hL : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.pure (.un .clz w) [v] :: rest) env k) :=
    wpOps_pure_erased_step_val (A := A)
      (hVal := by simp only [envGetList, List.map, hArg]; exact evalCorePureOp_un_clz _ _ _ w a)
      (by rw [hRaw.logic_eq]; exact hCont)
  rw [hRaw.logic_eq] at hL; exact hL

end CoreSteppers

/-! ## 7. Memory Barriers (`DMB` / `DSB` / `ISB` / `CLREX`) -/

/-- AArch64 memory barriers (`DMB`, `DSB`, `ISB`, `CLREX`, decoded as `Arm64.Instr.barrier crm op2`)
    are sequential no-ops advancing PC by 4 without modifying registers or memory. In ProofLib V4/V5
    lowering (`Arm64RulesAlu`), `DMB`/`barrier` instructions lower to `[]` ops (zero `Op.isaRaw`). -/
theorem execInstPure_dmb_barrier (crm : BitVec 4) (op2 : BitVec 3) (s : _root_.Arm64.State) :
    _root_.Arm64.execInstPure (.barrier crm op2) s = s.advancePC :=
  rfl

/-- Specialization of `execInstPure_dmb_barrier` for `DMB <option>` (`dmb ish`, `dmb ishst`,
    `dmb sy`, etc., encoded as `Arm64.Instr.barrier crm 5#3`). -/
theorem execInstPure_dmb (crm : BitVec 4) (s : _root_.Arm64.State) :
    _root_.Arm64.execInstPure (.barrier crm 5#3) s = s.advancePC :=
  rfl

end

end ProofLib.Arm64.V5
