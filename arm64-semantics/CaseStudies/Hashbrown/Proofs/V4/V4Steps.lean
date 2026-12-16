/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.WP.Algebra

/-!
# V4 NEON Raw-Island & Core Stepping Helpers (`V4Steps`)

Provides focused `.erased` stepping lemmas for the AArch64 NEON 8B SIMD raw islands not yet
covered by `wp_arm64_isaRaw` (`scalarToV128 .w64`, `v128ToScalar .w64`, `fmovWFromS`,
`fmovXFromD`, `orr8B`, `cmeq8B`, `cmltZero8B`, `cmgeZero8B`, `umaxv8B`, `dup8BGpr`), together
with thin pure/terminator helpers (`wpOps_pure_ent`, `wpOps_br`, `wpOps_ret`,
`wpOps_condBr_split`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

public section

section StepRules

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

/-! ## 1. Pure & Terminator Helpers -/

theorem wpOps_pure_ent {pop : CorePureOp} {args : List VarId} {v : Val}
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env args) = v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure pop args :: rest) env k := by
  have h1 : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop (envGetList env args) :: env) k := by
    change P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env args) :: env) k
    rwa [hv]
  simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased]
  cases pop with
  | bin bop w =>
    cases h : bop.isDiv
    · simpa [h] using h1
    · simp only [h, ite_true]
      exact Entails.trans h1 (by change _ ⊢ emp ∗ _; sep_perm)
  | _ => exact h1

theorem wpOps_br {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {tgt : BlockId} {tArgs : List VarId}
    (hCont : P ⊢ jump tgt (envGetList env tArgs)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt tArgs) env') :=
  hCont

theorem wpOps_ret {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {rArgs : List VarId}
    (hCont : P ⊢ post (envGetList env rArgs)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret rArgs) env') :=
  hCont

theorem wpOps_condBr_split {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {c : VarId} {b : Bool}
    {tBlk : BlockId} {tArgs : List VarId} {eBlk : BlockId} {eArgs : List VarId}
    (hc : envGet env c = .bool b)
    (hTrue : b = true → P ⊢ jump tBlk (envGetList env tArgs))
    (hFalse : b = false → P ⊢ jump eBlk (envGetList env eArgs)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.condBr c tBlk tArgs eBlk eArgs) env') := by
  change P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
    (.condBr c tBlk tArgs eBlk eArgs) env
  simp only [wpTerm, arm64V4Arch_emitLeak_erased, hc]
  change P ⊢ emp ∗ _
  cases b with
  | true =>
    simp only [Val.asBool, ite_true]
    exact Entails.trans (hTrue rfl) (by sep_perm)
  | false =>
    simp only [Val.asBool, Bool.false_eq_true, ite_false]
    exact Entails.trans (hFalse rfl) (by sep_perm)

/-! ## 2. NEON SIMD Raw-Island Stepping Rules -/

private theorem wpOps_isaRaw_det1 {r : RawId} {eff : RawEffect} {timing : RawTiming}
    {retTy : Ty} {argVars : List VarId} {outVal : Val}
    (hTab : arm64V4Arch.rawTable r = some (eff, timing, [retTy]))
    (hDet : ∀ outs, arm64RawRel cfg r (envGetList env argVars) outs → outs = [outVal])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outVal :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw r argVars :: rest) env k := by
  simp only [wpOps]
  rw [wpOp_isaRaw_erased_eq arm64V4Arch envCtx cfg ab onExit r eff timing [retTy] argVars env _ hTab]
  refine sepForall_intro fun outs => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨hRel, _⟩ => ?_
  rw [arm64V4Arch_rawRel] at hRel
  have hOut := hDet outs hRel
  subst hOut
  simpa only [List.reverse_singleton, List.singleton_append] using hCont

theorem wpOps_isaRaw_scalarToV128_w64 {vVar : VarId} {v : BitVec 64}
    (hv : envGet env vVar = .int .w64 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 (v.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x103 [vVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, hv] at hRel
    rcases (arm64RawSimdRel_scalarToV128_iff .w64 _ outs).mp hRel with ⟨v', hIn, hEq⟩
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hIn
    subst hIn; exact hEq) hCont

theorem wpOps_isaRaw_v128ToScalar_w64 {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 (v.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x107 [vVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTy := .int .w64) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, hv] at hRel
    rcases (arm64RawSimdRel_v128ToScalar_iff .w64 _ outs).mp hRel with ⟨v', hIn, hEq⟩
    simp only [List.cons.injEq, Val.v128.injEq, and_true] at hIn
    subst hIn; exact hEq) hCont

theorem wpOps_isaRaw_fmovWFromS {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 ((v.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x110 [vVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .varTime) (retTy := .int .w64) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, hv] at hRel
    rcases (arm64RawSimdRel_fmovWFromS_iff _ outs).mp hRel with ⟨v', hIn, hEq⟩
    simp only [List.cons.injEq, Val.v128.injEq, and_true] at hIn
    subst hIn; exact hEq) hCont

theorem wpOps_isaRaw_fmovXFromD {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 (v.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x111 [vVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .varTime) (retTy := .int .w64) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, hv] at hRel
    rcases (arm64RawSimdRel_fmovXFromD_iff _ outs).mp hRel with ⟨v', hIn, hEq⟩
    simp only [List.cons.injEq, Val.v128.injEq, and_true] at hIn
    subst hIn; exact hEq) hCont

theorem wpOps_isaRaw_orr8B {aVar bVar : VarId} {a b : BitVec 128}
    (ha : envGet env aVar = .v128 a) (hb : envGet env bVar = .v128 b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (((a ||| b).truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x243 [aVar, bVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, ha, hb] at hRel
    rcases (arm64RawSimdRel_orr8B_iff _ outs).mp hRel with ⟨a', b', hIn, hEq⟩
    simp only [List.cons.injEq, Val.v128.injEq, and_true] at hIn
    rcases hIn with ⟨rfl, rfl⟩; exact hEq) hCont

theorem wpOps_isaRaw_cmeq8B {aVar bVar : VarId} {a b : BitVec 128}
    (ha : envGet env aVar = .v128 a) (hb : envGet env bVar = .v128 b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 8 a b (fun x y => if x == y then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x291 [aVar, bVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, ha, hb] at hRel
    rcases (arm64RawSimdRel_cmeq8B_iff _ outs).mp hRel with ⟨a', b', hIn, hEq⟩
    simp only [List.cons.injEq, Val.v128.injEq, and_true] at hIn
    rcases hIn with ⟨rfl, rfl⟩; exact hEq) hCont

theorem wpOps_isaRaw_cmltZero8B {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 v (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x40a [vVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, hv] at hRel
    rcases (arm64RawSimdRel_cmltZero8B_iff _ outs).mp hRel with ⟨v', hIn, hEq⟩
    simp only [List.cons.injEq, Val.v128.injEq, and_true] at hIn
    subst hIn; exact hEq) hCont

theorem wpOps_isaRaw_cmgeZero8B {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 v (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x488 [vVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, hv] at hRel
    rcases (arm64RawSimdRel_cmgeZero8B_iff _ outs).mp hRel with ⟨v', hIn, hEq⟩
    simp only [List.cons.injEq, Val.v128.injEq, and_true] at hIn
    subst hIn; exact hEq) hCont

theorem wpOps_isaRaw_umaxv8B {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (Id.run do
        let mut cur : BitVec 128 := 0#128
        for i in [0:8] do
          let lane := (v >>> (i * 8)) &&& 0xff#128
          if BitVec.ult cur lane then
            cur := lane
        return cur) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x68a [vVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, hv] at hRel
    rcases (arm64RawSimdRel_umaxv8B_iff _ outs).mp hRel with ⟨v', hIn, hEq⟩
    simp only [List.cons.injEq, Val.v128.injEq, and_true] at hIn
    subst hIn; exact hEq) hCont

theorem wpOps_isaRaw_dup8BGpr {vVar : VarId} {xn : BitVec 64}
    (hv : envGet env vVar = .int .w64 xn)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 0#128 (fun _ => (xn.zeroExtend 128) &&& 0xff#128)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x1011 [vVar] :: rest) env k :=
  wpOps_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTy := .v128) (by rw [arm64V4Arch_rawTable]; rfl) (fun outs hRel => by
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hRel
    simp only [envGetList, List.map, hv] at hRel
    rcases (arm64RawSimdRel_dup8BGpr_iff _ outs).mp hRel with ⟨xn', hIn, hEq⟩
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hIn
    subst hIn; exact hEq) hCont

end StepRules

end -- public section

end CaseStudies.Hashbrown.Proofs.V4
