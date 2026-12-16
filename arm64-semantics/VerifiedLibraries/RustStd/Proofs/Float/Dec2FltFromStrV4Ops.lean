/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import ProofLib.Arm64.V4.Arm64Raw
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltModel
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltDecimal
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParse
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltLemire
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4

/-!
# Shared V4 FP Combinators, Callee Specs, & Epilogue WP for `f64::from_str`

Provides:
1. Pure equivalence lemmas between `Arm64.*` and `PureFp.*` scalar FP evaluators.
2. `.erased`-mode V4 WP combinators for `ucvtf`, `fmul`, `fdiv`, and `fneg` (`f64`).
3. `V4CallSpec` definitions and `FnSpecAt` bridges for the 6 callees of `f64FromStrAtom`
   (`parse_number`, `compute_float`, `parse_decimal_seq`, `right_shift`, `left_shift`, `round`).
4. Shared epilogue WP lemmas (`B37`, `B38`, `B39`, `B40`, `B70`, `B71`, `B84`) of `f64FromStr_l2`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Equivalence Between `Arm64.*` FP Operations and `PureFp.*` -/

theorem ffs_fpNeg64_eq_pure (x : BitVec 64) :
    Arm64.fpNeg64 x = PureFp.fpNeg64 x := rfl

theorem ffs_evalIntToFp64_64_eq_pure (unsigned : Bool) (x : BitVec 64) :
    Arm64.evalIntToFp64_64 unsigned x = PureFp.evalIntToFp64_64 unsigned x := by
  dsimp only [Arm64.evalIntToFp64_64, Arm64.evalFixedToFp64_64, Arm64.fixedToFp,
    PureFp.evalIntToFp64_64, PureFp.evalFixedToFp64_64, PureFp.fixedToFp]
  rfl

private def ffsMapUnpackedFp : Arm64.UnpackedFp → PureFp.UnpackedFp
  | .nan s => .nan s
  | .inf s => .inf s
  | .zero s => .zero s
  | .finite s sig exp2 => .finite s sig exp2

private theorem ffs_unpackFp64_eq_pure (x : BitVec 64) :
    PureFp.fpFormat64.unpackFp x = ffsMapUnpackedFp (Arm64.fpFormat64.unpackFp x) := by
  let r : Nat := x.toNat
  have hmax : PureFp.fpFormat64.maxExp = Arm64.fpFormat64.maxExp := rfl
  have hfb : PureFp.fpFormat64.fracBits = Arm64.fpFormat64.fracBits := rfl
  have hraw : PureFp.fpFormat64.unpackRaw r = Arm64.fpFormat64.unpackRaw r := rfl
  have hfin : PureFp.fpFormat64.unpackFinite r = Arm64.fpFormat64.unpackFinite r := rfl
  change (let (sign, exp, frac) := PureFp.fpFormat64.unpackRaw r
    if exp == PureFp.fpFormat64.maxExp then
      if frac == 0 then .inf sign else .nan (((frac >>> (PureFp.fpFormat64.fracBits - 1)) &&& 1) == 0)
    else if exp == 0 && frac == 0 then .zero sign
    else let (s, sig, exp2) := PureFp.fpFormat64.unpackFinite r; .finite s sig exp2) =
    ffsMapUnpackedFp (let (sign, exp, frac) := Arm64.fpFormat64.unpackRaw r
      if exp == Arm64.fpFormat64.maxExp then
        if frac == 0 then .inf sign else .nan (((frac >>> (Arm64.fpFormat64.fracBits - 1)) &&& 1) == 0)
      else if exp == 0 && frac == 0 then .zero sign
      else let (s, sig, exp2) := Arm64.fpFormat64.unpackFinite r; .finite s sig exp2)
  dsimp only []
  rw [hmax, hfb, hraw, hfin]
  rcases Arm64.fpFormat64.unpackRaw r with ⟨sign, exp, frac⟩
  dsimp only []
  by_cases h1 : (exp == Arm64.fpFormat64.maxExp) = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (frac == 0) = true <;> simp [h2, ffsMapUnpackedFp]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (exp == 0 && frac == 0) = true
    · simp [h2, ffsMapUnpackedFp]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl

theorem ffs_fpMul64_eq_pure (a b : BitVec 64) :
    Arm64.fpMul64 a b = PureFp.fpMul64 a b := by
  dsimp only [Arm64.fpMul64, Arm64.fpMul, Arm64.processNaNs2,
    PureFp.fpMul64, PureFp.fpMul, PureFp.processNaNs2]
  rw [ffs_unpackFp64_eq_pure a, ffs_unpackFp64_eq_pure b]
  rcases Arm64.fpFormat64.unpackFp a with ⟨_ | _⟩ | _ | _ | ⟨_, _, _⟩ <;>
    rcases Arm64.fpFormat64.unpackFp b with ⟨_ | _⟩ | _ | _ | ⟨_, _, _⟩ <;> rfl

theorem ffs_fpDiv64_eq_pure (a b : BitVec 64) :
    Arm64.fpDiv64 a b = PureFp.fpDiv64 a b := by
  dsimp only [Arm64.fpDiv64, Arm64.fpDiv, Arm64.processNaNs2,
    PureFp.fpDiv64, PureFp.fpDiv, PureFp.processNaNs2]
  rw [ffs_unpackFp64_eq_pure a, ffs_unpackFp64_eq_pure b]
  rcases Arm64.fpFormat64.unpackFp a with ⟨_ | _⟩ | _ | _ | ⟨_, _, _⟩ <;>
    rcases Arm64.fpFormat64.unpackFp b with ⟨_ | _⟩ | _ | _ | ⟨_, _, _⟩ <;> rfl

theorem ffs_trunc64_zext128 (w : BitVec 64) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 w) = w := by
  ext k hk; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

/-! ## 2. Scalar FP & Call V4 `.erased` WP Combinators -/

theorem wpOps_cons_call_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (spec : V4CallSpec SepProp) (P : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (Entails.refl _) fun retVals =>
      Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hRest retVals)

theorem wpOps_ucvtfF64U64_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (xVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (x : BitVec 64)
    (hArg : envGetList env [xVar] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((PureFp.evalIntToFp64_64 true x).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x11f [xVar] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .varTime) (retTys := [.v128]) rfl ?_
  intro outs hRel _
  rw [hArg, arm64RawRel_ucvtfF64U64] at hRel
  rcases hRel with ⟨xn, hEq, hOuts⟩
  injection hEq with hx _; injection hx with _ hx'
  subst hx'; rw [hOuts, ffs_evalIntToFp64_64_eq_pure]
  exact hRest

theorem wpOps_fmulF64_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (aVar bVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (a b : BitVec 64)
    (hArgs : envGetList env [aVar, bVar] = [.v128 (a.zeroExtend 128), .v128 (b.zeroExtend 128)])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((PureFp.fpMul64 a b).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x121 [aVar, bVar] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .varTime) (retTys := [.v128]) rfl ?_
  intro outs hRel _
  rw [hArgs, arm64RawRel_fmulF64] at hRel
  rcases hRel with ⟨vn, vm, hEq, hOuts⟩
  injection hEq with ha htl; injection htl with hb _
  injection ha with ha'; injection hb with hb'
  subst ha'; subst hb'
  rw [hOuts, ffs_trunc64_zext128, ffs_trunc64_zext128]
  change P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
    (.v128 ((Arm64.fpMul64 a b).zeroExtend 128) :: env) k
  rw [ffs_fpMul64_eq_pure]
  exact hRest

theorem wpOps_fdivF64_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (aVar bVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (a b : BitVec 64)
    (hArgs : envGetList env [aVar, bVar] = [.v128 (a.zeroExtend 128), .v128 (b.zeroExtend 128)])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((PureFp.fpDiv64 a b).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 7 [aVar, bVar] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .varTime) (retTys := [.v128]) rfl ?_
  intro outs hRel _
  rw [hArgs, arm64RawRel_fdivF64] at hRel
  rcases hRel with ⟨vn, vm, hEq, hOuts⟩
  injection hEq with ha htl; injection htl with hb _
  injection ha with ha'; injection hb with hb'
  subst ha'; subst hb'
  rw [hOuts, ffs_trunc64_zext128, ffs_trunc64_zext128]
  change P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
    (.v128 ((Arm64.fpDiv64 a b).zeroExtend 128) :: env) k
  rw [ffs_fpDiv64_eq_pure]
  exact hRest

theorem wpOps_fnegF64_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (aVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (a : BitVec 64)
    (hArg : envGetList env [aVar] = [.v128 (a.zeroExtend 128)])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((PureFp.fpNeg64 a).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x119 [aVar] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .varTime) (retTys := [.v128]) rfl ?_
  intro outs hRel _
  rw [hArg, arm64RawRel_fnegF64] at hRel
  rcases hRel with ⟨vn, hEq, hOuts⟩
  injection hEq with ha _; injection ha with ha'
  subst ha'
  rw [hOuts, ffs_trunc64_zext128]
  change P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
    (.v128 ((Arm64.fpNeg64 a).zeroExtend 128) :: env) k
  rw [ffs_fpNeg64_eq_pure]
  exact hRest

theorem wpOps_v128ToScalar64_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (x : BitVec 64)
    (hArg : envGetList env [v] = [.v128 (x.zeroExtend 128)])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 x :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x107 [v] :: rest) env k := by
  refine wpOps_cons_v128ToScalar_erased (w := .w64) hArg ?_
  rw [ffs_trunc64_zext128]
  exact hRest

/-! ## 3. V4 Call Specs & `FnSpecAt` Bridges for the 6 Callees -/

@[expose] def parseNumberV4Spec (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId_sret 2
  pre := fun args =>
    ⌜args = [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] ∧
      bs.length < 2 ^ 62 ∧ sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsTo slicePtr dq bs
  post := fun _ rets =>
    ⌜rets = []⌝ ∗
    OptionNumberAt sretPtr (pureParseNumber bs) ∗
    ptsTo slicePtr dq bs

@[expose] def computeFloatV4Spec : V4CallSpec SepProp where
  cc := ccId_gpr 2 2
  pre := fun args =>
    ⌜∃ q w : BitVec 64, args = [Val.int W.w64 q, Val.int W.w64 w]⌝
  post := fun args rets =>
    ⌜∀ q w : BitVec 64, args = [Val.int W.w64 q, Val.int W.w64 w] →
      let res := pureComputeFloat q.toInt w.toNat
      rets = [Val.int W.w64 res.1, Val.int W.w64 (BitVec.zeroExtend 64 res.2)]⌝

@[expose] def parseDecimalSeqFromOptNumV4Spec (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (opt : Option PureNumber) : V4CallSpec SepProp where
  cc := ccId_sret 2
  pre := fun args =>
    ⌜args = [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] ∧
      bs.length < 2 ^ 62 ∧ sretPtr.toNat + 784 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    OptionNumberAt sretPtr opt ∗
    ptsToUninit (sretPtr + 24#64) 760 ∗
    ptsTo slicePtr dq bs
  post := fun _ rets =>
    ⌜rets = []⌝ ∗
    DecimalSeqAt sretPtr .full (pureParseDecimalSeq bs) ∗
    ptsTo slicePtr dq bs ∗
    ⌜(pureParseDecimalSeq bs).WF⌝

@[expose] def decRightShiftV4Spec (ptr : BitVec 64) (ds : PureDecSeq) (sh : Nat) :
    V4CallSpec SepProp where
  cc := ccId_gpr 2 0
  pre := fun args =>
    ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sh)] ∧
      1 ≤ sh ∧ sh ≤ 60 ∧ ds.WF⌝ ∗
    DecimalSeqAt ptr .full ds
  post := fun _ rets =>
    ⌜rets = []⌝ ∗
    DecimalSeqAt ptr .full (pureDecimalRightShift ds sh) ∗
    ⌜(pureDecimalRightShift ds sh).WF⌝

@[expose] def decLeftShiftV4Spec (ptr : BitVec 64) (ds : PureDecSeq) (sh : Nat) :
    V4CallSpec SepProp where
  cc := ccId_gpr 2 0
  pre := fun args =>
    ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sh)] ∧
      1 ≤ sh ∧ sh ≤ 60 ∧ ds.WF⌝ ∗
    DecimalSeqAt ptr .full ds
  post := fun _ rets =>
    ⌜rets = []⌝ ∗
    DecimalSeqAt ptr .full (pureDecimalLeftShift ds sh) ∗
    ⌜(pureDecimalLeftShift ds sh).WF⌝

@[expose] def decRoundV4Spec (ptr : BitVec 64) (ds : PureDecSeq) : V4CallSpec SepProp where
  cc := ccId_gpr 1 1
  pre := fun args =>
    ⌜args = [.int .w64 ptr] ∧ ds.WF⌝ ∗
    DecimalSeqAt ptr .full ds
  post := fun _ rets =>
    ⌜rets = [.int .w64 (pureDecimalRound ds)]⌝ ∗
    DecimalSeqAt ptr .full ds

private theorem ffs_readArgs_ccSret2 (rb : MachineRegs) :
    readCallConvArgs ccSret2 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] := rfl
private theorem ffs_readRets_ccSret2 (rb : MachineRegs) :
    readCallConvRets ccSret2 rb = [] := rfl
private theorem ffs_readArgs_cc2_2 (rb : MachineRegs) :
    readCallConvArgs cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem ffs_readRets_cc2_2 (rb : MachineRegs) :
    readCallConvRets cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem ffs_readArgs_cc2_0 (rb : MachineRegs) :
    readCallConvArgs cc2_0 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem ffs_readRets_cc2_0 (rb : MachineRegs) :
    readCallConvRets cc2_0 rb = [] := rfl
private theorem ffs_readArgs_cc1_1 (rb : MachineRegs) :
    readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] := rfl
private theorem ffs_readRets_cc1_1 (rb : MachineRegs) :
    readCallConvRets cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec target : AbiSpec} {flavor : AbiFlavor}
    (hStack : spec.stackNeed ≤ target.stackNeed)
    (hPre : ∀ rb, target.pre rb ⊢ |==> spec.pre rb)
    (hPost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb')
    (hOk : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx target flavor := by
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  have h1 := hOk rb cap hsp (Nat.le_trans hStack hcap)
  refine Reaches.bupd_in_pre
    (by sep_perm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ target.pre rb)
    (hPre rb) ?_
  refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ h1)
  intro pc'
  refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (hPost rb rb')))

theorem parseNumber_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hOk : AbiCallOk onExit entry ctx (parseNumberSpec sretPtr slicePtr dq bs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 16)
        (parseNumberV4Spec sretPtr slicePtr dq bs)) := by
  refine fnSpecAt_of_abiCallOk_v4 (cc := ccSret2) (stackNeed := 16) (flavor := .sysv)
    (callConvToCallSig?_ccSret2 16 .sysv) (Nat.le_refl 16) ?_ ?_ hOk
  · intro rb
    dsimp only [parseNumberV4Spec, parseNumberSpec]
    rw [ffs_readArgs_ccSret2]
    refine pure_sepConj_elim_left fun ⟨hargs, h1, h2, h3, h4⟩ => ?_
    injection hargs with hx0 htl; injection htl with hx1 htl2; injection htl2 with hx8 _
    injection hx0 with _ hx0'; injection hx1 with _ hx1'; injection hx8 with _ hx8'
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hx8', hx0', hx1', h1, h2, h3, h4⟩) (Entails.refl _))
  · intro _ _
    dsimp only [parseNumberV4Spec, parseNumberSpec]
    rw [ffs_readRets_ccSret2]
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) (Entails.refl _))

theorem computeFloat_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (hOk : AbiCallOk onExit entry ctx computeFloatSpec .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 2 0 .sysv) computeFloatV4Spec) := by
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_2) (stackNeed := 0) (flavor := .sysv)
    (callConvToCallSig?_cc2_2 0 .sysv) (Nat.le_refl 0) ?_ ?_ hOk
  · intro rb
    dsimp only [computeFloatV4Spec, computeFloatSpec]
    exact pure_elim fun _ => Entails.refl _
  · intro rb rb'
    dsimp only [computeFloatV4Spec, computeFloatSpec]
    rw [ffs_readArgs_cc2_2, ffs_readRets_cc2_2]
    refine pure_elim fun ⟨hx0, hx1⟩ => pure_intro fun q w heq => ?_
    injection heq with hq htl; injection htl with hw _
    injection hq with _ hq'; injection hw with _ hw'
    subst hq'; subst hw'
    rw [hx0, hx1]

theorem parseDecimalSeqFromOptNum_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (opt : Option PureNumber)
    (hOk : AbiCallOk onExit entry ctx (parseDecimalSeqSpec sretPtr slicePtr dq bs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 848)
        (parseDecimalSeqFromOptNumV4Spec sretPtr slicePtr dq bs opt)) := by
  let targetAbi : AbiSpec :=
    { stackNeed := 848
      pre := fun rb =>
        ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bs.length < 2 ^ 62 ∧ sretPtr.toNat + 784 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        OptionNumberAt sretPtr opt ∗
        ptsToUninit (sretPtr + 24#64) 760 ∗
        ptsTo slicePtr dq bs
      post := (parseDecimalSeqSpec sretPtr slicePtr dq bs).post }
  have hOk' : AbiCallOk onExit entry ctx targetAbi .sysv := by
    refine abiCallOk_bupd_pre (spec := parseDecimalSeqSpec sretPtr slicePtr dq bs)
      (Nat.le_refl 848) ?_ (fun _ _ => Entails.refl _) hOk
    intro rb
    dsimp only [targetAbi, parseDecimalSeqSpec]
    refine pure_sepConj_elim_left fun hp => ?_
    have hu : OptionNumberAt sretPtr opt ∗ (ptsToUninit (sretPtr + 24#64) 760 ∗ ptsTo slicePtr dq bs) ⊢
        |==> (ptsToUninit sretPtr 24 ∗ (ptsToUninit (sretPtr + 24#64) 760 ∗ ptsTo slicePtr dq bs)) :=
      Entails.trans (sepConj_mono_left _ (optionNumberAt_to_uninit sretPtr opt)) (bupd_frame_r _ _)
    refine Entails.trans hu (bupd_mono ?_)
    have hm : (ptsToUninit sretPtr 24 ∗ ptsToUninit (sretPtr + 24#64) 760) = ptsToUninit sretPtr 784 :=
      ptsToUninit_remerge_eq (by decide) rfl rfl
    refine Entails.trans (by sep_perm :
        (ptsToUninit sretPtr 24 ∗ ptsToUninit (sretPtr + 24#64) 760 ∗ ptsTo slicePtr dq bs) ⊢
        emp ∗ (ptsToUninit sretPtr 24 ∗ ptsToUninit (sretPtr + 24#64) 760) ∗ ptsTo slicePtr dq bs) ?_
    rw [hm]
    exact sepConj_mono (pure_intro hp) (Entails.refl _)
  refine fnSpecAt_of_abiCallOk_v4 (cc := ccSret2) (stackNeed := 848) (flavor := .sysv)
    (callConvToCallSig?_ccSret2 848 .sysv) (Nat.le_refl 848) ?_ ?_ hOk'
  · intro rb
    dsimp only [parseDecimalSeqFromOptNumV4Spec, targetAbi]
    rw [ffs_readArgs_ccSret2]
    refine pure_sepConj_elim_left fun ⟨hargs, h1, h2, h3⟩ => ?_
    injection hargs with hx0 htl; injection htl with hx1 htl2; injection htl2 with hx8 _
    injection hx0 with _ hx0'; injection hx1 with _ hx1'; injection hx8 with _ hx8'
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hx8', hx0', hx1', h1, h2, h3⟩) (Entails.refl _))
  · intro _ _
    dsimp only [parseDecimalSeqFromOptNumV4Spec, targetAbi, parseDecimalSeqSpec]
    rw [ffs_readRets_ccSret2]
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) (Entails.refl _))

theorem decRightShift_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (ptr : BitVec 64) (ds : PureDecSeq) (sh : Nat)
    (hOk : AbiCallOk onExit entry ctx (decimalRightShiftSpec ptr ds sh) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 0 16 .sysv) (decRightShiftV4Spec ptr ds sh)) := by
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_0) (stackNeed := 16) (flavor := .sysv)
    (callConvToCallSig?_cc2_0 16 .sysv) (Nat.le_refl 16) ?_ ?_ hOk
  · intro rb
    dsimp only [decRightShiftV4Spec, decimalRightShiftSpec]
    rw [ffs_readArgs_cc2_0]
    refine pure_sepConj_elim_left fun ⟨hargs, h1, h60, hwf⟩ => ?_
    injection hargs with hx0 htl; injection htl with hx1 _
    injection hx0 with _ hx0'; injection hx1 with _ hx1'
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hx0', hx1', h1, h60, hwf⟩) (Entails.refl _))
  · intro _ _
    dsimp only [decRightShiftV4Spec, decimalRightShiftSpec]
    rw [ffs_readRets_cc2_0]
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) (Entails.refl _))

theorem decLeftShift_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (ptr : BitVec 64) (ds : PureDecSeq) (sh : Nat)
    (hOk : AbiCallOk onExit entry ctx (decimalLeftShiftSpec ptr ds sh) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 0 16 .sysv) (decLeftShiftV4Spec ptr ds sh)) := by
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_0) (stackNeed := 16) (flavor := .sysv)
    (callConvToCallSig?_cc2_0 16 .sysv) (Nat.le_refl 16) ?_ ?_ hOk
  · intro rb
    dsimp only [decLeftShiftV4Spec, decimalLeftShiftSpec]
    rw [ffs_readArgs_cc2_0]
    refine pure_sepConj_elim_left fun ⟨hargs, h1, h60, hwf⟩ => ?_
    injection hargs with hx0 htl; injection htl with hx1 _
    injection hx0 with _ hx0'; injection hx1 with _ hx1'
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hx0', hx1', h1, h60, hwf⟩) (Entails.refl _))
  · intro _ _
    dsimp only [decLeftShiftV4Spec, decimalLeftShiftSpec]
    rw [ffs_readRets_cc2_0]
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) (Entails.refl _))

theorem decRound_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (ptr : BitVec 64) (ds : PureDecSeq)
    (hOk : AbiCallOk onExit entry ctx (decimalRoundSpec ptr .full ds) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) (decRoundV4Spec ptr ds)) := by
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 0) (flavor := .sysv)
    (callConvToCallSig?_cc1_1 0 .sysv) (Nat.le_refl 0) ?_ ?_ hOk
  · intro rb
    dsimp only [decRoundV4Spec, decimalRoundSpec]
    rw [ffs_readArgs_cc1_1]
    refine pure_sepConj_elim_left fun ⟨hargs, hwf⟩ => ?_
    injection hargs with hx0 _; injection hx0 with _ hx0'
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hx0', hwf⟩) (Entails.refl _))
  · intro _ rb'
    dsimp only [decRoundV4Spec, decimalRoundSpec]
    rw [ffs_readRets_cc1_1]
    refine pure_sepConj_elim_left fun hr0 => ?_
    rw [hr0]
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) (Entails.refl _))

/-! ## 4. Shared Epilogue WP Lemmas (`B40`, `B39`, `B38`, `B37`, `B70`, `B71`, `B84`) -/

private theorem ffs_val_select_v128 (c : Bool) (a b : BitVec 128) :
    (if (if c = true then Val.v128 a else Val.v128 b).ty = Ty.v128 then
      if c = true then Val.v128 a else Val.v128 b else Val.default Ty.v128) =
    Val.v128 (if c = true then a else b) := by
  cases c <;> simp [Val.ty]

private theorem ffs_val_select_w32 (c : Bool) (a b : BitVec 32) :
    (if (if c = true then Val.int .w32 a else Val.int .w32 b).ty = Ty.int .w32 then
      if c = true then Val.int .w32 a else Val.int .w32 b else Val.default (Ty.int .w32)) =
    Val.int .w32 (if c = true then a else b) := by
  cases c <;> simp [Val.ty]

private theorem ffs_ite_zext128 (c : Bool) (a b : BitVec 64) :
    (if c = true then a.zeroExtend 128 else b.zeroExtend 128) =
    (if c = true then a else b).zeroExtend 128 := by
  cases c <;> rfl

/-- Block 40 -> Block 41 (`ret`): negate `rawBits` if `b0 == 45`, store `Ok(finalBits)` at `outPtr`. -/
theorem ffs_blk40_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr : BitVec 64) (b0 : BitVec 8) (rawBits : BitVec 64) (isNeg : Bool) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPost :
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 40
        [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 b0), .v128 (rawBits.zeroExtend 128)] := by
  have hSplitOut : ptsToUninit outPtr 16 =
      (ptsToUninit outPtr 1 ∗ ptsToUninit (outPtr + 1#64) 7 ∗ ptsToUninit (outPtr + 8#64) 8) := by
    have h1 : (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8) = ptsToUninit outPtr 16 :=
      ptsToUninit_remerge_eq (by decide) rfl rfl
    have h2 : (ptsToUninit outPtr 1 ∗ ptsToUninit (outPtr + 1#64) 7) = ptsToUninit outPtr 8 :=
      ptsToUninit_remerge_eq (by decide) rfl rfl
    rw [← h1, ← h2, sepConj_assoc]
  have hTr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 b0) = BitVec.zeroExtend 32 b0 := by
    ext i hi; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 40 _ _ _ _ rfl _ ?_
  refine wpOps_fnegF64_erased envCtx cfg ab onExit 0 _ _ _ _ rawBits (by v4_eval) ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [hSplitOut]
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit outPtr 1 ∗
        (ptsToUninit (outPtr + 1#64) 7 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ R)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w8) (a := outPtr) rfl ?_
  change (ptsTo outPtr .full _ ∗ _) ⊢ _
  v4_eval
  rw [val_encodeLE_w8]
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [hTr32, hisNeg]
  let finalBits : BitVec 64 := if isNeg then PureFp.fpNeg64 rawBits else rawBits
  have hSelV :
      evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.insertLane128 64 64)
        [(if (if isNeg = true then Val.v128 (BitVec.zeroExtend 128 (PureFp.fpNeg64 rawBits))
              else Val.v128 (BitVec.zeroExtend 128 rawBits)).ty = Ty.v128 then
            if isNeg = true then Val.v128 (BitVec.zeroExtend 128 (PureFp.fpNeg64 rawBits))
            else Val.v128 (BitVec.zeroExtend 128 rawBits)
          else Val.default Ty.v128), Val.v128 0#128] = Val.v128 (finalBits.zeroExtend 128) := by
    cases isNeg <;>
      simp only [Val.ty, finalBits, evalCorePureOp, argAt, Val.as128, bvInsertBits,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte] <;>
      (congr 1; ext i hi; by_cases h64 : i < 64
       · have hmask : (18446744073709551615#128 : BitVec 128)[i] = true := by
           rw [BitVec.getElem_eq_testBit_toNat,
             show (18446744073709551615#128 : BitVec 128).toNat = 2 ^ 64 - 1 by decide,
             Nat.testBit_two_pow_sub_one, decide_eq_true h64]
         simp [BitVec.zeroExtend, h64, hmask]
       · simp [BitVec.zeroExtend, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ i)])
  refine wpOps_v128ToScalar64_erased envCtx cfg ab onExit 2 _ _ _ _ finalBits (by
    dsimp only [envGetList, List.map, envGet_cons_succ, envGet_cons_zero]
    exact congrArg (· :: []) hSelV) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (outPtr + 8#64) 8 ∗ (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗ R)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w64) (a := outPtr + 8#64) rfl ?_
  change (ptsTo (outPtr + 8#64) .full _ ∗ _) ⊢ _
  v4_eval
  rw [val_encodeLE_w64]
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 41 _ _ _ _ rfl _ ?_
  apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
  refine Entails.trans (by dsimp only [ptsToU64]; sep_perm) hPost

/-- Block 39 -> Block 40: `fmov d0, x_bits`. -/
theorem ffs_blk39_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr : BitVec 64) (b0 : BitVec 8) (rawBits : BitVec 64) (isNeg : Bool) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPost :
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 39
        [.int .w64 rawBits, .int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 b0)] := by
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 39 _ _ _ _ rfl _ ?_
  refine wpOps_cons_fmovDFromX_erased (by v4_eval) ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  exact ffs_blk40_wp envCtx cfg ab post tailPost onExit outPtr b0 rawBits isNeg R hisNeg hPost

/-- Block 38 -> Block 39: pack `mant ||| (exp <<< 52)`. -/
theorem ffs_blk38_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr : BitVec 64) (b0 : BitVec 8) (mant exp : BitVec 64) (isNeg : Bool) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPost :
      let rawBits := mant ||| (exp <<< 52)
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 38
        [.int .w64 outPtr, .int .w64 mant, .int .w64 exp, .int .w64 (BitVec.zeroExtend 64 b0)] := by
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 38 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  have hsh : (0x34#64 : BitVec 64).toNat % 64 = 52 := rfl
  rw [hsh]
  exact ffs_blk39_wp envCtx cfg ab post tailPost onExit outPtr b0 (mant ||| (exp <<< 52)) isNeg R hisNeg hPost

/-- Block 37 -> Block 38: `+Inf` (`0x7ff0000000000000`). -/
theorem ffs_blk37_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPost :
      let finalBits := if isNeg then PureFp.fpNeg64 0x7ff0000000000000#64 else 0x7ff0000000000000#64
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 37
        [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 b0)] := by
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 37 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  refine ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0 0#64 0x7ff#64 isNeg R hisNeg ?_
  simpa [show (0#64 : BitVec 64) ||| (0x7ff#64 <<< 52) = 0x7ff0000000000000#64 by decide] using hPost

/-- Block 70 -> Block 38: `+0.0` (`0#64`). -/
theorem ffs_blk70_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPost :
      let finalBits := if isNeg then PureFp.fpNeg64 0#64 else 0#64
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 70
        [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 b0)] := by
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 70 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  refine ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0 0#64 0#64 isNeg R hisNeg ?_
  simpa [show (0#64 : BitVec 64) ||| (0#64 <<< 52) = 0#64 by decide] using hPost

/-- Block 71 -> Block 38: zero mantissa with biased exponent `exp2 + 1022`. -/
theorem ffs_blk71_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr : BitVec 64) (b0 : BitVec 8) (exp2 : BitVec 32) (isNeg : Bool) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPost :
      let rawBits := (BitVec.zeroExtend 64 (exp2 + 1022#32)) <<< 52
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 71
        [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 exp2), .int .w64 (BitVec.zeroExtend 64 b0)] := by
  have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 exp2) = exp2 := by
    ext i hi; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 71 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  rw [hTr]
  refine ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0 0#64
    (BitVec.zeroExtend 64 (exp2 + 0x3fe#32)) isNeg R hisNeg ?_
  simpa [BitVec.zero_or] using hPost

/-- Block 84 -> Block 38: pack rounded mantissa `m` and exponent `exp2`. -/
theorem ffs_blk84_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr : BitVec 64) (b0 : BitVec 8) (m : BitVec 64) (exp2 : BitVec 32)
    (isNeg : Bool) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPost :
      let biased : BitVec 32 := (if (m >>> 52 == 0#64) then 1022#32 else 1023#32) + exp2
      let rawBits := (m &&& 0x000fffffffffffff#64) ||| (BitVec.zeroExtend 64 biased <<< 52)
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 84
        [.int .w64 m, .int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 exp2),
         .int .w64 (BitVec.zeroExtend 64 b0)] := by
  have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 exp2) = exp2 := by
    ext i hi; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 84 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  rw [show (0x34#64 : BitVec 64).toNat % 64 = 52 from rfl, hTr, ffs_val_select_w32, val_asInt_int]
  exact ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0
    (m &&& 0x000fffffffffffff#64)
    (BitVec.zeroExtend 64 ((if (m >>> 52 == 0#64) = true then 0x3fe#32 else 0x3ff#32) + exp2))
    isNeg R hisNeg hPost

end VerifiedLibraries.RustStd
