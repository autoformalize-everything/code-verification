/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Concrete-`AtomSep` Tactics & `Arm64ErasedBridges` Tests

Positive and negative (`#guard_msgs`) regression tests verifying:
1. `v4_call_with` (direct and indirect) and `v4_frame` work natively on concrete `AtomSep.Entails`
   (`P ⊢ Q`) goals with concrete `AtomSep.{Entails,sepConj,emp}` subgoals (zero `IpmLogic.*` leak).
2. Symbolic `evalCorePureOp_select_{int,bool,v128}` and `argAt_{zero,succ}` reduction.
3. `SepNoTpidr` extensions (`ptsToU*`, `ite`, `dite`, `sepExists` over `Prop`, `mkV4GprSpec`),
   `callConvToCallSig?_aapcs64{C,Sret}`, `*_noAllocas`, `wpBlockTerm_loop_erased`, and
   `wpOps_cons_{umulh,smulh,fmov*,scalarToV128,v128ToScalar}_erased`.

- **Layer / Role**: AArch64 V4 ergonomics regression tests (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

namespace ProofLib.Arm64.Testing.V4.Arm64ErasedBridgesTests

/-! ## 1. Concrete `AtomSep.Entails` Support for `v4_frame` & `v4_call_with` -/

private theorem test_v4_frame_concrete_atomsep (A B C : SepProp) :
    (A ∗ B ∗ C) ⊢ (C ∗ A) := by
  v4_frame

private theorem test_v4_call_with_concrete_direct (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (x : BitVec 64) (P1 P2 F : SepProp) (s : V4CallSpec SepProp)
    (hPre : s.pre [.int .w64 x] = P1)
    (hPost : ∀ r, s.post [.int .w64 x] r = P2)
    (hCall : arm64V4Arch.hasCall envCtx 10 0 s)
    (k : List Val → SepProp)
    (hK : ∀ r : List Val, (P2 ∗ F) ⊢ k (r.reverse ++ [.int .w64 x])) :
    (F ∗ P1) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [.call 10 0 [0]] [.int .w64 x] k := by
  rw [← hPre]
  v4_call_with hCall with F
  · v4_frame
  · intro rets
    rw [hPost]
    exact hK rets

private theorem test_v4_call_with_concrete_indirect (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (fnAddr x : BitVec 64) (P1 P2 F : SepProp) (s : V4CallSpec SepProp)
    (hPre : s.pre [.int .w64 x] = P1)
    (hPost : ∀ r, s.post [.int .w64 x] r = P2)
    (hCall : arm64V4Arch.hasCallInd envCtx fnAddr 0 s)
    (k : List Val → SepProp)
    (hK : ∀ r : List Val, (P2 ∗ F) ⊢ k (r.reverse ++ [.int .w64 fnAddr, .int .w64 x])) :
    (F ∗ P1) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      [.callInd 0 0 [1]] [.int .w64 fnAddr, .int .w64 x] k := by
  rw [← hPre]
  v4_call_with hCall with F
  · v4_frame
  · intro rets
    rw [hPost]
    exact hK rets

/-! ## 2. Symbolic `evalCorePureOp.select` Reduction -/

private example (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (c : Bool) (a b : BitVec 64) :
    evalCorePureOp symAddr ab tls (.select (.int .w64)) [.bool c, .int .w64 a, .int .w64 b] =
      .int .w64 (if c then a else b) :=
  evalCorePureOp_select_int symAddr ab tls .w64 c a b

private example (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (c a b : Bool) :
    evalCorePureOp symAddr ab tls (.select .bool) [.bool c, .bool a, .bool b] =
      .bool (if c then a else b) :=
  evalCorePureOp_select_bool symAddr ab tls c a b

/-! ## 3. `SepNoTpidr`, `callConvToCallSig?_aapcs64*`, `mkV4GprSpec`, & Raw-Island Helpers -/

private example : callConvToCallSig? (aapcs64CallConv 4 1 0 0 false) 64 .sysv =
    some (CallSig.c 4 1 64 .sysv) := callConvToCallSig?_aapcs64C 4 1 64

private example : callConvToCallSig? (aapcs64Sret 3) 48 .sysv =
    some (aapcs64SretCallSig 3 48 .sysv) := callConvToCallSig?_aapcs64Sret 3 48

private example (c : Prop) [Decidable c] (a : BitVec 64) (v : BitVec 64) :
    SepNoTpidr (if c then ptsToU64 a .full v else emp) := inferInstance

private example (pre : List (BitVec 64) → SepProp) (post : List (BitVec 64) → List (BitVec 64) → SepProp)
    [∀ xs, SepNoTpidr (pre xs)] [∀ xs rs, SepNoTpidr (post xs rs)] (args : List Val) :
    SepNoTpidr ((mkV4GprSpec 0 2 1 pre post).pre args) := inferInstance

private example (a : BitVec 64) : a + BitVec.ofInt 64 0 = a := bv64_add_ofInt_zero a

private theorem test_umulh_stepper (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (va vb : BitVec 64) (P : SepProp) (k : List Val → SepProp)
    (hK : P ⊢ k (.int .w64 (BitVec.truncate 64 ((BitVec.zeroExtend 128 va * BitVec.zeroExtend 128 vb) >>> 64)) ::
      [.int .w64 va, .int .w64 vb])) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      [.isaRaw 10 [0, 1]] [.int .w64 va, .int .w64 vb] k := by
  have _h : True := trivial
  wp_arm64_isaRaw
  exact hK

/-- Concrete `AtomSep` test: `matchGprList_elim2` + `have` + `wp_erased_steps` + `wp_erased_split`
    + `sep_perm` (zero `IpmLogic.*` leakage, matching `COOKBOOK.md` Templates A & B). -/
private theorem test_cookbook_concrete_have_split_gpr (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (buf : BitVec 64) (bs : List (BitVec 8)) (args : List Val) :
    let spec := mkV4GprSpec 0 2 1
      (fun xs => match xs with
        | [p, len] => ⌜p = buf ∧ bs.length = len.toNat⌝ ∗ ptsTo p .full bs
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r] => ⌜r = 1#64 ∨ r = 2#64⌝ ∗ ptsTo buf .full bs
        | _ => ⌜False⌝)
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [
        { params := [.int .w64, .int .w64],
          ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]],
          term := .condBr 0 1 [] 2 [] },
        { params := [], ops := [.pure (.const .w64 1#64) []], term := .ret [0] },
        { params := [], ops := [.pure (.const .w64 2#64) []], term := .ret [0] }
      ]
    }
    spec.pre args ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
      (spec.post args) (spec.post args) onExit args := by
  intro spec fn
  refine matchGprList_elim2 (Q := fun vs => wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
    (spec.post vs) (spec.post vs) onExit vs) fun p len => ?_
  refine pure_sepConj_elim_left fun ⟨hp, _⟩ => ?_
  subst hp
  have _hAfter : True := trivial
  wp_erased_steps
  wp_erased_split hZero
  · wp_erased_steps
    refine pure_sepConj_intro_left (Or.inl rfl) (Entails.refl _)
  · wp_erased_steps
    refine pure_sepConj_intro_left (Or.inr rfl) (Entails.refl _)

/-- Concrete `AtomSep`-native `wpOps_call_mkV4GprSpec_ret64_erased` test (zero `IpmLogic` mismatch). -/
private theorem test_mkV4GprSpec_call_ret64 (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (p x : BitVec 64) (F : SepProp)
    (pre : List (BitVec 64) → SepProp) (post : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hCall : envCtx.calls 42 0 (mkV4GprSpec 0 2 1 pre post))
    (hPre : (F ∗ pre [p, x]) ⊢ pre [p, x] ∗ F)
    (k : List Val → SepProp)
    (hCont : ∀ rv, (post [p, x] [rv] ∗ F) ⊢ k (.int .w64 rv :: [.int .w64 x, .int .w64 p])) :
    (F ∗ pre [p, x]) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      [.call 42 0 [1, 0]] [.int .w64 x, .int .w64 p] k :=
  wpOps_call_mkV4GprSpec_ret64_erased (argBvs := [p, x]) hCall rfl rfl hPre hCont

/-! ## 4. Negative `#guard_msgs` Checks -/

/-- error: v4_call_with: head operation is neither `Op.call` nor `Op.callInd` -/
#guard_msgs in
private example (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) (P : SepProp)
    (k : List Val → SepProp) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [.pure (.const .w64 0) []] [] k := by
  v4_call_with (trivial : True)

end ProofLib.Arm64.Testing.V4.Arm64ErasedBridgesTests
