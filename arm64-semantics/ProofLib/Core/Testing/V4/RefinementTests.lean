/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement

/-!
# ProofLib V4 IR, CallConv, & WP Refinement Regression Suite (`ProofLib.Core.Testing.V4.RefinementTests`)

- **Layer / Role**: ISA-agnostic regression tests (`prooflib-core`, `Role::Testing`, zero
  target-ISA imports).
- **Coverage**:
  1. Negative static well-formedness checks (`CorePureOp.wf` and `V4Fn.wf` returning `false`)
     alongside positive baselines: out-of-range `insertBits` / `insertLane128`, illegal
     narrowing/widening casts, unregistered `RawId` in `Op.isaRaw`, wrong `Op.syscall` arity,
     and type mismatch on `Op.assert`.
  2. Concrete and symbolic checks for fixed-polarity carry/borrow arithmetic (`evalAdc*`,
     `evalSbb*`, `evalSbb_not_carry`), `evalCorePureOp` (`parity8`, `select`, `bvBswap`,
     `bvRbit`, `bvClz`, `bvCtz`, `bvPopcnt`), and sub-register bitfield truncation
     (`trunc_w8_insertBits_low8`, `trunc_w16_insertBits_low16`, `trunc_w32_insertBits_low32`).
  3. Polymorphic `V4Arch` / `FnRefines` / `LeakModel` tests: 3-function refinement chaining
     (`FnRefines.refl`, `FnRefines.trans`, `FnRefines.weaken_ctx`, `FnRefines.of_block_equiv`),
     zero-leak division under `.erased` (`wpOp_pure_erased_eq`), `Op.isaRaw` timing classes
     (`.ditSafe`, `.leakInputs`, `.varTime`) in `.traced` vs. `.erased` modes, `Term.switch`
     and `Term.unreachable`, and `Op.storeExcl` consuming `A.exclFuel` with `Bool` status
     branching.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.V4.RefinementTests

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Negative Static Well-Formedness Checks (`= false := by decide`) -/

/-- Sample pure-island metadata table registering `RawId` `0` (`.ditSafe`), `1` (`.leakInputs`),
    and `2` (`.varTime`), each returning `[.int .w64]`. -/
@[expose] def testRawTable (r : RawId) : Option (RawEffect × RawTiming × List Ty) :=
  if r == 0 then some (.pureDet, .ditSafe, [.int .w64])
  else if r == 1 then some (.pureDet, .leakInputs, [.int .w64])
  else if r == 2 then some (.pureDet, .varTime, [.int .w64])
  else none

/-- Sample calling-convention signature table:
    - `0`: `([.int .w64, .int .w64], [.int .w64])`
    - `1`: `([.int .w64], [.int .w64])`
    - `2`: `([.v128, .v128], [.v128])` -/
@[expose] def testCcSig (cc : CallConvId) : Option (List Ty × List Ty) :=
  if cc == 0 then some ([.int .w64, .int .w64], [.int .w64])
  else if cc == 1 then some ([.int .w64], [.int .w64])
  else if cc == 2 then some ([.v128, .v128], [.v128])
  else none

theorem wf_accepts_insertBits_in_range :
    (CorePureOp.insertBits .w64 56 8).wf = true := by decide

theorem wf_rejects_insertBits_oob :
    (CorePureOp.insertBits .w64 60 8).wf = false := by decide

theorem fnWf_accepts_insertBits_in_range :
    V4Fn.wf testRawTable testCcSig
      { cc := 0
        blocks := [{
          params := [.int .w64, .int .w64]
          ops := [.pure (.insertBits .w64 56 8) [0, 1]]
          term := .ret [0]
        }] } = true := by decide

theorem fnWf_rejects_insertBits_oob :
    V4Fn.wf testRawTable testCcSig
      { cc := 0
        blocks := [{
          params := [.int .w64, .int .w64]
          ops := [.pure (.insertBits .w64 60 8) [0, 1]]
          term := .ret [0]
        }] } = false := by decide

theorem wf_accepts_insertLane128_in_range :
    (CorePureOp.insertLane128 112 16).wf = true := by decide

theorem wf_rejects_insertLane128_oob :
    (CorePureOp.insertLane128 120 16).wf = false := by decide

theorem fnWf_rejects_insertLane128_oob :
    V4Fn.wf testRawTable testCcSig
      { cc := 2
        blocks := [{
          params := [.v128, .v128]
          ops := [.pure (.insertLane128 120 16) [0, 1]]
          term := .ret [0]
        }] } = false := by decide

theorem wf_rejects_zext_narrowing :
    (CorePureOp.zext .w64 .w32).wf = false := by decide

theorem wf_rejects_sext_narrowing :
    (CorePureOp.sext .w64 .w32).wf = false := by decide

theorem wf_rejects_trunc_widening :
    (CorePureOp.trunc .w8 .w64).wf = false := by decide

theorem fnWf_accepts_registered_isaRaw :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        blocks := [{
          params := [.int .w64]
          ops := [.isaRaw 0 [0]]
          term := .ret [0]
        }] } = true := by decide

theorem fnWf_rejects_unregistered_isaRaw :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        blocks := [{
          params := [.int .w64]
          ops := [.isaRaw 99 [0]]
          term := .ret [0]
        }] } = false := by decide

theorem fnWf_accepts_syscall_six_args :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        blocks := [{
          params := [.int .w64]
          ops := [.syscall 0 [0, 0, 0, 0, 0, 0]]
          term := .ret [0]
        }] } = true := by decide

theorem fnWf_rejects_syscall_five_args :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        blocks := [{
          params := [.int .w64]
          ops := [.syscall 0 [0, 0, 0, 0, 0]]
          term := .ret [0]
        }] } = false := by decide

theorem fnWf_accepts_assert_bool :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        blocks := [{
          params := [.int .w64]
          ops := [.pure (.constBool true) [], .assert 0]
          term := .ret [1]
        }] } = true := by decide

theorem fnWf_rejects_assert_non_bool :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        blocks := [{
          params := [.int .w64]
          ops := [.assert 0]
          term := .ret [0]
        }] } = false := by decide

theorem fnWf_rejects_allocaAddr_empty_allocas :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        allocas := []
        blocks := [{
          params := [.int .w64]
          ops := [.pure (.allocaAddr 0 0) []]
          term := .ret [0]
        }] } = false := by decide

theorem fnWf_rejects_allocaAddr_oob :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        allocas := [{ size := 8, align := 8 }]
        blocks := [{
          params := [.int .w64]
          ops := [.pure (.allocaAddr 1 0) []]
          term := .ret [0]
        }] } = false := by decide

theorem fnWf_accepts_allocaAddr_in_bounds :
    V4Fn.wf testRawTable testCcSig
      { cc := 1
        allocas := [{ size := 16, align := 8 }]
        blocks := [{
          params := [.int .w64]
          ops := [.pure (.allocaAddr 0 8) []]
          term := .ret [0]
        }] } = true := by decide

/-! ## 2. Carry/Borrow Polarity & Bitfield Algebraic Checks -/

theorem adc_concrete_checks :
    evalAdc .w8 0x10#8 0x20#8 false = 0x30#8 ∧
    evalAdc .w8 0x10#8 0x20#8 true = 0x31#8 ∧
    evalAdc .w8 0xFF#8 0x00#8 true = 0x00#8 ∧
    evalAdcCarry .w8 0xFF#8 0x00#8 false = false ∧
    evalAdcCarry .w8 0xFF#8 0x00#8 true = true ∧
    evalAdcCarry .w8 0x80#8 0x80#8 false = true ∧
    evalAdcOvf .w8 0x7F#8 0x00#8 false = false ∧
    evalAdcOvf .w8 0x7F#8 0x00#8 true = true ∧
    evalAdcOvf .w8 0x80#8 0x80#8 false = true := by
  decide

theorem sbb_concrete_checks :
    evalSbb .w8 0x10#8 0x05#8 false = 0x0B#8 ∧
    evalSbb .w8 0x10#8 0x05#8 true = 0x0A#8 ∧
    evalSbb .w8 0x00#8 0x00#8 true = 0xFF#8 ∧
    evalSbbBorrow .w8 0x00#8 0x00#8 false = false ∧
    evalSbbBorrow .w8 0x00#8 0x00#8 true = true ∧
    evalSbbBorrow .w8 0x05#8 0x06#8 false = true ∧
    evalSbbBorrow .w8 0x05#8 0x05#8 true = true ∧
    evalSbbOvf .w8 0x80#8 0x00#8 false = false ∧
    evalSbbOvf .w8 0x80#8 0x00#8 true = true ∧
    evalSbbOvf .w8 0x7F#8 0xFF#8 false = true := by
  decide

theorem evalCorePureOp_parity_and_select_checks :
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .parity8 [.int .w8 0x00#8] = .bool true ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .parity8 [.int .w8 0x03#8] = .bool true ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .parity8 [.int .w8 0x07#8] = .bool false ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.select (.int .w64))
      [.bool true, .int .w64 0xAAAA#64, .int .w64 0xBBBB#64] = .int .w64 0xAAAA#64 ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.select (.int .w64))
      [.bool false, .int .w64 0xAAAA#64, .int .w64 0xBBBB#64] = .int .w64 0xBBBB#64 := by
  simp only [evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD, Val.asInt_int, Val.asBool, Val.ty, Bool.false_eq_true, ↓reduceIte,
    Val.bool.injEq, true_and]
  decide

theorem evalCorePureOp_bit_ops_checks :
    bvBswap .w16 0x1234#16 = 0x3412#16 ∧
    bvBswap .w32 0x12345678#32 = 0x78563412#32 ∧
    bvBswap .w64 0x0102030405060708#64 = 0x0807060504030201#64 ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.un .bswap .w32)
      [.int .w32 0x12345678#32] = .int .w32 0x78563412#32 ∧
    bvRbit 0x01#8 = 0x80#8 ∧
    bvRbit 0xB4#8 = 0x2D#8 ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.un .rbit .w8)
      [.int .w8 0xB4#8] = .int .w8 0x2D#8 ∧
    bvClz 0x00#8 = 8 ∧
    bvClz 0x10#8 = 3 ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.un .clz .w8)
      [.int .w8 0x10#8] = .int .w8 3#8 ∧
    bvCtz 0x00#8 = 8 ∧
    bvCtz 0x18#8 = 3 ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.un .ctz .w8)
      [.int .w8 0x18#8] = .int .w8 3#8 ∧
    bvPopcnt 0x00#8 = 0 ∧
    bvPopcnt 0xA5#8 = 4 ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.un .popcnt .w8)
      [.int .w8 0xA5#8] = .int .w8 4#8 := by
  simp only [evalCorePureOp, evalUnOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD,
    Val.asInt_int, Val.int.injEq, true_and, heq_eq_eq]
  decide

theorem symbolic_sbb_inverted_carry (w : W) (a b : BitVec w.bits) (cFlag : Bool) :
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.sbb w)
      [.int w a, .int w b, .bool (!cFlag)] =
    .int w (a + ~~~b + BitVec.ofNat w.bits (if cFlag then 1 else 0)) := by
  simp only [evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD, Val.asInt_int, Val.asBool, evalSbb_not_carry]

theorem symbolic_insertBits_low_truncs
    (base : BitVec 64) (b : BitVec 8) (h : BitVec 16) (v : BitVec 32) :
    (bvInsertBits 0 8 base (b.zeroExtend 64)).truncate 8 = b ∧
    (bvInsertBits 0 16 base (h.zeroExtend 64)).truncate 16 = h ∧
    (bvInsertBits 0 32 base (v.zeroExtend 64)).truncate 32 = v :=
  ⟨trunc_w8_insertBits_low8 base b,
   trunc_w16_insertBits_low16 base h,
   trunc_w32_insertBits_low32 base v⟩

/-! ## 3. Polymorphic `FnRefines` & `LeakModel` Tests -/

/-- Three-stage bitfield-folding refinement fixture:
    `fnFold2` inserts an 8-bit value into the low byte of a 64-bit register then truncates back
    to 8 bits; `fnFold1` drops the `insertBits`; `fnFold0` drops the round-trip `zext`/`trunc`. -/
@[expose] def fnFold2 : V4Fn :=
  { cc := 0
    blocks := [{
      params := [.int .w64, .int .w8]
      ops := [
        .pure (.zext .w8 .w64) [0],
        .pure (.insertBits .w64 0 8) [2, 0],
        .pure (.trunc .w64 .w8) [0]
      ]
      term := .ret [0]
    }] }

@[expose] def fnFold1 : V4Fn :=
  { cc := 0
    blocks := [{
      params := [.int .w64, .int .w8]
      ops := [
        .pure (.zext .w8 .w64) [0],
        .pure (.trunc .w64 .w8) [0]
      ]
      term := .ret [0]
    }] }

@[expose] def fnFold0 : V4Fn :=
  { cc := 0
    blocks := [{
      params := [.int .w64, .int .w8]
      ops := [.pure (.trunc .w8 .w8) [0]]
      term := .ret [0]
    }] }

private theorem fold2_refines_fold1 {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) :
    FnRefines A lm ctx hPers fnFold2 fnFold1 := by
  apply FnRefines.of_block_equiv A lm ctx hPers (fnHi := fnFold2) (fnLo := fnFold1) rfl
  · intro blkId hNone
    cases blkId with
    | zero => simp [fnFold2] at hNone
    | succ n => simp [fnFold1]
  · intro blkId bHi hSome
    cases blkId with
    | zero =>
        simp only [fnFold2, List.getElem?_cons_zero, Option.some.injEq] at hSome
        subst hSome
        refine ⟨fnFold1.blocks[0], by rfl, ?_⟩
        intro envCtx cfg ab onExit jump post tailPost args
        simp only [fnFold1, List.getElem_cons_zero, wpOps, wpOp, wpTerm, evalCorePureOp,
          envGetList, envGet, argAt, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD, Val.asInt_int, W.bits,
          trunc_w8_insertBits_low8]
        have hTrunc : ∀ x : BitVec 8, (x.zeroExtend 64).truncate 8 = x := by
          intro x
          apply BitVec.eq_of_toNat_eq
          simp
        rw [hTrunc]
        exact A.logic.entails_refl _
    | succ n =>
        simp [fnFold2] at hSome

private theorem fold1_refines_fold0 {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) :
    FnRefines A lm ctx hPers fnFold1 fnFold0 := by
  apply FnRefines.of_block_equiv A lm ctx hPers (fnHi := fnFold1) (fnLo := fnFold0) rfl
  · intro blkId hNone
    cases blkId with
    | zero => simp [fnFold1] at hNone
    | succ n => simp [fnFold0]
  · intro blkId bHi hSome
    cases blkId with
    | zero =>
        simp only [fnFold1, List.getElem?_cons_zero, Option.some.injEq] at hSome
        subst hSome
        refine ⟨fnFold0.blocks[0], by rfl, ?_⟩
        intro envCtx cfg ab onExit jump post tailPost args
        simp only [fnFold0, List.getElem_cons_zero, wpOps, wpOp, wpTerm, evalCorePureOp,
          envGetList, envGet, argAt, List.map, List.getD, List.getElem?_cons_zero,
          Option.getD, Val.asInt_int, W.bits]
        have hTrunc : ∀ x : BitVec 8, (x.zeroExtend 64).truncate 8 = x := by
          intro x
          apply BitVec.eq_of_toNat_eq
          simp
        have hId : ∀ x : BitVec 8, x.truncate 8 = x := by
          intro x
          apply BitVec.eq_of_toNat_eq
          simp
        rw [hTrunc, hId]
        exact A.logic.entails_refl _
    | succ n =>
        simp [fnFold1] at hSome

/-- Polymorphic 3-function refinement chain `fnFold2 ⊑ fnFold1 ⊑ fnFold0` combining
    `FnRefines.refl`, `FnRefines.trans`, and `FnRefines.weaken_ctx` under any `V4Arch` and
    `LeakModel`. -/
theorem fnRefines_three_fn_chain {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    {ctx1 ctx2 : Prop_} (hPers1 : A.logic.Persistent ctx1) (hPers2 : A.logic.Persistent ctx2)
    (hCtx : A.logic.Entails ctx2 ctx1) :
    FnRefines A lm ctx2 hPers2 fnFold2 fnFold0 := by
  have h22 : FnRefines A lm ctx1 hPers1 fnFold2 fnFold2 :=
    FnRefines.refl A lm ctx1 hPers1 fnFold2
  have h21 : FnRefines A lm ctx1 hPers1 fnFold2 fnFold1 :=
    FnRefines.trans h22 (fold2_refines_fold1 A lm ctx1 hPers1)
  have h20 : FnRefines A lm ctx1 hPers1 fnFold2 fnFold0 :=
    FnRefines.trans h21 (fold1_refines_fold0 A lm ctx1 hPers1)
  exact FnRefines.weaken_ctx hCtx h20

/-- Generic polymorphic chaining combinator for any 3 functions `fn2 ⊑ fn1 ⊑ fn0`. -/
theorem fnRefines_chain_generic {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    {ctx1 ctx2 : Prop_} {hPers1 : A.logic.Persistent ctx1} {hPers2 : A.logic.Persistent ctx2}
    {fn2 fn1 fn0 : V4Fn}
    (hCtx : A.logic.Entails ctx2 ctx1)
    (h21 : FnRefines A lm ctx1 hPers1 fn2 fn1)
    (h10 : FnRefines A lm ctx1 hPers1 fn1 fn0) :
    FnRefines A lm ctx2 hPers2 fn2 fn0 :=
  FnRefines.weaken_ctx hCtx
    (FnRefines.trans (FnRefines.trans (FnRefines.refl A lm ctx1 hPers1 fn2) h21) h10)

/-- Integer division produces zero leakage obligation in `.erased` mode (`wpOp_pure_erased_eq`),
    while `.traced` mode emits an explicit `.divOp` leakage event. -/
theorem wpOp_div_erased_zero_leak {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : W) (args : List VarId) (env : List Val) (k : List Val → Prop_) :
    wpOp A .erased envCtx cfg ab onExit (.pure (.bin .udiv w) args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) (.bin .udiv w) (envGetList env args) :: env) :=
  wpOp_pure_erased_eq A envCtx cfg ab onExit (.bin .udiv w) args env k

theorem wpOp_div_traced_emits_divOp {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : W) (args : List VarId) (env : List Val) (k : List Val → Prop_) :
    let argVals := envGetList env args
    let a64 := ((argAt argVals 0).asInt w).zeroExtend 64
    let b64 := ((argAt argVals 1).asInt w).zeroExtend 64
    let v := evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) (.bin .sdiv w) argVals
    wpOp A .traced envCtx cfg ab onExit (.pure (.bin .sdiv w) args) env k =
      A.logic.sepConj (A.emitLeak .traced (.divOp w true a64 b64)) (k (v :: env)) := by
  rfl

/-- `Op.isaRaw` with `.ditSafe` has zero leak obligation in both `.traced` and `.erased` modes. -/
theorem wpOp_isaRaw_ditSafe_zero_leak {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (id : RawId) (eff : RawEffect) (retTys : List Ty) (args : List VarId) (env : List Val)
    (k : List Val → Prop_)
    (hTab : A.rawTable id = some (eff, .ditSafe, retTys)) :
    wpOp A lm envCtx cfg ab onExit (.isaRaw id args) env k =
      A.logic.sepForallT fun outs : List Val =>
        A.logic.sepImp
          (A.logic.pure (A.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length))
          (k (outs.reverse ++ env)) := by
  simp only [wpOp, hTab, A.logic.emp_sepConj]

/-- `Op.isaRaw` with `.leakInputs` emits `LeakEvent.rawInputs` in `.traced` mode and collapses
    to zero leak obligation in `.erased` mode. -/
theorem wpOp_isaRaw_leakInputs_traced_vs_erased {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (id : RawId) (eff : RawEffect) (retTys : List Ty) (args : List VarId) (env : List Val)
    (k : List Val → Prop_)
    (hTab : A.rawTable id = some (eff, .leakInputs, retTys)) :
    let body := A.logic.sepForallT fun outs : List Val =>
      A.logic.sepImp
        (A.logic.pure (A.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length))
        (k (outs.reverse ++ env))
    wpOp A .traced envCtx cfg ab onExit (.isaRaw id args) env k =
      A.logic.sepConj (A.emitLeak .traced (.rawInputs id (envGetList env args))) body ∧
    wpOp A .erased envCtx cfg ab onExit (.isaRaw id args) env k = body := by
  constructor
  · simp only [wpOp, hTab]
  · simp only [wpOp, hTab, A.emitLeak_erased, A.logic.emp_sepConj]

/-- `Op.isaRaw` with `.varTime` emits fail-closed `LeakEvent.rawVarTime` in `.traced` mode and
    collapses to zero leak obligation in `.erased` mode. -/
theorem wpOp_isaRaw_varTime_traced_vs_erased {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (id : RawId) (eff : RawEffect) (retTys : List Ty) (args : List VarId) (env : List Val)
    (k : List Val → Prop_)
    (hTab : A.rawTable id = some (eff, .varTime, retTys)) :
    let body := A.logic.sepForallT fun outs : List Val =>
      A.logic.sepImp
        (A.logic.pure (A.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length))
        (k (outs.reverse ++ env))
    wpOp A .traced envCtx cfg ab onExit (.isaRaw id args) env k =
      A.logic.sepConj (A.emitLeak .traced (.rawVarTime id)) body ∧
    wpOp A .erased envCtx cfg ab onExit (.isaRaw id args) env k = body ∧
    ¬ (LeakEvent.rawVarTime id).preservesCT := by
  refine ⟨?_, ?_, LeakEvent.not_preservesCT_rawVarTime id⟩
  · simp only [wpOp, hTab]
  · simp only [wpOp, hTab, A.emitLeak_erased, A.logic.emp_sepConj]

/-- Unregistered `Op.isaRaw` fails closed to `pure False`. -/
theorem wpOp_isaRaw_unregistered_false {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (id : RawId) (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (hNone : A.rawTable id = none) :
    wpOp A lm envCtx cfg ab onExit (.isaRaw id args) env k = A.logic.pure False := by
  simp only [wpOp, hNone]

/-- `Term.switch` dispatches in-bounds arms (emitting `.switchArm` in `.traced` mode and zero
    leakage in `.erased` mode), fails closed to `pure False` when out of bounds with `none`,
    and `Term.unreachable` always reduces to `pure False`. -/
theorem wpTerm_switch_in_bounds_traced_vs_erased {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (scrut : VarId) (arms : List (BlockId × List VarId))
    (defTgt : Option (BlockId × List VarId)) (env : List Val)
    (tgt : BlockId) (armArgs : List VarId)
    (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs)) :
    wpTerm A .traced envCtx blkId jump post tailPost (.switch scrut arms defTgt) env =
      A.logic.sepConj
        (A.emitLeak .traced (.switchArm blkId (envGet env scrut).asNat))
        (jump tgt (envGetList env armArgs)) ∧
    wpTerm A .erased envCtx blkId jump post tailPost (.switch scrut arms defTgt) env =
      jump tgt (envGetList env armArgs) := by
  constructor
  · simp only [wpTerm, hArm]
  · simp only [wpTerm, hArm, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpTerm_switch_oob_none_false {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (scrut : VarId) (arms : List (BlockId × List VarId)) (env : List Val)
    (hNone : arms[(envGet env scrut).asNat]? = none) :
    wpTerm A lm envCtx blkId jump post tailPost (.switch scrut arms none) env =
      A.logic.pure False := by
  simp only [wpTerm, hNone]

theorem wpTerm_switch_oob_some_default {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (scrut : VarId) (arms : List (BlockId × List VarId))
    (defBlk : BlockId) (defArgs : List VarId) (env : List Val)
    (hNone : arms[(envGet env scrut).asNat]? = none) :
    wpTerm A .traced envCtx blkId jump post tailPost (.switch scrut arms (some (defBlk, defArgs))) env =
      A.logic.sepConj
        (A.emitLeak .traced (.switchArm blkId (envGet env scrut).asNat))
        (jump defBlk (envGetList env defArgs)) ∧
    wpTerm A .erased envCtx blkId jump post tailPost (.switch scrut arms (some (defBlk, defArgs))) env =
      jump defBlk (envGetList env defArgs) := by
  constructor
  · simp only [wpTerm, hNone]
  · simp only [wpTerm, hNone, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpTerm_unreachable_false {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (env : List Val) :
    wpTerm A lm envCtx blkId jump post tailPost .unreachable env = A.logic.pure False :=
  rfl

/-- `Op.storeExcl` consumes `A.exclFuel fuel` for some `fuel : Nat`, emits `.memWrite`, and
    branches universally on the `Bool` commit status (`true` writes `Val.encodeLE w v` and pushes
    `.bool true`; `false` gives `0 < fuel` + `A.exclFuel (fuel - 1)`, preserves `oldBs`, and
    pushes `.bool false`). -/
theorem wpOp_storeExcl_requires_exclFuel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit (.storeExcl w ord addr val) env k)
      (A.logic.sepExistsT A.exclFuel) :=
  A.logic.sepExistsT_elim fun fuel =>
    A.logic.entails_trans (A.logic.sepConj_elim_left (A.exclFuel fuel) _)
      (A.logic.sepExistsT_intro A.exclFuel fuel)

theorem wpOp_storeExcl_init_branch {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → Prop_)
    (fuel : Nat) (oldBs : List (BitVec 8)) (hLen : oldBs.length = w.bytes)
    (hSucc : A.logic.Entails
      (A.logic.ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val)))
      (k (.bool true :: env)))
    (hFail : 0 < fuel → A.logic.Entails
      (A.logic.sepConj (A.exclFuel (fuel - 1)) (A.logic.ptsTo (envGet env addr).as64 .full oldBs))
      (k (.bool false :: env))) :
    A.logic.Entails
      (A.logic.sepConj (A.exclFuel fuel)
        (A.logic.sepConj (A.emitLeak lm (.memWrite (envGet env addr).as64 w))
          (A.logic.ptsTo (envGet env addr).as64 .full oldBs)))
      (wpOp A lm envCtx cfg ab onExit (.storeExcl w ord addr val) env k) := by
  let L := A.logic
  let a := (envGet env addr).as64
  let v := envGet env val
  refine L.entails_trans ?_ (L.sepExistsT_intro _ fuel)
  refine L.sepConj_mono (L.entails_refl (A.exclFuel fuel)) ?_
  refine L.sepConj_mono (L.entails_refl (A.emitLeak lm (.memWrite a w))) ?_
  refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ oldBs)
  refine L.pure_sepConj_intro_left hLen ?_
  have hBranches : L.Entails L.emp
      (L.sepForallT fun succeeded : Bool =>
        if succeeded then
          L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env))
        else
          L.sepImp (L.pure (0 < fuel))
            (L.sepImp (A.exclFuel (fuel - 1))
              (L.sepImp (L.ptsTo a .full oldBs) (k (.bool false :: env))))) := by
    refine L.sepForallT_intro fun succeeded => ?_
    cases succeeded with
    | true =>
        refine L.sepImp_intro ?_
        rw [L.emp_sepConj]
        exact hSucc
    | false =>
        refine L.sepImp_intro ?_
        rw [L.sepConj_comm]
        refine L.pure_sepConj_elim_left fun hPos => ?_
        exact L.sepImp_intro (L.sepImp_intro (by
          rw [L.emp_sepConj]
          exact hFail hPos))
  have hAddEmp : L.Entails (L.ptsTo a .full oldBs)
      (L.sepConj (L.ptsTo a .full oldBs) L.emp) := by
    rw [L.sepConj_comm, L.emp_sepConj]
    exact L.entails_refl _
  exact L.entails_trans hAddEmp (L.sepConj_mono (L.entails_refl _) hBranches)

theorem wpOp_storeExcl_uninit_branch {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → Prop_)
    (fuel : Nat)
    (hSucc : A.logic.Entails
      (A.logic.ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val)))
      (k (.bool true :: env)))
    (hFail : 0 < fuel → A.logic.Entails
      (A.logic.sepConj (A.exclFuel (fuel - 1)) (A.logic.ptsToUninit (envGet env addr).as64 w.bytes))
      (k (.bool false :: env))) :
    A.logic.Entails
      (A.logic.sepConj (A.exclFuel fuel)
        (A.logic.sepConj (A.emitLeak lm (.memWrite (envGet env addr).as64 w))
          (A.logic.ptsToUninit (envGet env addr).as64 w.bytes)))
      (wpOp A lm envCtx cfg ab onExit (.storeExcl w ord addr val) env k) := by
  let L := A.logic
  let a := (envGet env addr).as64
  let v := envGet env val
  refine L.entails_trans ?_ (L.sepExistsT_intro _ fuel)
  refine L.sepConj_mono (L.entails_refl (A.exclFuel fuel)) ?_
  refine L.sepConj_mono (L.entails_refl (A.emitLeak lm (.memWrite a w))) ?_
  refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
  have hBranches : L.Entails L.emp
      (L.sepForallT fun succeeded : Bool =>
        if succeeded then
          L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env))
        else
          L.sepImp (L.pure (0 < fuel))
            (L.sepImp (A.exclFuel (fuel - 1))
              (L.sepImp (L.ptsToUninit a w.bytes) (k (.bool false :: env))))) := by
    refine L.sepForallT_intro fun succeeded => ?_
    cases succeeded with
    | true =>
        refine L.sepImp_intro ?_
        rw [L.emp_sepConj]
        exact hSucc
    | false =>
        refine L.sepImp_intro ?_
        rw [L.sepConj_comm]
        refine L.pure_sepConj_elim_left fun hPos => ?_
        exact L.sepImp_intro (L.sepImp_intro (by
          rw [L.emp_sepConj]
          exact hFail hPos))
  have hAddEmp : L.Entails (L.ptsToUninit a w.bytes)
      (L.sepConj (L.ptsToUninit a w.bytes) L.emp) := by
    rw [L.sepConj_comm, L.emp_sepConj]
    exact L.entails_refl _
  exact L.entails_trans hAddEmp (L.sepConj_mono (L.entails_refl _) hBranches)

end ProofLib.Core.Testing.V4.RefinementTests
