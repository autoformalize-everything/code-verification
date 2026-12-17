/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Sep.Tactics
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V5 Iter-2 Multi-Function, Recursion, & Tier-0/1 Ergonomics Regression Tests

Covers every ProofLib V5 Iter-2 upgrade:
1. FP-relative two's-complement negative offset folding (`(base + 48#64) + (-20#64)` → `base + 28#64`).
2. Byte-0 `.w8` projection from `ptsToU64` (`ldrb`), general-width slice `.w32` loads, native exact
   `ptsToUninit`/`ptsToU64` stores, and scalar `ptsToU64` reclamation inside `prog_reclaim`.
3. `prog_steps` multi-block `Term.br` stepping, `prog_steps_block` trailing-`Term.br` continuation,
   fast `Term.switch` dispatch, and `MidBlockCtx.wpBlk` transparent reduction.
4. `prog_ext_call!` auto-resolving `Arm64EnvCtx.withCall` chains, `=> _` / `=> r0` / `=> r0 r1`
   return unpacking, `sret` (`V4CallSpec.ofCallSpecSret` / `mkV4SretSpec`), automatic persistent
   `.rodata` duplication (`IsPersistent`), and `prog_materialize`.
5. Depth-indexed self-recursion with non-zero stack frame (`wpProgCallN` + `arm64_wpProgCallN_rec_gen`
   + `Arm64ProgLinkedDepth` + `abiCallOk_of_wpProgCallN_noTpidr`).
6. Tier-1 `funcm_load` on `ptsToU64` (exact `.w64` & byte-0 `.w8`) and slice `.w32`,
   `BufCell.write_uninit_w64_*`, and `buf_enter` under concrete `ite`.
7. Multi-entrypoint `Arm64ExtSound` / `arm64ProgLinked_add` / `sret` /
   `abiCallOk_of_funcIR_buf_noTpidr_gpr` export surface.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.VevalIter2Tests

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## 1. FP-Relative Negative-Offset Folding, Byte-0 `ptsToU64` `ldrb`, Slice `.w32` Load, & `prog_reclaim` -/

private def fnFpNegAndLoads : V4Fn where
  cc := 0
  allocas := [{ size := 64, align := 8 }]
  entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w64]
       ops :=
         [ .pure (.allocaAddr 0 48) [],
           .pure (.const .w64 0xffffffffffffffec#64) [],
           .pure (.bin .add .w64) [1, 0],                -- ab 0 + 28#64 (env: [ab0+28, -20, ab0+48, buf, v])
           .store .w64 0 4,                              -- store v into uninit slot at ab 0 + 28#64
           .load .w8 4,                                  -- byte-0 ldrb from ptsToU64 at v (env: [b0, ...])
           .pure (.const .w64 4#64) [],                  -- env: [4, b0, ab0+28, -20, ab0+48, buf, v]
           .pure (.bin .add .w64) [5, 0],                -- buf + 4#64
           .load .w32 0 ]                                -- w32 slice load from buf at off 4 (env: [w32, buf+4, 4, b0, ...])
       term := .ret [0, 3] }]

private def baseEnv : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun s => 0x2000#64 + BitVec.ofNat 64 (s * 0x40))
    (arm64CallConvTableOf
      [(0, aapcs64CallConv 2 2 0 0 false),
       (1, aapcs64CallConv 2 1 0 0 false),
       (2, aapcs64Sret 1),
       (3, aapcs64CallConv 1 1 0 0 false)])

private def progFpNeg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnFpNegAndLoads, cc := 0 }

theorem test_fp_neg_offset_byte0_slice_and_reclaim (onExit : ProcessOutcome → Prop)
    (v : BitVec 64) (buf : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 8) :
    (ptsToU64 v .full 0x1122334455667788#64 ∗ ptsTo buf .full bs) ⊢
      wpProgCall arm64V4Arch .erased progFpNeg baseEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 [.int .w64 v, .int .w64 buf]
        (fun rets =>
          ⌜rets = [Val.decodeLE .w32 ((bs.drop 4).take 4), .int .w8 0x88#8]⌝ ∗
          ptsToU64 v .full 0x1122334455667788#64 ∗ ptsTo buf .full bs) := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [28, 8, 28]
  prog_steps_block
  prog_reclaim
  refine pure_sepConj_intro_left rfl ?_
  sep_perm

/-! ## 2. `prog_steps` Multi-Block `Term.br`, Fast `Term.switch`, & `MidBlockCtx.wpBlk` -/

private def fnBrSwitch : V4Fn where
  cc := 3; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64]
       ops := [.pure (.const .w64 0#64) []]
       term := .switch 0 [(1, [1]), (2, [1])] (some (3, [1])) },
     { params := [.int .w64]
       ops := [.pure (.const .w64 10#64) [], .pure (.bin .add .w64) [1, 0]]
       term := .br 2 [0] },
     { params := [.int .w64]
       ops := [.pure (.const .w64 5#64) [], .pure (.bin .add .w64) [1, 0]]
       term := .ret [0] },
     { params := [.int .w64], ops := [], term := .ret [0] }]

private def progBrSwitch : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnBrSwitch, cc := 3 }

theorem test_switch_multibr_and_midBlockCtx (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    let ctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := progBrSwitch, ext := baseEnv, cfg := { tlsBase := 0#64 },
        onExit := fun o _ => onExit o, fn := fnBrSwitch, ab := ab,
        post := fun rets => ⌜rets = [.int .w64 (x + 15#64)]⌝ }
    emp ⊢ ctx.wpBlk 0 [.int .w64 x] := by
  intro ctx
  prog_steps
  exact pure_intro rfl

/-! ## 3. `prog_ext_call!` With Auto-`withCall`, `=>` Return Unpacking, `sret`, Persistent `.rodata`, & `prog_materialize` -/

private def extAdd2Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => match xs with
      | [ro, _] => ptsTo ro .discarded [1#8, 2#8]
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, y], [r0] => ⌜r0 = y + 3#64⌝
      | _, _ => ⌜False⌝)

private def extPairSpec : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 2
    (fun _ => emp)
    (fun xs rs => match xs, rs with
      | [a, b], [r0, r1] => ⌜r0 = a + 1#64 ∧ r1 = b + 2#64⌝
      | _, _ => ⌜False⌝)

private def sretCallSpec (sn : Nat) : CallSpec where
  sig := CallSig.sret 1 sn .sysv
  pre xs := match xs with
    | [.gpr outPtr, .gpr _] => ptsToUninit outPtr 8
    | _ => ⌜False⌝
  post xs _ := match xs with
    | [.gpr outPtr, .gpr v] => ptsToU64 outPtr .full (v + 7#64)
    | _ => ⌜False⌝

private def extSretSpec (sn : Nat) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecSret 2 1 (sretCallSpec sn)

private def multiExtEnv (sn : Nat) : Arm64EnvCtx :=
  ((baseEnv.withCall 10 1 extAdd2Spec).withCall 11 0 extPairSpec).withCall 12 2 (extSretSpec sn)

private def fnMultiExt : V4Fn where
  cc := 1; allocas := [{ size := 8, align := 8 }]; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w64]
       ops :=
         [ .call 10 1 [1, 0],             -- env=[x, ro]: args=[ro, x] -> pushes r1 (env=[r1, x, ro])
           .call 10 1 [2, 0],             -- args=[ro, r1] -> pushes r2 (env=[r2, r1, x, ro])
           .call 11 0 [0, 1],             -- args=[r2, r1] -> pushes p1, p0 (env=[p1, p0, r2, r1, x, ro])
           .pure (.allocaAddr 0 0) [],    -- pushes ab 0 (env=[ab0, p1, p0, ...])
           .call 12 2 [2, 0] ]            -- sret call: args=[p0, ab 0] -> returns []
       term := .br 1 [2] },               -- pass p0 to blk 1
     { params := [.int .w64]
       ops := [.pure (.allocaAddr 0 0) [], .load .w64 0, .pure (.bin .add .w64) [2, 0]]
       term := .ret [0] }]

private def progMultiExt : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnMultiExt, cc := 1 }

theorem test_prog_ext_call_withCall_as_pers_sret (onExit : ProcessOutcome → Prop)
    (sn : Nat) (ro x : BitVec 64) :
    ptsTo ro .discarded [1#8, 2#8] ⊢
      wpProgCall arm64V4Arch .erased progMultiExt (multiExtEnv sn) { tlsBase := 0#64 }
        (fun o _ => onExit o) 0 1 [.int .w64 ro, .int .w64 x]
        (fun rets =>
          ⌜rets = [.int .w64 ((x + 3#64 + 3#64 + 1#64) + (x + 3#64 + 3#64 + 1#64 + 7#64))]⌝ ∗
          ptsTo ro .discarded [1#8, 2#8]) := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8]
  prog_enter; prog_enter
  -- 1st external call: auto-resolves `withCall`, keeps persistent `ptsTo ro .discarded`, unpacks `r1`
  prog_ext_call! => r1
  refine pure_sepConj_elim_left fun hr1 => ?_; subst hr1
  -- 2nd external call: persistent `ptsTo ro .discarded` is STILL in the frame!
  prog_ext_call! => r2
  refine pure_sepConj_elim_left fun hr2 => ?_; subst hr2
  -- 3rd external call: 2-GPR return unpacked via `=> (p0, p1)`!
  prog_ext_call! => (p0, p1)
  refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_; subst hp0; subst hp1
  prog_pure_n 1
  -- 4th external call: `sret` (`aapcs64Sret 1`) unpacked via `=> _`!
  prog_ext_call! => _
  -- Trailing `Term.br 1 [2]`: `prog_steps_block` smoothly crosses into block 1 and steps it!
  prog_steps_block
  prog_reclaim
  sep_perm

/-- Test `prog_materialize` on a `ptsToUninit` atom before a call boundary. -/
theorem test_prog_materialize (onExit : ProcessOutcome → Prop) (p : BitVec 64)
    (hAfter : ∀ bs : List (BitVec 8), bs.length = 8 →
      (ptsTo p .full bs ∗ emp) ⊢
        wpProgCall arm64V4Arch .erased progMultiExt (multiExtEnv 0) { tlsBase := 0#64 }
          (fun o _ => onExit o) 0 1 [.int .w64 p, .int .w64 0#64] (fun _ => emp)) :
    (ptsToUninit p 8 ∗ emp) ⊢
      wpProgCall arm64V4Arch .erased progMultiExt (multiExtEnv 0) { tlsBase := 0#64 }
        (fun o _ => onExit o) 0 1 [.int .w64 p, .int .w64 0#64] (fun _ => emp) := by
  prog_materialize p
  intro bs hbs
  exact hAfter bs hbs

/-! ## 4. Depth-Indexed Self-Recursion With `frameSize > 0` (`wpProgCallN` + `Arm64ProgLinkedDepth`) -/

/-- Self-recursive countdown with a 16-byte local stack alloca (`frameSize > 0`). -/
private def fnRecSum : V4Fn where
  cc := 3
  allocas := [{ size := 16, align := 8 }]
  entry := 0
  blocks :=
    [{ params := [.int .w64]
       ops :=
         [ .pure (.allocaAddr 0 0) [],
           .store .w64 0 1,
           .pure (.const .w64 0#64) [],
           .pure (.cmp .eq .w64) [2, 0] ]
       term := .condBr 0 1 [] 2 [3] },
     { params := []
       ops := [.pure (.const .w64 0#64) []]
       term := .ret [0] },
     { params := [.int .w64]
       ops :=
         [ .pure (.const .w64 1#64) [],
           .pure (.bin .sub .w64) [1, 0],
           .call 0 3 [0],
           .pure (.allocaAddr 0 0) [],
           .load .w64 0,
           .pure (.bin .add .w64) [2, 0] ]
       term := .ret [0] }]

private def progRecSum : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnRecSum, cc := 3 }

private def triSum : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => BitVec.ofNat 64 (n + 1) + triSum n

theorem test_selfRec_frameSize_gt0_wpProgCallN (onExit : ProcessOutcome → Prop) :
    ∀ (d : Nat) (args : List Val),
      (⌜d < 2 ^ 64 ∧ args = [.int .w64 (BitVec.ofNat 64 d)]⌝ : SepProp) ⊢
        wpProgCallN arm64V4Arch .erased progRecSum baseEnv { tlsBase := 0#64 }
          (fun o _ => onExit o) (d + 1) 0 3 args
          (fun rets => ⌜rets = [.int .w64 (triSum d)]⌝) := by
  refine arm64_wpProgCallN_rec_gen
    (inv := fun d args => (⌜d < 2 ^ 64 ∧ args = [.int .w64 (BitVec.ofNat 64 d)]⌝ : SepProp))
    (post := fun d _ rets => ⌜rets = [.int .w64 (triSum d)]⌝) ?_
  intro d args ih
  refine pure_elim fun ⟨hd, hArgs⟩ => ?_; subst hArgs
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8]
  prog_steps_block
  cases d with
  | zero =>
      prog_branch_true
      prog_steps_block
      prog_reclaim
      exact pure_intro rfl
  | succ k =>
      have hNe : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro hEq
        have hToNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at hToNat
        omega
      prog_branch_false by exact hNe
      prog_steps_block
      have hSub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
          Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
        omega
      rw [hSub]
      have hIh := ih k [.int .w64 (BitVec.ofNat 64 k)] (Nat.lt_succ_self k)
      prog_call! hIh
      · exact ⟨by omega, rfl⟩
      · intro rets
        refine pure_sepConj_elim_left fun hRets => ?_; subst hRets
        prog_steps_block
        prog_reclaim
        refine pure_intro ?_
        congr 2
        simp [triSum]
        bv_omega

/-! ## 5. Tier-1 `funcm_load` (`ptsToU64` Exact & Byte-0, Slice `.w32`) & `BufCell.write_uninit_w64_*` -/

theorem test_funcm_load_ptsToU64_and_byte0_and_slice (onExit : ProcessOutcome → Prop)
    (p buf : BitVec 64) (v : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 8) :
    (ptsToU64 p .full v ∗ ptsTo buf .full bs) ⊢
      wpFuncM arm64V4Arch baseEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        (fun x => ⌜x = (Val.int .w8 (v.truncate 8), Val.decodeLE .w64 (AsmCore.leBytes64 v),
                        Val.decodeLE .w32 ((bs.drop 4).take 4))⌝ ∗
                  ptsToU64 p .full v ∗ ptsTo buf .full bs)
        (fun _ => emp)
        (.load .w8 p fun b0 =>
          .load .w64 p fun w64 =>
            .load .w32 (buf + 4#64) fun w32 =>
              .ret (b0, w64, w32)) := by
  funcm_load
  funcm_load
  funcm_load
  dsimp only [wpFuncM]
  refine pure_sepConj_intro_left rfl ?_
  sep_perm

theorem test_buf_write_uninit_w64 (base : BitVec 64) (x y : BitVec 64) :
    (BufCell.uninit base 16).write base .w64 (.int .w64 x) =
      some [.init base .full (Val.encodeLE .w64 (.int .w64 x)), .uninit (base + 8#64) 8] ∧
    (BufCell.uninit (base + 8#64) 8).write (base + 8#64) .w64 (.int .w64 y) =
      some [.init (base + 8#64) .full (Val.encodeLE .w64 (.int .w64 y))] :=
  ⟨BufCell.write_uninit_w64_zero_gt base 16 x (by decide) (by omega),
   BufCell.write_uninit_w64_zero_eq (base + 8#64) y⟩

/-! ## 6. Multi-Entrypoint `Arm64ExtSound` / `Arm64ProgLinked` / `Arm64ProgLinkedDepth` / `sret` Surface -/

example := @Arm64ProgLinkedDepth
example := @Arm64ProgLinkedDepthTpidr
example := @prog_link_depth_sound
example := @prog_link_depth_sound_tpidr
example := @arm64ProgLinkedDepth_single
example := @arm64ProgLinkedDepthTpidr_single
example := @abiCallOk_of_wpProgCallN_noTpidr
example := @fnSpecAt_of_wpProgCallN_noTpidr
example := @abiCallOk_of_wpProgCallN_tpidr
example := @fnSpecAt_of_wpProgCallN_tpidr
example := @arm64_wpProgCallN_rec_gen
example := @mkV4SretSpec
example := @V4CallSpec.ofCallSpecSret
example := @fnSpecAt_ofCallSpecSret
example := @fnSpecAt_of_abiCallOk_ofCallSpecSret
example := @wpProgOps_call_ext_sret
example := @wpProgOps_call_ext_sret_bupd
example := @wpProgOps_call_ext_gpr2
example := @wpProgOps_call_ext_gpr2_bupd
example := @wpProgTerm_tailCall_ext_gpr0
example := @wpProgTerm_tailCall_ext_gpr2
example := @Arm64ExtSound
example := @arm64ExtSound_empty
example := @arm64ExtSound_withCall
example := @arm64ExtSound_withCall_callSpec
example := @arm64ExtSound_withCall_sret
example := @fnSpecAt_of_abiCallOk_gpr
example := @arm64ExtSound_withCall_abiCallOk_gpr
example := @arm64ProgLinked_empty
example := @arm64ProgLinked_add
example := @arm64ProgLinkedTpidr_empty
example := @arm64ProgLinkedTpidr_add
example := @abiCallOk_of_funcIR_buf_noTpidr_gpr
example := @fnSpecAt_of_callSpec_funcIR_buf_noTpidr
example := @fnSpecAt_of_callSpec_singleMidFn_noTpidr
example := @fnSpecAt_of_callSpec_singleMidFn_tpidr

end ProofLib.Arm64.Testing.V5.VevalIter2Tests
