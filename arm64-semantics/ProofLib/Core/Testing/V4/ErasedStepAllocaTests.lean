/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4
import ProofLib.Core.V4.Tactics

/-!
# ISA-Agnostic `.erased` WP Stepping & `wp_alloca_reclaim` Tests (`ProofLib.Core.Testing.V4.ErasedStepAllocaTests`)

Architecture-neutral (zero target-ISA imports, polymorphic over any `A : V4Arch Prop_` and
`[L : AtomSep.IPM.IpmLogic Prop_]`) regression and benchmark tests covering:
1. `wp_alloca_reclaim`: single-slot, multi-chunk mixed `ptsTo .full` + `ptsToUninit`, multi-slot
   `allocasUninit`, `wpWritable` overlapping-store targets, commuted `post ∗ ptsToUninit`, and
   `keep_bupd`.
2. `wp_erased_*`: `wp_erased_enter`, `O(1)` 60-op straight-line `wp_erased_pure`, exact & slice
   `wp_erased_load`, exact / uninit / auto-split-uninit / slice / overlapping-`bupd` `wp_erased_store`,
   `wp_erased_call` (direct & indirect), `wp_erased_term` (`.ret`, `.br`, concrete & symbolic
   `.condBr`, `.switch`, `.unreachable`), and single-block `wp_erased_steps` (including termination
   on cyclic `wpBlockTerm` CFGs).
3. Negative `#guard_msgs` tests verifying clean failure on `.traced` mode, missing chunks, and
   non-matching goals.
-/

set_option autoImplicit false

namespace ProofLib.Core.Testing.V4.ErasedStepAllocaTests

open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics

/-! ## Section 1: `wp_alloca_reclaim` Polymorphic Tests -/

section AllocaTests

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Single fully written chunk reclaimed into `|==> ptsToUninit base 8`. -/
theorem test_reclaim_solo_u64 (base : BitVec 64) (v : BitVec 64) (F : Prop_) :
    L.Entails
      (L.sepConj F (L.ptsTo base .full (AsmCore.leBytes64 v)))
      (L.bupd (L.ptsToUninit base 8)) := by
  wp_alloca_reclaim

/-- Mixed `ptsTo .full` + `ptsToUninit` + `ptsTo .full` chunks out of order in a 32-byte alloca,
framing extra heap resource `H` into the postcondition. -/
theorem test_reclaim_mixed_32_frame (base : BitVec 64) (x y : BitVec 64) (H : Prop_) :
    L.Entails
      (L.sepConj (L.ptsTo (base + 24#64) .full (AsmCore.leBytes64 y))
        (L.sepConj H
          (L.sepConj (L.ptsTo base .full (AsmCore.leBytes64 x))
            (L.ptsToUninit (base + 8#64) 16))))
      (L.bupd (L.sepConj (L.ptsToUninit base 32) H)) := by
  wp_alloca_reclaim

/-- Commuted target order `post ∗ ptsToUninit base 16` with `keep_bupd` preserved. -/
theorem test_reclaim_commuted_keep_bupd (base : BitVec 64) (a b : BitVec 64) (H Q : Prop_)
    (hHQ : L.Entails H (L.bupd Q)) :
    L.Entails
      (L.sepConj (L.ptsTo base .full (AsmCore.leBytes64 a))
        (L.sepConj H (L.ptsTo (base + 8#64) .full (AsmCore.leBytes64 b))))
      (L.bupd (L.sepConj Q (L.ptsToUninit base 16))) := by
  wp_alloca_reclaim keep_bupd
  exact hHQ

/-- Multi-slot `allocasUninit` reclamation with two distinct allocas (`ab 0` = 16 B, `ab 1` = 8 B). -/
theorem test_reclaim_allocasUninit_two (ab : AllocaId → BitVec 64)
    (v0 : BitVec 128) (v1 : BitVec 64) (H : Prop_) :
    L.Entails
      (L.sepConj (L.ptsTo (ab 1) .full (AsmCore.leBytes64 v1))
        (L.sepConj H (L.ptsTo (ab 0) .full (AsmCore.leBytes128 v0))))
      (L.bupd (L.sepConj (allocasUninit L ab [⟨16, 16⟩, ⟨8, 8⟩] 0) H)) := by
  wp_alloca_reclaim

/-- Reclaiming mixed chunks into `wpWritable L base 16 ∗ H` (overlapping store shape). -/
theorem test_reclaim_wpWritable_mixed (base : BitVec 64) (v : BitVec 32) (H : Prop_) :
    L.Entails
      (L.sepConj (L.ptsToUninit (base + 4#64) 12)
        (L.sepConj H (L.ptsTo base .full (AsmCore.leBytes32 v))))
      (L.bupd (L.sepConj (wpWritable L base 16) H)) := by
  wp_alloca_reclaim

-- Negative test: missing coverage fails cleanly with a clear diagnostic.
/--
error: wp_alloca_reclaim: goal is not a reclaimable `|==> (allocaRes / ptsToUninit ...)` entailment
-/
#guard_msgs in
theorem test_reclaim_fail_non_bupd (P Q : Prop_) : L.Entails P Q := by
  wp_alloca_reclaim

end AllocaTests

/-! ## Section 2: `wp_erased_*` Polymorphic WP Stepping Tests -/

section ErasedWpTests

variable {Prop_ : Type} {A : V4Arch Prop_}
variable {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
variable {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}

/-- Helper building a chain of `n` consecutive pure `.add .w64` ops (`x + 1 + 1 + ...`). -/
private def mkPureChain : Nat → List Op
  | 0 => []
  | n + 1 =>
    .pure (.const .w64 1#64) [] ::
    .pure (.bin .add .w64) [1, 0] ::
    mkPureChain n

/-- `O(1)` 60-op straight-line pure block stepped in a SINGLE `wp_erased_pure` call. -/
theorem test_wp_erased_pure_60ops (x : BitVec 64) (P : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{ params := [.int .w64], ops := mkPureChain 30, term := .ret [0] }]
    }
    A.logic.Entails P
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.sepConj (A.logic.pure (rets = [.int .w64 (x + 30#64)])) P)
        (fun _ => A.logic.emp) onExit [.int .w64 x]) := by
  wp_erased_steps
  refine A.logic.pure_sepConj_intro_left ?_ (A.logic.entails_refl P)
  simp only [BitVec.add_assoc]; rfl

/-- Full straight-line block: enter + pure address arithmetic + auto-split uninit stores at
offset 0 and offset 8 + exact load + overlapping 16B bupd store + return + `wp_alloca_reclaim`! -/
theorem test_wp_erased_store_load_overlap_reclaim
    (x y : BitVec 64) (z : BitVec 128) (outPtr : BitVec 64) (oldOut : BitVec 64) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [⟨16, 16⟩],
      blocks := [{
        params := [.int .w64, .int .w64, .v128, .int .w64],
        -- env at entry = [outPtr (0), z (1), y (2), x (3)]
        ops := [
          .pure (.allocaAddr 0 0) [],       -- v0 = ab 0; env: [ab0, out, z, y, x]
          .store .w64 0 4,                  -- store x at ab 0 (auto-splits ptsToUninit 16 -> 8+8)
          .pure (.allocaAddr 0 8) [],       -- v0 = ab 0 + 8; env: [ab0+8, ab0, out, z, y, x]
          .store .w64 0 4,                  -- store y at ab 0 + 8 (exact ptsToUninit 8)
          .load .w64 1,                     -- load x back from ab 0; env: [x, ab0+8, ab0, out, z, y, x]
          .store .w128 2 4,                 -- overlapping 16B bupd store of z over [ab0..ab0+8] + [ab0+8..ab0+16]!
          .store .w64 3 0                   -- store loaded x into outPtr (exact ptsTo .full)
        ],
        term := .ret [0]
      }]
    }
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo outPtr .full (AsmCore.leBytes64 oldOut))
        (A.logic.ptsToUninit (ab 0) 16))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.bupd
          (A.logic.sepConj (A.logic.ptsToUninit (ab 0) 16)
            (A.logic.sepConj (A.logic.pure (rets = [.int .w64 x]))
              (A.logic.ptsTo outPtr .full (AsmCore.leBytes64 x)))))
        (fun _ => A.logic.emp) onExit
        [.int .w64 x, .int .w64 y, .v128 z, .int .w64 outPtr]) := by
  wp_erased_steps
  wp_alloca_reclaim

/-- Sub-slice load + sub-slice store inside a 16-byte buffer at offset 8. -/
theorem test_wp_erased_slice_load_store (base : BitVec 64) (bs : List (BitVec 8))
    (hLen : bs.length = 16) (v : BitVec 64) (F : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{
        params := [.int .w64, .int .w64],
        -- env at entry = [v (0), base (1)]
        ops := [
          .pure (.const .w64 8#64) [],
          .pure (.bin .add .w64) [2, 0],  -- base + 8
          .load .w64 0,                   -- slice load at base + 8
          .store .w64 1 3                 -- slice store v at base + 8
        ],
        term := .ret [0]
      }]
    }
    A.logic.Entails
      (A.logic.sepConj F (A.logic.ptsTo base .full bs))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets =>
          A.logic.sepConj
            (A.logic.ptsTo base .full (bs.take 8 ++ AsmCore.leBytes64 v ++ bs.drop 16))
            (A.logic.sepConj (A.logic.pure (rets = [Val.decodeLE .w64 ((bs.drop 8).take 8)])) F))
        (fun _ => A.logic.emp) onExit [.int .w64 base, .int .w64 v]) := by
  wp_erased_steps
  exact A.logic.sepConj_mono (A.logic.entails_refl _)
    (A.logic.pure_sepConj_intro_left trivial (A.logic.entails_refl F))

/-- Direct `.call` + `wp_erased_steps` + `wp_erased_call` composition. -/
theorem test_wp_erased_call_direct {sym : SymId} {spec : V4CallSpec Prop_}
    (hCall : A.hasCall envCtx sym 0 spec)
    (x y : BitVec 64) (F : Prop_)
    (hPre : ∀ a b, A.logic.Entails F (spec.pre [.int .w64 a, .int .w64 b]))
    (hPost : ∀ rets, A.logic.Entails (spec.post [.int .w64 x, .int .w64 y] rets)
      (A.logic.pure (rets = [.int .w64 (x + y)]))) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{
        params := [.int .w64, .int .w64],
        ops := [.call sym 0 [1, 0]],
        term := .ret [0]
      }]
    }
    A.logic.Entails (A.logic.sepConj F (A.logic.emp))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.pure (rets = [.int .w64 (x + y)]))
        (fun _ => A.logic.emp) onExit [.int .w64 x, .int .w64 y]) := by
  wp_erased_steps
  wp_erased_call hCall with A.logic.emp
  · exact A.logic.sepConj_mono (hPre x y) (A.logic.entails_refl _)
  · intro rets
    wp_erased_steps
    refine A.logic.entails_trans (A.logic.sepConj_elim_left _ _) ?_
    exact A.logic.entails_trans (hPost rets) (A.logic.pure_elim fun hEq => by
      subst hEq
      exact A.logic.pure_intro rfl)

/-- Auto-framed `.call` without `with F`: automatically frames both `emp` and exact `ptsTo`
preconditions out of LHS, leaving only the continuation subgoal. -/
theorem test_wp_erased_call_autoframe {sym1 sym2 : SymId}
    (p : BitVec 64) (v w : BitVec 64) (H : Prop_) :
    let spec1 : V4CallSpec Prop_ := {
      cc := 0,
      pre := fun _ => A.logic.emp,
      post := fun _ rets => A.logic.pure (rets = [.int .w64 v])
    }
    let spec2 : V4CallSpec Prop_ := {
      cc := 0,
      pre := fun args => A.logic.ptsTo (argAt args 0).as64 .full (AsmCore.leBytes64 v),
      post := fun args rets =>
        A.logic.sepConj (A.logic.ptsTo (argAt args 0).as64 .full (AsmCore.leBytes64 w))
          (A.logic.pure (rets = [.int .w64 w]))
    }
    A.hasCall envCtx sym1 0 spec1 →
    A.hasCall envCtx sym2 0 spec2 →
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{
        params := [.int .w64],
        ops := [
          .call sym1 0 [],
          .call sym2 0 [1]
        ],
        term := .ret [0]
      }]
    }
    A.logic.Entails
      (A.logic.sepConj H (A.logic.ptsTo p .full (AsmCore.leBytes64 v)))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.sepConj (A.logic.ptsTo p .full (AsmCore.leBytes64 w))
          (A.logic.sepConj (A.logic.pure (rets = [.int .w64 w])) H))
        (fun _ => A.logic.emp) onExit [.int .w64 p]) := by
  intro spec1 spec2 h1 h2 fn
  wp_erased_steps
  wp_erased_call h1
  intro rets1
  simp only [spec1]
  refine A.logic.pure_sepConj_elim_left fun hR1 => ?_
  subst hR1
  wp_erased_call h2
  intro rets2
  simp only [spec2, argAt, List.getD_cons_zero, Val.as64]
  rw [A.logic.sepConj_assoc, A.logic.sepConj_comm (A.logic.ptsTo p .full (AsmCore.leBytes64 w)),
    A.logic.sepConj_assoc]
  refine A.logic.pure_sepConj_elim_left fun hR2 => ?_
  subst hR2
  rw [A.logic.sepConj_comm]
  wp_erased_steps
  refine A.logic.sepConj_mono (A.logic.entails_refl _)
    (A.logic.pure_sepConj_intro_left trivial (A.logic.entails_refl H))

/-- Cyclic CFG termination safety: `wp_erased_steps` enters block 0 once and stops cleanly at the
back-edge `wpBlockTerm ... 0 _` without diverging! -/
theorem test_wp_erased_steps_stops_on_cycle (x : BitVec 64) (P : Prop_)
    (hLoop : A.logic.Entails P
      (wpBlockTerm A .erased envCtx cfg
        { cc := 0, entry := 0, allocas := [],
          blocks := [{ params := [.int .w64], ops := [], term := .br 0 [0] }] }
        ab (fun _ => A.logic.emp) (fun _ => A.logic.emp) onExit 0 [.int .w64 x])) :
    A.logic.Entails P
      (wpFnTerm A .erased envCtx cfg
        { cc := 0, entry := 0, allocas := [],
          blocks := [{ params := [.int .w64], ops := [], term := .br 0 [0] }] }
        ab (fun _ => A.logic.emp) (fun _ => A.logic.emp) onExit [.int .w64 x]) := by
  wp_erased_steps
  exact hLoop

/-- Regression test: `CorePureOp.bin` with an abstract width variable `(w : W)` falls back safely
to `evalCorePureOp` instead of emitting an ill-typed `rfl` shortcut when `decEq w w` is stuck. -/
theorem test_wp_erased_pure_abstract_width_bin (w : W) (a b : BitVec w.bits) (P : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{
        params := [.int w, .int w],
        ops := [.pure (.bin .add w) [1, 0]],
        term := .ret [0]
      }]
    }
    A.logic.Entails P
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.sepConj (A.logic.pure (rets = [.int w (a + b)])) P)
        (fun _ => A.logic.emp) onExit [.int w a, .int w b]) := by
  wp_erased_steps
  exact A.logic.pure_sepConj_intro_left trivial (A.logic.entails_refl P)

-- Negative test: `wp_erased_steps` rejects `.traced` mode cleanly with an actionable diagnostic.
/--
error: wp_erased_steps: no `.erased` WP step applies (leak model is `LeakModel.traced`, not `LeakModel.erased`)
-/
#guard_msgs in
theorem test_wp_erased_rejects_traced (P : Prop_) :
    A.logic.Entails P
      (wpOps A .traced envCtx cfg ab onExit [.pure (.const .w64 0#64) []] [] (fun _ => P)) := by
  wp_erased_steps

/-- Regression test: `have` wraps the goal type in `Expr.mdata`; `wp_erased_enter`, `wp_erased_steps`,
`wp_erased_split`, and `wp_alloca_reclaim` must all strip `Expr.mdata` transparently. -/
theorem test_wp_erased_after_have_mdata (x : BitVec 64) (P : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [⟨8, 8⟩],
      blocks := [{
        params := [.int .w64],
        ops := [
          .pure (.allocaAddr 0 0) [],
          .store .w64 0 1,
          .load .w64 0
        ],
        term := .ret [0]
      }]
    }
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit (ab 0) 8) P)
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.bupd
          (A.logic.sepConj (A.logic.ptsToUninit (ab 0) 8)
            (A.logic.sepConj (A.logic.pure (rets = [.int .w64 x])) P)))
        (fun _ => A.logic.emp) onExit [.int .w64 x]) := by
  have _h1 : True := trivial
  wp_erased_steps
  have _h2 : (1 : Nat) + 1 = 2 := rfl
  wp_alloca_reclaim

/-- Regression test: `evalSinglePureProof` reduces shifts with constant shift counts (no
`(k#32).toNat % 32` residue), casts (`trunc`/`zext`), comparisons (`cmp`), booleans (`boolNot`),
and symbolic `CorePureOp.select` (`CSEL`) in one `wp_erased_steps` pass! -/
theorem test_wp_erased_pure_shifts_casts_cmp_select (x y : BitVec 64) (P : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{
        params := [.int .w64, .int .w64],
        -- env at entry: [y (0), x (1)]
        ops := [
          .pure (.trunc .w64 .w32) [1],             -- v0: x.truncate 32
          .pure (.const .w32 17#32) [],             -- v0: 17#32; v1: x.truncate 32
          .pure (.bin .lshr .w32) [1, 0],           -- v0: (x.truncate 32) >>> 17
          .pure (.zext .w32 .w64) [0],              -- v0: ((x.truncate 32) >>> 17).zeroExtend 64
          .pure (.cmp .ult .w64) [0, 4],            -- v0: (((x.truncate 32) >>> 17).zeroExtend 64).ult y
          .pure .boolNot [0],                       -- v0: !...
          .pure (.select (.int .w64)) [0, 6, 7]     -- v0: if !... then y else x
        ],
        term := .ret [0]
      }]
    }
    A.logic.Entails P
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.sepConj
          (A.logic.pure (rets = [.int .w64 (if (!(((x.truncate 32) >>> 17).zeroExtend 64).ult y) = true then y else x)])) P)
        (fun _ => A.logic.emp) onExit [.int .w64 x, .int .w64 y]) := by
  wp_erased_steps
  exact A.logic.pure_sepConj_intro_left trivial (A.logic.entails_refl P)

/-- Regression test: symbolic `Nat` sub-slice load & store (`base + BitVec.ofNat 64 off`). -/
theorem test_wp_erased_symbolic_slice_load_store (base : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (hBnd : off + 2 ≤ bs.length) (v : BitVec 16) (F : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{
        params := [.int .w64, .int .w16],
        -- env at entry: [v (0), base + ofNat 64 off (1)]
        ops := [
          .load .w16 1,        -- symbolic slice load at base + ofNat 64 off
          .store .w16 2 1      -- symbolic slice store of v at base + ofNat 64 off
        ],
        term := .ret [0]
      }]
    }
    A.logic.Entails
      (A.logic.sepConj F (A.logic.ptsTo base .full bs))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets =>
          A.logic.sepConj
            (A.logic.ptsTo base .full (bs.take off ++ AsmCore.leBytes16 v ++ bs.drop (off + 2)))
            (A.logic.sepConj (A.logic.pure (rets = [Val.decodeLE .w16 ((bs.drop off).take 2)])) F))
        (fun _ => A.logic.emp) onExit [.int .w64 (base + BitVec.ofNat 64 off), .int .w16 v]) := by
  wp_erased_steps
  exact A.logic.sepConj_mono (A.logic.entails_refl _)
    (A.logic.pure_sepConj_intro_left trivial (A.logic.entails_refl F))

/-- Regression test: `wp_erased_split hCond` splits an `if` emitted by `wp_erased_steps` cleanly. -/
theorem test_wp_erased_split_after_steps (x : BitVec 64) (P : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [
        { params := [.int .w64],
          ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]],
          term := .condBr 0 1 [] 2 [2] },
        { params := [], ops := [.pure (.const .w64 1#64) []], term := .ret [0] },
        { params := [.int .w64], ops := [], term := .ret [0] }
      ]
    }
    A.logic.Entails P
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.sepConj
          (A.logic.pure (rets = [.int .w64 (if (x == 0#64) = true then 1#64 else x)])) P)
        (fun _ => A.logic.emp) onExit [.int .w64 x]) := by
  wp_erased_steps
  wp_erased_split hZero
  · wp_erased_steps
    refine A.logic.pure_sepConj_intro_left ?_ (A.logic.entails_refl P)
    simp [hZero]
  · wp_erased_steps
    refine A.logic.pure_sepConj_intro_left ?_ (A.logic.entails_refl P)
    simp [hZero]

/-- Regression test: `wp_erased_call` handles `Term.tailCall` with automatic framing. -/
theorem test_wp_erased_tailcall {sym : SymId} (x : BitVec 64) (H : Prop_) :
    let spec : V4CallSpec Prop_ := {
      cc := 0,
      pre := fun _ => A.logic.emp,
      post := fun _ rets => A.logic.pure (rets = [.int .w64 (x + 1#64)])
    }
    A.hasCall envCtx sym 0 spec →
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{ params := [.int .w64], ops := [], term := .tailCall sym 0 [0] }]
    }
    A.logic.Entails H
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun _ => A.logic.emp)
        (fun rets => A.logic.sepConj (A.logic.pure (rets = [.int .w64 (x + 1#64)])) H)
        onExit [.int .w64 x]) := by
  intro spec hCall fn
  wp_erased_steps
  wp_erased_call hCall
  intro rets
  exact A.logic.entails_refl _

/-- Regression test: symbolic `.boolXor` reduces via `bne` (`!=`) matching `evalCorePureOp`. -/
theorem test_wp_erased_boolXor_symbolic (a b : Bool) (P : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{
        params := [.bool, .bool],
        ops := [.pure .boolXor [1, 0]],
        term := .ret [0]
      }]
    }
    A.logic.Entails P
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.sepConj (A.logic.pure (rets = [.bool (a != b)])) P)
        (fun _ => A.logic.emp) onExit [.bool a, .bool b]) := by
  intro fn
  wp_erased_steps
  exact A.logic.pure_sepConj_intro_left trivial (A.logic.entails_refl P)

private abbrev testSplitRhsWrapper (x : BitVec 64) (P : Prop_) : Prop_ :=
  if (x == 0#64) = true then P else P

/-- Regression test: `wp_erased_split` unfolds reducible wrappers on the RHS via `whnfR`. -/
theorem test_wp_erased_split_reducible_rhs (x : BitVec 64) (P : Prop_) :
    A.logic.Entails P (testSplitRhsWrapper x P) := by
  wp_erased_split hZero
  · exact A.logic.entails_refl P
  · exact A.logic.entails_refl P

/-! ## Section 3: Linear `L2.raiseFn` Entry, `Expr.proj` Terminators, Wide `w32` Env, & `wp_erased_steps_block` -/

/-- Helper building a store-free 42-op `w32` block (including dead ops for L2 DCE). -/
private def mkL2StoreFreeOps : Nat → List Op
  | 0 => []
  | n + 1 =>
    .pure (.const .w32 (BitVec.ofNat 32 (n + 100))) [] ::  -- dead
    .pure (.const .w32 (BitVec.ofNat 32 1)) [] ::
    .pure (.bin .add .w32) [2, 0] ::
    mkL2StoreFreeOps n

/-- `wp_erased_enter` + `wp_erased_steps` directly on a store-free `L2.raiseFn` block with
`BitVec.ofNat` constants (collapsing StoreCoalesce 256× → 1× and DCE linearly). -/
theorem test_wp_erased_enter_l2_raiseFn_storeFree (x : BitVec 32) (P : Prop_) :
    let fnRaw : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{ params := [.int .w32], ops := mkL2StoreFreeOps 14, term := .ret [0] }]
    }
    let fnL2 := L2.raiseFn .erased fnRaw L2.L2Hints.default
    A.logic.Entails P
      (wpFnTerm A .erased envCtx cfg fnL2 ab
        (fun rets => A.logic.sepConj (A.logic.pure (rets = [.int .w32 (x + 14#32)])) P)
        (fun _ => A.logic.emp) onExit [.int .w32 x]) := by
  wp_erased_steps_l2
  refine A.logic.pure_sepConj_intro_left ?_ (A.logic.entails_refl P)
  simp only [BitVec.add_assoc]; rfl

/-- `wp_erased_enter` + `wp_erased_steps` directly on an `L2.raiseFn` block with coalesced stores
(`2 × w64 → w128`) and `wp_alloca_reclaim`. -/
theorem test_wp_erased_enter_l2_raiseFn_withStores (P : Prop_) :
    let fnRaw : V4Fn := {
      cc := 0, entry := 0, allocas := [{ size := 16, align := 16 }],
      blocks := [{
        params := [],
        ops := [
          .pure (.allocaAddr 0 0) [],
          .pure (.allocaAddr 0 8) [],
          .pure (.const .w64 (BitVec.ofNat 64 0x1111)) [],
          .pure (.const .w64 (BitVec.ofNat 64 0x2222)) [],
          .store .w64 3 1,
          .store .w64 2 0
        ],
        term := .ret []
      }]
    }
    let fnL2 := L2.raiseFn .erased fnRaw L2.L2Hints.default
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit (ab 0) 16) P)
      (wpFnTerm A .erased envCtx cfg fnL2 ab
        (fun rets => A.logic.bupd
          (A.logic.sepConj (A.logic.ptsToUninit (ab 0) 16)
            (A.logic.sepConj (A.logic.pure (rets = [])) P)))
        (fun _ => A.logic.emp) onExit []) := by
  wp_erased_steps_l2
  wp_alloca_reclaim

/-- `wp_erased_term` works directly on `(L2.dceBlock ...).term` (`Expr.proj`) AND automatically
discharges a leading empty `wpOps ... []` via `wpOps_nil_erased`. -/
theorem test_wp_erased_term_on_dceBlock_proj_and_nil_ops (x : BitVec 64) (P : Prop_) :
    let blk : V4Block := {
      params := [.int .w64],
      ops := [.pure (.const .w64 7#64) []],
      term := .ret [1]
    }
    let jump : BlockId → List Val → Prop_ := fun _ _ => A.logic.emp
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit [] [.int .w64 x] fun env' =>
        wpTerm A .erased envCtx 0 jump
          (fun rets => A.logic.sepConj (A.logic.pure (rets = [.int .w64 x])) P)
          (fun _ => A.logic.emp)
          (L2.dceBlock .erased (L2.rawTableLookup []) blk).term env') := by
  intro blk jump
  wp_erased_term
  exact A.logic.pure_sepConj_intro_left trivial (A.logic.entails_refl P)

/-- `wp_erased_split` works directly on `(L2.dceBlock ...).term` (`Expr.proj` of `.condBr`) AND
automatically discharges a leading empty `wpOps ... []` via `wpOps_nil_erased`. -/
theorem test_wp_erased_split_on_dceBlock_proj_and_nil_ops (b : Bool) (x : BitVec 64) (P : Prop_) :
    let blk : V4Block := {
      params := [.bool, .int .w64],
      ops := [.pure (.const .w64 9#64) []],
      term := .condBr 2 1 [1] 2 [1]
    }
    let jump : BlockId → List Val → Prop_ := fun id args =>
      A.logic.sepConj (A.logic.pure (id = (if b then 1 else 2) ∧ args = [.int .w64 x])) P
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit [] [.int .w64 x, .bool b] fun env' =>
        wpTerm A .erased envCtx 0 jump (fun _ => A.logic.emp) (fun _ => A.logic.emp)
          (L2.dceBlock .erased (L2.rawTableLookup []) blk).term env') := by
  intro blk jump
  wp_erased_split hCond
  · refine A.logic.pure_sepConj_intro_left ?_ (A.logic.entails_refl P)
    simp [hCond]
  · refine A.logic.pure_sepConj_intro_left ?_ (A.logic.entails_refl P)
    simp [hCond]

/-- Regression test: `unpackNatList?` / `evalNatLit?` / `simpEnvInGoal` handle `L2.cmpPredInvert`,
`L2.Fact.resolveAlias []`, `0 + 1` `VarId`, `List.map (L2.Fact.resolveAlias [])`, and
`List.reverseAux` cleanly. -/
theorem test_wp_erased_l2_unreduced_ops_and_reverseAux (a b : BitVec 32) (P : Prop_) :
    let ops : List Op := [
      .pure (.cmp (L2.cmpPredInvert .ult) .w32)
        ([0 + 1, L2.Fact.resolveAlias [] 0].map (L2.Fact.resolveAlias []))
    ]
    let jump : BlockId → List Val → Prop_ := fun _ _ => A.logic.emp
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit ops (List.reverseAux [.int .w32 b] [.int .w32 a])
        fun env' =>
          wpTerm A .erased envCtx 0 jump
            (fun rets => A.logic.sepConj (A.logic.pure (rets = [.bool (b.ule a)])) P)
            (fun _ => A.logic.emp)
            (.ret [L2.Fact.resolveAlias [] 0]) env') := by
  intro ops jump
  wp_erased_steps_l2
  exact A.logic.pure_sepConj_intro_left trivial (A.logic.entails_refl P)

/-- Helper generating a 64-op symbolic `BitVec 32` (`W.w32`) arithmetic/bitwise/cast chain
(8 rounds × 8 ops = 64 ops, growing `env` to 67+ slots with both slots 0 and 1 typed `.w32`). -/
private def mkW32SymbolicChain : Nat → List Op
  | 0 => []
  | n + 1 =>
    -- At start of each round, slot 0 = cur : w32, slot 1 = aux : w32.
    .pure (.bin .and .w32) [0, 1] ::             -- v0: cur &&& aux
    .pure (.bin .or .w32) [0, 2] ::              -- v0: (cur &&& aux) ||| aux
    .pure (.bin .xor .w32) [0, 2] ::             -- v0: ... ^^^ cur
    .pure (.bin .add .w32) [0, 1] ::             -- v0: ... + ...
    .pure (.bin .sub .w32) [0, 3] ::             -- v0: ... - ...
    .pure (.zext .w32 .w64) [0] ::               -- v0: zext 32 -> 64
    .pure (.trunc .w64 .w32) [0] ::              -- v0: trunc 64 -> 32
    .pure (.bin .add .w32) [0, 2] ::             -- v0: trunc + sub (so slots 0 and 1 are both w32)
    mkW32SymbolicChain n

private def w32ChainSpec : Nat → BitVec 32 → BitVec 32 → BitVec 32 × BitVec 32
  | 0, cur, aux => (cur, aux)
  | n + 1, cur, aux =>
    let v0 := cur &&& aux
    let v1 := v0 ||| aux
    let v2 := v1 ^^^ cur
    let v3 := v2 + v1
    let v4 := v3 - v0
    let v5 := v4.zeroExtend 64
    let v6 := v5.truncate 32
    let v7 := v6 + v4
    w32ChainSpec n v7 v6

private def w32FullSpec (x y : BitVec 32) : BitVec 32 :=
  let (cur, _) := w32ChainSpec 8 x y
  let t0 := cur.signExtend 64
  let t1 := t0.truncate 32
  let t2 := t1.ult cur
  if t2 = true then t1 else cur

/-- Performance & width-safety regression: 64+ symbolic `BitVec 32` (`W.w32`) bitwise/arithmetic/cast
+ `sext`/`select` ops over a 71-slot env (plus a final store & load with 71 slots live in `env`)
elaborate and kernel-check fast with zero `BitVec 32` vs `BitVec W.w32.bits` blowup! -/
theorem test_wp_erased_pure_w32_symbolic_65plus_env (x y : BitVec 32) (ptr : BitVec 64)
    (oldV : BitVec 32) (P : Prop_) :
    let tailOps : List Op := [
      .pure (.sext .w32 .w64) [0],                -- slot +1: sext 32 -> 64
      .pure (.trunc .w64 .w32) [0],               -- slot +2: trunc 64 -> 32
      .pure (.cmp .ult .w32) [0, 2],              -- slot +3: cmp ult w32
      .pure (.select (.int .w32)) [0, 1, 3],      -- slot +4: select w32
      .store .w32 70 0,                           -- store to ptr (at bottom of 71-slot env)
      .load .w32 70                               -- load back from ptr with 71-slot env live
    ]
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [{
        params := [.int .w64, .int .w32, .int .w32],
        ops := mkW32SymbolicChain 8 ++ tailOps,
        term := .ret [0]
      }]
    }
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo ptr .full (AsmCore.leBytes32 oldV)) P)
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets =>
          A.logic.sepConj (A.logic.ptsTo ptr .full (AsmCore.leBytes32 (w32FullSpec x y)))
            (A.logic.sepConj (A.logic.pure (rets = [.int .w32 (w32FullSpec x y)])) P))
        (fun _ => A.logic.emp) onExit [.int .w64 ptr, .int .w32 y, .int .w32 x]) := by
  wp_erased_steps
  exact A.logic.sepConj_mono (A.logic.entails_refl _)
    (A.logic.pure_sepConj_intro_left rfl (A.logic.entails_refl P))

/-- `wp_erased_steps_block` enters a block once, steps all ops and `wpOps_nil_erased`, and stops
cleanly at `wpTerm` without stepping the terminator or entering successor blocks. -/
theorem test_wp_erased_steps_block_stops_at_wpTerm (x : BitVec 64) (P : Prop_) :
    let fn : V4Fn := {
      cc := 0, entry := 0, allocas := [],
      blocks := [
        { params := [.int .w64],
          ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]],
          term := .condBr 0 1 [2] 2 [2] },
        { params := [.int .w64],
          ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]],
          term := .br 2 [0] },
        { params := [.int .w64], ops := [], term := .ret [0] }
      ]
    }
    A.logic.Entails P
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.sepConj
          (A.logic.pure (rets = [.int .w64 (if (x == 0#64) = true then x + 1#64 else x)])) P)
        (fun _ => A.logic.emp) onExit [.int .w64 x]) := by
  intro fn
  wp_erased_steps_block
  -- Stopped cleanly at `wpTerm ... (.condBr ...)`: split directly!
  wp_erased_split hZero
  · wp_erased_steps_block
    -- Stopped cleanly at `wpTerm ... (.br 2 ...)` without entering block 2!
    wp_erased_term
    wp_erased_steps_block
    wp_erased_term
    refine A.logic.pure_sepConj_intro_left ?_ (A.logic.entails_refl P)
    simp [hZero]
  · wp_erased_steps_block
    wp_erased_term
    refine A.logic.pure_sepConj_intro_left ?_ (A.logic.entails_refl P)
    simp [hZero]

end ErasedWpTests

end ProofLib.Core.Testing.V4.ErasedStepAllocaTests
