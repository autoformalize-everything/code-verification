/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Sep.Tactics

/-!
# ProofLib V5 Iter-3 Automation Pack Regression Tests (`v5_cfg_cases`, `v5_vcgen`, & Tier-0 IPM)

Covers all three ProofLib V5 Iter-3 (`D1.A`, 0 TCB) components:
1. **`v5_cfg_cases` (Tier 0 & Tier 1)**: flat CFG cutpoint-table splitting with tagged `block_<id>`
   subgoals and automatic closure of unreachable / `⌜False⌝`-invariant blocks.
2. **`Sym.Grind`-backed `v5_vcgen` / `v5_vcgen_block` / `prog_branch` / `prog_branch_grind`**:
   - Tier 0 (`MidProg`): LHS `∃ₛ` / `⌜φ⌝` unpacking into the live E-graph, non-syntactic masked
     pointer offsets (`ctrl + (pos &&& mask)`), hypothesis-aliased pointers (`hPtr : p = base + 8#64`),
     `.w8` slice stores, dead-branch pruning, live-branch splitting, CFG `hJump` dispatch, and
     `Term.ret` reclamation/framing.
   - Tier 1 (`BufReaches`): auto-indexed `BufCell` load & store (`v5_vcgen`, `buf_load_auto`,
     `buf_store_auto`) with automatic `BufCell.read`/`write` bounds discharge (including `.init`
     and `.uninit` cells), dead-branch pruning, and pure VC closing.
3. **Thin Tier-0 `ProofLib.IPM` bridge**: `ipm enter`/`have`/`update`/`frame!` (with `ElimBupd`/
   `ElimUninit` instances on `MidProg` goals), wand cancellation, struct-predicate unfolding,
   `v5_ipm_do`, `v5_ipm_unpack`, `v5_ipm_frame`, `v5_ipm_apply`, and `v5_ipm_reclaim`.
4. **Negative `#guard_msgs` regression tests** for `v5_cfg_cases` and `v5_vcgen`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.VevalIter3Tests

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5

private def baseEnv : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun s => 0x2000#64 + BitVec.ofNat 64 (s * 0x40))
    (arm64CallConvTableOf
      [(0, aapcs64CallConv 3 1 0 0 false),
       (1, aapcs64CallConv 2 1 0 0 false),
       (2, aapcs64CallConv 1 1 0 0 false)])

/-! ## 1. Multi-Block Masked-Probe Table Lookup (`v5_cfg_cases` + `v5_vcgen` + E-Graph Offset) -/

/-- A 6-block probe-table lookup pattern (`args.reverse` de Bruijn indexing):
    - Block 0 (entry): masks `pos0 := posRaw &&& 15#64`, jumps to block 1.
    - Block 1 (probe): loads control byte at `ctrl + (pos &&& 15#64)`, branches on `byte == tag`.
    - Block 2 (hit): returns `pos`.
    - Block 3 (miss): checks `byte == 0#8`; if zero jumps to block 4 (`-1`), else returns `pos` via block 2.
    - Block 4 (empty slot): returns `0xffffffffffffffff#64`.
    - Block 5 (unreachable cold block): guarded by `⌜False⌝` in the cutpoint table. -/
private def fnProbeLookup : V4Fn where
  cc := 0
  allocas := []
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64, .int .w8]        -- args.reverse = [tag, posRaw, ctrl]
        ops :=
          [ .pure (.const .w64 15#64) [],                  -- [15, tag, posRaw, ctrl]
            .pure (.bin .and .w64) [2, 0] ]                -- [posRaw&&&15, 15, tag, posRaw, ctrl]
        term := .br 1 [4, 0, 2] },
      { params := [.int .w64, .int .w64, .int .w8]        -- args.reverse = [tag, pos, ctrl]
        ops :=
          [ .pure (.const .w64 15#64) [],                  -- [15, tag, pos, ctrl]
            .pure (.bin .and .w64) [2, 0],                 -- [pos&&&15, 15, tag, pos, ctrl]
            .pure (.bin .add .w64) [4, 0],                 -- [ctrl+(pos&&&15), pos&&&15, 15, tag, pos, ctrl]
            .load .w8 0,                                   -- [b, ctrl+..., pos&&&15, 15, tag, pos, ctrl]
            .pure (.cmp .eq .w8) [0, 4] ]                  -- [b==tag, b, ctrl+..., pos&&&15, 15, tag, pos, ctrl]
        term := .condBr 0 2 [6] 3 [1, 6] },
      { params := [.int .w64]
        ops := []
        term := .ret [0] },
      { params := [.int .w8, .int .w64]                    -- args.reverse = [pos, b]
        ops :=
          [ .pure (.const .w8 0#8) [],                     -- [0, pos, b]
            .pure (.cmp .eq .w8) [2, 0] ]                  -- [b==0, 0, pos, b]
        term := .condBr 0 4 [] 2 [2] },
      { params := []
        ops := [.pure (.const .w64 0xffffffffffffffff#64) []]
        term := .ret [0] },
      { params := []
        ops := []
        term := .unreachable } ]

private def progProbe : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnProbeLookup, cc := 0 }

/-- Single-table flat CFG proof using `MidBlockCtx.wpFn_of_cfgTable_blocks` + `v5_cfg_cases` +
    `v5_vcgen`:
    - `v5_cfg_cases` splits `[0, 1, 2, 3, 4, 5]` and auto-closes unreachable `block_5` (`⌜False⌝`).
    - `v5_vcgen` resolves the non-syntactic masked offset `ctrl + (pos &&& 15#64)` via the
      persistent `Sym.Grind` E-graph (`(pos &&& 15#64).toNat < 16`) and splits/prunes branches. -/
theorem test_probe_lookup_cfg_cases_and_vcgen (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64)
    (ctrl posRaw : BitVec 64) (tag : BitVec 8) (bs : List (BitVec 8)) (hLen : bs.length = 16) :
    let idx := (posRaw &&& 15#64).toNat
    have hIdxLt : idx < bs.length := by
      have hMod : (posRaw &&& 15#64).toNat ≤ 15 := bv64_toNat_and_le_right posRaw 15#64
      omega
    let expected : BitVec 64 :=
      if bs[idx] == tag then posRaw &&& 15#64
      else if bs[idx] == 0#8 then 0xffffffffffffffff#64
      else posRaw &&& 15#64
    let ctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := progProbe, ext := baseEnv, cfg := { tlsBase := 0#64 },
        onExit := fun o _ => onExit o, fn := fnProbeLookup, ab := ab,
        post := fun rets => ⌜rets = [.int .w64 expected]⌝ ∗ ptsTo ctrl .full bs }
    ptsTo ctrl .full bs ⊢ ctx.wpFn [.int .w64 ctrl, .int .w64 posRaw, .int .w8 tag] := by
  intro idx hIdxLt expected ctx
  have hMaskIdem : ((posRaw &&& 15#64) &&& 15#64) = (posRaw &&& 15#64) := by
    rw [BitVec.and_assoc]; rfl
  let T : BlockId → List Val → Nat → SepProp
    | 0, args, m =>
        ⌜args = [.int .w64 ctrl, .int .w64 posRaw, .int .w8 tag] ∧ m = 3⌝ ∗ ptsTo ctrl .full bs
    | 1, args, m =>
        ⌜args = [.int .w64 ctrl, .int .w64 (posRaw &&& 15#64), .int .w8 tag] ∧ m = 2⌝ ∗ ptsTo ctrl .full bs
    | 2, args, _ =>
        ⌜args = [.int .w64 expected]⌝ ∗ ptsTo ctrl .full bs
    | 3, args, m =>
        ⌜args = [.int .w8 bs[idx], .int .w64 (posRaw &&& 15#64)] ∧ (bs[idx] == tag) = false ∧ m = 1⌝ ∗
          ptsTo ctrl .full bs
    | 4, args, _ =>
        ⌜args = [] ∧ expected = 0xffffffffffffffff#64⌝ ∗ ptsTo ctrl .full bs
    | _, _, _ => ⌜False⌝
  have hTable := ctx.wpFn_of_cfgTable_blocks [0, 1, 2, 3, 4, 5] T (by simp [ctx, fnProbeLookup])
    (fun b hb => by
      revert b hb
      v5_cfg_cases
      · -- block_0: jump to block_1 automatically dispatched via `hJump`!
        v5_vcgen
      · -- block_1: masked offset load `ctrl + ((posRaw &&& 15) &&& 15)` + condBr split + `hJump`!
        v5_vcgen_block
        · -- hit branch (`bs[idx] == tag = true`)
          refine Entails.trans ?_ (hJump 2 (by decide) _ 1 (by omega))
          v5_ipm_frame
        · -- miss branch (`bs[idx] == tag = false`)
          refine Entails.trans ?_ (hJump 3 (by decide) _ 1 (by omega))
          v5_ipm_frame
      · -- block_2: return directly closed by `v5_vcgen`!
        v5_vcgen
      · -- block_3: branch on `bs[idx] == 0#8` and dispatch to block_4 / block_2
        v5_vcgen_block
        · refine Entails.trans ?_ (hJump 4 (by decide) _ 0 (by omega))
          v5_ipm_frame
        · refine Entails.trans ?_ (hJump 2 (by decide) _ 0 (by omega))
          v5_ipm_frame
      · -- block_4: return `-1` closed by `v5_vcgen`!
        v5_vcgen)
    [.int .w64 ctrl, .int .w64 posRaw, .int .w8 tag] 3
  refine Entails.trans ?_ hTable
  v5_ipm_frame

/-! ## 2. Record-Decoder Pattern: Dead-Branch Pruning, Aliased Pointer Load, & `.w8` Slice Store -/

/-- Decodes a 2-field record header (aliased pointer `p = base + 8#64`), branches on a condition
    that `Sym.Grind` proves dead from context (`k + 1 ≠ 0`), and writes a masked status byte into
    `buf + (3#64 &&& 7#64)`. -/
private def fnRecordUpdate : V4Fn where
  cc := 0
  allocas := []
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64, .int .w64]        -- args.reverse = [n, buf, p]
        ops :=
          [ .pure (.const .w64 0#64) [],                   -- [0, n, buf, p]
            .pure (.cmp .eq .w64) [1, 0] ]                 -- [n==0, 0, n, buf, p]
        term := .condBr 0 1 [] 2 [4, 3] },
      { params := []
        ops := [.pure (.const .w64 999#64) []]
        term := .ret [0] },
      { params := [.int .w64, .int .w64]                    -- args.reverse = [buf, p]
        ops :=
          [ .load .w32 1,                                   -- [v32, buf, p] (aliased load from `p = base + 8#64`)
            .pure (.const .w64 7#64) [],                    -- [7, v32, buf, p]
            .pure (.const .w64 3#64) [],                    -- [3, 7, v32, buf, p]
            .pure (.bin .and .w64) [0, 1],                  -- [3&&&7, 3, 7, v32, buf, p]
            .pure (.bin .add .w64) [4, 0],                  -- [buf+3, 3&&&7, 3, 7, v32, buf, p]
            .pure (.const .w8 0xab#8) [],                   -- [0xab, buf+3, 3&&&7, 3, 7, v32, buf, p]
            .store .w8 1 0 ]                                -- .w8 slice store into `ptsTo buf .full bs`
        term := .ret [5] } ]

private def progRecord : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnRecordUpdate, cc := 0 }

/-- Demonstrates:
    - Dead branch `(BitVec.ofNat 64 (k + 1) == 0#64) = false` silently pruned by `Sym.Grind` (zero
      manual `BitVec.toNat` boilerplate!).
    - Non-syntactic aliased pointer load (`hPtr : p = base + 8#64` against `ptsTo base .full hdr`).
    - `.w8` slice store into `ptsTo buf .full bs` closed in ONE `v5_vcgen` call! -/
theorem test_record_dead_branch_alias_load_and_slice_store (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64)
    (base p buf : BitVec 64) (hPtr : p = base + 8#64)
    (hdr bs : List (BitVec 8)) (hHdr : hdr.length = 16) (hBs : bs.length = 8)
    (k : Nat) (hk : k + 1 < 2 ^ 64) :
    (ptsTo base .full hdr ∗ ptsTo buf .full bs) ⊢
      wpFnTerm (progArch arm64V4Arch .erased progRecord baseEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased baseEnv { tlsBase := 0#64 } fnRecordUpdate ab
        (fun rets =>
          ⌜rets = [Val.decodeLE .w32 ((hdr.drop 8).take 4)]⌝ ∗
          ptsTo base .full hdr ∗ ptsTo buf .full (bs.set 3 0xab#8))
        (fun _ => emp) (fun o _ => onExit o)
        [.int .w64 p, .int .w64 buf, .int .w64 (BitVec.ofNat 64 (k + 1))] := by
  v5_vcgen

/-- Standalone `prog_branch_grind` resolves `BitVec.ofNat 64 (k + 1) == 0#64 = false`
    in 1 line without manual `BitVec.toNat` arithmetic. -/
theorem test_prog_branch_grind_countdown (k : Nat) (hk : k + 1 < 2 ^ 64) (P Q : Prop) (hq : Q) :
    (if (BitVec.ofNat 64 (k + 1) == 0#64) = true then P else Q) := by
  prog_branch_grind
  exact hq

/-! ## 3. Thin Tier-0 `ProofLib.IPM` Bridge (`ipm <verb>` + `v5_ipm_*` + `ElimUninit`) -/

private def WidgetInv (p : BitVec 64) (x : BitVec 64) : SepProp :=
  ∃ₛ tag : BitVec 8, ⌜tag = 0x55#8⌝ ∗ ptsToU64 p .full x

private def fnStackWidget : V4Fn where
  cc := 1
  allocas := [{ size := 16, align := 8 }]
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]                    -- args.reverse = [ro, p]
        ops :=
          [ .load .w64 1,                                   -- [x, ro, p]
            .load .w8 1,                                    -- [b0, x, ro, p]
            .pure (.allocaAddr 0 0) [],                     -- [ab0, b0, x, ro, p]
            .store .w64 0 2 ]                               -- store x to ab0
        term := .ret [2] } ]

private def progStackWidget : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnStackWidget, cc := 1 }

/-- Full Tier-0 IPM workflow on a `wpProgCall` goal:
    - Enters IPM mode (`ipm enter as [[hW, [hWand, pers hRo]], ...]`),
    - Unpacks `WidgetInv` via `ipm have`, cancels a magic wand `-∗` via `ipm have ... with [...]`,
    - Steps `MidProg` inside IPM mode via `v5_ipm_do`,
    - Reclaims stack allocas and frames the postcondition via `v5_ipm_reclaim`! -/
theorem test_tier0_ipm_bridge_struct_wand_and_reclaim (onExit : ProcessOutcome → Prop)
    (p ro : BitVec 64) (x : BitVec 64) (roBs : List (BitVec 8)) (hRoLen : roBs.length = 4)
    (R : SepProp) :
    (WidgetInv p x ∗ (ptsToU64 p .full x -∗ R) ∗ □ ptsTo ro .discarded roBs) ⊢
      wpProgCall arm64V4Arch .erased progStackWidget baseEnv { tlsBase := 0#64 }
        (fun o _ => onExit o) 0 1 [.int .w64 p, .int .w64 ro]
        (fun rets => ⌜rets = [.int .w64 x]⌝ ∗ R ∗ ptsTo ro .discarded roBs) := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8]
  ipm enter as [[hW, [hWand, pers hRo]], [pure hBound, [hSlot0, hSlot1]]]
  ipm ctx unfold [WidgetInv]
  ipm have exists _tag, [pure _hTag, hP] from hyp hW
  -- Step `MidProg` straight through `EnvsEntails` using `v5_ipm_do`!
  v5_ipm_do (prog_steps_block)
  -- Cancel the magic wand `ptsToU64 p .full x -∗ R` in 1 line inside IPM!
  ipm have hR from hyp hWand with [hyp hP]
  -- Reclaim stack alloca slots and frame `R ∗ ptsTo ro .discarded roBs`!
  v5_ipm_reclaim

/-- Test `ElimUninit` modal materialization via `ipm update` directly on a `wpProgCall` goal. -/
theorem test_tier0_ipm_update_materialize_uninit (onExit : ProcessOutcome → Prop)
    (p ro : BitVec 64)
    (hAfter : ∀ bs : List (BitVec 8), bs.length = 8 →
      ptsTo p .full bs ⊢
        wpProgCall arm64V4Arch .erased progStackWidget baseEnv { tlsBase := 0#64 }
          (fun o _ => onExit o) 0 1 [.int .w64 p, .int .w64 ro] (fun _ => emp)) :
    ptsToUninit p 8 ⊢
      wpProgCall arm64V4Arch .erased progStackWidget baseEnv { tlsBase := 0#64 }
        (fun o _ => onExit o) 0 1 [.int .w64 p, .int .w64 ro] (fun _ => emp) := by
  ipm enter as hU
  ipm update exists bs, [pure hLen, hPts] from hyp hU
  ipm goal apply by hAfter bs hLen
  ipm frame

/-! ## 4. Tier-1 (`BufReaches`) `v5_cfg_cases` + `v5_vcgen` (Zero Manual Cell Indices!) -/

/-- A 3-block Tier-1 buffer-transform function with an initialized source buffer and an
    uninitialized 16-byte destination buffer:
    - Block 0: reads byte at `src + 1#64`, checks `flag == 0#64` (pruned by `Sym.Grind`), jumps to block 1.
    - Block 1: writes two `.w64` words into `.uninit dst 16` (at `dst` and `dst + 8#64`) and updates
      byte 0 of `src`, then returns the loaded byte. -/
private def fnBufTransform : V4Fn where
  cc := 0
  allocas := []
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64, .int .w64]        -- args.reverse = [flag, dst, src]
        ops :=
          [ .pure (.const .w64 1#64) [],                    -- [1, flag, dst, src]
            .pure (.bin .add .w64) [3, 0],                  -- [src+1, 1, flag, dst, src]
            .load .w8 0,                                    -- [b1, src+1, 1, flag, dst, src]
            .pure (.const .w64 0#64) [],                    -- [0, b1, src+1, 1, flag, dst, src]
            .pure (.cmp .eq .w64) [3, 0] ]                  -- [flag==0, 0, b1, src+1, 1, flag, dst, src]
        term := .condBr 0 2 [] 1 [7, 6, 2] },
      { params := [.int .w64, .int .w64, .int .w8]          -- args.reverse = [b1, dst, src]
        ops :=
          [ .pure (.const .w64 0x11#64) [],                 -- [0x11, b1, dst, src]
            .store .w64 2 0,                                -- write 8 bytes at dst (splits uninit 16 -> init 8, uninit 8)
            .pure (.const .w64 8#64) [],                    -- [8, 0x11, b1, dst, src]
            .pure (.bin .add .w64) [3, 0],                  -- [dst+8, 8, 0x11, b1, dst, src]
            .pure (.const .w64 0x22#64) [],                 -- [0x22, dst+8, 8, 0x11, b1, dst, src]
            .store .w64 1 0,                                -- write 8 bytes at dst + 8#64 (fills uninit 8)
            .pure (.const .w8 0xff#8) [],                   -- [0xff, 0x22, dst+8, 8, 0x11, b1, dst, src]
            .store .w8 7 0 ]                                -- write 0xff at src[0]
        term := .ret [5] },
      { params := []
        ops := [.pure (.const .w8 0#8) []]
        term := .ret [0] } ]

/-- Tier-1 `BufReaches` proof using `BufReaches.of_cfgTable_blocks` + `v5_cfg_cases` + `v5_vcgen`:
    ZERO manual `buf_load idx`, ZERO manual `buf_store idx`, ZERO manual `BufCell.read_*`/`write_*`! -/
theorem test_tier1_buf_cfg_cases_and_vcgen
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (src dst : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 4)
    (flag : BitVec 64) (_hFlag : flag ≠ 0#64) :
    let pfn := promoteFn fnBufTransform Mem2RegPlan.empty
    let m0 : BufMem := [.init src .full bs, .uninit dst 16]
    let mOut : BufMem :=
      [ .init src .full (bs.set 0 0xff#8),
        .init dst .full (Val.encodeLE .w64 (.int .w64 0x11#64)),
        .init (dst + 8#64) .full (Val.encodeLE .w64 (.int .w64 0x22#64)) ]
    BufReaches pfn symAddr ab tls
      (fun out m' => out = .ret [.int .w8 bs[1]] [] ∧ m' = mOut)
      0 [.int .w64 src, .int .w64 dst, .int .w64 flag] [] m0 := by
  intro pfn m0 mOut
  let Inv : BlockId → List Val → RegEnv → BufMem → Nat → Prop
    | 0, vs, rs, m, k =>
        vs = [.int .w64 src, .int .w64 dst, .int .w64 flag] ∧ rs = [] ∧ m = m0 ∧ k = 1
    | 1, vs, rs, m, k =>
        vs = [.int .w64 src, .int .w64 dst, .int .w8 bs[1]] ∧ rs = [] ∧ m = m0 ∧ k = 0
    | _, _, _, _, _ => False
  refine BufReaches.of_cfgTable_blocks [0, 1, 2] Inv (fun b hb => by
      revert b hb
      v5_cfg_cases
      · -- block_0: auto-indexed load from cell 0, dead branch `flag == 0` pruned, `hJump` to block_1!
        rcases hInv with ⟨rfl, rfl, rfl, rfl⟩
        v5_vcgen
      · -- block_1: two `.uninit` stores + `.init` `.w8` store + return VC closed in ONE `v5_vcgen`!
        rcases hInv with ⟨rfl, rfl, rfl, rfl⟩
        v5_vcgen)
    0 (by decide) [.int .w64 src, .int .w64 dst, .int .w64 flag] [] m0 1 ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Sibling-Goal Preservation (`v5_ipm_frame` / `v5_ipm_do`) & Multi-`Nat` `hJump` Regression Tests -/

/-- `v5_ipm_frame` and `v5_ipm_do` must leave sibling goals untouched in multi-goal proofs. -/
theorem test_v5_ipm_preserves_sibling_goals (p q : BitVec 64) (v w : BitVec 64) :
    ((ptsToU64 p .full v ∗ ptsToU64 q .full w) ⊢ (ptsToU64 q .full w ∗ ptsToU64 p .full v)) ∧
    ((ptsToU64 p .full v) ⊢ (ptsToU64 p .full v)) := by
  constructor
  · v5_ipm_frame
  · exact Entails.rfl

/-- `v5_ipm_do` inside IPM mode preserves a non-IPM sibling entailment goal untouched. -/
theorem test_v5_ipm_do_preserves_non_ipm_sibling (p q : BitVec 64) (v w : BitVec 64) :
    ((ptsToU64 p .full v ∗ ptsToU64 q .full w) ⊢ (ptsToU64 q .full w ∗ ptsToU64 p .full v)) ∧
    ((ptsToU64 p .full v) ⊢ (ptsToU64 p .full v)) := by
  constructor
  · ipm enter as [hp, hq]
    v5_ipm_do (sep_perm)
  · exact Entails.rfl

/-- `tryDispatchBufCfgJump` backtracks past an earlier `Nat` parameter (`_extraNat`) to find the
    true induction measure `k : Nat`. -/
theorem test_tier1_buf_hjump_backtracks_nat_vars
    (_extraNat : Nat)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (src dst : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 4)
    (flag : BitVec 64) (_hFlag : flag ≠ 0#64) :
    let pfn := promoteFn fnBufTransform Mem2RegPlan.empty
    let m0 : BufMem := [.init src .full bs, .uninit dst 16]
    let mOut : BufMem :=
      [ .init src .full (bs.set 0 0xff#8),
        .init dst .full (Val.encodeLE .w64 (.int .w64 0x11#64)),
        .init (dst + 8#64) .full (Val.encodeLE .w64 (.int .w64 0x22#64)) ]
    BufReaches pfn symAddr ab tls
      (fun out m' => out = .ret [.int .w8 bs[1]] [] ∧ m' = mOut)
      0 [.int .w64 src, .int .w64 dst, .int .w64 flag] [] m0 := by
  intro pfn m0 mOut
  let Inv : BlockId → List Val → RegEnv → BufMem → Nat → Prop
    | 0, vs, rs, m, k =>
        vs = [.int .w64 src, .int .w64 dst, .int .w64 flag] ∧ rs = [] ∧ m = m0 ∧ k = 1
    | 1, vs, rs, m, k =>
        vs = [.int .w64 src, .int .w64 dst, .int .w8 bs[1]] ∧ rs = [] ∧ m = m0 ∧ k = 0
    | _, _, _, _, _ => False
  refine BufReaches.of_cfgTable_blocks [0, 1, 2] Inv (fun b hb => by
      revert b hb
      v5_cfg_cases
      · rcases hInv with ⟨rfl, rfl, rfl, rfl⟩
        v5_vcgen
      · rcases hInv with ⟨rfl, rfl, rfl, rfl⟩
        v5_vcgen)
    0 (by decide) [.int .w64 src, .int .w64 dst, .int .w64 flag] [] m0 1 ⟨rfl, rfl, rfl, rfl⟩

/-! ## 6. Negative Regression Tests (`#guard_msgs`) -/

/-- error: v5_cfg_cases: expected a `∀ (b : BlockId), ...` goal from `*_of_cfgTable*` -/
#guard_msgs in
example : True := by
  v5_cfg_cases

/-- error: v5_vcgen: goal is not a V5 Tier-0 (`MidProg`/`EnvsEntails`), Tier-1 (`BufReaches`), or closable pure VC -/
#guard_msgs in
example (P : Prop) : P := by
  v5_vcgen

end ProofLib.Arm64.Testing.V5.VevalIter3Tests
