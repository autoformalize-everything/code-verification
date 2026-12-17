# ProofLib V5 AArch64 Verification Cookbook (`ProofLib/Arm64/V5/`)

Practical API and tactic reference for proving compiled AArch64 functions with **ProofLib V5**'s two-tier IR (`ProofLib.Arm64.V5` over `ProofLib.Core.V5` and `arm64-decompile --v4-atom-bridge` `Arm64AbiLowerSoundTerm*` certificates; `Role::Proof`, `0 TCB`). Import [`ProofLib.Arm64.V5`](../V5.lean) or [`Arm64Bridge.lean`](Arm64Bridge.lean) privately in proof files (`import ProofLib.Arm64.V5`); it transitively imports `ProofLib.Core.V5` (including [`CorePureEval.lean`](../../Core/V5/CorePureEval.lean) for fast pure-op and two's-complement negative-offset normalization) and `ProofLib.Arm64.V4.Upper`.

> [!NOTE]
> **Status & Active Tiers:**
> - **ProofLib V5** is the **sole forward-looking IR** (active today for `.erased` AArch64 scalar FP raw islands, scalar loops, and NEON SIMD; planned target scope includes a future x86-64 backend and `.traced` CT bridges/tactics), while **ProofLib V2** ([`ProofLib/VDec/V2/COOKBOOK.md`](../../VDec/V2/COOKBOOK.md)) remains the **ARM64 production default** through the V5 Iter-2 sprint and **Shallow V4** ([`ProofLib/Arm64/V4/COOKBOOK.md`](../V4/COOKBOOK.md)) is deprecated (legacy maintenance only). For current `.traced` CT proofs today, use [`ProofLib/Effects/README.md`](../../Effects/README.md) (`CtFnSpecAt` / `WpAtEff`) or [`ProofLib/Arm64/V4/Arm64CtBridge.lean`](../V4/Arm64CtBridge.lean) (`CtCallSummary` / `v4_ct_call`) until V5 `.traced` tactics and bridges land.
> - **V5 Tiers:** Use **Tier 0 (`MidProg`)** and **Tier 1 (`Mem2Reg` + `BufReaches`)**.

---

## 1. Tier Selection Decision Tree

| Function / Call-Graph Shape | Recommended Tier | Key Mechanism |
|---|---|---|
| Raw-pointer multi-function C/Rust clusters (`ptsToSlice` / `AbiCallOk` external calls), `sret`, self-recursion with `frameSize > 0`, arbitrary SL invariants, syscalls, uninit page scans, or NEON SIMD / scalar FP (`Op.isaRaw`) | **Tier 0 (`MidProg`)** | `wpProgCall` / `wpProgCallN`, `MidBlockCtx`, `prog_steps_block`, `prog_isa_raw`, `prog_inline`, `prog_call!`, `prog_ext_call!` |
| Leaf or multi-call function with fixed disjoint buffers/structs, scalar stack spills, 0-alloca leaves (`Mem2RegPlan.empty`), or pointer-out-param calls (`&out`) | **Tier 1 (`Mem2Reg` + `BufReaches`)** | `Mem2RegPlan.empty` / `inferEntryAbs`, `BufReaches`, `liftedCall`, `wpProgCall_of_*` |
| Calling legacy V1/V2/V4 leaves (e.g. `my_calloc`, `my_memset`, `SVC #0` wrappers) from either tier | **Uniform `AbiCallOk` Seam** | `Arm64ExtSound`, `V4CallSpec.ofCallSpec{Exact,Sret}`, `fnSpecAt_of_abiCallOk_{seam,gpr}` |

**Mix Tier 0 and Tier 1 freely in one `MidProg`:** Prove pure/buffer-indexed leaves in Tier 1 (`BufReaches`), plug them into `MidProg` via `wpProgCall_of_bufReaches[_noKept]` or `wpProgCall_of_mem2reg[_noKept]`, and verify callers in Tier 0 (`MidProg`).

---

## 2. Tier 0 (`MidProg`) Quick Reference

Register internal `V4Fn`s in a `MidProg` (`MidProg.empty`, `MidProg.add`, `MidProg.ofList`), link them incrementally via `Arm64ProgLinked` (`arm64ProgLinked_{empty,add}`) or `Arm64ProgLinkedTpidr` (`arm64ProgLinkedTpidr_{empty,add}`, lifting `*NoTpidr*` certs via `arm64NoTpidr_to_tpidr` / `arm64NoTpidrWith_to_tpidrWith`), and export closed machine theorems with `{abiCallOk,fnSpecAt}_of_wpProgCall[_noTpidr|_ctx|_tpidr|_tpidr_ctx|_withTpidr|_gpr]` (or `{abiCallOk,fnSpecAt}_of_singleMidFn_*` / `fnSpecAt_of_callSpec_singleMidFn_*`).

- **Stepping, L2 Blocks, Switch, Slice Loads, & `Op.isaRaw`** ([`MidProg/Tactics.lean`](../../Core/V5/MidProg/Tactics.lean), [`Arm64RawStep.lean`](Arm64RawStep.lean)):
  - `prog_enter` — enter a `wpBlockTerm` / `wpFnTerm` block (reducing `L2.raiseFn` linearly once on entry and normalizing `remapV4Fn`).
  - `prog_steps` / `prog_steps N` — step straight-line pure ops (including FP-relative two's-complement negative offsets `(ab 0 + N) + 0xffff...`), registered deterministic `Op.isaRaw` NEON/FP ops (`prog_isa_raw`), exact loads/stores, byte-0 `ldrb` from `ptsToU64`/`ptsToU32`/`ptsToU16`, general-width slice loads (`.w8`/`.w16`/`.w32`/`.w64`), `Term.switch`, and non-cyclic `Term.br` jumps with a hard fuel cap (`maxSteps := 128`) and visited-block cycle guard. Unfolds local `abbrev`s wrapping `wpBlockTerm` (e.g. `MidBlockCtx.wpBlk`) automatically.
  - `prog_steps_block` / `prog_steps_block N` — same, crossing a leading/trailing `Term.br` when entering a block and stopping at the first branch/jump out of that block (ideal inside loops and large CFGs).
  - `MidBlockCtx` — bundle `(prog, ext, cfg, onExit, fn, ab, post)` once and write `ctx.wpBlk blkId args` / `ctx.wpFn args` instead of repeating 9-argument `wpBlockTerm` signatures across block helpers.
  - `prog_isa_raw`, `prog_pure`, `prog_pure_n N`, `prog_load`, `prog_load_uninit`, `prog_store`, `prog_branch[_true|_false]`, `prog_materialize [addr]` (materializes `ptsToUninit addr len` into `∀ bs, bs.length = len → ptsTo addr .full bs` at call boundaries).
- **Internal & External Calls**:
  - `prog_inline` — unfold an internal `wpProgCall` / `wpProgCallN` or `Op.call` / `Term.tailCall` to its `MidFn` body.
  - `prog_call! hLemma [=> _ | => r0 | => (r0, r1)]` (or `prog_call hLemma [with F]`) — apply a proven internal `wpProgCall` / `wpProgCallN` lemma with automatic framing and optional return unpacking.
  - `prog_ext_call! [hExt] [=> _ | => r0 | => (r0, r1)]` (or `prog_ext_call hExt [with F]`, concrete-`AtomSep` `wpProgOps_call_ext_{gpr0,gpr1,gpr2,sret}[_bupd]`, `wpProgTerm_tailCall_ext_gpr{0,1,2}[_bupd]`) — step an external call (`P.fns sym = none`): omit `hExt` to auto-resolve `Arm64EnvCtx.withCall` chains (through user `def` wrappers), keep `IsPersistent` atoms (e.g. `ptsTo ro .discarded bs`) in the frame across consecutive calls, split leading `⌜...⌝` pure guards into subgoals, handle `bupd` / `ptsTo → |==> ptsToUninit` reclamation, and unpack `rets` (`=> _` for void/`sret`, `=> r0` for 1 GPR, `=> (r0, r1)` for 2 GPRs).
- **Stack Allocas, Loops, & Self-Recursion (`frameSize > 0`)**:
  - `prog_alloca_split (ab 0) into [8, 8, 16]` — split `ptsToUninit` (unfolding `midAllocaRes`/`allocaRes`) into flat contiguous slices.
  - `prog_reclaim` (`prog_alloca_reclaim`) — step `.ret` if present, normalize `AllocaSlot.size`, expand stack-targeted `ptsToU*`, cancel `midAllocaRes` pure bounds, and pack stack pieces into `|==> midAllocaRes` in 1 line.
  - `wpBlockTerm_loop_gen` / `wpBlockTerm_wf_loop_gen` — strong `Nat` or well-founded induction over `wpBlockTerm` (works under `progArch` / `progArchN`).
  - **Self-recursion with `frameSize > 0`**: prove depth-indexed `wpProgCallN` via `arm64_wpProgCallN_rec_gen` (stepping recursive calls with `prog_call! (ih ...)`), link with `Arm64ProgLinkedDepth[Tpidr]` (`arm64ProgLinkedDepth[Tpidr]_single`), and export via `{abiCallOk,fnSpecAt}_of_wpProgCallN_{noTpidr,ctx,tpidr}`.

- **Flat CFG Cutpoint Tables, `Sym.Grind` VCGen, & Tier-0 `ProofLib.IPM` Bridge** ([`CfgCases.lean`](../../Core/V5/CfgCases.lean), [`MidProg/VCGen.lean`](../../Core/V5/MidProg/VCGen.lean), [`MidProg/IpmBridge.lean`](../../Core/V5/MidProg/IpmBridge.lean)):
  - `wpBlockTerm_of_cfgTable[_blocks|_wf]` / `wpFnTerm_of_cfgTable[_blocks]` / `MidBlockCtx.of_cfgTable_blocks` / `MidBlockCtx.wpFn_of_cfgTable_blocks` + **`v5_cfg_cases` (`v5_cfg_cases [b₀, b₁, ...]`)** — turns a multi-block CFG into one compact cutpoint table with cleanly tagged `case block_<id>` subgoals (`args, m, hJump`) and automatic closure of unreachable / `⌜False⌝`-invariant blocks.
  - **`v5_vcgen` / `v5_vcgen [h₁, ...]` / `v5_vcgen_block`** — persistent `Lean.Meta.Sym.Grind` E-graph VC generator over Tier-0 `MidProg` (and `EnvsEntails` IPM goals): unpacks `∃ₛ`/`⌜φ⌝` preconditions into the live E-graph, runs `CorePureEval` straight-line steps, prunes infeasible `Term.condBr` branches silently and splits live branches with `hCond` internalized, resolves non-syntactic pointer offsets (`base + (pos &&& mask)`, aliases) in `Op.load` / `Op.store` (including `.w8` slice stores), dispatches CFG-table `hJump` transitions, and closes finished `Term.ret` goals via `prog_reclaim` + `v5_ipm_frame`.
  - **`prog_branch` / `prog_branch_grind`** — resolves branch conditions via `omega`/`grind`/`Sym.Grind` before falling back to a split.
  - **Tier-0 `ProofLib.IPM` bridge (`ProofLib.IPM.Dsl` re-exported automatically)**: use `ipm enter [as <pat>]`, `ipm have`, `ipm update` (with structural `ElimBupd`/`ElimUninit` instances on `wpProgCall`/`wpProgCallN`/`wpOps`/`wpTerm`), `ipm goal`, `ipm frame!`, and `ipm exit` directly on Tier-0 goals. Bridge seamlessly between `EnvsEntails` and `prog_*` tactics with `v5_ipm_do <tac>`, `v5_ipm_unpack`, `v5_ipm_frame`, `v5_ipm_apply <lem>`, and `v5_ipm_reclaim`.
  - **Common pure & SL helpers ([`Core/V5/Helpers.lean`](../../Core/V5/Helpers.lean))**: re-exported automatically via `ProofLib.Core.V5` / `ProofLib.Arm64.V5`: `trunc32_zext64` (`simp`-handled in V5 via `bv32_trunc_zext64`; kept non-`@[simp]` in `AtomSep.Pure`), `bv64_add_ofNat` (non-`@[simp]`), `bv64_sub_ofNat` (non-`@[simp]`), `leBytes64_len`, `leBytes32_len`, `leBytes128_append64`, plus `IpmLogic`-polymorphic (`ProofLib.Core.V5.*`) and concrete (`AtomSep.*`) `ptsToU64_to_uninit`, `ptsToU32_to_uninit`, `bupd_pair`, `bupd_sep_pair`, `ptsTo_split_prefix`, and `ptsTo_split_at`.
  - **NEON `CMGE` (`#0` & 3-register), `FCVTAS`/`FCVTAU`, & `DMB` barriers ([`Arm64RawStep.lean`](Arm64RawStep.lean))**: `@[prog_isa_raw]` steppers cover `CMGE #0` (`8B`/`16B`/`4S`/`2D`, parameterized `wpOps_isaRaw_cmgeZero`), 3-register `CMGE` (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`, parameterized `wpOps_isaRaw_cmge`), and `FCVTAS`/`FCVTAU` (`0x188..0x18f`, parameterized `wpOps_isaRaw_fcvta`/`fcvtas`/`fcvtau`). AArch64 `DMB`/`DSB`/`ISB` barriers (`Arm64.Instr.barrier`) lower to `[]` ops (`execInstPure_dmb`).

### Worked Recipe: Multi-Block CFG Table (`v5_cfg_cases` + `v5_vcgen` + Tier-0 IPM)

```lean
-- 1. Define one flat cutpoint table `T : BlockId → List Val → Nat → SepProp`:
refine ctx.wpFn_of_cfgTable_blocks [0, 1, 2, 3] T (by decide) ?_ args m
v5_cfg_cases                    -- emits `case block_0`, `block_1`, ...; auto-closes `⌜False⌝` blocks
· v5_vcgen                      -- unpacks `⌜...⌝`/`∃ₛ`, resolves `base + (pos &&& mask)`, prunes dead branches
· ipm enter as [hRec, hWand]    -- unpack struct predicates & cancel wands in IPM without manual `sep_perm`
  ipm have [hVal, hBuf] consuming hRec by unfold_record
  v5_ipm_do prog_steps_block    -- step `MidProg` inside IPM mode and stay in IPM mode
  v5_ipm_reclaim                -- reclaim allocas + frame postcondition + close pure VCs via `Sym.Grind`
```

### Worked Recipe: Multi-Call Cluster (`withCall`, `=>`, `sret`, Persistent `.rodata`, `MidBlockCtx`, & Recursion)

```lean
-- 1. Build `ext` and prove `Arm64ExtSound` incrementally (no custom `calls` lambdas):
private def myExt := ((Arm64EnvCtx.empty.withCall symA 1 specA).withCall symB 2 (V4CallSpec.ofCallSpecSret 2 1 sretSpec))
private theorem myExtSound : Arm64ExtSound onExit ctx myExt :=
  (arm64ExtSound_empty.withCall_callSpec hSpecA).withCall_sret hSretSpec
-- 2. Link internal functions with `arm64ProgLinked_add` (or `arm64ProgLinkedTpidr_add`):
private theorem myLinked : Arm64ProgLinked onExit ctx myProg myExt stackOf .sysv :=
  (arm64ProgLinked_empty myExtSound).add hLowerA
-- 3. Step calls with auto-`withCall`, persistent `.rodata` framing, `=>` unpacking, and 1-line `prog_reclaim`:
theorem my_caller_wp : ptsTo ro .discarded bs ⊢ wpProgCall arm64V4Arch .erased myProg myExt cfg onExit sym 1 args post := by
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [8]; prog_steps_block
  prog_ext_call! => r1                       -- auto-resolves `withCall`, keeps `ptsTo ro .discarded`, unpacks `r1`
  prog_ext_call! => _                        -- `sret` call (`aapcs64Sret`) unpacked via `=> _`
  prog_steps_block; prog_reclaim; sep_perm
-- 4. Self-recursive `frameSize > 0`: `arm64_wpProgCallN_rec_gen` + `Arm64ProgLinkedDepth`:
--    `refine arm64_wpProgCallN_rec_gen (inv := ...) (post := ...) fun d args ih => by ...; prog_call! (ih ...); ...`
--    Export: `abiCallOk_of_wpProgCallN_noTpidr (arm64ProgLinkedDepth_single hExt hLower) ...`
```

---

## 3. Tier 1 (`Mem2Reg` + `liftedCall` + `BufReaches`) Quick Reference

Promote scalar stack allocas into pure local registers (`RegEnv`) and run buffer-only loops in pure `Prop` (`BufReaches` over `BufMem := List BufCell`, with `BufCell.init` / `BufCell.uninit`) with zero separation logic inside the body.

1. **Plan & Decide-Check** ([`Mem2RegAllocas.lean`](../../Core/V5/Tier1/Mem2RegAllocas.lean)):
   - For 0-alloca or unpromoted functions, use `Mem2RegPlan.empty` with `checkMem2Reg_empty fn` (O(1), avoiding `inferEntryAbs` and `decide` on L2 functions; block entry also hits the `promoteOps_empty` fast path).
   - Otherwise define `Mem2RegPlan` with `fields : List PromotedField`, `kept : List KeptRange` (prefer `kept := []` whenever every stack slot is promoted or passed as a scalar out-param via `liftedCall`), `retArities`, and `entryAbs := inferEntryAbs fn retArities`, validated once via `checkMem2Reg myFn myPlan = true := by decide`.
2. **Pure Buffer Execution (`BufReaches`)** ([`Tier1/Tactics.lean`](../../Core/V5/Tier1/Tactics.lean), [`Tier1/VCGen.lean`](../../Core/V5/Tier1/VCGen.lean)):
   - `buf_enter` / `buf_steps` / `buf_pure` / `buf_pure N` (bounded `N`-op batching) / `buf_branch` / `buf_br` / `buf_ret`.
   - **Automated `Sym.Grind` VCGen & auto-indexed memory**: `v5_vcgen` / `v5_vcgen_block` (and standalone `buf_load_auto` / `buf_store_auto`) automatically infer which `BufMem` cell owns `addr`, discharge `BufCell.read`/`write` bounds & alignment obligations via the persistent `Sym.Grind` E-graph, prune dead `condBr` branches, dispatch `hJump`, and close pure `Term.ret` VCs.
   - Explicit O(1) indexed memory access when manual control is preferred: `buf_load idx`, `buf_load_uninit idx`, `buf_store idx` (auto-reducing literal-index `BufMem.replaceAt`; pair with `BufCell.read_*` / `BufCell.write_*`, including `BufCell.write_init_w8`, `BufCell.write_uninit_{zero_eq,zero_gt,at_tail}`, and `BufCell.write_uninit_w{64,32}_zero_{eq,gt}`).
   - Loops & flat CFG tables: `BufReaches.loop_nat` (single loop) or `BufReaches.of_cfgTable[_blocks|_blocks_wf]` + `v5_cfg_cases` (multi-block cutpoint tables).
3. **Promoted Calls & `liftedCall` (`arm64WpPromotedBlock` / `arm64WpFuncM`)**:
   - Step promoted blocks with `funcm_enter`, `funcm_steps`, `funcm_pure N`, `funcm_load` (exact `ptsTo`/`ptsToU*`, byte-0 `ldrb` from `ptsToU64`/`ptsToU32`/`ptsToU16`, and `.w8`/`.w16`/`.w32`/`.w64` slice loads), `funcm_store`, `funcm_branch`, `funcm_call h` (supporting `wpFuncM_call_bupd` / `wpFuncM_progCall_bupd`), and `funcm_lifted_call h` (supporting `bupd` preconditions via `wpFuncM_liftedCall[_1]_bupd_intro`, or `arm64WpFuncM_liftedCall_1[_some]`).
   - Drop into pure `BufReaches` for any call-free loop via `arm64WpPromotedBlock_of_bufReaches` (or pack existential witnesses with `BufWitness` / `wpFnTerm_of_bufWitness`).
4. **Bridging to `MidProg` or Standalone `AbiCallOk` / `FnSpecAt`**:
   - Plug into `MidProg`: `wpProgCall_of_mem2reg[_noKept]`, `wpProgCall_of_wpPromotedBlock[_noKept]`, `wpProgCall_of_bufReaches[_noKept]`, or `wpProgCall_of_pureReaches`.
   - Standalone export: `{abiCallOk,fnSpecAt}_of_funcIR_buf_{noTpidr,tpidr}`, `abiCallOk_of_funcIR_buf_noTpidr_{conseq,gpr}`, `fnSpecAt_of_callSpec_funcIR_buf_noTpidr`, `{abiCallOk,fnSpecAt}_of_funcIR_promoted[_noKept]_{noTpidr,tpidr}` (plus `*_tpidrWith_withTpidr`).

```lean
private def myPlan : Mem2RegPlan :=
  { fields := [⟨0, 0, .w64⟩], kept := [], retArities := [(0, 1)], entryAbs := inferEntryAbs myFn [(0, 1)] }
private theorem myPlan_ok : checkMem2Reg myFn myPlan = true := by decide
-- Inside `BufReaches`: `buf_enter; buf_pure 4; buf_load 0; · exact BufCell.read_init_zero ...; buf_store 1; · exact BufCell.write_uninit_w64_zero_eq ...`
-- Plug into `MidProg`: `refine wpProgCall_of_bufReaches_noKept myPlan hLookup rfl myPlan_ok rfl hReach hPost`
```

---

## 4. Uniform `AbiCallOk` / `sret` Escape-Hatch Seam & Multi-Entrypoint Exports

Legacy V1/V2/V4 leaves (such as `my_calloc`, `my_memcpy`, or raw syscall wrappers) plug straight into both ProofLib V5 tiers without re-decompiling or re-lifting:

- **`AbiCallOk` / V2 `CallSpec` / `sret` → `Arm64ExtSound` (`Arm64EnvCtx.withCall`)**:
  - `V4CallSpec.ofCallSpecExact ccId nArgs nRets cs` (with `fnSpecAt_ofCallSpecExact`, `v4SpecExact`) — exact-GPR V2 `CallSpec` adapter.
  - `V4CallSpec.ofCallSpecSret ccId nArgs cs` / `mkV4SretSpec ccId nArgs pre post` (with `fnSpecAt_ofCallSpecSret`, `fnSpecAt_of_abiCallOk_ofCallSpecSret`) — exact `sret` (`x8`) adapter handling `CallSig.sret` (`x8` first) ↔ `aapcs64Sret` (`x8` last) rotation automatically.
  - `arm64ExtSound_{empty,withCall,withCall_callSpec,withCall_sret,withCall_abiCallOk_gpr}` — composable external-environment soundness proofs with zero manual `Or.inl`/`Or.inr` case splits.
  - `fnSpecAt_of_abiCallOk_{seam,gpr}` / `abiCallOk_seam_fnSpecAt` — direct `AbiCallOk` ↔ `FnSpecAt` adapters.

### Multi-Entrypoint Recipe (Separate Public `FnSpecAt` + `AbiCallOk` Exports)

```lean
-- 1. Chain external callees onto `Arm64EnvCtx.empty` (or `baseEnv`) and prove `Arm64ExtSound`:
let ext := (Arm64EnvCtx.empty.withCall symA 1 (V4CallSpec.ofCallSpecExact 1 2 1 specA)).withCall symB 2 (V4CallSpec.ofCallSpecSret 2 1 sretSpec)
-- 2. Export a target V2 `CallSpec` in 1 line (Tier 0 single-fn `MidProg` or Tier 1 `BufReaches`/`Mem2Reg`):
theorem my_leaf_fnSpecAt : ctx ⊢ FnSpecAt onExit entry myCallSpec :=
  fnSpecAt_of_callSpec_singleMidFn_noTpidr hExtSound rfl hLower fun args => ...
--    (or Tier 1: `fnSpecAt_of_callSpec_funcIR_buf_noTpidr` / `fnSpecAt_of_callSpec_funcIR_promoted_noKept_tpidr`)
-- 3. Derive the paired public `AbiCallOk` in 1 line:
theorem my_leaf_abiCallOk : AbiCallOk onExit entry ctx myCallSpec.toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl my_leaf_fnSpecAt
```

---

## 5. Common Pitfalls & Performance Tips

- **Module hygiene & `.olean` cones:** Start every proof file with `module`, keep `Arm64Bridge`, `Sep.Tactics`, and generated `*V4`/`*Decomp` files as **private** `import`s, and use `public import` only for types appearing in exported theorem signatures.
- **RSS budgeting via semantic 2-file splits:** Never pack a 4–6 function cluster's helpers and top-level caller into one monolith. Put leaf helpers + shared `MidProg` definitions in `*Helpers.lean` and the top-level caller + machine linking in the main file so each module builds fast with low peak RSS.
- **Large pure DAGs (`buf_pure N` / `funcm_pure N` / `prog_pure_n N`):** Unbounded `buf_steps` / `prog_steps` on 50+-op straight-line pure blocks builds huge intermediate terms; chunk with `buf_pure 8`, `funcm_pure 8`, or `prog_steps_block` + `prog_pure_n N` and `have`/`generalize` intermediate bitvector expressions.

| Symptom / Failure | Fix |
|---|---|
| `checkMem2Reg fn plan = true := by decide` returns `false` | Check `retArities` covers every `CallConvId` called in `fn`, verify `fields`/`kept` are disjoint and in-bounds, and set `entryAbs := inferEntryAbs fn retArities`. |
| `prog_steps` crosses into a loop header or stalls on big blocks | Use `prog_steps_block` (stops at first branch/jump out of the block) and chunk pure runs with `prog_pure_n N`. |
| `prog_ext_call!` cannot auto-resolve `withCall` or drops `.rodata` | Build `ext` with `Arm64EnvCtx.withCall` (or pass `hExt` explicitly); mark read-only memory `ptsTo addr .discarded bs` so `IsPersistent` framing keeps it automatically. |
| `prog_alloca_split` / `prog_reclaim` cannot match stack slots | Ensure split sizes sum to the slot size; `prog_reclaim` handles `AllocaSlot.size`, `midAllocaRes` pure bounds, and stack-targeted `ptsToU*` automatically. |
| `Arm64ProgLinked[Tpidr]` certificate flavor / stack mismatch | Lift `*NoTpidr` certs via `arm64NoTpidr_to_with` / `arm64NoTpidr_to_tpidr` and weaken stack bounds via `arm64NoTpidrWith_mono_stackNeed` / `arm64TpidrWith_mono_stackNeed`. |
| `buf_load idx` / `buf_store idx` fails on offset arithmetic | Normalize `base + off` with `BufCell.read_*` / `BufCell.write_*` (e.g., `BufCell.read_init_at`, `BufCell.read_init_zero`, `BufCell.read_init_w8`, `BufCell.write_init_w8`, `BufCell.write_uninit_w64_zero_eq`) or `BufFuncMReaches.load_uninit_exact_at`. |
