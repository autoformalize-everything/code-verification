# ProofLib V4 AArch64 Cookbook (`ProofLib/Arm64/V4/`) — Legacy Maintenance Reference

> [!CAUTION]
> **Deprecated — Legacy Maintenance Only:** **Shallow V4** (`Origins`/`MemState`/`WorldState`/`v4_vcgen`) is **deprecated for all new proofs** (`2.00×` V2 spend and `1.31×` slower Lean builds in clean-room evals).
> - For **new ARM64 production proofs**, use **ProofLib V2** ([`ProofLib/VDec/V2/COOKBOOK.md`](../../VDec/V2/COOKBOOK.md) — ARM64 production default through V5 Iter-2).
> - For **new IR proofs** (`.erased` scalar FP raw islands, scalar loops, NEON SIMD; planned target scope includes x86-64 and `.traced` CT), use **ProofLib V5** Tier 0 (`MidProg`) + Tier 1 (`Mem2Reg` + `BufReaches`) ([`ProofLib/Arm64/V5/COOKBOOK.md`](../V5/COOKBOOK.md)). For current `.traced` CT proofs today, use [`ProofLib/Effects/README.md`](../../Effects/README.md) (`CtFnSpecAt` / `WpAtEff`) or [Recipe 5](#recipe-5-constant-time--memory-bound-proofs-leakmodeltraced) (`Arm64CtBridge` / `v4_ct_call`) until V5 `.traced` tactics and bridges land.
> - Existing compiled V4 proofs remain intact and compose with V2 and V5 over `FnSpecAt`/`AbiCallOk` (zero new V4 migrations). The recipes below are preserved solely as a reference for maintaining already-landed V4 proofs.

Worked legacy maintenance recipes for compiled Linux AArch64 functions verified with ProofLib V4 ([`ProofLib.Arm64.V4`](../V4.lean), [`Upper.lean`](Upper.lean), [`Arm64ShallowBridges.lean`](Arm64ShallowBridges.lean), [`Arm64ErasedBridges.lean`](Arm64ErasedBridges.lean), [`ProofLib/Core/V4`](../../Core/V4/README.md); `Role::Proof`, `0 TCB`). See `AGENT_MEMORY.md` for the legacy cheatsheet and error→fix table, and [`README.md`](README.md) for backend architecture.

> [!IMPORTANT]
> **Mandatory certificate rule (shared by V4 maintenance and ProofLib V5):**
> **NEVER commit generated V4 IR, hint ASTs, or Cert 1/2 shards under `Proofs/`.** Always emit V4 certificates into `.gitignore`d `Generated/` via `Proofs/Build/decompile.toml` (`v4_atom_bridge = true`, `v4_no_tpidr = true`, `v4_emit_with = true`, `v4_l2 = true`, and `shards = N` for 150+ insns) wired through `scripts/LakeExports.lean` (`ensureDecompiles`). The `no-committed-v4-ir` lint in `repo-lints` / `check-trust-guards` / `pre-push-check` rejects any new committed V4 IR or Cert 1/2 files in `Proofs/`.
>
> Every worked legacy Shallow recipe in Recipes 1–2 remains compiled and mechanically verified (`0 sorry`, `0 maxHeartbeats`) in [`ProofLib/Arm64/Testing/V4/ShallowCookbookTests.lean`](../Testing/V4/ShallowCookbookTests.lean).

## Fast Routing — Existing V4 Maintenance Reference

| Scenario (Existing V4 Proofs Only) | Jump to |
|---|---|
| **Multi-buffer, callee calls, or stateful functions (Legacy Shallow)**: `Origins` / `MemState` + `CallSummary` / `WorldCallSummary` + `InstOk` + `WorldState` / `FdTable` / `LinuxSyscalls` + `Arm64ShallowBridges` + `v4_call_with` / `v4_frame` / `v4_origin_rw` | **[Recipe 1](#recipe-1-legacy-shallow-codeatom-proof-origins--callsummary--worldstate)** |
| **Multi-exit loops (`RegionLiftTerm`), flat CFG tables (`v4_cfg_cases`/`v4_vcgen`), `v4_state_simp`, `UninitRegion`, or raw slab/allocator pointer math (`FlatFallback`)**: `fnSpecAt_of_cfgTable_*`, `wpFnTerm_of_cfgTable*`, `v4_cfg_cases`, `v4_vcgen`, `v4_state_simp`, `regionLiftTerm_tailrec_loop`, `regionLiftTerm_arm64_{single_block,loop}`, `regionLiftTerm_then{,_link}`, `fnSpecAt_of_regionLiftTerm_*`, `wpOps_materialize_uninit`, `wpOps_cons_{load,store}_slab_erased`, `arm64Wp{Fn,Block}Term_of_flatFallback_*` | **[Recipe 2](#recipe-2-multi-exit-regionliftterm-loops--flatfallback-slab-interop)** |
| **Direct `tools/vdec` emission into `.gitignore`d `Generated/`** (also used by ProofLib V5): `Proofs/Build/decompile.toml` (`v4_atom_bridge = true`, `v4_no_tpidr = true`, `v4_emit_with = true`, `v4_l2 = true`, `shards = N`), `ensureDecompiles`, `no-committed-v4-ir` lint | **[Recipe 3](#recipe-3-direct-toolsvdec-emission-to-gitignored-generated-v4_atom_bridge--true)** |
| **Tiny scalar/register-only leaves (flat `wp_erased_*` without `Shallow`), stack allocas (`wp_alloca_reclaim`), TLS, & pure `Op.isaRaw` islands** | **[Recipe 4](#recipe-4-flat-wp_erased_-escape-hatch-allocas-tls--raw-islands)** |
| **Constant-time (`ElfConstantTime`) and/or `memAccessBytes` bounds** (`.traced`, `FEAT_DIT`, `CtCallSummary`, `v4_ct_call`) | **[Recipe 5](#recipe-5-constant-time--memory-bound-proofs-leakmodeltraced)** |
| **Custom `CallConv` profiles & hand-written `.S` kernels / multi-SP prologues** | **[Recipe 6](#recipe-6-callconv-profiles--custom-s-kernels)** |
| **Orthogonal heap-budget reasoning (`AllocModel`, `MallocngBudgetIface`/`MallocngOomIface`, & `origin_budget_solve`)** | **[Recipe 7](#recipe-7-orthogonal-heap-budgets-allocmodel-mallocng-adapters--origin_budget_solve)** |

---

## Recipe 1: Legacy Shallow `CodeAtom` Proof (`Origins` + `CallSummary` + `WorldState`)

Reference for maintaining already-landed Shallow V4 proofs that read or write multiple buffers, call helper functions, thread user/FD state, or frame untouched allocations (for new proofs, use [ProofLib V5](../V5/COOKBOOK.md) Tier 0/1 or [ProofLib V2](../../VDec/V2/COOKBOOK.md)). `Shallow` (`ProofLib.V4.Shallow`) keeps every buffer as a named `OriginId` inside `MemState`, so untouched origins frame by `rfl` / `v4_origin_rw` instead of manual `ptsTo` permutation chains, and [`Arm64ShallowBridges.lean`](Arm64ShallowBridges.lean) (re-exported by [`Upper.lean`](Upper.lean)) connects `Shallow` directly to `Arm64AtomBridge`, `SepNoTpidr`, and concrete `AtomSep` `.erased` stepping.

### Step 1: Emit Cert 1+2 into `.gitignore`d `Generated/` via `Proofs/Build/decompile.toml`

Never commit `*V4Defs.lean`, `*V4Cert*.lean`, or `Arm64AtomHints`/`V4Fn` AST literals inside `Proofs/`. Declare the target in `Proofs/Build/decompile.toml` (wired in `lakefile.lean` via `ensureDecompiles` from `scripts/LakeExports.lean`):

```toml
# CaseStudies/<Campaign>/Proofs/Build/decompile.toml
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"     # `.gitignore`d — NEVER emit into `Proofs/`!
v4_atom_bridge = true
v4_no_tpidr = true        # emits `*_lowerSoundNoTpidr` (zero `SepNoTpidr` on TLS-free atoms)
v4_emit_with = true       # emits `*_lowerSoundNoTpidrWith` (`FrameChunksAbLayout` + symbolic callee stacks)
v4_l2 = true              # emits L2 raised IR + `checkRaise` cert (default when `v4_atom_bridge = true`)

[[fn]]
atom = "widget_copy_and_bump"
fn_name = "widgetCopyAndBump"
args = ["x0", "x1"]
ret = ["x0"]
v4_callee_stacks = ["helper:32"]
shards = 4                # required for 150+ insn atoms so `decide +kernel` stays < 2 GiB RSS
out = "WidgetCopyAndBumpV4.lean"
```

### Step 2: Multi-Buffer + Callee Call via `Origins`, `CallSummary`, `InstOk`, & `Arm64ShallowBridges`

Compiled regression test: `widgetCopyAndBump_fnSpecAt` and `widgetRawRoMutCallee_interop` in [`ShallowCookbookTests.lean`](../Testing/V4/ShallowCookbookTests.lean).

```lean
module

public import ProofLib.ABI.V2
-- Private proof-only imports (invisible to downstream `.olean` cones):
import ProofLib.Arm64.V4.Upper       -- Arm64Abi, Arm64AtomBridge, Arm64ErasedBridges, Arm64ShallowBridges, Arm64CtBridge
import ProofLib.Core.V4.Tactics      -- wp_erased_*, wp_alloca_reclaim, v4_call_with, v4_frame, v4_origin_rw, v4_ct_call
import ProofLib.Sep.Tactics          -- sep_perm, sep_frame, ptsTo_focus
import CaseStudies.Widget.Generated.WidgetAtoms
import CaseStudies.Widget.Generated.WidgetCopyAndBumpV4

public section
set_option autoImplicit false

namespace CaseStudies.Widget.Proofs

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-- 3-origin memory state: origin 0 (`immut` src), origin 1 (`mut` dst), origin 2 (untouched `aux`). -/
def widget3OriginState (srcPtr dstPtr auxPtr : BitVec 64) (srcBs dstBs auxBs : Bytes) : MemState :=
  { origins := [some ⟨.immut .discarded, ⟨srcPtr, 8⟩⟩,
                some ⟨.mut, ⟨dstPtr, 8⟩⟩,
                some ⟨.immut .discarded, ⟨auxPtr, 8⟩⟩]
    bytes := fun i => match i with | 0 => srcBs | 1 => dstBs | 2 => auxBs | _ => [] }

/-- Origin-generic callee contract: reads param 0 (`false` = immut), writes param 1 (`true` = mut). -/
def widgetHelperSummary (bumpVal : BitVec 64) : CallSummary RegWidth :=
  { params := [false, true], consumed := []
    pre := fun args exts _ => ∃ sp dp : BitVec 64, args = [.int .w64 sp, .int .w64 dp] ∧
      exts = [⟨sp, 8⟩, ⟨dp, 8⟩]
    post := fun _ _ _ rets outs fresh =>
      rets = [.int .w64 bumpVal] ∧ fresh = [] ∧
      ∃ outDst : Bytes, outs = [[], outDst] ∧ outDst.length = 8 }

/-- End-to-end `FnSpecAt` proof: calls shallow helper, loads `src`, bumps, stores `dst`, frames `aux` by `v4_origin_rw`. -/
theorem widgetCopyAndBump_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} (srcPtr dstPtr auxPtr bumpVal : BitVec 64)
    (srcBs dstBs auxBs : Bytes)
    (hSrcLen : srcBs.length = 8) (hDstLen : dstBs.length = 8) (hAuxLen : auxBs.length = 8)
    (hSrcNw : srcPtr.toNat + 8 ≤ 2 ^ 64) (hDstNw : dstPtr.toNat + 8 ≤ 2 ^ 64)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr widget_copy_and_bumpAtom.id) ctx
      envCtx widgetCopyAndBump_cc 32 .sysv widgetCopyAndBump_l2)
    (hCallee : envCtx.calls 0 0
      (V4CallSpec.ofShallowSummaryAt 0 (widgetHelperSummary bumpVal)
        (widget3OriginState srcPtr dstPtr auxPtr srcBs dstBs auxBs)
        [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8])) :
    let st0 := widget3OriginState srcPtr dstPtr auxPtr srcBs dstBs auxBs
    let expected := (Val.decodeLE .w64 srcBs).as64 + bumpVal
    let spec := mkV4GprMemSpec 0 2 1 st0
      (fun xs => xs = [srcPtr, dstPtr])
      (fun _ rs st' =>
        rs = [expected] ∧
        st'.readOrigin 0 = srcBs ∧
        st'.readOrigin 1 = AsmCore.leBytes64 expected ∧
        st'.readOrigin 2 = auxBs)
    ctx ⊢ FnSpecAt onExit (pl.atomAddr widget_copy_and_bumpAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 2 1 32 .sysv) spec) := by
  intro st0 expected spec
  -- `SepNoTpidr` synthesizes automatically for `mkV4GprMemSpec` and `ofShallowSummaryAt`!
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas rfl (callConvToCallSig?_aapcs64C 2 1 32)
    hLower fun args ab => ?_
  refine matchGprList_elim2 (Q := fun vs => wpFnTerm _ _ _ _ _ _ _ _ _ vs) fun p0 p1 => ?_
  refine pure_sepConj_elim_left fun hEq => ?_
  injection hEq with hP0 hP1; injection hP1 with hP1 _; subst p0 p1
  have hInst : InstOk st0 (widgetHelperSummary bumpVal) [Slice.fullOrigin 0 8, Slice.fullOrigin 1 8] :=
    InstOk.of_params2_immut_mut rfl rfl hWrDst0 (Slice.disjoint_of_origin_ne (by decide))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  wp_erased_enter
  -- 1. Step callee directly over `Shallow.interp`: untouched origins (`src`, `aux`) frame automatically:
  refine wpOps_cons_call_shallow_erased hCallee hInst hCalleePre fun rets outs fresh hPost => ?_
  rcases hPost with ⟨rfl, rfl, outDst, rfl, hOutLen⟩
  -- 2. Step load directly over `Shallow.interp st1` (no manual `ptsTo_focus` or `sep_perm`!):
  refine wpOps_cons_load_shallow_erased (w := .w64) (s := Slice.fullOrigin 0 8) rfl hResSrc1 hWs1 ?_
  rw [hLoadSrc]
  wp_erased_pure
  -- 3. Step store directly into `Shallow.interp (st1.storeVal ...)`:
  refine wpOps_cons_store_shallow_erased (w := .w64) (s := Slice.fullOrigin 1 8) rfl hWrDst1 hResDst1 hWs1 ?_
  wp_erased_steps
  -- 4. Untouched origins (`0` and `2`) discharge cleanly via `v4_origin_rw` / `rfl`:
  have hAuxPres : st2.readOrigin 2 = auxBs := by v4_origin_rw; exact readOrigin_applyCall_immut ..
  ...
-- Export `@[fn_spec]` / `AbiCallOk` for downstream callers or `Proofs/Link.lean`:
-- #derive_fn_specs widgetCopyAndBump_fnSpecAt
end
```

### Step 3: Interop with Existing Raw `ptsTo` Callees, `WorldCallSummary`, `WorldState FdTable`, & Linux Syscalls

- **User-state-updating callees (`WorldCallSummary`):** Package callees that mutate both `MemState` slices and user state `u ↦ u'` via `V4CallSpec.ofWorldSummaryAt` and step directly with `wpOps_cons_call_shallowWorld` (or framed single-mutable-slice raw callees via `wpOps_cons_call_shallowWorld_mut1`). Lift existing 1-mutable-slice V1 `AbiCallOk` callees directly into `FnSpecAt` over `V4CallSpec.ofShallowSummaryAt` / `V4CallSpec.ofWorldSummaryAt` via `fnSpecAt_of_shallowSummary1_abiCallOk` / `fnSpecAt_of_worldCallSummary1_abiCallOk` (or general V1 callees via `fnSpecAt_of_abiCallOk_v4`).
- **Calling a raw `ptsTo`-based `(ro, mut)` callee from `Shallow.interp st`:** Use `wpOps_cons_call_shallow_ro_mut_erased` (or `v4_call_with hCall [with F]` for arbitrary concrete/polymorphic `wpOps .call` goals).
- **Pairing `MemState` with user state (`WorldState FdTable` / custom records):** Build specs with `mkV4GprShallowSpec` and `ShallowState.withPure` (or `ShallowState.prod` / `ShallowState.map`). `Arm64ShallowBridges` supplies automatic `SepNoTpidr` instances for `Shallow.interp`, `Shallow.interpWorld`, `ShallowState.*`, `uninitRegionState`, `FlatSlab.interp`, `V4CallSpec.ofShallow{Summary,World}At`, and `V4CallSpec.ofWorldSummaryAt`, plus `@[simp]` bridges `arm64V4Arch_logic_*`, `arm64V4ArchNoTpidr_logic_*`, and `arm64Ipm_*` so `rw`/`sep_perm` work seamlessly across `V4Arch.logic` and `AtomSep.SepProp`.
- **Pre-built Linux `stdin`/`stdout` `SVC #0` syscalls (`ProofLib.Arm64.V4.LinuxSyscalls`):** Use `LinuxSyscalls.{stdinFdState,stdoutFdState,stdioFdState}`, `mk{Stdin,Stdout,Stdio}FdTable`, `wpOps_syscall_erased_step{,_noTpidr}`, `sysReadStdinTransition_sound{,_noTpidr}`, and `sysWriteStdoutTransition_sound{,_noTpidr}`. For `MRS TPIDR_EL0`-free atoms containing `SVC #0`, use `checkAtomNoMrsTpidr` + `arm64V4ArchNoTpidr` + `Arm64AbiLowerSoundTermNoTpidrSvc{,With}` + `abiCallOk_of_regionLiftTerm_abiNoTpidrSvc{,With,_noAllocas}_args` (zero `tpidrOwn` or `SepNoTpidr` obligations); for `Arm64AbiLowerSoundTermTpidr` atoms using `effErased`, use `abiCallOk_of_regionLiftTerm_abiTpidr_effErased`.

```lean
-- Step loads, stores, and memory-only callees while holding `Shallow.interpWorld widgetFdState w`:
refine wpOps_cons_load_world_erased (w := .w64) (s := Slice.fullOrigin 0 8) rfl hRes0 hWs0 ?_
wp_erased_pure
refine wpOps_cons_store_world_erased (w := .w64) (s := Slice.fullOrigin 0 8) rfl hWr0 hRes0 hWs0 ?_
-- Step Linux `SYS_write(stdout)` under `Arm64AbiLowerSoundTermNoTpidrSvc` with zero `tpidrOwn`:
refine LinuxSyscalls.wpOps_syscall_erased_step_noTpidr
  (LinuxSyscalls.sysWriteStdoutTransition_sound_noTpidr slice) rfl hPreSys ?_
-- Untouched memory origins frame via `v4_origin_rw`; untouched `FdId`s frame via `v4_frame`:
example (tbl : FdTable) (s : FdStream) (data : Bytes) :
    (((tbl.openFd 3#32 s).writeFd 3#32 data).1.closeFd 3#32) 1#32 = tbl 1#32 := by
  v4_frame
```

---

## Recipe 2: Multi-Exit `RegionLiftTerm` Loops & `FlatFallback` Slab Interop

### 2.1 Multi-Exit Loops (`RegionLiftTerm` + `fnSpecAt_of_regionLiftTerm_*`) & `UninitRegion`

For cyclic loops with normal exits and early break/error exits (such as parsers, scanners, decoders, and tree walks), prove the loop over a multi-exit `RegionView` using `regionLiftTerm_arm64_loop` (or `regionLiftTerm_arm64NoTpidr_loop`) + `regionLiftTerm_arm64_single_block` + `regionLiftTerm_then` / `regionLiftTerm_then_link` (which place `hFirst` before the defaulted `hEntry := by rfl` so `rv₁` unifies first), and close directly to `FnSpecAt` / `AbiCallOk` via `fnSpecAt_of_regionLiftTerm_*` / `abiCallOk_of_regionLiftTerm_*`. When entry arguments or `ab : AllocaId → BitVec 64` appear in `stSpec`, `pre`, or `exitPost`, use the `*_args` / `*_conseq` / `*_effErased` / `*_abiNoTpidrSvc{,With}_args` bridges in [`Arm64ShallowBridges.lean`](Arm64ShallowBridges.lean).

For uninitialized output or stack buffers tracked as shallow user state, pair `MemState` with `UninitRegion` (`uninitRegionState`): step stores directly with `wpOps_materialize_uninit` (or `wpOps_materialize_uninit_prod` for `U × UninitRegion`) to split off `w.bytes` into a fresh `.mut` origin and advance the region, and reclaim origins back into `ptsToUninit` via `interp_reclaim_origin_to_uninit` + `wpOps_bupd_left_erased` / `wpBlockTerm_bupd_left_erased`. Compiled tests: `widgetScanZero_fnSpecAt`, `widgetStoreAlloca_abiCallOk`, and `widgetCountDown_abiCallOk` in [`ShallowCookbookTests.lean`](../Testing/V4/ShallowCookbookTests.lean).

```lean
let rvWhole : RegionView := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4], exits := [] }
let rvLoop  : RegionView := { entry := 1, bodyBlocks := [1, 3], exits := [2, 4] }

refine fnSpecAt_of_regionLiftTerm_mem_abiNoTpidrWith_noAllocas (rv := rvWhole)
  (pre := pre0) (exitPost := fun _ _ _ => False) (callConvToCallSig?_aapcs64C 2 1 16) hLower
  hPack fun args ab _ _ ⟨hArgsEq, _⟩ => ?_
-- 1. Prove the multi-exit loop region `{ entry := 1, exits := [2, 4] }` by `regionLiftTerm_loop`:
have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
    (spec.post args) (spec.post args) (fun out _ => onExit out) unitSpec rvLoop loopInv loopExitPost := by
  refine regionLiftTerm_loop loopInv loopMeas loopExitPost fun m => ?_
  refine regionLiftTerm_single_block_erased
    (rv := { entry := 1, bodyBlocks := [1, 3], exits := [1, 2, 4] })
    rfl fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
  wp_erased_steps              -- enters loop header once (never diverges on cyclic CFGs)
  wp_erased_split hRemZero     -- splits `condBr` / `if` cleanly into `true` and `false`
  · exact hExit 2 [.int .w64 idx] w (by simp) (Or.inr ⟨by simp [rvLoop], ...⟩) -- normal exit
  · wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_world_erased (w := .w8) (s := ⟨0, idx.toNat, 1⟩) ... ?_
    wp_erased_steps; wp_erased_split hIsZero
    · exact hExit 4 [.int .w64 idx] w (by simp) (Or.inr ⟨by simp [rvLoop], ...⟩) -- early break exit
    · exact hExit 1 nextArgs w (by simp) (Or.inl ⟨rfl, ..., by omega⟩)           -- back-edge (measure drops)
-- 2. Stitch entry block -> loop region -> exit blocks with `regionLiftTerm_seq`:
exact regionLiftTerm_seq hEntryRegion (fun b hb => ...)
```

### 2.2 `FlatFallback` Slab & Allocator Interop (`wpFnTerm` / `wpBlockTerm` / `wpOps`)

When a routine drops into raw pointer arithmetic on one buffer (e.g., byte slicing, alignment, or allocator `malloc`/`free`/`brk`/`mmap`) while keeping all other buffers framed in `Origins`, use the cyclic `FlatFallback` bridges in [`Arm64ShallowBridges.lean`](Arm64ShallowBridges.lean) (`arm64Wp{Fn,Block}Term_of_flatFallback_{carve,scoped,absorb}`, `shallow_interp_{origin_to_flat,flat_to_origin}`), direct slab steppers (`wpOps_cons_{load,store}_slab_erased`), non-wrapping extractors (`shallow_ptsTo{,Uninit}_noWrap`), and `shallow_flatSlab_interp_eq` / `shallow_interp_free_{writeOrigin,alloc}`. Compiled tests: `widgetRawZero_fnSpecAt`, `widgetCarveStoreAbsorb_wpBlockTerm`, `widgetFlatSlabStep_demo`, and `widgetPtsToNoWrap_demo` in [`ShallowCookbookTests.lean`](../Testing/V4/ShallowCookbookTests.lean).

```lean
-- Scoped drop of origin `0` to `FlatSlab` while framing every other origin untouched:
refine arm64WpFnTerm_of_flatFallback_scoped (st := st0) (oid := 0)
  (o := ⟨.mut, ⟨p0, bs0.length⟩⟩) rfl rfl hNw0 ?_
wp_erased_enter; wp_erased_pure
rw [shallow_flatSlab_interp_eq]      -- turns `FlatSlab.interp` into concrete `ptsTo` for `wp_erased_store`
...
-- Allocator carve -> operate in `Origins` -> free & absorb back into `FlatSlab`:
refine arm64WpBlockTerm_of_flatFallback_carve (s := slab) (off := off) (n := 8)
  (st := st0) hBounds ?_
refine wpOps_cons_store_shallow_erased (w := .w64) (s := Slice.fullOrigin oid 8) rfl hWr hRes hWs ?_
-- Absorb tombstoned origin back into surrounding slab via `Shallow.interp_free_absorb`
```

### 2.3 Flat CFG Invariant Tables (`v4_cfg_cases`), Shallow VCGen (`v4_vcgen`), Pointer-Cached State Folding (`v4_state_simp`), & Ghost-Update `tailrec_loop`

*(High-level designs adopted cleanly from Kraken [`AeneasVerif/kraken`] and re-implemented from scratch over ProofLib V4's `IpmLogic` and Knaster-Tarski `wpBlockTerm`, `0` TCB.)*

- **Flat CFG invariant tables (`fnSpecAt_of_cfgTable_*`, `wpFnTerm_of_cfgTable{,_blocks,_wf,_sep}`, `regionLiftTerm_of_cfgTable*`) + `v4_cfg_cases`:** For multi-loop, nested-loop, diamond-join, switch-dispatcher, or irreducible CFGs, replace nested `regionLiftTerm_seq`/`regionLiftTerm_loop` combinators with a single flat invariant table `T : BlockId → List Val → WorldState S → Prop` and variant `μ` (either `Nat` or any `WellFounded` relation `R`, e.g., `Prod.Lex` for nested loops). Call `v4_cfg_cases` (or `v4_cfg_cases [0, 1, ...]`) to split the universal block obligation into one independent tagged subgoal `case block_<id>` per block/cutpoint; non-cutpoint straight-line blocks are stepped inline automatically.
- **Automated Shallow basic-block VCGen (`v4_vcgen [h₁, ...]`):** Inside each block VC, `v4_vcgen` enters the block (L2-aware), collapses `Op.pure` prefixes in `O(1)`, automatically steps Shallow `Op.load`/`Op.store` directly over `Shallow.interp`/`Shallow.interpWorld` (using local or hint `Resolves`/`Writable`/`WellSized` proofs), splits `condBr`, folds updated states via `v4_state_simp`, and dispatches CFG-table `hJump`/`hExit` edges — leaving only pure invariant and measure VCs.
- **Pointer-cached `Sym.Simp` state folding (`v4_state_simp [extra,*] (at loc)?` & `@[v4_state_simp_rule]`):** Normalizes stacked `MemState` (`writeOrigin_writeOrigin_self`, `writeSlice_writeSlice_self`, `storeVal_storeVal_self`, read-after-write, `origins`, `liveBytes`/`liveCount`), `WorldState`, `FdTable`, `Val`/`Slice`, and `BitVec` pointer offsets (`(p + a) + b = p + (a + b)`) bottom-up in `O(N)` over Lean 4's maximally shared `Sym.Simp` DAG without unfolding `interp`/`wp*`/`V4Fn`. Runs automatically inside `v4_vcgen` and can replace `v4_origin_rw` on new stacked-update proofs.
- **Closed-first, fuel-bounded separation cancellation (`v4_frame` / `v4_call_with`):** Cancels all closed (`!hasExprMVar`) clauses with fuel-bounded `matchClosedAtom (fuel := 2)` before touching metavariables (`?F`) and without unfolding opaque heads (`Shallow.interp`, `FlatSlab.interp`, `uninitRegionState`, `ptsTo`, `wp*`).
- **Ghost-update `tailrec_loop` (`regionLiftTerm_tailrec_loop{,_wf}`, `wpBlockTerm_tailrec_loop`):** For suffix-fold streaming loops (parsers, hashes, reductions), thread a ghost state `g ↦ g'` with a 1-step suffix-update implication `onExit g' → onExit g` instead of manual accumulator invariants.

Compiled regression tests: `widgetCfgTableLoop_fnSpecAt` in [`ShallowCookbookTests.lean`](../Testing/V4/ShallowCookbookTests.lean) and [`KrakenAutomationTests.lean`](../../Core/Testing/V4/KrakenAutomationTests.lean).

```lean
-- Flat CFG table + `v4_cfg_cases` + `v4_vcgen` on Arm64 `FnSpecAt` (zero nested `RegionView`s):
refine fnSpecAt_of_cfgTable_mem_abiNoTpidr_noAllocas
  (pre := pre0) [0, 1, 2, 3] T μ (callConvToCallSig?_aapcs64C 2 1 16) hLower hPack
  (by decide) hInit ?_
intro args0 ab stInit ⟨hArgs0, hStInit⟩
v4_cfg_cases
· rcases hInv with ⟨rfl, n, bad, rfl⟩
  v4_vcgen                -- enters block 0, steps pure/load/store, splits condBr, dispatches hJump
  · ...
· ...
```

---

## Recipe 3: Direct `tools/vdec` Emission to `.gitignore`d `Generated/` (`v4_atom_bridge = true`)

All generated V4 IR, `Arm64AtomHints`, and Cert 1/2 lowering proofs **must** live in `.gitignore`d `Generated/` directories (never committed inside `Proofs/`). Wire `Proofs/Build/decompile.toml` into `lakefile.lean` via `ensureDecompiles` (`scripts/LakeExports.lean`) so `lake build` regenerates `Generated/*V4.lean` deterministically whenever atoms or `decompile.toml` change:

```toml
# CaseStudies/<Campaign>/Proofs/Build/decompile.toml
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v4_atom_bridge = true
v4_no_tpidr = true      # emit `checkAtomNoTpidr` + `Arm64AbiLowerSoundTermNoTpidr[With]`
v4_emit_with = true     # emit `*_lowerSoundWith` (`FrameChunksAbLayout` + symbolic callee stacks)
v4_l2 = true            # emit L2 raised IR (`raiseFn .erased`) + `checkRaise` cert

[[fn]]
atom = "widget_fn"
fn_name = "widgetFn"
args = ["x0", "x1"]
ret = ["x0"]
v4_callee_stacks = ["helper:32"]
v4_dead_offsets = [0x40]
shards = 4              # split 150+ insn atoms into `Meta.lean` + private `Shard0..3.lean` + `Top.lean`
out = "WidgetV4.lean"
```

One-off CLI invocation (always targeting `.gitignore`d `Generated/`):

```bash
./tools/target/release/arm64-decompile --v4-atom-bridge \
  --v4-no-tpidr --v4-emit-with \
  --atoms Generated/WidgetAtoms.lean --atom widget_fn \
  --args x0,x1 --ret x0 \
  --call-sig atom:helperAtomId:1:1 \
  --v4-callee-stack helper:32 \
  --v4-dead-offset 0x40 \
  --shards 4 \
  --namespace MyPkg.Generated.WidgetV4 \
  --fn-name widgetFn \
  --out Generated/WidgetV4.lean
```

### Emitted Declarations, Flags, & Lint Enforcement
- **Single-file (`shards <= 1`) vs. sharded (`shards > 1`)**: emits `<fn>_cc`, `<fn>_ccTable`, `<fn>_hints`, `<fn>_l1`, `<fn>_atom_ok : checkArm64Atom ... = true := by decide +kernel` (or sharded `Meta.lean` + privately imported `Shard0..Shard(k-1).lean` + `Top.lean`), `<fn>_l2 := raiseFn .erased <fn>_l1 L2Hints.default` (disable with `--v4-no-l2` / `v4_l2 = false`), and `<fn>_lowerSound : Arm64AbiLowerSoundTerm{Tpidr,NoTpidr} ...`.
- **`--v4-emit-with` / `v4_emit_with = true`**: emits `<fn>_lowerSoundWith` exposing `FrameChunksAbLayout <fn>_hints.frameSize <fn>_hints.chunks ab` (16-byte SP alignment and inter-alloca offsets) and symbolic `(maxCalleeStack, calleeStack)` bounds outside `decide +kernel`.
- **`--v4-no-tpidr` / `v4_no_tpidr = true`**: emits `<fn>_no_tpidr : checkAtomNoTpidr ... = true` and targets `Arm64AbiLowerSoundTermNoTpidr[With]`, removing `tpidrOwn` obligations on `MRS TPIDR_EL0`-free / `SVC #0`-free atoms. For `MRS TPIDR_EL0`-free atoms that issue `SVC #0` syscalls, check `checkAtomNoMrsTpidr` and target `Arm64AbiLowerSoundTermNoTpidrSvc[With]` over `arm64V4ArchNoTpidr` (zero `tpidrOwn` obligations).
- **Fast L2 block reduction (`v4_reduce_l2_block` / `L2.raiseBlock_eq` & `wp_erased_{enter_l2,steps_l2,steps_block}`)**: When opening a raised L2 block (`(raiseFn .erased fn hints).blocks[bid]? = some blk`), use `v4_reduce_l2_block` (which leverages the `countStores = 0` shortcut in `L2.raiseBlock_eq` to avoid quadratic `rfl` kernel reduction), or enter/step directly with `wp_erased_enter_l2` / `wp_erased_steps_l2` / `wp_erased_steps_block` (the latter stops cleanly at `wpTerm`). Explicit `wp_erased_term` and `wp_erased_split` directly reduce `Expr.proj` on `(L2.dceBlock ...).term` and auto-discharge empty `wpOps ... []`.
- **Namespace disambiguation (`ProofLib.Arm64.V4.ErasedSteps`)**: Legacy low-level steppers in `Arm64ErasedSteps.lean` live under `ProofLib.Arm64.V4.ErasedSteps`, so importing `Arm64ErasedSteps` alongside `Arm64WpSteps` never causes ambiguous-identifier collisions.
- **Large atoms (`> 150` instructions)**: set `shards = 4` (up to `32–50` for 300+ block functions) in `decompile.toml` so `decide +kernel` stays `< 2–4 GiB` RSS and edits to WP proofs never re-run `decide +kernel`.
- **No-committed-IR lint (`no-committed-v4-ir`)**: `repo-lints` / `check-trust-guards` / `pre-push-check` enforce a strictly shrink-only allowlist (`scripts/ci/committed-v4-ir-allowlist.txt`) forbidding any new `Arm64AtomHints`/`CpsAtomHints`/`V4Fn`/`V4Block` AST literals, `tools/vdec` banners, or committed Cert 1/2 `decide +kernel` shards inside `Proofs/`. After migrating a legacy file to `decompile.toml` → `Generated/`, shrink the allowlist with `tools/target/release/repo-lints --update-committed-v4-ir-allowlist`.
- **Exposed `DecidableEq` rule (`v4-exposed-decidable-eq`)**: When adding public V4 AST types under `ProofLib/Core/V4/` or `ProofLib/Arm64/V4/`, place `deriving instance DecidableEq for ...` inside `@[expose] section` so `decide +kernel` reduces across Lean 4.35 `module` boundaries.
- See [`ProofLib/Arm64/Testing/V4/AtomBridgeDirectEmitTests.lean`](../Testing/V4/AtomBridgeDirectEmitTests.lean) for a kernel-checked E2E test of single-file, sharded, L2, `NoTpidr`, and `With` certificates.

---

## Recipe 4: Flat `wp_erased_*` Escape Hatch, Allocas, TLS, & Raw Islands

### 4.1 When Flat `wp_erased_*` Without `Shallow` Is Appropriate

Use flat `AtomSep.SepProp` (`mkV4GprSpec` + `wp_erased_*` without `Shallow`) **only** for:
- **Tiny scalar / register-only leaves** (bit-twiddling, integer/float math, single-word getters/setters with zero multi-buffer framing and zero helper calls), or
- **Trivial single-buffer straight-line wrappers** (`< 25` instructions, no loop exits, no callee origin framing).

As soon as an existing V4 function touches `>= 2` buffers, calls helpers with framed buffers, tracks user/FD state, or contains a multi-exit loop, see **Recipe 1–2 (Legacy `Shallow`)** when maintaining already-landed V4 proofs (for all new proofs, use [ProofLib V5](../V5/COOKBOOK.md) Tier 0/1 or [ProofLib V2](../../VDec/V2/COOKBOOK.md)).

```lean
@[expose] def widgetScalarSpec : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 1 (fun _ => emp) (fun xs rs => match xs, rs with | [a, b], [r] => ⌜r = a + b⌝ | _, _ => ⌜False⌝)

theorem widget_add_fnSpecAt ... :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr widget_addAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv) widgetScalarSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas rfl (callConvToCallSig?_aapcs64C 2 1 0)
    hLower fun args ab => ?_
  refine matchGprList_elim2 (Q := fun vs => wpFnTerm _ _ _ _ _ _ _ _ _ vs) fun a b => ?_
  wp_erased_steps
```

For simple single-exit flat loops on scalar/single-buffer leaves where `RegionLiftTerm` is unnecessary, [`Arm64ErasedBridges.lean`](Arm64ErasedBridges.lean) also provides `wpBlockTerm_loop_erased` (`Nat.strongRecOn`) and `wpBlockTerm_wf_loop_erased` (`WellFounded`) paired with `wp_erased_steps` + `wp_erased_split`.

### 4.2 Stack Allocas, Overlapping `|==>` Stores, & 16-Byte Alignment

- **Zero allocas (`fn.allocas = []`):** Use `*_noAllocas` bridges (`fnSpecAt_of_regionLiftTerm_*_noAllocas`, `fnSpecAt_of_abiLowerSoundTerm{NoTpidr,Tpidr}_noAllocas`) to eliminate `allocaRes []` and `|==>` completely.
- **Overlapping uninit/init stack zero-init (`STUR Q` + `STP Q, Q`):** `wp_erased_store` automatically splits larger `ptsToUninit` chunks and handles overlapping mixed `ptsTo .full` + `ptsToUninit` stores via `|==>`.
- **Reclaiming allocas at `Term.ret`:** Call `wp_alloca_reclaim` (or `wp_alloca_reclaim keep_bupd` if the remaining postcondition still needs `|==>`). Normalize leftover `ab i + BitVec.ofInt 64 0` with `bv64_add_ofInt_zero` / `ptsToUninit_add_ofInt_zero`.
- **16-byte alignment & inter-alloca offsets:** Enable `v4_emit_with = true` to get `*_lowerSound[NoTpidr]With` exposing `FrameChunksAbLayout frameSize chunks ab`.

### 4.3 Persistent `tpidrOwn .discarded tp` (TLS) & V1 Callee Interop

- **TLS-free atoms (preferred):** Enable `v4_no_tpidr = true` and use `Arm64AbiLowerSoundTermNoTpidr*` (zero `SepNoTpidr` needed).
- **`MRS TPIDR_EL0`-free atoms with `SVC #0` syscalls:** Check `checkAtomNoMrsTpidr` and use `Arm64AbiLowerSoundTermNoTpidrSvc{,With}` over `arm64V4ArchNoTpidr` with `abiCallOk_of_regionLiftTerm_abiNoTpidrSvc{,With,_noAllocas}_args` and `ProofLib.Arm64.V4.LinuxSyscalls.*_sound_noTpidr` (zero `tpidrOwn` or `SepNoTpidr` obligations).
- **Atoms reading `MRS TPIDR_EL0`:**
  - `Arm64ShallowBridges` auto-synthesizes `SepNoTpidr` for `Shallow.interp`, `Shallow.interpWorld`, `ShallowState.*`, `uninitRegionState`, `FlatSlab.interp`, `mkV4GprShallowSpec`, `mkV4GprMemSpec`, `V4CallSpec.ofShallow{Summary,World}At`, and `V4CallSpec.ofWorldSummaryAt`, so `*_abiTpidr*` works out of the box (and `abiCallOk_of_regionLiftTerm_abiTpidr_effErased` supplies persistent `effErased` for syscalls without needing `SepNoTpidr` on `stSpec`).
  - Otherwise use `*_Tpidr_ctx` (when `ctx` supplies `tpidrOwn`), `*_withTpidr` (threaded in `AbiSpec`), or `*_tpidrPre` (existential in `pre`).
- **Existing V1 `AbiCallOk` callees (e.g., `VerifiedLibraries/*`):** Lift in one line via `fnSpecAt_of_abiCallOk_v4` (or `fnSpecAt_of_{shallowSummary1,worldCallSummary1}_abiCallOk` for 1-mutable-slice shallow summaries).

### 4.4 Pure Raw Islands (`Op.isaRaw`)

Never unfold the non-`@[expose]` `arm64RawRel` across module boundaries. Step common pure islands directly with **`wp_arm64_isaRaw`** (or `wpOps_cons_{umulh,smulh,fmov*,scalarToV128,v128ToScalar}_erased` / `wpOps_cons_isaRaw_erased` + public `arm64RawRel_*` lemmas in [`Arm64Raw.lean`](Arm64Raw.lean)).

---

## Recipe 5: Constant-Time & Memory-Bound Proofs (`LeakModel.traced`)

Switch to `LeakModel.traced` to prove `ElfConstantTime`, `memAccessBytes` upper/exact bounds, or both together ([`Arm64CtBridge.lean`](Arm64CtBridge.lean), [`Arm64V4Arch.lean`](Arm64V4Arch.lean), [`Arm64Raw.lean`](Arm64Raw.lean)).

### `FEAT_DIT`, Memory Credits, & Pure Islands
- `arm64V4Arch.ditInv .traced` requires the persistent predicate `ditOwn .discarded true` (`PSTATE.DIT = 1`).
- Every load/store emits `memCredits w.bytes ∗ ditOwn .discarded true` (`arm64V4Arch_emitLeak_traced_memRead`, `arm64V4Arch_emitLeak_traced_memWrite`), split from `arm64TracedEffects ct st (w.bytes + rest)` via `arm64TracedEffects_split_memRead` / `arm64TracedEffects_split_memWrite` (or minted from `arm64TracedEffectsUnbounded` when memory bounds are not needed). Drop `memSpent` for upper bounds, or sum it via `memSpent_add` alongside `memBoundCap` for exact `memAccessBytes`.
- Pure ISA islands in `arm64RawTable` (combining legacy `Arm64RawId` `0..11` and parameterized [`Arm64RawSimd.lean`](Arm64RawSimd.lean) `0x100..0x7fff`) follow three strict `RawTiming` classes:

| `RawTiming` | Instructions | Behavior in `.traced` mode |
|---|---|---|
| `.ditSafe` | `aese`, `aesd`, `aesmc`, `aesimc`, `pmull64`, `sha256h`, `simdCnt16B`, `smulh`, `umulh`, plus DIT-covered SIMD families (`0x100..0x107`, `0x200..0x7fff`) | Zero extra leakage (`emp`); `arm64IslandSpec_ditSafe_ctTrace?` certifies clean `ctTrace?` under `PSTATE.DIT = 1`. |
| `.leakInputs` | `simdSqadd16B` and non-DIT saturating SIMD ops | Emits `.rawInputs` (`.nonDit` operand observation); callers must prove operands depend only on public inputs. |
| `.varTime` | `fdivF64`, `fsqrtF64`, `FmovGprVec` (`0x110..0x115`) | **Fail-closed**: `emitLeak .traced (.rawVarTime _) = ⌜False⌝`; admissible only in `.erased` mode. |

### `CtCallSummary`, `PublicLayout`, & Unified Whole-Binary Closure
1. State each CT subroutine via `CtCallSummary Pub Sec RegWidth`, enforcing `∀ pub, ∃ ctDelta, ∀ sec` (`CtCallSummary.sound`, `CtCallSummary.noninterference`), and compose callees with `CtCallSummary.{empty,reparam,ofCleanTrace,seq,seqList,cond,loop}`.
2. Preserve `PublicLayout st₁.origins st₂.origins` across secret-differing runs (`PublicLayout.preserve_applyCall` requires equal origin-table lengths and matching fresh extents), discharging public addresses (`resolves_public_addr_of_layout`), `Effect.{memRead,memWrite}`, `CtCallStep`, and `ctTraceEquiv` append chains via **`v4_ct_call`** (`v4_ct_call [S₁, S₂]` for `++` chains).
3. Lift traced `wpFn` or `CtCallSummary` proofs into `FnSpecEffAt` / `CtFnSpecAt` via `ctFnSpecAt_of_wpFn_traced` or `ctFnSpecAt_of_ctCallSummary`, then close the whole-binary `Spec/Top.lean` theorem with `elfConstantTime_of_v4_traced` (CT only) or `elfConstantTime_and_memExact_of_v4_traced` (unified `ElfConstantTime` + exact `memAccessBytes`).

```lean
-- Compose two CT call summaries and discharge `PublicLayout` / trace equivalence in one pass:
def combinedCt : CtCallSummary Pub Sec RegWidth := step1Ct.seq step2Ct

private theorem step_noninterference ... : AsmCore.ctTraceEquiv (tr₁ ++ tr₂) (tr₁' ++ tr₂') := by
  v4_ct_call [step1Ct, step2Ct]

-- Lift to `CtFnSpecAt`, then close unified whole-binary CT + exact memory bounds:
theorem my_ct_fn_ok ... :
    ctx ⊢ CtFnSpecAt onExit entry (arm64CtCallSpecOfSummary sig ccId combinedCt stOf σOf memCost true) :=
  ctFnSpecAt_of_ctCallSummary combinedCt stOf σOf memCost true hLower hWp  -- or `ctFnSpecAt_of_wpFn_traced`

theorem my_elf_ct_and_mem_ok :
    Arm64.Process.ElfConstantTime myElf valid pubView ∧ Arm64.Process.ElfRunsTo myElf ... :=
  elfConstantTime_and_memExact_of_v4_traced (B := memBound) hparse htop hload_ex hexec
```

---

## Recipe 6: `CallConv` Profiles & Custom `.S` Kernels

[`Arm64CallConv.lean`](Arm64CallConv.lean) registers 9 built-in calling conventions in `arm64DefaultCallConvTable` (`arm64DefaultCallConvTable_wf`):

| `CallConvId` | Constructor | Args / Rets | Preserved Locs | Typical Use |
|---|---|---|---|---|
| `ccIdAapcs64Default` | `aapcs64Default` | `x0..x1` / `x0` (`aapcs64CallConv` up to `x0..x7`, `v0..v7`; `callConvToCallSig?_aapcs64C`) | `x19..x29`, `v8..v15`, `sp` | Standard C / Rust functions |
| `ccIdAapcs64Sret` | `aapcs64Sret 2` | `x0..x1`, hidden `x8` / `[]` (`callConvToCallSig?_aapcs64Sret`) | `x19..x29`, `v8..v15`, `sp` | Struct-return (`sret`) callees |
| `ccIdOutlineAtomic1`..`3` | `outlineAtomicCallConv k` (`k ∈ 1..3`) | `x0..x{k-1}` / `x0` | `x{k}..x29`, `v0..v31`, `sp` | `__aarch64_cas*` / `ldadd*` / `swp*` (preserves `x18`, implying `.fixedX18`) |
| `ccIdCustomKernel2Ptr` / `3Ptr` | `customKernel{2,3}PtrCallConv` | 2 or 3 ptrs (`x0..`) / `[]` | `x19..x29`, `v8..v15`, `sp` | Hand-written scalar `.S` kernels |
| `ccIdCustomSimd3Ptr` | `customSimd3PtrCallConv` | 3 ptrs (`x0..x2`) / `[]` | `x19..x29`, `v8..v15`, `sp` | Hand-written NEON/crypto `.S` kernels |
| `ccIdCustomSimdCore` | `customSimdCoreCallConv` | `v0`, ctx `x2` / `v0` | `x19..x29`, `v8..v15`, `sp` | Register-passed 128-bit SIMD core routines |

For a bespoke `.S` kernel not in the default table, define a `CallConv Arm64Loc` via `mkArm64CallConv` (`mkArm64CallConv_wf`) and build a custom table via `arm64CallConvTableOf` + `arm64CallConvTableOf_wf`. For large stack frames (`> 504` bytes), scan multi-SP prologues with `scanMultiSpPrologue` and validate with `PrologueShape.isValidArm64`:

```lean
def myKernelCc : CallConv Arm64Loc :=
  mkArm64CallConv [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.v0] [Arm64Loc.x0] Arm64Loc.aapcs64Preserved
def myCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf ((myKernelCcId, myKernelCc) :: arm64DefaultCallConvEntries)
have hPrologueValid : (scanMultiSpPrologue prologueInsns).isValidArm64 = true :=
  scanMultiSpPrologue_isValidArm64_of_aligned prologueInsns (by decide)
```

---

## Recipe 7: Orthogonal Heap Budgets (`AllocModel`, `Mallocng` Adapters, & `origin_budget_solve`)

Keep functional leaf proofs independent of concrete allocator internals (`vaSlots`, `VaGranularity`, `SlabPoolBounds`, and custom recycle pools) by parameterizing over `AllocModel` (`.oomAllowed`, `.monotonic B`, `.reclaiming B`) in [`ProofLib/Core/V4/Shallow/AllocModel.lean`](../../Core/V4/Shallow/AllocModel.lean) and [`Arm64AllocBridge.lean`](Arm64AllocBridge.lean) (compiled tests in [`AllocModelTests.lean`](../../Core/Testing/V4/AllocModelTests.lean) and [`Arm64AllocBridgeTests.lean`](../Testing/V4/Arm64AllocBridgeTests.lean)).

### Step 1: Write Allocating Leaves Once Over `AllocModel` & `Arm64AllocBackend`
1. Attach an `AllocDelta` (`ofAlloc`, `ofFree`, `ofRealloc`, `seq`) to a `WorldCallSummary` via `AllocCallSummary U RegWidth`, then project uniformly with `V4CallSpec.ofAllocCallSummaryAt ccId am userSpec alloc summary w σ`.
2. Prove each leaf once as an `Arm64AllocLeafProof` polymorphic in `(am : AllocModel)` and `(alloc : Arm64AllocBackend onExit am)`. Instantiate immediately via `.instOomAllowed`, `.instMonotonic`, or `.instReclaiming` with zero re-proving.
3. Discharge straight-line and loop `MemState.liveBytes` / `liveCount`, `AllocState` / `AllocDelta`, and `OriginsAllocSync` conservation goals in one call via **`origin_budget_solve`** (which extends `bound_solve` without unfolding `interp` or `wp*`).

```lean
-- Discharge `realloc` (`free` + `alloc`) or loop byte conservation in 1 tactic call:
example (st : MemState) (oid : OriginId) (oOld oNew : Origin) (newBs : Bytes)
    (ho : st.origins[oid]? = some (some oOld))
    (hOld : oOld.ext.len = 64) (hNew : oNew.ext.len = 128) (hB : st.liveBytes + 64 ≤ 512) :
    let st' := ((st.free oid).alloc oNew newBs).1
    st'.liveBytes ≤ 512 ∧ st'.liveCount = st.liveCount := by
  dsimp only []
  origin_budget_solve [hOld, hNew]
```

### Step 2: Instantiate Whole Binaries With the Two Canonical `VerifiedLibraries.Mallocng` Adapters
Never write per-campaign `*HybridPool` or `*RecyclePool` wrappers. Choose one of the two canonical adapters in `VerifiedLibraries.Mallocng`:

| Whole-Binary Target | Canonical Adapter | What It Hides & Exposes |
|---|---|---|
| **Bounded RAM (`.bounded`, `oom := False`)** | `MallocngBudgetIface` (`VerifiedLibraries/Mallocng/Proofs/V4/BudgetIface.lean`) | Wraps `LiveSlabPool` behind a single scalar `liveBytes ≤ maxBytes ∧ liveAllocs ≤ maxAllocs` (`≤ 128 MiB`, `≤ 32` concurrent blocks, unlimited recycled calls); projects to `Arm64AllocBackend` via `toArm64AllocBackend_{reclaiming,monotonic}` and closes `ElfRunsTo` via `elfRunsTo_bounded_of_alloc`. |
| **Functional-First (`.oomAllowed`, `oom := True`)** | `MallocngOomIface` (`VerifiedLibraries/Mallocng/Proofs/V4/OomIface.lean`) | Hides `SlabPool`, `vaSlots`, `VaGranularity`, and `physMemAvail` completely (via `mkMallocngOomIface` over `MallocngIface` or `MallocngOomIface.ofBudgetIface` for recycled cycles) and closes `ElfRunsTo ... (oom := fun _ _ => True)` via `MallocngOomIface.elfRunsTo_oomAllowed` with zero `MemOk` in `Spec/Top.lean`. |
