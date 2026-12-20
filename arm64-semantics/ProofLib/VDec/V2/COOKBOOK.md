# ProofLib V2 Cookbook (`ProofLib.VDec.V2` + `ProofLib.ABI.V2` + `ProofLib.IPM`)

Copy-pasteable recipes for proving compiled AArch64 functions with the canonical **ProofLib V2** workflow: `arm64-decompile --v2` + `ProofLib.VDec.V2` (WP-direct verified decompilation) + `ProofLib.ABI.V2` (`CallSpec` / `FnSpecAt`) + `ProofLib.IPM` (deterministic Iris Proof Mode). Every recipe is zero-TCB (`Role::Proof`) and produces standard `FnSpecAt` / `AtomSep.AbiCallOk` theorems over strict `[propext, Classical.choice, Quot.sound]` axioms.

**Related references:** [`VDec/V2/README.md`](README.md) · `VDec/V2/AGENT_MEMORY.md` · [`IPM/README.md`](../../IPM/README.md) · [`ABI/README.md`](../../ABI/README.md) · [`tools/arm64-decompile/README.md`](../../../tools/arm64-decompile/README.md)

| If your function has... | Jump to |
| :--- | :--- |
| Standard C/Rust code calling V1-verified libraries (`VerifiedLibraries/*`, `AbiCallOk`) | [Recipe 1: End-to-End V2 Workflow & V1 Library Interop](#recipe-1-end-to-end-v2-workflow--v1-library-interop) |
| Wire-format / byte-slice parsing, `.rodata` tables, uninit buffers, or aliasing | [Recipe 2: Byte Slicing, `.rodata`, & Uninit Buffers](#recipe-2-byte-slicing-rodata--uninit-buffers) |
| Branches, jump tables, loops, tail calls, noreturn/panic blocks, GOT, or stack budgets | [Recipe 3: Control Flow, Loops, Dead Blocks, & GOT Wrappers](#recipe-3-control-flow-loops-dead-blocks--got-wrappers) |
| FP/SIMD (`v0..v7`) args/returns/callees, or syscalls / non-decompilable tiny wrappers | [Recipe 4: FP/SIMD in VDec V2 & Hybrid `IPM` + `sym_*`](#recipe-4-fpsimd-in-vdec-v2--hybrid-ipm--sym_) |
| Existing V1 (`AbiSpec` / `sym_*` / `IRFnOk` / `MProgOk`) proofs to simplify | [Recipe 5: Migrating V1 Boilerplate Patterns to V2](#recipe-5-migrating-v1-boilerplate-patterns-to-v2) |

> [!TIP]
> **Preflight (`< 100 ms`):** Run `.agents/skills/lean-ide/lean-ide doctor --build` once per worktree to verify `arm64-decompile`, `lean-ide`, `arm64-dev`, `repo-lints`, `bv-smt`, and `.olean`s are built and fresh. Pair V2 stepping with `bv_solve`/`bv_smt`, `slice_smt`, `limb_smt` ([`ProofLib/BV/README.md`](../../BV/README.md)) and `ProofLib/Solvers/` (`list_solve`, `nat_ring`, `nat_divmod`, `cond_solve`, `enc_cursor_solve`).

---

## Recipe 1: End-to-End V2 Workflow & V1 Library Interop

### Step 1: Discover and Inspect Atoms (Zero Files Written)

```bash
# 1. List atoms with instruction counts and quick ABI summaries:
./tools/target/release/arm64-decompile --list \
  --atoms MyPkg/Generated/WidgetAtoms.lean

# 2. Inspect one atom: prints inferred args/rets, callees + ready-to-paste `call_sigs`,
#    jump tables, cold/panic blocks + `unreachable_blocks`, and a `v2 = true` [[fn]] stanza:
./tools/target/release/arm64-decompile --inspect \
  --atoms MyPkg/Generated/WidgetAtoms.lean \
  --atom widget_process
```

### Step 2: Declare Out-of-Source V2 Generation (`decompile.toml`)

Setting `v2 = true` disables unused V1 `VDec.Extract.*` emission by default (`emit_pure = false`, `emit_monadic = false`, `emit_high = false`) so generated `*Decomp.lean` files stay compact and fast to check, and switches `--emit-skeleton` / `--split-arms` to emit ProofLib V2 proofs:

```toml
# MyPkg/Proofs/Build/decompile.toml
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v2 = true

[[fn]]
atom = "widget_process"
fn_name = "widgetProcess"
out = "WidgetProcessDecomp.lean"
# Optional: override inferred callee signatures via compact map syntax:
call_sigs = { "my_libc_memcpy" = [3, 1], "widget_helper" = [2, 1] }
```

Generate the `*Decomp.lean` (and optional V2 starter skeleton with `--v2 --emit-skeleton`):

```bash
./tools/target/release/arm64-decompile \
  --config MyPkg/Proofs/Build/decompile.toml \
  --out-manifest MyPkg/.lake/vdec-manifest.txt
```

### Step 3: Prove Against V1-Verified Callees & Export `@[fn_spec]`

Keep `ProofLib.VDec.V2` and `*Decomp` as **private** `import`s inside a `module` with plain `public section`. Lift any V1 `AbiCallOk` callee (such as a `VerifiedLibraries/*` function) into `FnSpecAt` in **one line** via `fnSpecAt_of_abiCallOk_c` / `fnSpecAt_of_abiCallOk_sret` / `fnSpecAt_of_abiCallOk_ofAbiSpec` (no parallel `CallSpec` duplication or manual `fnSpecAt_of_abiCallOk_conseq`!):

```lean
module

public import ProofLib
public import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import MyPkg.Generated.WidgetAtoms
import MyPkg.Generated.WidgetProcessDecomp
import MyPkg.Proofs.Helpers   -- exports V1 `my_helper_sym_ok : AbiCallOk ... (myHelperSpec ...)`

public section
set_option autoImplicit false

namespace MyPkg.Proofs

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-- Calling-convention-abstract contract (`FrameX16`/`FrameX30`/`FrameX18` hold automatically). -/
@[expose] def widgetProcessSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 64)
    (pre := fun dst src len =>
      ⌜len.toNat = srcBs.length⌝ ∗
      ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs)
    (post := fun dst src _ ret =>
      ⌜ret = modelChecksum srcBs⌝ ∗
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs)

/-- Layout-generic proof calling a V1-verified `AbiCallOk` callee (`my_helper`). -/
theorem widget_process_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded widget_processAtom pl)
    (hnoVen : ∀ r ∈ widget_processAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → pl.veneerAt widget_processAtom.id r.offset = none)
    (hHelper : AbiCallOk onExit (pl.symAddr "widget_helper") ctx (myHelperSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr widget_processAtom.id) ctx
      (widgetProcessSpec dq srcBs).toAbiSpec := by
  -- 1. Zero-ceremony veneer bundle from per-site `veneerAt = none`:
  have hven : ctx ⊢ AtomVeneersLoaded widget_processAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs hnoVen)
  -- 2. One-line V1 `AbiCallOk` → V2 `FnSpecAt` bridge via `CallSpec.ofAbiSpec`:
  have hHelperV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "widget_helper")
      (CallSpec.ofAbiSpec (.c 2 1 (myHelperSpec dq srcBs).stackNeed .sysv) (myHelperSpec dq srcBs)) :=
    fnSpecAt_of_abiCallOk_c 2 1 hHelper
  -- 3. Lift `FnV2Ok` straight into `AbiCallOk`:
  refine VDec.V2.liftFn_abiCallOk_decompiled
    widget_processAtom widgetProcessMachCFG widgetProcessHints widgetProcessIR
    (widgetProcessSpec dq srcBs) hcode hven widgetProcess_decompiled ?_
  v2_start as [#hctx [%hlen [hdst hsrc]]]
  -- Pull the V2 callee spec into the persistent IPM context `Δp`:
  ipm have pers hcall borrowing hctx by hHelperV2
  wp_steps
  wp_call (CallSpec.ofAbiSpec (.c 2 1 (myHelperSpec dq srcBs).stackNeed .sysv) (myHelperSpec dq srcBs))
  ipm frame!
  wp_steps
  wp_ret

-- Export `@[fn_spec "widget_process"]` for downstream V1/V2 callers and `#check_fn_specs`:
#derive_fn_specs sym "widget_process" from widget_process_atom_ok as widget_process_sym_ok

end MyPkg.Proofs
```

**Choosing the right soundness wrapper** (every `liftFn_abiCallOk_decompiled*` has a sibling `liftFn_sound_decompiled*` concluding `ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec`):
- **No relocations (`atom.relocs = []`):** `VDec.V2.liftFn_abiCallOk_decompiled_noRelocs` (omits `hven`).
- **`.rodata`-only relocations (no `.call26`/`.jump26`):** `VDec.V2.liftFn_abiCallOk_decompiled_noCallRelocs` (omits `hven`).
- **Direct/tail calls:** `VDec.V2.liftFn_abiCallOk_decompiled` (takes `hven : ctx ⊢ AtomVeneersLoaded atom pl`).
- **Dead/cold panic blocks pruned by `unreachable_blocks`:** `VDec.V2.liftFn_abiCallOk_decompiled_deadBlocks`.
- **GOT-slot loads (`m.gotTargets ≠ []`):** `VDec.V2.liftFn_abiCallOk_decompiled_got`.
- **Symbolic callee stack budget (`mcs : Nat`):** `VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack`.

---

## Recipe 2: Byte Slicing, `.rodata`, & Uninit Buffers

### Focused Read-Write & Read-Only Byte Slices (`ptsTo_slice`, `ptsTo_slice_ro`)

```lean
-- RW sub-slice [off, off + len) out of `hbuf : ptsTo base .full bs` (`ProofLib/IPM/Memory.lean`):
ipm have [hsub, hback] consuming hbuf by ptsTo_slice off len
-- (`ptsTo_slice0 len` emits clean `bs.take len` and `bs' ++ bs.drop len` with no `+ 0#64`.)
-- After updating `hsub` to `ptsTo (base + off) .full bsNew` with `hlenNew : bsNew.length = len`:
ipm have hbuf from hyp hback with [val bsNew, proof hlenNew, hyp hsub]
-- (`proof _` auto-discharges simple length equalities via `omega`/`bv_omega`/`rfl`!)

-- Spatial RO / polymorphic `Dfrac` slice (returns plain restoration wand):
ipm have [hsub, hback] consuming hbuf by ptsTo_slice_ro off len
wp_step
ipm have hbuf from hyp hback with [hyp hsub]

-- Persistent `.rodata` projection directly into `Δp` (zero restoration wand!):
ipm have pers hEntry borrowing hro by ptsTo_slice_ro_pers 16 8
```

### Realizing `.rodata` Tables Into `Δp`

Extract a persistent `.rodata` atom once at the start of the proof (or project sub-slices via `ptsTo_slice_ro_pers`):

```lean
-- When `hroAtom : ctx ⊢ RODataAtomLoaded tableAtom pl`:
have hroBytes : ctx ⊢ ptsTo (pl.atomAddr tableAtom.id) .discarded
    (realizeRODataBytes tableAtom pl) :=
  Entails.trans hroAtom (roDataAtomLoaded_realizes_bytes (by decide))
ipm have pers hro borrowing hctx by hroBytes
-- Now `ipm have pers hWord borrowing hro by ptsTo_slice_ro_pers off 8` projects any 8-byte entry into `Δp` with zero wand.
```

### Uninitialized Buffer Carving, Materialization, Reclamation, & Merging (`ProofLib/IPM/Memory.lean`)

```lean
-- 1. Carve [0, 16) out of `hu : ptsToUninit base total` (or interior `[off, off + len)` via `ptsToUninit_slice off len`):
ipm have [hHead, hTail] consuming hu by ptsToUninit_slice0 16
-- (To materialize an uninitialized slice into initialized bytes, use `ElimModal`:
--  `ipm update exists bs, [pure hlen, hbuf] from hyp hHead`.)
wp_steps                                     -- stores into `hHead`, producing `hHead : ptsTo base .full bs16`

-- 2. Reclaim initialized exclusive memory (`ptsTo`/`ptsToU8`..`ptsToU128`) back to `ptsToUninit`
--    via `ipm update` (works under any `ElimBupd` goal: `wpOps`, `wpBlock`, `wpTerm`, `|==> Q`, `Reaches`):
ipm update huHead consuming hHead by ptsTo_reclaim_len 16
-- (or `ptsTo_reclaim` / `ptsTo_to_uninit` / `ptsToU64_to_uninit` / `ptsToU32_to_uninit` / etc.)

-- 3. Merge adjacent `ptsToUninit` (or `ptsTo`) slices automatically via open `CombineSepAs`:
ipm have huAll := combine [huHead, hTail]
```

### Aliasing-Safe Single-Buffer Load + Store

When a function reads from `src` and writes to `dst` inside one shared `hbuf : ptsTo base .full bs`:

```lean
wp_steps                                      -- stops at the load on `src`
ipm have [hSrc, hBackSrc] consuming hbuf by ptsTo_slice_ro srcOff 8
wp_step                                       -- executes load
ipm have hbuf from hyp hBackSrc with [hyp hSrc] -- restore full buffer before writing
wp_steps                                      -- stops at the store on `dst`
ipm have [hDst, hBackDst] consuming hbuf by ptsTo_slice dstOff 8
wp_step                                       -- executes store
ipm have hbuf from hyp hBackDst with [val newBytes, proof hlenNew, hyp hDst]
```

---

## Recipe 3: Control Flow, Loops, Dead Blocks, & GOT Wrappers

### Branches (`wp_branch`) & Jump Tables (`wp_switch`)

```lean
-- Conditional branch: auto-intros `hbr`, simplifies `evalCond`/`Val.as*`, reduces branch args:
wp_branch hbr
· wp_steps; wp_ret        -- taken arm (`hbr : ... = true`)
· wp_steps; wp_ret        -- fallthrough arm (`hbr : ... = false`)

-- Jump table (`Term.switch`): splits on the switch key against the case table:
wp_switch
· wp_steps; wp_ret        -- case 0
· wp_steps; wp_ret        -- case 1
· wp_steps; wp_ret        -- default arm
```

### Loops in IPM Mode (`wp_nat_loop`, `wp_loop`, & CPS Decomposition)

Both `wp_nat_loop` and `wp_loop` operate directly inside IPM mode (`EnvsEntails`) — never `ipm exit; refine Entails.trans ...`, which collapses `Δs` into an opaque tree leaf:

```lean
-- 1. Counted / Nat-measured loop in IPM mode (`wp_nat_loop`):
wp_nat_loop (fun (st : Nat × BitVec 64) =>
    ∃ₛ acc, ⌜st.1 ≤ n⌝ ∗ loopInv ptr n st.1 acc) with (fun st => n - st.1)
· -- Entry obligation: establish invariant for initial state
  ipm goal exists 0#64; ipm frame!
· -- Step obligation: `ih` gives the loop invariant at strictly smaller measure
  intro ⟨i, cur⟩ ih
  ipm intro exists acc, [pure hle, hinv]
  wp_steps
  wp_branch hdone
  · wp_steps; wp_ret
  · wp_steps
    ipm goal apply by ih (i + 1, cur + 8#64) (by omega)
    ipm goal exists (acc + elem); ipm frame!

-- 2. General well-founded loop in IPM mode (`wp_loop R hwf Inv`):
wp_loop (· < ·) Nat.lt_wfRel.wf (fun rem => loopInv rem)
```

For **nested or large loops** (`> 150` lines), factor each inner loop into a standalone `private theorem my_loop` parameterized over `{cfg allocaBase post tailPost}` proved by structural recursion or `Nat.strongRecOn` (avoid `termination_by` WF recursion on IPM goals) with a CPS wand continuation (`ptsTo ... -∗ post ...`), then invoke it via `ipm goal apply by my_loop ...`.

### Tail Calls, Noreturn, & Dead/Cold Panic Blocks

```lean
-- Tail call (`Term.tailCall` / `Term.tailCallIndirect`):
wp_tail_call helperSpec
ipm frame!

-- Noreturn call (`abort`, `panic`, `exit`):
wp_call_noret abortSpec
ipm frame!

-- Dead/cold block pruned via `unreachable_blocks = [7, 8]` in `decompile.toml`
-- (use `liftFn_abiCallOk_decompiled_deadBlocks` at theorem entry):
wp_branch hbounds
· -- unreachable panic arm (`Term.unreachable`):
  exfalso; bv_solve        -- or `wp_unreachable` once contradiction is derived
· wp_steps; wp_ret
```

### GOT Loads & Symbolic Callee Stack Budgets

- **GOT-slot loads (`m.gotTargets ≠ []`):** Supply `(hgot : ctx ⊢ GotSlotsLoaded myMachCFG.gotTargets pl)` and lift with `VDec.V2.liftFn_abiCallOk_decompiled_got` (or `liftFn_sound_decompiled_got`).
- **Symbolic `maxCalleeStack` (`mcs : Nat`):** Keep `max_callee_stack = 0` in `decompile.toml` so `checkFnDecompiled` stays concrete, and pass the symbolic stack budget `mcs` to `VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack` (or `liftFn_sound_decompiled_withMaxCalleeStack`).

---

## Recipe 4: FP/SIMD in VDec V2 & Hybrid `IPM` + `sym_*`

### Full FP/SIMD (`v0..v7`) Functions & Callees in VDec V2

VDec V2 natively supports FP/SIMD (`v0..v7`, `d0..d7`, `s0..s7`, `q0..q7`) entry arguments, function returns, **and** `BL` callee arguments/returns (`symSimdSigs` on `FnMachCFG`, `retVRegs` on `FnHints`), using canonical AAPCS64 ordering:
- **Arguments:** `[x8? (if sret)] ++ x0..x(ac-1) ++ v0..v(vac-1)`
- **Returns:** `x0..x(rc-1) ++ v0..v(vrc-1)`

Configure mixed GPR + FP/SIMD signatures cleanly in `decompile.toml`:

```toml
[[fn]]
atom = "format_f64"
fn_name = "formatF64"
out = "FormatF64Decomp.lean"
v2 = true
args = ["x0", "d0"]                       # GPR x0 + FP/SIMD v0
ret = ["x0"]
# Map syntax supports `[gpr_args, gpr_rets, v_args, v_rets]` or table form:
call_sigs = { "scale_f64" = [0, 0, 2, 1], "round_f64" = { args = 1, rets = 1, vargs = 1, vrets = 0 } }
```

Use `wp_step` or `wp_steps` for scalar S/D operations such as `SCVTF`/`UCVTF`, S↔D
`FCVT`, and `FMUL`/`FDIV`/`FADD`/`FSUB`. These pure operators use the trusted Arm64
semantics with `FPCR = 0`. The LowIR operation produces the register value, and the
instruction soundness lemma accounts for the machine's FPSR update. For example,
`scvtf s0, w0, #1` truncates X0 to W0 and emits
`.intToFp false false false false 1`. The final argument counts fractional bits
(zero for integer inputs, 1–32 for 32-bit fixed-point sources, 1–64 for 64-bit sources).
`fmul d0, d1, v2.d[1]` emits `.fmulElem true 1#3` and reads the upper lane of V2.
V2 rejects FP16 forms. See [ScalarFpTests.lean](../../Testing/VDec/ScalarFpTests.lean)
for a complete `wp_steps` example.

Frame inference keeps private saves of `d8..d15` separate from spills after an FP write.
For `stp d8, d9, [sp, #-16]!` followed by `fadd d8, d8, d0`, the input D8 lane
is outside the IR ABI. The weakest precondition quantifies over the operand and the
certificate instantiates it with the concrete register bits. Subsequent scalar
reads of the updated D8 use the computed SSA value, and `ldp d8, d9, [sp], #16`
can restore the originals from the private slots.

For direct variadic calls and tail calls, inference keeps the largest scalar FP argument
prefix prepared across paths to the call sites.
For example, `[8, 0, 1, 0]` places V0 after eight GPR arguments. If only one predecessor
prepares V0 at a shared call, its edge supplies the computed value and an edge where V0
is absent supplies an undefined value. A separate integer-only site also supplies an
undefined vector for V0. Extra GPR slots can take undefined values when a site or edge
has no value to pass. When `args` is omitted, explicit `call_sigs` make their FP
operands required reads for caller ABI inference. The inferred FP signature of a
fixed-signature sibling also keeps these operands live, so a path that skips a local
write forwards the incoming value. For conditional full-vector arguments, specify the
register count in `call_sigs` because an unused vector write can be scratch storage.

#### Forwarding to a variadic callee

For a wrapper whose body is just `b fprintf`, inference can miss the FP slot because
the wrapper has no local definition of V0. `args` supplies the incoming value for a
slot in the callee signature. Use `call_sigs` to declare the slot when inference
misses it. To forward a stream pointer, a format string and a double, set these fields
in the wrapper's `[[fn]]` entry.

```toml
args = ["x0", "x1", "v0"]
ret = ["x0"]
call_sigs = { fprintf = [2, 1, 1, 0] }
```

The tail call now passes `fprintf(x0, x1, v0)`.

The same `call_sigs` entry can be needed when the wrapper computes V0 locally.
For example, `scvtf d0, w5` followed by `str d0, [x2]` and then `b fprintf`
can infer `[2, 1]` when X0 and X1 are prepared. The store reads D0 before the
branch, so inference can drop the FP count. Set `call_sigs = { fprintf = [2, 1, 1, 0] }`
to pass the already computed V0.

#### Low-word stack addresses

For a low-word stack calculation such as `add w0, wsp, #1`, V2 applies `.trunc64to32`
to an existing alloca address or to `.entrySp64 fn.allocas.length off`, where `off`
is measured from entry SP. The V2 soundness bridge supplies the concrete entry SP
at `allocaBase fn.allocas.length`. This index carries no stack ownership.
Use the V2 weakest precondition to reason about this value. The standalone pure
and state-passing extractors reject blocks containing `.entrySp64` because their
evaluators have no entry-SP input.
The same forms apply to a stack address held in a GPR or spilled to a private slot.
In a frameless function, `add x1, sp, #16` or `sub x1, sp, #16` followed by
`sub w0, w1, w0` uses `.entrySp64` with offset `16` or `-16` before the
low-word subtraction. For `add x1, sp, x0` followed by `add w0, w1, #1`,
V2 computes the register-offset address from `.entrySp64` and X0 with
`.add64`, then truncates the result before `.add32`. Shifted or extended
register operands can also read a stack address held in a GPR. SP updates
and memory accesses follow the frame layout.

After `mov x1, sp`, the conversion `scvtf d0, x1` uses the full stack address as
a signed integer, even without a frame. The W-source form `scvtf d0, w1`
truncates that address to 32 bits before conversion. The same width rules
apply to unsigned and fixed-point conversions.

For example, after `str x1, [sp, #8]`, a matching `ldr w0, [sp, #8]` takes the low
word of the stored X1. A later `ldr x1, [sp, #8]` can still restore the full value.
If the slot holds the caller's original `d8`, V2 models the word load as a truncated
`.undef64` and keeps the saved value available to restore `d8`.

If one branch keeps the address in X0 and another writes W0, the join takes an
`.i64` argument. The first edge passes the full address and the second uses
`.zext32to64` on the word. A private spill works the same way if both paths
store X0. If one path stores W0 instead, the decompiler promotes the slot to
an alloca so the four-byte store leaves the upper bytes intact. The address
stored by `str x0, [sp]` can still use `.entrySp64` even if it points outside
all allocas.

In `mov x1, sp; dup v0.4s, w1`, the
`.simdInsDup` operation consumes a zero-extended stack word when no full-width
address is available. The same rule applies to W-source `INS` and byte or
halfword extensions such as `add x0, x0, w1, sxtb`. Standalone extensions such as
`sxtw x0, w1` use the same low-word read. Their 64-bit bitfield instruction reads
only source bits through `imms`, including the sign bit for `SBFM`. A 64-bit
`AND` or `ANDS` with a low-word mask uses the same operand path. The result
and the `ANDS` flags are evaluated at 64 bits.

In Lean, use the FP/SIMD `CallSpec` constructors (`fn_v1`, `fn_v2`, `fn_x1_v1`, `fn_x2_v1`, `fn_x1_v1_pair`, `fn_v1_ret_v1`, `fn_v2_ret_v1`, `fn_x1_v1_ret_v1`, `fn_v1_void`, `fn_x1_v1_void`, or `CallSig.mixed` + `a64`/`a128`):

```lean
@[expose] def scaleF64Spec : CallSpec :=
  .fn_v2_ret_v1 (stackNeed := 0)
    (pre := fun _ _ => emp)
    (post := fun v0 v1 rv0 => ⌜rv0.truncate 64 = modelScaleF64 (v0.truncate 64) (v1.truncate 64)⌝)

@[expose] def formatF64Spec : CallSpec :=
  .fn_x1_v1 (stackNeed := 32)
    (pre := fun dst v0 => ptsToUninit dst 32)
    (post := fun dst v0 len =>
      ∃ₛ outBs, ⌜len.toNat = outBs.length ∧ outBs = modelFormatF64 (v0.truncate 64)⌝ ∗
        ptsTo dst .full outBs ∗ ptsToUninit (dst + len) (32 - outBs.length))
```

`wp_step` / `wp_steps` automatically step all 17 `LowIR.Op` memory operations, including FP/SIMD (`loadD`/`storeD`, `loadQ`/`storeQ`, `loadPairQ`/`storePairQ`, multi-vector `loadVecN`/`storeVecN`), scalar (`load`/`store`, `loadPair64`/`storePair64`), and atomics (`loadAtomic`/`storeAtomic`/`atomicRmw`/`cas`/`stxr`).

### Hybrid `IPM` + `ABI.V2` + `sym_*` (When Skipping VDec)

When a function executes `SVC #0` syscalls, is a tiny hand-written assembly wrapper (`< 20` insns), or uses an instruction not yet lifted by `arm64-decompile`, combine `CallSpec` / `FnSpecAt` + `sym_*` stepping + `ipm enter` / `ipm frame!` for spatial postconditions:

```lean
theorem tiny_syscall_wrapper_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded tiny_wrapperAtom pl) :
    AbiCallOk onExit (pl.atomAddr tiny_wrapperAtom.id) ctx tinyWrapperSpec.toAbiSpec := by
  -- Use `change` if unfolding `CallSpec.toAbiSpec` before `sym_open_inv`:
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [tinyWrapperSpec, CallSpec.toAbiSpec, CallSpec.fn2, CallSpec.a64]
  sym_steps
  -- Switch to IPM for any spatial entailment side goal (`P ⊢ Q` or `P ⊢ |==> Q`):
  sym_ret
  ipm enter as [h1, h2]
  ipm frame!
```

---

## Recipe 5: Migrating V1 Boilerplate Patterns to V2

When migrating an existing V1 proof (`AbiSpec` + `sym_*`, `IRFnOk`, `MProgOk`, or custom per-campaign `WpTactics` helpers) to ProofLib V2, replace recurring manual boilerplate with its built-in V2 equivalent:

| V1 / Ad-Hoc Boilerplate Pattern | Built-In ProofLib V2 Equivalent |
| :--- | :--- |
| `@[expose] def mySpec : AbiSpec` + `#derive_abi_frames mySpec` (`FrameX16`/`FrameX30`) | `CallSpec.fn0`..`fn8`, `fn*_void`, `fn*_pair`, `sret0`..`sret4`, `fn_v*` (`FrameX16`/`FrameX30`/`FrameX18` hold universally by type) |
| Parallel `CallSpec` copy + `fnSpecAt_of_abiCallOk_conseq` to call V1 libraries | One-line `fnSpecAt_of_abiCallOk_c nArgs nRets hok` / `fnSpecAt_of_abiCallOk_sret nArgs hok` / `fnSpecAt_of_abiCallOk_ofAbiSpec sig hok` |
| `CalleeEnv` + `calleeEnvOfList` + `CalleeAbiEnv` + per-offset `veneerAt` `match`es | `AtomVeneersLoaded atom pl` (`atomVeneersLoaded_of_relocs`) + `FnSpecAt` in `Δp` + `wp_call spec` |
| `sep_perm` / `sep_frame` / manual `sepConj_mono_*` / `reframe_wand_ac` | `ipm enter as pat`, `ipm frame`, `ipm frame!`, `ipm have hOut from hyp hw with [hyp ha]`, `ipm have hOut := combine [h1, h2]` |
| Custom `ptsToUninit` split / merge / `bupd` reclaim helpers | `ptsToUninit_slice*` via `ipm have`, `ipm update exists bs, [pure hlen, hbuf] from hyp hu` (`ElimModal`), `ipm update hu consuming h by ptsTo_reclaim_len n`, `ipm have h := combine [h1, h2]` (`CombineSepAs`) |
| Manual `∀ₛ` + `⌜φ⌝ -∗` + spatial wand specialization chains | Multi-arg `ipm have pat from hyp hw with [val t1, proof _, pers hPers, hyp hSpat]` and `ipm goal apply hyp h` |
| Splitting `□ P ∗ Q` or `Q ∗ □ P` via manual partition workarounds | Direct `ipm goal split` (handles `∧ₛ`, pure `∗`, persistent-left `□ P ∗ Q`, and persistent-right `Q ∗ □ P` natively) |
| Consuming persistent + spatial inputs in forward lemmas or view-shifts | `ipm have pat consuming [h1, ...] by lem`, `ipm have pat borrowing h by lem`, and `ipm update pat consuming [h1, ...] by lem` |
| Manual `CalleeSavedPreserved` / `AbiLoopPreserved` / `rb.x30` threading across loops | Eliminated by `FnCert` + `wpBlock`; use `wp_nat_loop` or `wp_loop` directly in IPM mode |
| Generating unused `*Pure`/`*Monadic`/`*High` boilerplate in `*Decomp.lean` | Set `v2 = true` in `decompile.toml` (or `--v2` on CLI) |
