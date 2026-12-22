# `arm64-decompile`

Deterministic AArch64 decompiler supporting **ProofLib V2 (ARM64 production default through V5 Iter-2)** (`--v2` / `v2 = true`, `ProofLib.VDec.V2` + `ProofLib.ABI.V2` + `ProofLib.IPM`) and **`--v4-atom-bridge` / `v4_atom_bridge = true` Cert 1+2 emission** for **ProofLib V5 (default forward-looking IR)** (and legacy V4 maintenance, backed by [`tools/vdec`](../vdec/README.md)).

Reads an extracted `AtomSep.ObjLink` `*Atoms.lean` (+ companion `.bin`) file, automatically infers module paths, GPR + FP/SIMD (`v0..v7`) ABI signatures, callee/indirect call arities, cold/panic blocks, and stack-frame layout (using DWARF/`.elf`/`.o`/`.a`/`*Index.json` plus static inter-procedural and dataflow analysis), lifts functions into kernel-checked Lean 4 certificates (`*Decomp.lean` for V2 or `*V4.lean` for ProofLib V5 / legacy V4).

- **ProofLib V2 guides (ARM64 production default through V5 Iter-2):** [`ProofLib/VDec/V2/README.md`](../../ProofLib/VDec/V2/README.md) · [`ProofLib/VDec/V2/COOKBOOK.md`](../../ProofLib/VDec/V2/COOKBOOK.md) · `ProofLib/VDec/V2/AGENT_MEMORY.md`
- **ProofLib V5 guide (default forward-looking IR — Tier 0 `MidProg` + Tier 1 `Mem2Reg`/`BufReaches`):** [`ProofLib/Arm64/V5/COOKBOOK.md`](../../ProofLib/Arm64/V5/COOKBOOK.md) · [`tools/vdec/README.md`](../vdec/README.md)
- **ProofLib V4 guides (Shallow V4 deprecated — legacy maintenance only):** `ProofLib/Arm64/V4/AGENT_MEMORY.md` · [`ProofLib/Arm64/V4/COOKBOOK.md`](../../ProofLib/Arm64/V4/COOKBOOK.md) · [`ProofLib/Arm64/V4/README.md`](../../ProofLib/Arm64/V4/README.md)

---

## ProofLib V5 / V4 Cert Emission Quickstart (`v4_atom_bridge = true`)

> [!NOTE]
> **Choosing between V2, V5, and V4:** Use **ProofLib V2** (`v2 = true`, below) as the **ARM64 production default** through V5 Iter-2. Use **`v4_atom_bridge = true`** with **ProofLib V5** Tier 0 (`MidProg`) + Tier 1 (`Mem2Reg` + `BufReaches`) ([`ProofLib/Arm64/V5/COOKBOOK.md`](../../ProofLib/Arm64/V5/COOKBOOK.md)) for new `.erased` IR proofs (scalar FP raw islands, scalar loops, NEON SIMD; planned target scope includes x86-64 and `.traced` CT). For current `.traced` CT proofs today, use [`ProofLib/Effects/README.md`](../../ProofLib/Effects/README.md) or [`ProofLib/Arm64/V4/Arm64CtBridge.lean`](../../ProofLib/Arm64/V4/Arm64CtBridge.lean). **Shallow V4** is deprecated (legacy maintenance only).

Use **`--v4-atom-bridge`** (or **`v4_atom_bridge = true`** in `Proofs/Build/decompile.toml`) to emit placement-generic `ProofLib.Arm64.V4.Arm64AtomBridge` Cert 1+2 Lean 4.35 `module`s directly into `Generated/` (gitignored, `0` committed cert LOC, `0` `Arm64AtomSynth` wrappers):

```toml
# CaseStudies/<Campaign>/Proofs/Build/decompile.toml
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v4_atom_bridge = true
v4_no_tpidr = true       # emit `checkAtomNoTpidr` + `*_lowerSoundNoTpidr[With]` (TLS-free atoms)
v4_emit_with = true      # emit `*_lowerSound[NoTpidr]With` (`FrameChunksAbLayout` + symbolic callee stacks)

[[fn]]
atom = "widget_process"
fn_name = "widgetProcess"
args = ["x0", "x1"]
ret = ["x0"]
v4_callee_stacks = ["helper:32"]
v4_dead_offsets = [0x40]
shards = 2               # recommended for 150+ insn atoms (`Meta.lean` + private `Shard*.lean` + `Top.lean`)
out = "WidgetProcessV4.lean"
```

Direct single-function CLI:

```bash
./tools/target/release/arm64-decompile --v4-atom-bridge \
  --v4-no-tpidr --v4-emit-with \
  --atoms CaseStudies/<Campaign>/Generated/WidgetAtoms.lean \
  --atom widget_process \
  --args x0,x1 --ret x0 \
  --v4-callee-stack helper:32 \
  --v4-dead-offset 0x40 \
  --shards 2 \
  --out CaseStudies/<Campaign>/Generated/WidgetProcessV4.lean
```

**V4 TOML & CLI options:**
- `v4 = true` / `--v4` (core V4 `V4Fn` + Cert 1+2), **`v4_atom_bridge = true` / `--v4-atom-bridge`** (recommended: direct `Arm64AtomBridge` `*_lowerSound*` emission), `v4_no_tpidr = true` / `--v4-no-tpidr`, `v4_emit_with = true` / `--v4-emit-with`, `v4_l2 = true|false` / `--v4-no-l2`, `v4_callee_stacks = ["sym:bytes", ...]` / `--v4-callee-stack`, `v4_max_callee_stack`, `v4_dead_offsets = [0x...]` / `--v4-dead-offset`, `v4_leak_model`, `shards = N` / `--shards N`, `v4_max_block_insns` / `--v4-max-block-insns` (defaults to `64` under `v4_atom_bridge`, `0` = explicit opt-out), `--v4-wf-from-shards`, and `--v4-census`.
- Import the generated `*V4.lean` (always emitted into `.gitignore`d `Generated/`, never committed in `Proofs/`) **privately** inside your `module` (`import CaseStudies.<Campaign>.Generated.WidgetProcessV4`) and prove with **ProofLib V5** Tier 0 (`MidProg`) + Tier 1 (`Mem2Reg` + `BufReaches`) ([`ProofLib/Arm64/V5/COOKBOOK.md`](../../ProofLib/Arm64/V5/COOKBOOK.md)); legacy V4 maintenance recipes live in [`ProofLib/Arm64/V4/COOKBOOK.md`](../../ProofLib/Arm64/V4/COOKBOOK.md#recipe-1-legacy-shallow-codeatom-proof-origins--callsummary--worldstate).

---

## ProofLib V2 Quickstart (`v2 = true`)

### 1. Discover & Inspect Atoms (Read-Only, Zero Files Written)

```bash
# List all atoms in *Atoms.lean (or configured targets in decompile.toml) with insn count & ABI summary:
./tools/target/release/arm64-decompile --list \
  --atoms CaseStudies/<Campaign>/Generated/WidgetAtoms.lean

# Inspect one atom: prints inferred entry args/rets (GPR + FP/SIMD), detected callees + ready-to-paste
# `call_sigs`, jump tables, cold/panic blocks + `unreachable_blocks`, and a `v2 = true` [[fn]] stanza:
./tools/target/release/arm64-decompile --inspect \
  --atoms CaseStudies/<Campaign>/Generated/WidgetAtoms.lean \
  --atom widget_process
```

### 2. Declare Out-of-Source V2 Generation in `decompile.toml`

Packages commit a small `Proofs/Build/decompile.toml` and generate `*Decomp.lean` files **out-of-source into `Generated/`** (gitignored, excluded from Proof LOC measurements) during `lake build` (`ensureDecompiles` in `scripts/LakeExports.lean`).

Setting **`v2 = true`** suppresses unused V1 `VDec.Extract.*` emission by default (`emit_pure = false`, `emit_monadic = false`, `emit_high = false`) for compact, fast-elaborating `*Decomp.lean` certificates, and switches `emit_skeleton` / `split_arms` to emit **ProofLib V2** (`CallSpec`, `FnSpecAt`, `v2_start`, `wp_steps`, `liftFn_abiCallOk_decompiled*`):

```toml
# CaseStudies/<Campaign>/Proofs/Build/decompile.toml
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v2 = true

[[fn]]
atom = "widget_process"
fn_name = "widgetProcess"
out = "WidgetProcessDecomp.lean"
call_sigs = { "my_libc_memcpy" = [3, 1], "widget_helper" = [2, 1] }

[[fn]]
atom = "format_f64"
fn_name = "formatF64"
out = "FormatF64Decomp.lean"
args = ["x0", "d0"]
ret = ["x0"]
# FP/SIMD callee signatures: `[gpr_args, gpr_rets, v_args, v_rets]` or table `{ args, rets, vargs, vrets, sret }`
call_sigs = { "scale_f64" = [0, 0, 2, 1], "round_f64" = { args = 1, rets = 1, vargs = 1, vrets = 0 } }
unreachable_blocks = [7, 8]

[[fn]]
atom = "big_loop"
fn_name = "bigLoop"
out = "BigLoopDecomp.lean"
max_block_insns = 128
shards = 4
```

Run batch generation (or filter with `--only <atom|fn_name|stem>`), or generate a starter V2 proof skeleton directly:

```bash
./tools/target/release/arm64-decompile \
  --config CaseStudies/<Campaign>/Proofs/Build/decompile.toml

# Generate a ready-to-compile ProofLib V2 proof skeleton for one atom:
./tools/target/release/arm64-decompile --v2 \
  --atoms CaseStudies/<Campaign>/Generated/WidgetAtoms.lean \
  --atom widget_process \
  --out CaseStudies/<Campaign>/Generated/WidgetProcessDecomp.lean \
  --skeleton-out CaseStudies/<Campaign>/Proofs/WidgetProcess.lean
```

Import the generated `*Decomp.lean` **privately** inside your `module`:

```lean
import CaseStudies.<Campaign>.Generated.WidgetProcessDecomp
```

---

## TOML Schema (`decompile.toml`)

- **Top-level defaults** (inherited by every `[[fn]]` entry unless overridden):
  - Paths & mode: `base_dir` (default `"."`, relative to the TOML file's directory), `out_dir` (default `"Generated"`), `atoms`, `mode` (`"fn"`), `atom_import`, `dwarf`, `no_dwarf`, `extra_imports`, `open`, `max_block_insns`, `noreturn_syms`.
  - **V2 & skeleton controls**: **`v2`** (default `false`; when `true`, defaults `emit_pure`/`emit_monadic`/`emit_high` to `false` and makes `emit_skeleton` & `split_arms` emit ProofLib V2 proofs), **`emit_skeleton`**, **`skeleton_out`** (relative to `out_dir`).
  - V1 extraction & lens controls: `emit_pure` (omit = auto or `false` when `v2 = true`, `true` = require, `false` = disable), `emit_monadic`, `emit_high`, `typed_calls`, `emit_lenses`, `shared_lenses`, `shared_lenses_namespace`, `layout_json`, `struct_specs`.
  - Scaling: `shards`, `split_arms` (`true` = `<Stem>Arms` next to `out`, `false` = off, or path relative to `out_dir`), `max_arms` (default `8`).
- **Per-target `[[fn]]` fields**:
  - `atom` (required), `out` (optional; defaults to `<UpperCamel(fn_name)>Decomp.lean` under `out_dir`), `fn_name`, `namespace`, `atom_expr`, `entry_offset`.
  - **ABI & FP/SIMD registers**: `args` and `ret` accept GPRs (`x0..x30`, `w0..w30`) and FP/SIMD (`v0..v7`, `d0..d7`, `s0..s7`, `q0..q7`, canonicalized to `VReg 0..7`) as arrays (`["x0", "d0"]`, `[]`) or comma-separated strings (`"x0,d0"`, `""`).
  - **Callee signatures (`call_sigs`)**: accepts either the **map form** `{ "<sym>" = [a, r] | [a, r, va, vr] | { args = ..., rets = ..., vargs = ..., vrets = ..., sret = ..., variadic = ... } }` or the legacy string list `["sym:a:r[:va:vr][:sret|:nosret][:variadic|:fixed]", ...]`.
  - Additional per-target fields: `indirect_sigs`, `unreachable_blocks` (list of cold/panic block indices lifted to `Term.unreachable`), `noreturn_syms`, `max_callee_stack`, `allocas`, `dwarf_fn`, `names`, `param_structs`, plus any top-level default override (`v2`, `emit_skeleton`, `skeleton_out`, `shards`, `split_arms`, ...).
- **Batch flags**: `--config <path>`, `--base-dir <dir>` (override `base_dir`), `--out-manifest <path>` (write sorted relative output paths for Lake), `--only <atom|fn_name|stem>` (repeatable filter). Unchanged files preserve mtimes (`write_if_changed`) and obsolete shard files are cleaned automatically.

---

## Direct Single-Function CLI

```bash
./tools/target/release/arm64-decompile --v2 \
  --atoms MyPkg/Generated/WidgetAtoms.lean \
  --atom widget \
  --out MyPkg/Generated/WidgetDecomp.lean
```

With `--v2` (and default `--mode fn`), `arm64-decompile` prints a compact inference summary to `stderr` (silence with `-q`) — including **actionable hints** whenever a 0-arg inferred callee has live argument-register writes (suggesting a `call_sigs` override) or when cold panic/abort blocks are detected (suggesting `unreachable_blocks = [...]`) — and automatically infers:
- **`--atom-import`, `--namespace`, & `--open`**: derived from `--atoms`, `--out`, and the `namespace` declared in `*Atoms.lean`.
- **`--args` & `--ret`**: inferred from DWARF (auto-discovered nearby or supplied via `--dwarf <path>`) combined with static upward-exposed liveness and dead-under-void return analysis (`x0..x7`, FP/SIMD `v0..v7`/`d0..d7`/`s0..s7`/`q0..q7`, `x8` `sret`, void, and 2-register `(x0, x1)` returns).
- **`--call-sig` & `--indirect-sig`**: resolved per callee via DWARF → sibling atoms in the same `*Atoms.lean` → built-in C/libc table → caller-site static dataflow (including FP/SIMD `vargs`/`vrets`).
- **`--allocas`**: inferred from escaped `sp`/`x29` addresses (promoting directly-stored escaped buffers from private slots) and refined with DWARF local variable sizes when available.

V2 lifts single- and double-precision scalar `SCVTF`/`UCVTF` from W/X or SIMD scalar
registers. W and X each convert to either S or D. A SIMD scalar source has the
same width as its destination. Both integer and fixed-point inputs work, with
up to 32 fractional bits for a 32-bit source and 64 for a 64-bit source.
V2 also lifts `FCVT` (S↔D), scalar register-to-register `FMOV` (S or D), `FABS`, `FNEG`, `FSQRT`, the
modeled `FRINT*` forms, `FMUL`, `FDIV`, `FADD`, `FSUB`, `FMAX`, `FMIN`, `FMAXNM`, `FMINNM`,
and `FNMUL`. Scalar `FMUL` accepts either a scalar register or an indexed element
(`Vm.S[0..3]` or `Vm.D[0..1]`) as its second operand. The `LowIR` evaluators call
the trusted Arm64 definitions with `FPCR = 0`. V2 rejects scalar FP16 forms.

Frame inference distinguishes private saves of `d8..d15` from spills of computed values.
Scalar FP instructions can read the incoming low lane while it is still preserved.
The lifter represents a lane outside the function's argument list as an arbitrary value
and keeps the private frame slot available to restore it after a write.
A word load at the start of a private slot truncates a spilled stack address or a
computed 64-bit value. For an original callee-saved register, the load produces an
undefined word in LowIR. The full slot remains available for restoration.
At a join, full-width spills can pass a stack address as an `.i64` block argument.
When a word store and a full-width store meet, the decompiler can promote the slot
to an alloca and store the original address as data.

For known variadic externals such as `printf` and `fprintf`, inference retains the largest
scalar FP argument prefix prepared on a path to any of the target's call sites. An unused
scalar result can extend the prefix on just one path. Vector writes alone count only within
the prefix valid on every path to that site, since a branch can use vector registers as
scratch. For a custom variadic target, use a `call_sigs` table entry such as
`log_message = { args = 2, rets = 0, vargs = 1, variadic = true }`
or `--call-sig log_message:2:0:1:0:variadic`. Use `variadic = false` or `:fixed` to
override the built-in classification. Fixed-signature callees require their FP operands
on every path to the call, including paths that forward an incoming register.

At a shared call, each predecessor supplies its prepared value or an undefined vector
where the argument is absent. A separate site with no local SIMD value also uses an
undefined vector if its slot was inferred from another site to the same external
symbol. Extra GPR slots in an external call signature can likewise take undefined
values, including on edges into a shared site. At a variadic site that only forwards
an incoming register, `args` supplies its value for a slot in the callee signature.
Use `call_sigs` to declare the slot if inference misses it. For a body consisting only
of `b fprintf` that forwards a double in V0, set `args = ["x0", "x1", "v0"]` and
`call_sigs = { fprintf = [2, 1, 1, 0] }` to pass X0, X1 and V0.
An explicit FP count can also be needed for a locally computed argument. For example,
`scvtf d0, w5` followed by `str d0, [x2]` and then `b fprintf` can infer
`[2, 1]` when X0 and X1 are prepared for the call. The store consumes the scalar
write tracked by inference. Use `call_sigs = { fprintf = [2, 1, 1, 0] }` to pass
the computed V0 as the third argument.

V2 can read the low word of `WSP` or a stack address held in a GPR, even in frameless
functions and at private save slots. Immediate and register-offset `ADD` and `SUB`
to a 64-bit GPR can form stack addresses outside the frame. Register-offset forms
can read SP as the base or a stack address held in a GPR as an arithmetic operand.
The lifter uses an existing alloca address or an `entrySp64` value computed from
the tracked offset, and truncates the 64-bit result at a low-word use.
An X-source `SCVTF` or `UCVTF` uses the full numeric address even outside an alloca.
When paths disagree on the offset, the incoming block argument retains all 64 bits.
Arithmetic, tests, stores,
and the W-source forms of `DUP` and `INS` can consume the low word. This also works
for 64-bit bitfields whose source ends at bit 31 or below, including `SXTB`, `SXTH`,
`SXTW` and `UXTW`, and for 64-bit `AND` and `ANDS` with immediate masks confined to
the low word. These instructions keep their 64-bit result and flag semantics. A later
X-register read zero-extends a W-register result.

Use V2 for functions that emit `entrySp64`. The V2 proof bridge supplies the
concrete entry stack pointer. The standalone pure and state-passing extractors
reject `entrySp64` because their evaluators have no entry-SP input.

### Key CLI Flags

- **Discovery & planning**: `--list` (summary table of atoms/configs), `--inspect` (single-atom or filtered-config diagnostics + ready-to-paste `v2 = true` stanza), `--plan [--roots ...] [--emit-toml <path>]` (whole-crate SCC call-graph planner), `--census`.
- **V2 & skeleton controls**: `--v2`, `--emit-skeleton`, `--skeleton-out <path>`, `--split-arms <DIR> [--max-arms N]`, `--bv-oracle`, `--synth-invariants`.
- **Modes & DWARF**: `--mode fn` (default), `--dwarf <path>` (repeatable; `.elf`/`.o`/`.a`/`*Index.json`), `--no-dwarf`, `--oracle <path>`.
- **ABI & CFG overrides**: `--args x0,d0` (`--args ""` for 0 args), `--ret x0` / `--ret d0` / `--ret x0,x1` (`--ret ""` for void), `--call-sig name:a:r[:va:vr][:sret|:nosret]` / `atom:id_expr:a:r...`, `--indirect-sig <off>:a:r[:sret|:nosret]` / `default:a:r` / `tail:<off>:a` / `tail-default:a`, `--unreachable-block <idx,...>`, `--noreturn-sym <sym>`, `--allocas off:sz,...`, `--max-callee-stack <N>`, `--entry-offset <off>`.
- **Output & V1 extraction controls**: `--fn-name <id>`, `--atom-import <Mod>`, `--namespace <Ns>`, `--extra-import <Mod>`, `--open <Ns>`, `--emit-pure`, `--no-pure`, `--emit-monadic`, `--emit-high`, `--typed-calls`, `--emit-lenses`, `--emit-shared-lenses`, `--shards <N>`, `-q` / `--quiet`.

---

## High-IR & Lens/Codec Passes (V1 Extraction)

When `--emit-high` or `--emit-lenses` / `--emit-shared-lenses` is enabled (typically for V1 `VDec.Extract` or `--prove-equiv` cross-opt transfer), `arm64-decompile` runs deterministic passes paired with `ProofLib/VDec/High/` (auto-importing only referenced Lean modules):

- **Expression & guard normalization (`src/norm.rs` → `ProofLib.VDec.High.Norm`)**: Fixpoint normalizer over High-IR expressions and branch guards discharged in Lean via `vdec_norm`.
- **Contiguous & SIMD store coalescing (`src/coalesce.rs` → `ProofLib.VDec.High.StoreCoalesce`)**: Coalesces scalar/SIMD store runs into ascending byte payloads or 8-byte word-patch windows (`writeRWRegions_coalesce_*`).
- **Struct layouts & scalar field lenses (`src/lens_emit.rs` → `ProofLib.VDec.High.Lens`)**: Emits Lean `structure`s, `FieldLens`es, `O(F)` sorted `StructSchema`s, and `StructCodec`s from DWARF or CLI struct specifications.

## Build & Test

```bash
cargo test --locked --manifest-path tools/Cargo.toml --package arm64-decompile
cargo build --release --locked --manifest-path tools/Cargo.toml --bin arm64-decompile
```
