# `tools/vdec` — Unified Multi-ISA Verified Decompiler Architecture (Experimental)

> [!NOTE]
> **Workflow Status:** `tools/vdec/` (`vdec-core` and `vdec-arm64`) emits the shared L0/L1/L2 certificates backing **ProofLib V5** (default forward-looking IR: Tier 0 `MidProg` + Tier 1 `Mem2Reg`/`BufReaches`; see [`ProofLib/Arm64/V5/COOKBOOK.md`](../../ProofLib/Arm64/V5/COOKBOOK.md)) and existing legacy V4 proofs (**Shallow V4** is deprecated — legacy maintenance only). For the **ARM64 production default** through V5 Iter-2, use **ProofLib V2** via `arm64-decompile --v2` (`v2 = true`; see [`tools/arm64-decompile/README.md`](../arm64-decompile/README.md) and [`ProofLib/VDec/V2/COOKBOOK.md`](../../ProofLib/VDec/V2/COOKBOOK.md)).

`tools/vdec/` houses the ISA-neutral ProofLib V4 verified lifting core (`vdec-core`) and thin per-ISA frontends (`vdec-arm64`, with frontend traits designed for `vdec-x86`). All crates under `tools/vdec/` are classified `[proof]` (`[OUTSIDE TCB]`) by `tcb-map`: every generated certificate is kernel-checked in Lean 4.

## Crate Layout

| Crate | Path | Role |
| :--- | :--- | :--- |
| **`vdec-core`** | [`vdec-core/src/lib.rs`](./vdec-core/src/lib.rs) | Zero-ISA-dependency core: ProofLib V4 Core IR (`W`, `MemW`, `Ty`, `Val`, exploded `bool` flags, fixed-polarity `adc`/`sbb`, total `CorePureOp`, `Op.assert`, `Op.storeExcl`, whitelisted `Op.syscall`, pure `Op.isaRaw` with `RawTiming`), `LeakModel` (`erased` / `traced`), CFG dominators & automatic cutpoints, generic backward liveness & SSA block-argument construction, data-driven `CallConv` inference, legible `OriginMem` hint analysis, CT-safe `L2` raising passes, balanced block sharding, `IsaFrontend` traits, and Cert 1 (`L0+L1` sharded) / Cert 2 (`L2` composed) Lean emitters. |
| **`vdec-arm64`** | [`vdec-arm64/src/lib.rs`](./vdec-arm64/src/lib.rs) | Thin ARM64 (AArch64) frontend: bit-exact AArch64 instruction decoder (`decode`), exploded-flag `Arm64Loc`, core `UMULH`/`SMULH` and `B8`/`H16`/`S32`/`D64`/`Q128` SIMD memory lowering, AAPCS64 / outline-atomic / custom `.S` `CallConv` profiles + multi-SP-adjust prologue scanner, `FEAT_DIT`-tagged pure `Arm64Raw` islands (fixed IDs `0..11`, scalar↔`v128` bitcasts `0x100..0x107`, bitwise `FMOV` `0x110..0x115`, and parameterized NEON families `0x200..0x7fff`), and `Arm64Frontend` implementing `vdec_core::isa::IsaFrontend`. |

## Backward Compatibility & Gate 3 Census (`arm64-decompile`)

[`tools/arm64-decompile`](../arm64-decompile/README.md) depends on `vdec-core` and `vdec-arm64`, re-exporting `vdec_arm64::decode`, sharing CFG/dominator (`vdec_core::cfg`) and balanced sharding (`vdec_core::sharding`) implementations, preserving 100% backward compatibility for existing CLI workflows and tests, and exposing V4 Cert 1 / Cert 2 emission via `--v4 [--v4-leak-model erased|traced] [--shards N]` as well as direct placement-generic `Arm64AtomBridge` emission via `--v4-atom-bridge [--v4-no-l2] [--v4-no-tpidr] [--v4-emit-with] [--shards N]` (`v4_atom_bridge = true` in `decompile.toml`).

### Running the V4 Liftability Census (`--v4-census`)

`arm64-decompile --v4-census` runs the V4 frontend over one or more compiled AArch64 ELF binaries, separating task-local functions from shared runtime libraries and reporting strict whole-function instruction-weighted liftability, `Op.isaRaw` island fractions by `RawTiming` (`DitSafe` / `LeakInputs` / `VarTime`), `Op.assert` counts, and ranked residual blockers:

```bash
cargo build --release --locked --manifest-path tools/Cargo.toml -p arm64-decompile

./tools/target/release/arm64-decompile --v4-census \
  --v4-leak-model erased \
  --v4-census-elf MyLib=path/to/my_lib.elf \
  --v4-census-json /tmp/v4-census.json \
  --out /tmp/v4-census.md
```

Pass `--v4-leak-model traced` to verify constant-time admissibility (`VarTime` islands fail-closed) and repeat `--v4-census-elf LABEL=PATH` for multi-binary sweeps. For full corpus measurements and the `RawId` family breakdown, see `docs/design/prooflib-v4-liftability-census-2026-12-09.md`.

## ISA Frontend Contract (`IsaFrontend`)

Any target ISA frontend (such as `vdec-arm64` or a future `vdec-x86` crate) implements `vdec_core::isa::IsaFrontend`, supporting:

1. **Exploded `bool` flags & tri-state**: live flags are independent `Ty::Bool` locations (`FlagN`/`FlagZ`/`FlagC`/`FlagV` or `CF`/`ZF`/`SF`/`OF`/`PF`) with explicit `write_loc` / `kill_loc` moves and demonic `Op::Undef` reads on untracked/killed locations.
2. **Multi-effect single-instruction splitting**: one decoded machine instruction may emit multiple core V4 ops (e.g. load + compute + store + exploded flags, pair loads/stores, or load + pure `Op::IsaRaw`).
3. **1-block self-loop expansion**: string/repeat instructions (`rep movsq`/`stosq`/`repe cmpsb`) lower to a 1-block self-loop rather than bulk `memCopy`/`memFill` ops.
4. **Fault preconditions as `Op::Assert`**: divide-by-zero, 128-by-64 divide overflow, and aligned 128-bit vector loads emit explicit `Op::Assert` guards while all `CorePureOp`s remain total.
5. **Syscall register kills & whitelisting**: `Op::Syscall` models 6 `w64` arguments -> 1 `w64` result against an ISA-neutral `SyscallId` whitelist while frontends kill ISA-clobbered registers.

## Testing

```bash
cargo test --locked --manifest-path tools/Cargo.toml -p vdec-core -p vdec-arm64 -p arm64-decompile
```
