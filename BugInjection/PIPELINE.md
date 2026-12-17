# Bug-Injection Build, Replay, A-LINK, and Checkpoint Pipeline

This page documents the internal build, host-replay, provenance, and ARM64 checkpoint mechanics
behind the 33 symbolic and 42 computational proved disproofs indexed in [`README.md`](README.md).

## Running the Pipeline

Prerequisites match the root [`README.md`](../README.md): `elan`, the pinned Rust toolchain
(`rust-toolchain.toml`, including `rust-src` for `-Zbuild-std=std,panic_abort`), `protoc`, and the
stock `ld.lld` CLI ELF toolchain (`scripts/cli-elf-stock --stdbin`: `rustc 1.98.1` sysroot
`gcc-ld/ld.lld` and `zig 0.16.0` pinned in
`third_party/libsignal/libsignal-session/cli-elf/stock/inputs_stock_stdbin.lock`). The Python
driver (`scripts/bug_injection.py` and `scripts/bug_injection_ckpt.py`) is an internal
orchestration script not included in the public export. While the Lean witnesses, non-vacuity
checks, spec-half proofs (`Proofs/Spec/`), binary carriers (`Proofs/Binary/`), computational
disproof proofs (`Proofs/Computational/`), manifests, and Rust diffs/harness are included in this
repository, the gitignored `BaseLines*`, `BaseCheck*`, `Call*`, and `Stage1Carve.lean` /
`Stage2{a,b}Carve.lean` shards as well as the per-mutant `GeneratedLean.BugInjectionMutant*`
overlays (`BugInjectionMutant`, `BugInjectionMutantImage`, `BugInjectionMutantAtoms`,
`BugInjectionMutantPlacement`) require the internal `scripts/bug_injection.py` driver to
materialize and elaborate (`BugInjectionDisproofs` is excluded from default `lake build` and
`comparator`). In the public export without that driver, the default `lake build` verifies
`Framework/`, `NonVacuity.lean`, and `Proofs/Spec/`.

```bash
lake exe cache get
lake build
python3 scripts/bug_injection.py check --strict-witnesses  # offline SHA-256, scope, README & file check
python3 scripts/bug_injection.py verify-patches            # check diffs against upstream / v0.105.4
python3 scripts/bug_injection.py run                       # replay witnesses on mutant & clean host builds
python3 scripts/bug_injection.py gen-ckpt <bug>            # materialize base shards & execution checkpoints
python3 scripts/bug_injection.py disproof                         # build mutant ELFs and check symbolic disproofs
python3 scripts/bug_injection.py disproof --kind computational    # build mutant ELFs and check computational disproofs
python3 scripts/bug_injection.py disproof --kind both             # run both symbolic and computational disproofs
```

- **`run`** builds the host replayer (`third_party/libsignal/bug-injection/harness/`) against both
  the patched and unpatched Rust sources, executes each witness (`RunEvent` records `party`, `cmd`,
  `input`, `coins`, and `exit`; `clear` emits no event), checks byte-for-byte agreement with
  `<Bug>/Witness.lean`, and classifies each witness as `live` (mutant produces `evs`, unpatched
  control does not), `refuted-by-control`, or `not-expressible`. Passing `--record` regenerates
  `Witness.lean`, `NonVacuity.lean`, `DisproofSymbolic.lean`, and `README.md`.
- **`disproof`** stages a temporary per-mutant repo view pointing `vendor/libsignal` at the
  verified patched checkout (and applying any `cli_patch` or `patch_target = "libsignal-session"`
  diff inside the staged `libsignal-session` copy, failing closed both before and after the build
  if `HEAD`, `HEAD^{tree}`, or the patched-vs-clean binary diff SHA-256 do not match the expected
  bug patch), re-extracts the patched AArch64 Lean model with `rust-obj2lean`, links the mutant's
  `libsignal-cli` ELF with the stock `ld.lld` recipe
  (`scripts/cli-elf-stock --stdbin --build --unpinned --repo-root <staged>`), verifies A-LINK
  provenance on the mutant output (below), pins `mutantCliElfBytes` in
  `GeneratedLean.BugInjectionMutant` and `mutantCliElfAddrs` in
  `GeneratedLean.BugInjectionMutantImage` (plus `GeneratedLean.BugInjectionMutantAtoms` and
  `GeneratedLean.BugInjectionMutantPlacement` for computational ELF carving when
  `--kind computational` or `--kind both` is selected, asserting
  `mutantCliElfSha256 != cleanCliElfSha256`, plus `sessionCodeSha256 != cleanCodeSha256` whenever
  `patch_target == "libsignal"`), and elaborates `<Bug>/DisproofSymbolic.lean` and/or
  `<Bug>/DisproofComputational.lean` under `CV_BUG_INJECTION=<bug>`. All build artifacts live under
  the gitignored `.lake/bug-injection/`, and `#guard` checks reject unpatched or mismatched ELF
  images; nothing in the default `lake build` imports mutant overlays.

## Mutant Stock Link & A-LINK Provenance Checks

`scripts/stock-pin/alink_check.py` and
`third_party/libsignal/libsignal-session/cli-elf/stock/m4_stock.lock` remain untouched for the
shipped `cliElfBytes`. Inside `scripts/bug_injection.py`, `verify_mutant_stock_alink` imports
`alink_check.py` read-only and checks every mutant build against a policy-only seed lock derived
from `cli-elf/stock/m4_stock.lock`:

- **Enforced unchanged**:
  - Pre- and post-build `verify_staged_vendor_libsignal` check on the resolved `vendor/libsignal`
    checkout (`HEAD` commit SHA, git tree SHA, clean `git status`, and SHA-256 of
    `git diff --binary <clean_v0.105.4_sha> HEAD`, plus reverse-apply verification of any
    `patch_target = "libsignal-session"` or `cli_patch` diff on the staged `libsignal-session`
    crate), preventing any stale `vendor/libsignal` symlink from silently building clean code.
  - Non-identity guards in Python and Lean `#guard`s: `mutantCliElfSha256 != cleanCliElfSha256`
    (and `sessionCodeSha256 != cleanCodeSha256` for `patch_target = "libsignal"` mutants).
  - Toolchain, linker-script, shim, and prebuilt-`std` lock pins in
    `cli-elf/stock/inputs_stock_stdbin.lock` (`rustc 1.98.1`, `ld.lld`, `zig 0.16.0`, `stock_c2.ld`,
    `rdl_shim.S`, `libstd_rlib` member pins).
  - `alink_check.py` Rules `(i)`–`(vii)`: `ld.lld --verbose` input classification (`real_proved`,
    `real_hook_reached`, `retired_stub`, `failstop_z`), link-line flags (`--gc-sections`,
    `--icf=none`, `--apply-dynamic-relocs`, `-Bstatic`, `-T stock_c2.ld`), unexpected
    object/section rejection, `failstop_z` live-symbol subset check (`0` unexpected Zone-Z
    symbols), pure-zero `udf #0` (`0x00000000`) encoding across `.text.stubs` in
    `extern_stubs_clean.o`, and `d1_extern_data_lock` `kept_count` + `kept_symbols` set equality
    (`2` kept symbols: `MAX_LOG_LEVEL_FILTER` and `ED25519_BASEPOINT_TABLE`).
- **Skipped or adapted relative to the shipped-ELF `cli-elf/stock/m4_stock.lock` check**:
  - `output_elf.{sha256,size}` exact lock pin — **replaced** by
    `mutantCliElfSha256 != cleanCliElfSha256` + `sessionCodeSha256 != cleanCodeSha256`, because
    applying a bug patch intentionally changes `.text`/`.rodata` bytes and ELF size.
  - `engine_hooked_externs_sha256` exact lock pin — **skipped** (`""` in the mutant policy lock),
    because the bug patch shifts branch sites inside `libsignalSessionObj` and changes the raw
    `externs` digest (`BaseScalarsHooks.base_hooks` checks that `extractImageHooksElf` is empty
    under hook-free `Program.pureMem`, while `MutantParse.mutantCliElf_resolveAddrs` checks the
    `.symtab`-resolved `mutantCliElfAddrs` on each proved mutant).
  - `stub_object.{sha256,symbol_count}` exact symbol-count pin — **adapted** to verify pure-zero
    `0x00000000` `.text.stubs` bytes while recording `stub_symbol_count_delta` (`Δstub`), because
    a bug patch that removes or adds a call site can change the set of extern stubs in
    `extern_stubs_clean.o`.
  - `d1_extern_data_lock.kept[*].sha256` per-blob SHA-256 — **adapted** to `kept_count` +
    `kept_symbols` set equality, because `d1_extern_data.o` encodes relocated `.rodata` pointers
    whose target VMAs shift when `.text` grows or shrinks.
  - `retired_stub_slots[*]` fixed `origAddr` baseline (`m4_stock.lock`) — **adapted** to
    `verify_retired_stub_slots_symbol_relative` (`4 · Δstub` spread rule): all `39` retired symbols
    (`__retired_0..__retired_38` in `m4_stock.lock`) must exist in `.symtab` as unique `STB_LOCAL`
    entries at 4-byte-aligned VMAs in monotonic order, contain `0x00000000` (`udf #0`) in
    `PT_LOAD`, and shift monotonically relative to `orig_addr` with spread
    `max(delta) - min(delta) <= 4 * |Δstub|` bytes (accounting for at most `|Δstub|` dropped or
    added 4-byte stubs sorting ahead of a subset of the retired slots).

## Proof Structure and Checkpoints

Every proved mutant is kernel-refuted in its `CV_BUG_INJECTION=<bug>` build, with
`#print axioms` depending only on `[propext, Classical.choice, Quot.sound]`. Each
`<Bug>/DisproofSymbolic.lean` delegates to a carrier theorem in `Proofs/Binary/<Carrier>.lean`,
and each `<Bug>/DisproofComputational.lean` delegates to proofs under `Proofs/Computational/`
(`41/42` proving Tier 1a `BinaryRefinementRefuted`, plus `Mutants/Synthetic/Bug05` proving Tier 2
`GameAdvantageRefuted` / `BenchmarkGuaranteeRefuted` under `BenchmarkSampleNttRare` alongside
unconditional Tier 1a):

- **Specification proofs `(S)` and direct-ELF execution guards** build in the default
  `BugInjection` Lake library (`Proofs/Spec/`).
- **Symbolic binary execution proofs `(I)`** evaluate `ElfImage.parse mutantCliElfBytes` and
  `resolveCliElfAddrs mutantCliElfBytes mutantCliElfImage` in the kernel
  (`Proofs/Binary/MutantParse.lean` via `Proofs/Spec/CliExec/FastResolveCliElf.lean`), prove
  `ElfFullValidElf` (`Proofs/Binary/<Bug>/Base*.lean` via
  `Proofs/Spec/CliExec/ElfFullSpecDirect.lean`), step the CLI runs via
  `Proofs/Spec/CliExec/ElfRunDirectSound.lean` across `2^0`- to `2^12`-step chunks adaptively
  planned at prove-time from `Proofs/Binary/<Bug>/calls_spec.json` and `bug_config.json`
  (synthesizing `.lake/bug-injection/<bug>/ckpt_chunk_plan.json`), and combine `(S)` and `(I)` in
  `Proofs/Binary/<Bug>/Nodes*.lean`.
- **Computational ELF-carving proofs** (`Proofs/Computational/`, 272 files) statically carve
  `mutantCliElfBytes` against `GeneratedLean.BugInjectionMutantAtoms` and
  `GeneratedLean.BugInjectionMutantPlacement`, verify the patched machine-code atom(s) alongside
  reused clean `LibsignalBinary` contracts, and drive the whole-process CLI invocation to refute
  `CliPqxdhBinaryCorrect` (Tier 1a) or `ConcreteCliGuarantee` (Tier 2 on `Synthetic/Bug05`).
- **Checkpoints and generated carve shards**: `Base.lean`, `BaseFull.lean`, `BaseData.lean`,
  `BaseScalarsHooks.lean`, `BaseTail.lean` (in `depth4` mode), `calls_spec.json`, and
  `bug_config.json` are tracked in git, while `Proofs/Binary/<Bug>/BaseLines{0..15}.lean`,
  `Proofs/Binary/<Bug>/BaseCheck{0..15}.lean`, `Proofs/Binary/<Bug>/Stage1Carve.lean`,
  `Proofs/Binary/<Bug>/Stage2{a,b}Carve.lean`, `Proofs/Binary/<Bug>/Call<k>.lean` aggregators, and
  `Proofs/Binary/<Bug>/Call<k>/{C*,Ckpt*}.lean` chunk files are gitignored and materialized on
  demand at prove-time by `scripts/bug_injection.py gen-ckpt` (using
  `Proofs/Binary/CkptDump/{BasePlaced,RunPlaced}.lean` and `scripts/bug_injection_ckpt.py`, which
  enforces a pure-expression token allowlist and runs `check_axiom_tactics` and `sorry`/template
  checks before `rfl_kernel` verification).

### Adding a Bug

1. **Save the Rust patch** under `third_party/libsignal/bug-injection/patches/{historical,synthetic,natural}/<slug>/` and register a `[[bug]]` entry (with `folder` and plain-language `summary`) in `BugInjection/{Historical,Mutants/Synthetic,Mutants/Natural}/bugs.toml`.
2. **Write the witness inputs** in `<Suite>/<Folder>/witness.json`, listing `init`, `send`, `recv`, `clear`, and disk-compromise `leak` steps (`KeyInDir`, optional `"with_opk": true`) with literal or derived byte arguments (`slice`, `replace`, `or_at`; see `third_party/libsignal/bug-injection/harness/src/main.rs`).
3. **Record and generate Lean modules**: run `python3 scripts/bug_injection.py run <witness> --record` to write `Witness.lean`, `NonVacuity.lean`, `DisproofSymbolic.lean`, and `README.md` inside `<Suite>/<Folder>/`, register the new bug prefix in `lakefile.lean`, and update `EXCLUDED` in `scripts/check_lib_roots.py` and the synthetic/natural disproof sets in `scripts/check_no_sorry.py`.

### Limitations

- **No `comparator` replay**: mutant disproofs are checked by Lean and `#print axioms` inside
  their `CV_BUG_INJECTION=<bug>` builds rather than replayed against a separate held-out challenge
  package.
