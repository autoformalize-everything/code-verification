# Bug-Injection Interactive HTML Catalogs

This directory holds standalone, self-contained HTML documentation for the bug-injection mutation
testing suites in [`BugInjection/`](../../BugInjection/README.md). Each page renders locally with
zero external network requests or build steps.

## Catalogs

- **[Landing Page (`index.html`)](index.html)** — entry point linking into all three catalogs below.
- **[Historical Upstream Bugs (`historical/index.html`)](historical/index.html)** — plain-language
  walkthroughs, ported `v0.105.4` Rust diffs, concrete CLI witness traces, specification diagrams,
  and verified Lean proof references for all **4 proved historical `libsignal` vulnerabilities**
  (`0 sorry`, standard Lean axioms only, with both `DisproofSymbolic.lean` and Tier 1a
  `DisproofComputational.lean`):
  the **2** Cheval, Jacomme, and Richards (2026) ELF-direct disproofs—[`SmallSubgroup` (`5293caa6`)](historical/small-subgroup.html)
  and [`WeakState` (`cd361186`)](historical/weak-state.html)—and the **2** CV2F★ ACM CCS '26
  Unknown Key-Share (UKS) ELF-direct disproofs—[`WrongReceiverUks` (`98794de7`)](historical/wrong-receiver-uks.html)
  and [`WrongSenderUks` (`81afdfe2`)](historical/wrong-sender-uks.html) (matching
  [`BugInjection/Historical/README.md`](../../BugInjection/Historical/README.md) and
  [`BugInjection/Historical/bugs.toml`](../../BugInjection/Historical/bugs.toml)).
- **[Synthetic Spec-Audit & Boundary Mutants (`synthetic/index.html`)](synthetic/index.html)** —
  plain-language walkthroughs, Rust/CLI diffs, concrete witness traces, and specification diagrams
  for all **17 kernel-proved synthetic mutants** (`#01`–`#17`, each with both `DisproofSymbolic.lean`
  and `DisproofComputational.lean`—16 Tier 1a `BinaryRefinementRefuted`, plus `Bug05` Tier 2 under
  `BenchmarkSampleNttRare` alongside unconditional Tier 1a—matching
  [`BugInjection/Mutants/Synthetic/README.md`](../../BugInjection/Mutants/Synthetic/README.md) and
  [`BugInjection/Mutants/Synthetic/bugs.toml`](../../BugInjection/Mutants/Synthetic/bugs.toml))
  separately from **5 `Computational`-only / out-of-`Symbolic`-scope boundary mutants**
  (`C01`–`C05`).
- **[Spec-Blind Natural Mutants (`natural/index.html`)](natural/index.html)** — interactive,
  searchable, and filterable evaluation of all **46 spec-blind safe-Rust natural mutants**
  (12 kernel-proved in-scope `Symbolic` disproofs—all 12 also proved in `Computational` Tier 1a,
  including `#05` and `#08` under tightened `DEV-CLI3` Clause 6 `PksmRejectedAt`—1 specification
  revision exposed on `#26`, and 33 explicitly justified out-of-`Symbolic`-scope mutants including
  9 additional mutants proved in `Computational` Tier 1a for 21 total `Computational` Natural
  disproofs, matching
  [`BugInjection/Mutants/Natural/README.md`](../../BugInjection/Mutants/Natural/README.md) and
  [`BugInjection/Mutants/Natural/TRIAGE.md`](../../BugInjection/Mutants/Natural/TRIAGE.md)),
  together with the **15 Stage-1 real upstream `signalapp/libsignal` vulnerabilities (2024–2026)**
  that inspired them.

For the complete Lean proof index for all 33 symbolic and 42 computational proved disproofs and the
build/replay pipeline, see
[`BugInjection/README.md`](../../BugInjection/README.md) and
[`BugInjection/PIPELINE.md`](../../BugInjection/PIPELINE.md).

## Viewing Locally

Open [`docs/BugInjection/index.html`](index.html) directly in a web browser (all assets use
relative paths and work over `file://`), or serve the directory over local HTTP:

```bash
python3 -m http.server -d docs/BugInjection 8000
```

Then visit `http://localhost:8000/` (or `/historical/index.html`, `/synthetic/index.html`, and
`/natural/index.html`).
