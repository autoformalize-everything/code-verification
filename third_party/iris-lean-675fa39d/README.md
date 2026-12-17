# Vendored Third-Party Library: `iris-lean` (Core Algebra, BI, & `UPred`)

> **Third-Party Code Notice:** All Lean source files (`Iris.lean` and `Iris/**`) in this directory are **third-party open-source code** imported from the upstream [`iris-lean`](https://github.com/leanprover-community/iris-lean) project (`leanprover-community/iris-lean`) and were **not authored in this repository**.

## Upstream Provenance & Attribution

| Field | Value |
| --- | --- |
| **Upstream repository** | <https://github.com/leanprover-community/iris-lean> (`Iris/` subdirectory) |
| **Upstream commit SHA** | `675fa39db8f9f829b452742e2ca04518d3abc8df` (`master`, post-`v4.36.0`) |
| **Import date** | `2026-12-11` |
| **License** | Apache License, Version 2.0 ([`LICENSE`](LICENSE), [`NOTICE`](NOTICE)) |
| **Vendored scope** | 93 `.lean` files: `Iris.Std` core (incl. `StepIndex`), `Iris.Algebra` (OFE/ORA/CMRA/transfinite COFE solver/cameras + `Lib.{DFracAgree,ExclAuth,FracAuth,MonoNat,MonoZ,SetBij,TimeReceipts,UFracAuth}`), `Iris.BI` (bunched implications, `LocalBI`, `LaterCredits`, & big operators), and `Iris.Instances.UPred` (`UPred M` model) |

### Credit to `iris-lean` and the Rocq Iris Project

- **`iris-lean`** is developed and maintained by **The Iris-Lean Contributors** (<https://github.com/leanprover-community/iris-lean>; see [`NOTICE`](NOTICE) and per-file `Authors:` headers).
- **`iris-lean` is a Lean 4 port of the [Rocq Iris project](https://gitlab.mpi-sws.org/iris/iris/)** (<https://iris-project.org/>), the higher-order concurrent separation logic framework originally developed in Rocq (Coq) by researchers at MPI-SWS and collaborating institutions.

## Licensing & Modification Hygiene

- Upstream [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE) are preserved verbatim from commit `675fa39db8f9f829b452742e2ca04518d3abc8df`.
- Every `.lean` file retains its original upstream copyright and `Authors:` header unmodified; no Google copyright headers are added to files in this directory.
- Upstream `Iris.*` module paths and namespaces are preserved unchanged.
- Of the 93 vendored `.lean` files, **78 are byte-for-byte identical** to upstream and **15 carry minimal import/attribute decoupling edits** (so the algebra/BI/`UPred` core builds standalone without `Batteries`, `Iris.ProofMode`, `Iris.ProgramLogic`, `Iris.HeapLang`, `Iris.Std.Rewrite`, or `Qq`). Per Apache-2.0 §4(b), every modified file carries a `-- Modified by Google LLC: ...` notice immediately below its upstream header and is cataloged in [`MODIFICATIONS.md`](MODIFICATIONS.md).
- First-party code (custom proof-mode tactics, ARM64 machine/resource cameras, and program proofs) lives outside `third_party/` under `ProofLib/` and `CaseStudies/` and only imports `Iris.*`.

## How to Re-Import or Upgrade

1. Clone upstream `iris-lean` cleanly and check out the target commit `<NEW_SHA>`:
   ```bash
   git clone https://github.com/leanprover-community/iris-lean.git "$WORK/iris-lean"
   git -C "$WORK/iris-lean" checkout <NEW_SHA>
   ```
2. Create a new version-stamped directory `third_party/iris-lean-<short8>/`, copy verbatim `LICENSE`, `NOTICE`, and the `Algebra + BI + UPred` slice from `$WORK/iris-lean/Iris/`, and re-apply only the minimal decoupling edits documented in [`MODIFICATIONS.md`](MODIFICATIONS.md) (each marked with `-- Modified by Google LLC: <summary>` directly below the upstream header).
3. Update `ProofLib/Core/lakefile.toml` (and run `./scripts/dev/tool-bin-fresh.sh run ci-tools lib-globs --write`), `copy.bara.sky`, and `scripts/check_vendored_upstream.py` to point at `third_party/iris-lean-<short8>/` and `<NEW_SHA>`, and remove the superseded directory.
4. Verify provenance, licensing, trust boundaries, and Lake compilation:
   ```bash
   python3 scripts/check_vendored_upstream.py --upstream-iris "$WORK/iris-lean"
   python3 scripts/license_headers.py --check
   ./scripts/tcb-map --check --check-imports --tree
   timeout 600 lake -d ProofLib/Core build --no-ansi --wfail Iris ProofLibCore ProofLibCoreV4
   ```
