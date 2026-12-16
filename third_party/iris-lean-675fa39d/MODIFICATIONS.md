# Local Modifications to `iris-lean` (`675fa39db8f9f829b452742e2ca04518d3abc8df`)

Out of **93** vendored `.lean` files in `third_party/iris-lean-675fa39d/`, **78** are byte-for-byte identical to upstream `https://github.com/leanprover-community/iris-lean` (`Iris/` subdirectory) at commit `675fa39db8f9f829b452742e2ca04518d3abc8df`.

The **15** files below carry minimal decoupling edits so the `Algebra + BI + UPred` core builds standalone without `Batteries`, `Iris.ProofMode`, `Iris.ProgramLogic`, `Iris.HeapLang`, `Iris.Std.Rewrite` (`public import Lean.Elab.Tactic`), or `Qq`. Every listed file carries a `-- Modified by Google LLC: ...` marker directly below its upstream copyright header per Apache-2.0 §4(b), verified by `scripts/check_vendored_upstream.py`.

## Modified Files

| Path | Summary of Modification |
| --- | --- |
| `Iris.lean` | Trim umbrella imports to the vendored `Iris.Algebra`, `Iris.Algebra.Lib.{DFracAgree,ExclAuth,FracAuth,MonoNat,MonoZ,SetBij,TimeReceipts,UFracAuth}`, `Iris.BI`, and `Iris.Instances.UPred.Instance` modules. |
| `Iris/Init.lean` | Remove `public meta import Iris.Std.Linter` (and stub the `linter.iris.dupNamespace` option) so upstream style linters are not pulled into the vendored core. |
| `Iris/Algebra.lean` | Trim umbrella imports to the vendored OFE/ORA/CMRA camera modules (excluding `Batteries`-dependent `List`/`Vector`/`Heap`/`ReservationMap` modules). |
| `Iris/Algebra/IsOp.lean` | Replace `public import Iris.ProofMode.SynthInstanceAttr` with inline pure `InOut` / `semiOutParamIPM` definitions (6 lines), expose `IsOp.Direction.toInOut`, and drop `@[ipm_class]` / `@[ipm_backtrack]` attributes. |
| `Iris/BI.lean` | Trim umbrella imports to the vendored BI modules (excluding `Algebra`, `Embedding`, `MonPred`, and `SbiUnfold`). |
| `Iris/BI/BIBase.lean` | Remove `public import Iris.Std.Rewrite` so `Iris.BI` does not transitively `public import Lean.Elab.Tactic` into downstream proof files. |
| `Iris/BI/BI.lean` | Remove `@[rw_mono_rule]` attributes (defined in excluded `Iris.Std.Rewrite`). |
| `Iris/BI/DerivedLaws.lean` | Remove `public import Iris.Std.Rewrite` and `@[rw_mono_rule]` attributes. |
| `Iris/BI/DerivedLawsLater.lean` | Remove `public import Iris.Std.Rewrite` and `@[rw_mono_rule]` attributes. |
| `Iris/BI/Updates.lean` | Mark `Lean.Meta.Tactic.TryThis` as `public meta import` because excluded `Iris.Std.Rewrite`/`Iris.Std.Linter` no longer re-export it transitively. |
| `Iris/Instances/UPred/Instance.lean` | Remove `public import Iris.BI.Lib.BUpdPlain` and the `BUpdPlain_bupd*` compatibility lemmas so `UPred` does not pull in `Iris.ProofMode` and `Qq`. |
| `Iris/Std/FromMathlib.lean` | Remove `public import Batteries.Data.List.Basic`, drop unused `forall₂_zip`, and add `nodup_length_le_of_subset` using Lean `Init` list lemmas. |
| `Iris/Std/GenMultiSets.lean` | Remove unused `public import Batteries.Data.List.Perm`. |
| `Iris/Std/Infinite.lean` | Use `FromMathlib.nodup_length_le_of_subset` instead of Batteries `List.Nodup.length_le_of_subset`. |
| `Iris/Std/List.lean` | Remove `import Batteries.Data.List.Basic` and unused `List.Forall₂` lemmas. |
