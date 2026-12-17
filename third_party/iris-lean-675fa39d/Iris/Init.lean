/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Modified by Google LLC: Remove `Iris.Std.Linter` import (and stub `linter.iris.dupNamespace` option) so upstream style linters are not pulled into the vendored core.
module

public meta import Iris.Std.RocqPorting
public meta import Iris.Std.StepIndex
public meta import Lean.Data.Options

meta section
public register_option linter.iris.dupNamespace : Bool := {
  defValue := false
  descr := "stub option for upstream `set_option linter.iris.dupNamespace` when `Iris.Std.Linter` is excluded"
}
end
