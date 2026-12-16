/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
meta import Lean

/-!
# Cross-Module `#derive_code_word_tree` Fixtures (`ProofLib.Testing.CodeWordTreeReuseFixtures`)

- **Layer / Role**: Untrusted regression test fixtures (`ProofLib.Testing`).
- **Purpose**: Defines public `CodeAtom` fixtures and pre-derived `CodeWordTree` pairs via
  `#derive_code_word_tree` (single, multi-atom, `as <base>`, non-`@[expose]`, and naming-convention
  `<atom>_wtree` / `<atom>_wtree_ok`) so both same-module theorems (across async branches) and
  downstream modules can verify zero-duplicate-kernel-check reuse.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.CodeWordTreeReuseFixtures

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-- Helper encoding a list of 32-bit AArch64 words to little-endian bytes. -/
@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-- 160-instruction `CodeAtom`: 158 `ADD X0, X0, #1`, one relocated `.call26` at `0x278`, and `RET`
    at `0x27c`. Large enough that re-verifying `CodeWordTree.Valid` per theorem is measurable. -/
@[expose] def bigWidgetAtom : CodeAtom :=
  { id := { unit := "wtree_reuse_fixture.o", idx := 0 }
    debugName := "big_widget"
    align := 4
    bytes := wordsToBytes (List.replicate 158 0x91000400#32 ++ [0x94000000#32, 0xd65f03c0#32])
    relocs := [{ offset := 632, kind := .call26, target := .sym "widget_helper" false, addend := 0 }] }

#derive_code_word_tree bigWidgetAtom

/-- Non-`@[expose]` public `CodeAtom` whose pre-derived tree is still usable by downstream modules
    because `#derive_code_word_tree` exposes `nonExposedWidgetAtom_wtree` and exports
    `nonExposedWidgetAtom_wtree_ok`. -/
def nonExposedWidgetAtom : CodeAtom :=
  { id := { unit := "wtree_reuse_fixture.o", idx := 1 }
    debugName := "non_exposed_widget"
    align := 4
    bytes := wordsToBytes (List.replicate 12 0x91000400#32 ++ [0xd65f03c0#32])
    relocs := [] }

#derive_code_word_tree nonExposedWidgetAtom

/-- Fixture exercising `#derive_code_word_tree <atom> as <base>`. -/
@[expose] def aliasWidgetAtom : CodeAtom :=
  { id := { unit := "wtree_reuse_fixture.o", idx := 2 }
    debugName := "alias_widget"
    align := 4
    bytes := wordsToBytes (List.replicate 10 0x91000400#32 ++ [0xd65f03c0#32])
    relocs := [] }

#derive_code_word_tree aliasWidgetAtom as customWidgetTree

/-- Fixtures exercising multi-atom `#derive_code_word_tree a b`. -/
@[expose] def multiAtomA : CodeAtom :=
  { id := { unit := "wtree_reuse_fixture.o", idx := 3 }
    align := 4
    bytes := wordsToBytes (List.replicate 8 0x91000400#32 ++ [0xd65f03c0#32]) }

@[expose] def multiAtomB : CodeAtom :=
  { id := { unit := "wtree_reuse_fixture.o", idx := 4 }
    align := 4
    bytes := wordsToBytes (List.replicate 8 0x91000800#32 ++ [0xd65f03c0#32]) }

#derive_code_word_tree multiAtomA multiAtomB

/-- Fixture exercising naming-convention lookup (`<atom>_wtree` / `<atom>_wtree_ok`) WITHOUT
    `#derive_code_word_tree` registration. -/
@[expose] def namingWidgetAtom : CodeAtom :=
  { id := { unit := "wtree_reuse_fixture.o", idx := 5 }
    align := 4
    bytes := wordsToBytes (List.replicate 8 0x91000400#32) }

@[expose] def namingWidgetAtom_wtree : CodeWordTree :=
  .branch 4
    (.branch 2
      (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))
      (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32))))
    (.branch 2
      (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))
      (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32))))

theorem namingWidgetAtom_wtree_ok : namingWidgetAtom_wtree.Valid namingWidgetAtom 8 = true := rfl

/-! ## Same-Module Multi-Theorem Reuse Checks -/

theorem same_mod_reuse_1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr bigWidgetAtom.id)
      (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigWidgetAtom.id + 16#64⌝ ∗
        (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x10
  exact Reaches.refl _ _ _

theorem same_mod_reuse_2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr bigWidgetAtom.id + 0x200#64)
      (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigWidgetAtom.id + 0x210#64⌝ ∗
        (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x210
  exact Reaches.refl _ _ _

theorem same_mod_reuse_3 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr bigWidgetAtom.id + 0x100#64)
      (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigWidgetAtom.id + 0x110#64⌝ ∗
        (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x110
  exact Reaches.refl _ _ _

-- Verify all three same-module theorems (elaborated on independent async branches) reuse
-- `bigWidgetAtom_wtree_ok` directly with zero synthesized auxiliary `_wtree_ok` declarations.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  for thmNm in #[``same_mod_reuse_1, ``same_mod_reuse_2, ``same_mod_reuse_3] do
    let some (.thmInfo info) := env.find? thmNm
      | throwError "expected theorem `{thmNm}` in environment"
    let consts := info.value.getUsedConstants
    unless consts.contains ``bigWidgetAtom_wtree_ok do
      throwError "theorem `{thmNm}` did not reuse `bigWidgetAtom_wtree_ok`"
    for c in consts do
      let s := c.toString
      if (s.endsWith "_wtree_ok" || (s.splitOn "._wtree_ok").length > 1) &&
          c != ``bigWidgetAtom_wtree_ok then
        throwError "theorem `{thmNm}` unexpectedly synthesized duplicate `{c}`"

end AtomSep.Testing.CodeWordTreeReuseFixtures

end
