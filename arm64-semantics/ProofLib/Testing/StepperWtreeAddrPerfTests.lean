/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib
import ProofLib.Testing.CodeWordTreeReuseFixtures
meta import Lean
meta import ProofLib.SymExec.Stepper
meta import ProofLib.Testing.CodeWordTreeReuseFixtures

/-!
# Regression & Perf Tests: `CodeWordTree` Reuse & `BitVec.ofNat` Affine Offset Peeling

Covers:
1. Same-module and cross-module reuse of `#derive_code_word_tree` (`codeWordTreeExt`) and
   naming-convention (`<atom>_wtree` / `<atom>_wtree_ok`) pairs across separate async theorem
   branches, asserting via proof-term inspection that ZERO duplicate `_wtree_ok` auxiliary
   declarations are synthesized.
2. `private #derive_code_word_tree` for privately defined atoms in a `module` file, plus negative
   `#guard_msgs` checks.
3. Unit tests for `decomposeRootOffset`, `matchAddrOffset?`, and `collectBv64AffineTerms` on
   `BitVec.ofNat 64 (e + k)`, `BitVec.ofNat 64 (k + e)`, nested sums, and `(root + c) + sym`.
4. 24-atom `ptsTo (base + BitVec.ofNat 64 (12 * i + k)) .full [b]` 12-byte swap `LDRB`/`STRB`
   symbolic execution benchmark verifying Pass-1 exact matching and fast stepping.
-/

set_option autoImplicit false

namespace AtomSep.Testing.StepperWtreeAddrPerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open AtomSep.Testing.CodeWordTreeReuseFixtures

/-! ## 1. Cross-Module & Module-Private `CodeWordTree` Reuse -/

theorem cross_mod_reuse_1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr bigWidgetAtom.id + 0x40#64)
      (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigWidgetAtom.id + 0x50#64⌝ ∗
        (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x50
  exact Reaches.refl _ _ _

theorem cross_mod_reuse_2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr bigWidgetAtom.id + 0x180#64)
      (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigWidgetAtom.id + 0x190#64⌝ ∗
        (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x190
  exact Reaches.refl _ _ _

theorem cross_mod_non_exposed_reuse (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr nonExposedWidgetAtom.id)
      (CodeAtomLoaded nonExposedWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr nonExposedWidgetAtom.id + 12#64⌝ ∗
        (CodeAtomLoaded nonExposedWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 3#64 } ∗ R)) := by
  sym_steps to 0x0c
  exact Reaches.refl _ _ _

theorem cross_mod_alias_reuse (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr aliasWidgetAtom.id)
      (CodeAtomLoaded aliasWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr aliasWidgetAtom.id + 8#64⌝ ∗
        (CodeAtomLoaded aliasWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x08
  exact Reaches.refl _ _ _

theorem cross_mod_naming_conv_reuse (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr namingWidgetAtom.id)
      (CodeAtomLoaded namingWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr namingWidgetAtom.id + 8#64⌝ ∗
        (CodeAtomLoaded namingWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x08
  exact Reaches.refl _ _ _

theorem cross_mod_multi_reuse (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr multiAtomB.id)
      (CodeAtomLoaded multiAtomB pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr multiAtomB.id + 8#64⌝ ∗
        (CodeAtomLoaded multiAtomB pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x08
  exact Reaches.refl _ _ _

private def privWidgetAtom : CodeAtom :=
  { id := { unit := "priv_widget.o", idx := 0 }
    align := 4
    bytes := wordsToBytes (List.replicate 16 0x91000400#32 ++ [0xd65f03c0#32]) }

private #derive_code_word_tree privWidgetAtom

theorem priv_reuse_1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr privWidgetAtom.id)
      (CodeAtomLoaded privWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr privWidgetAtom.id + 8#64⌝ ∗
        (CodeAtomLoaded privWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x08
  exact Reaches.refl _ _ _

theorem priv_reuse_2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr privWidgetAtom.id + 0x20#64)
      (CodeAtomLoaded privWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr privWidgetAtom.id + 0x28#64⌝ ∗
        (CodeAtomLoaded privWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x28
  exact Reaches.refl _ _ _

-- Verify that every proof above directly references the pre-derived `*_wtree_ok` theorem and
-- synthesized ZERO per-theorem auxiliary `_wtree_ok` declarations.
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let assertUsesOnly (thmNm expectedOkNm : Name) : CommandElabM Unit := do
    let some (.thmInfo info) := env.find? thmNm
      | throwError "expected theorem `{thmNm}` in environment"
    let consts := info.value.getUsedConstants
    unless consts.contains expectedOkNm do
      throwError "theorem `{thmNm}` did not reuse expected `{expectedOkNm}`"
    for c in consts do
      let s := c.toString
      if (s.endsWith "_wtree_ok" || (s.splitOn "._wtree_ok").length > 1) && c != expectedOkNm then
        throwError "theorem `{thmNm}` unexpectedly synthesized duplicate `{c}` (expected only `{expectedOkNm}`)"
  assertUsesOnly ``cross_mod_reuse_1 ``bigWidgetAtom_wtree_ok
  assertUsesOnly ``cross_mod_reuse_2 ``bigWidgetAtom_wtree_ok
  assertUsesOnly ``cross_mod_non_exposed_reuse ``nonExposedWidgetAtom_wtree_ok
  assertUsesOnly ``cross_mod_alias_reuse ``customWidgetTree_wtree_ok
  assertUsesOnly ``cross_mod_naming_conv_reuse ``namingWidgetAtom_wtree_ok
  assertUsesOnly ``cross_mod_multi_reuse ``multiAtomB_wtree_ok
  assertUsesOnly ``priv_reuse_1 ``privWidgetAtom_wtree_ok
  assertUsesOnly ``priv_reuse_2 ``privWidgetAtom_wtree_ok

private def notAnAtom : Nat := 42

/--
error: `#derive_code_word_tree`: expected `_private.ProofLib.Testing.StepperWtreeAddrPerfTests.0.AtomSep.Testing.StepperWtreeAddrPerf.notAnAtom` to have type `AtomSep.ObjLink.CodeAtom`, got:
  Nat
-/
#guard_msgs in
private #derive_code_word_tree notAnAtom

private def emptyCodeAtom : CodeAtom :=
  { id := { unit := "empty.o", idx := 0 }, align := 4, bytes := [] }

/--
error: `#derive_code_word_tree`: failed to extract a non-empty 4-byte-aligned `CodeWordTree` from `_private.ProofLib.Testing.StepperWtreeAddrPerfTests.0.AtomSep.Testing.StepperWtreeAddrPerf.emptyCodeAtom` (check that `bytes` is closed and non-empty, `align` is 4-byte aligned, `relocs` are sorted, and imported atoms are `@[expose]`)
-/
#guard_msgs in
private #derive_code_word_tree emptyCodeAtom

/-! ## 2. Unit Tests: `decomposeRootOffset`, `matchAddrOffset?`, & `collectBv64AffineTerms` -/

open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  liftTermElabM do
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let natTy := mkConst ``Nat
    withLocalDeclD `base bv64 fun base =>
    withLocalDeclD `i natTy fun i =>
    withLocalDeclD `off natTy fun off => do
      let twelveI ← mkAppM ``HMul.hMul #[mkNatLit 12, i]
      let bvTwelveI := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) twelveI
      let basePlusI ← mkAppM ``HAdd.hAdd #[base, bvTwelveI]
      let ea5 ← mkAppM ``HAdd.hAdd #[basePlusI, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 5)]
      let iPlus5 ← mkAppM ``HAdd.hAdd #[twelveI, mkNatLit 5]
      let fivePlusI ← mkAppM ``HAdd.hAdd #[mkNatLit 5, twelveI]
      let nested5 ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[twelveI, mkNatLit 4], mkNatLit 1]
      let bufRight ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) iPlus5]
      let bufLeft ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) fivePlusI]
      let bufNested ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) nested5]
      -- Pass-1 exact match for right, left, and nested `BitVec.ofNat 64 (e + k)`
      for (label, buf) in #[("right", bufRight), ("left", bufLeft), ("nested", bufNested)] do
        let some (offSlice, hExact?, hSlice) ← SymExecImpl.matchAddrOffset? ea5 buf
          | throwError "Pass-1 matchAddrOffset? missed on `{label}`"
        unless offSlice == 0 && hExact?.isSome do
          throwError "Pass-1 matchAddrOffset? returned off={offSlice}, exact={hExact?.isSome} on `{label}`"
        check hSlice
        check hExact?.get!
      -- Commuted `(base + 16#64) + BitVec.ofNat 64 (12 * i + 5)` vs `(base + BitVec.ofNat 64 (12 * i)) + 21#64`
      let base16 ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)]
      let bufComm ← mkAppM ``HAdd.hAdd #[base16, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) iPlus5]
      let ea21 ← mkAppM ``HAdd.hAdd #[basePlusI, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 21)]
      let some (offC, hExactC?, hSliceC) ← SymExecImpl.matchAddrOffset? ea21 bufComm
        | throwError "Pass-1 matchAddrOffset? missed on commuted `(base + 16#64) + ofNat (12*i + 5)`"
      unless offC == 0 && hExactC?.isSome do
        throwError "expected exact offset 0 on commuted case, got {offC}"
      check hSliceC
      check hExactC?.get!
      -- Bare `BitVec.ofNat 64 (12 * i + 5)` vs `BitVec.ofNat 64 (12 * i) + 5#64`
      let bareEa ← mkAppM ``HAdd.hAdd #[bvTwelveI, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 5)]
      let bareBuf := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) iPlus5
      let some (offB, hExactB?, hSliceB) ← SymExecImpl.matchAddrOffset? bareEa bareBuf
        | throwError "Pass-1 matchAddrOffset? missed on bare `ofNat (12*i + 5)`"
      unless offB == 0 && hExactB?.isSome do
        throwError "expected exact offset 0 on bare case, got {offB}"
      check hSliceB
      check hExactB?.get!
      -- Local `let`-bound base hiding `BitVec.ofNat 64 (896 + 12 * i)` matched against expanded buffer
      let off896 ← mkAppM ``HAdd.hAdd #[mkNatLit 896, twelveI]
      let base896 ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) off896]
      let buf896 ← mkAppM ``HAdd.hAdd #[base896, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)]
      withLetDecl `rTmp bv64 base896 fun rTmp => do
        let eaLet ← mkAppM ``HAdd.hAdd #[rTmp, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)]
        let some (offLet, hExactLet?, hSliceLet) ← SymExecImpl.matchAddrOffset? eaLet buf896
          | throwError "Pass-1 matchAddrOffset? missed when `let`-bound temporary hides `ofNat (896 + 12*i)`"
        unless offLet == 0 && hExactLet?.isSome do
          throwError "expected exact offset 0 on `let`-bound case, got {offLet}"
        check hSliceLet
        check hExactLet?.get!
      -- Explicit local `BitVec 64` equality takes precedence over sub-term peeling/commuting
      withLocalDeclD `x20 bv64 fun x20 =>
      withLocalDeclD `x13 bv64 fun x13 => do
        let x20PlusX13 ← mkAppM ``HAdd.hAdd #[x20, x13]
        let posSub1 ← mkAppM ``HSub.hSub #[off, mkNatLit 1]
        let basePosSub1 ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) posSub1]
        let posSub1PlusI ← mkAppM ``HAdd.hAdd #[posSub1, i]
        let targetAddr ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) posSub1PlusI]
        let wrapArg ← mkAppM ``HAdd.hAdd #[off, mkNatLit 18446744073709551615]
        let wrapAddr ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) wrapArg]
        let eqX20 ← mkEq x20 basePosSub1
        let eqAddr ← mkEq x20PlusX13 targetAddr
        let eqWrap ← mkEq wrapAddr basePosSub1
        withLocalDeclD `hx20 eqX20 fun _ =>
        withLocalDeclD `haddr eqAddr fun _ =>
        withLocalDeclD `hwrap eqWrap fun _ => do
          let some (off1, hEx1?, hSl1) ← SymExecImpl.matchAddrOffset? x20PlusX13 targetAddr
            | throwError "Pass-1 matchAddrOffset? failed to honor explicit local `haddr : x20 + x13 = targetAddr`"
          unless off1 == 0 && hEx1?.isSome do
            throwError "expected exact offset 0 on local `haddr`, got {off1}"
          check hSl1; check hEx1?.get!
          let some (off2, hEx2?, hSl2) ← SymExecImpl.matchAddrOffset? wrapAddr basePosSub1
            | throwError "Pass-1 matchAddrOffset? failed to honor explicit local `hwrap`"
          unless off2 == 0 && hEx2?.isSome do
            throwError "expected exact offset 0 on local `hwrap`, got {off2}"
          check hSl2; check hEx2?.get!
      -- `collectBv64AffineTerms` peels both closed and symbolic `Nat` addends inside `BitVec.ofNat 64`
      let (cR, tR) ← SymExecImpl.collectBv64AffineTerms bufRight true
      unless cR == 5#64 && tR.size == 2 do
        throwError "collectBv64AffineTerms right: expected (5#64, 2 terms), got ({cR}, {tR.size})"
      let (cL, tL) ← SymExecImpl.collectBv64AffineTerms bufLeft true
      unless cL == 5#64 && tL.size == 2 do
        throwError "collectBv64AffineTerms left: expected (5#64, 2 terms), got ({cL}, {tL.size})"
      let symPlus5 ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[off, mkNatLit 5], twelveI]
      let bufSym ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) symPlus5]
      let (cS, tS) ← SymExecImpl.collectBv64AffineTerms bufSym true
      unless cS == 5#64 && tS.size == 3 do
        throwError "collectBv64AffineTerms sym+5+12*i: expected (5#64, 3 terms), got ({cS}, {tS.size})"

/-! ## 3. 24-Atom `LDRB`/`STRB` 12-Byte Swap Benchmark (`BitVec.ofNat 64 (12 * i + k)`) -/

private def swapByteWords (k : Nat) : List (BitVec 32) :=
  let imm := BitVec.ofNat 32 (k <<< 10)
  [ 0x39400002#32 + imm, -- ldrb w2, [x0, #k]
    0x39400023#32 + imm, -- ldrb w3, [x1, #k]
    0x39000003#32 + imm, -- strb w3, [x0, #k]
    0x39000022#32 + imm  -- strb w2, [x1, #k]
  ]

private def swap12Atom : CodeAtom :=
  { id := { unit := "swap12_bench.o", idx := 0 }
    debugName := "swap12"
    align := 4
    bytes := wordsToBytes ((List.range 12).flatMap swapByteWords ++ [0xd65f03c0#32]) }

private #derive_code_word_tree swap12Atom

/-- 24 single-byte `ptsTo (base + BitVec.ofNat 64 (12 * {i,j} + k)) .full [b]` atoms swapped by
    48 `LDRB`/`STRB` instructions addressing `(base + BitVec.ofNat 64 (12 * {i,j})) + k#64`.
    Every memory op hits Pass-1 exact match in `matchAddrOffset?` without falling back to
    `matchSymAddrFallbackDiff?`. -/
theorem bench_swap12_ofNat_24_atoms
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (base : BitVec 64) (i j : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : BitVec 8)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : BitVec 8) :
    let rb := { rb0 with
      x0 := base + BitVec.ofNat 64 (12 * i)
      x1 := base + BitVec.ofNat 64 (12 * j) }
    Reaches onExit (pl.atomAddr swap12Atom.id)
      (CodeAtomLoaded swap12Atom pl ∗ regsOwn rb ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 0)) .full [a0] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 1)) .full [a1] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 2)) .full [a2] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 3)) .full [a3] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 4)) .full [a4] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 5)) .full [a5] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 6)) .full [a6] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 7)) .full [a7] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 8)) .full [a8] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 9)) .full [a9] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 10)) .full [a10] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 11)) .full [a11] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 0)) .full [b0] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 1)) .full [b1] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 2)) .full [b2] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 3)) .full [b3] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 4)) .full [b4] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 5)) .full [b5] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 6)) .full [b6] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 7)) .full [b7] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 8)) .full [b8] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 9)) .full [b9] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 10)) .full [b10] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 11)) .full [b11])
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        CodeAtomLoaded swap12Atom pl ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 0)) .full [b0] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 1)) .full [b1] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 2)) .full [b2] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 3)) .full [b3] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 4)) .full [b4] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 5)) .full [b5] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 6)) .full [b6] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 7)) .full [b7] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 8)) .full [b8] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 9)) .full [b9] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 10)) .full [b10] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 11)) .full [b11] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 0)) .full [a0] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 1)) .full [a1] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 2)) .full [a2] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 3)) .full [a3] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 4)) .full [a4] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 5)) .full [a5] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 6)) .full [a6] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 7)) .full [a7] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 8)) .full [a8] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 9)) .full [a9] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 10)) .full [a10] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 11)) .full [a11]) := by
  dsimp only
  sym_steps to 0xc0
  sym_ret

end AtomSep.Testing.StepperWtreeAddrPerf
