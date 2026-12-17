/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4
public import ProofLib.Core.Testing.V4.CiscFixture

/-!
# ProofLib V4 `L2` Canonical Raising Regression Suite (`ProofLib.Core.Testing.V4.L2Tests`)

- **Layer / Role**: ISA-agnostic regression suite (`prooflib-core`, `Role::Testing`, zero
  `Arm64` and zero target-ISA imports).
- **Coverage**:
  1. Exploded-flag compare/branch/overflow fusion (`cmp`, `ovf`, `adc`, `sbb`, signed `N ^ V`,
     `condBr`) in both `LeakModel.erased` and `LeakModel.traced` (verifying `condBr` leakage
     preservation in `.traced` mode).
  2. Cast & partial-register `insertBits` folds, including automatic composed raising of
     `CiscFixture.shape2_movAlBl_lo` to `CiscFixture.shape2_movAlBl_hi` in both `.erased` and
     `.traced` modes.
  3. Algebraic & boolean simplifications plus constant folding (verifying `div` folding fires in
     `.erased` and is strictly blocked in `.traced`).
  4. `.rodata` exact and sub-slice constant inlining under persistent `□ (rodataCtx A ro)` in
     `.erased` mode, and strict preservation of `Op.load` / `LeakEvent.memRead` in `.traced` mode.
  5. CT-safe `StoreCoalesce` (`w8→w16`, `w16→w32`, `w32→w64`, `w64→w128`, symbolic pairs,
     multi-level `4×w8 → w32`, dead same-address overwrite) in `.erased` mode, and strict
     identity preservation in `.traced` mode even when `storeCoalesceEnabled := true`.
  6. CT-safe DCE across `.pure`, `.undef`, `.bin .udiv`, `.isaRaw` (`.ditSafe`, `.leakInputs`,
     `.varTime`), `.load`, `.store`, `.assert`, `.call`, and `.syscall` in both `.erased` and
     `.traced` modes.
  7. End-to-end composed `raise` / `checkRaise` certificates and polymorphic + concrete
     `FnRefines` soundness proofs.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.V4.L2Tests

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.V4.L2
open ProofLib.Core.Testing.V4.CiscFixture

/-! ## 1. Exploded-Flag Compare / Overflow / Carry-Borrow / `condBr` Fusion -/

/-- Exploded `SUBS`/`CMP` signed less-than (`N ^ V`) and negated branch (`condBr (boolNot ...)`).
    Initial env: `[0: b, 1: a]`. -/
@[expose] def fnExplodedSltBranch : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.bin .sub .w64) [1, 0],     -- 0: d = a - b
            .pure (.const .w64 0#64) [],       -- 0: zero, 1: d, 2: b, 3: a
            .pure (.cmp .slt .w64) [1, 0],     -- 0: N = (d <s 0), 1: zero, 2: d, 3: b, 4: a
            .pure (.ovf .subS .w64) [4, 3],    -- 0: V = ovf(subS, a, b), 1: N, ...
            .pure (.boolXor) [1, 0],           -- 0: slt = N ^ V
            .pure (.boolNot) [0] ]             -- 0: sge = !(N ^ V)
        term := .condBr 0 1 [7] 2 [6] }        -- then: a (idx 7), else: b (idx 6)
    , { params := [.int .w64]
        ops := []
        term := .ret [0] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

/-- Expected `fnExplodedSltBranch` after `explodedFlagsPass` + `dcePass` (both `.erased` and
    `.traced` fuse `!(N ^ V)` all the way to a single `cmp .sge .w64 [1, 0]`, dropping `sub`,
    `const 0`, `cmp .slt`, `ovf .subS`, `boolXor`, and `boolNot`!). -/
@[expose] def fnExplodedSltBranchExpected : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.cmp .sge .w64) [1, 0]]
        term := .condBr 0 1 [2] 2 [1] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

theorem exploded_slt_branch_erased_eq :
    raise .erased fnExplodedSltBranch L2Hints.default = some fnExplodedSltBranchExpected := by
  rfl

theorem exploded_slt_branch_traced_eq :
    raise .traced fnExplodedSltBranch L2Hints.default = some fnExplodedSltBranchExpected := by
  rfl

theorem exploded_slt_branch_wf_preserved :
    ciscFnWf fnExplodedSltBranch = true ∧ ciscFnWf fnExplodedSltBranchExpected = true := by
  decide

theorem exploded_slt_branch_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) :
    FnRefines A lm ctx hPers fnExplodedSltBranchExpected fnExplodedSltBranch := by
  cases lm
  · exact raise_sound_pure A .erased ctx hPers _ _ L2Hints.default rfl rfl
      exploded_slt_branch_erased_eq
  · exact raise_sound_pure A .traced ctx hPers _ _ L2Hints.default rfl rfl
      exploded_slt_branch_traced_eq

/-- Exploded `condBr (boolNot param)` tests the exact `.erased` vs `.traced` leakage boundary:
    - In `.erased`, `condBr (boolNot c) 1 2` flips to `condBr c 2 1` and DCE drops `boolNot`.
    - In `.traced`, flipping would invert `LeakEvent.branch 0 taken`, so `boolNot` and `condBr`
      polarity are strictly preserved! -/
@[expose] def fnCondBrNegParam : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.bool, .int .w64, .int .w64]
        ops := [.pure .boolNot [2]]            -- 0: !c, 1: y, 2: x, 3: c
        term := .condBr 0 1 [2] 2 [1] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

@[expose] def fnCondBrNegParamErased : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.bool, .int .w64, .int .w64]
        ops := []
        term := .condBr 2 2 [0] 1 [1] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

theorem condBr_neg_param_erased_flips :
    raise .erased fnCondBrNegParam L2Hints.default = some fnCondBrNegParamErased := by
  rfl

theorem condBr_neg_param_traced_preserves_branch_leak :
    raise .traced fnCondBrNegParam L2Hints.default = some fnCondBrNegParam := by
  rfl

/-- Constant-`false` carry/borrow fusion (`adc`/`sbb`/`sbbBorrow`/`adcCarry`) + unsigned `ULE`
    reconstruction (`ovf .subU || cmp .eq (sub a b) 0 → cmp .ule a b`). -/
@[expose] def fnAdcSbbFlags : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.constBool false) [],       -- 0: false, 1: b, 2: a
            .pure (.adc .w64) [2, 1, 0],       -- 0: a+b, 1: false, 2: b, 3: a
            .pure (.sbbBorrow .w64) [3, 2, 1], -- 0: a <u b, 1: a+b, 2: false, 3: b, 4: a
            .pure (.bin .sub .w64) [4, 3],     -- 0: a-b, 1: ult, 2: a+b, 3: false, 4: b, 5: a
            .pure (.const .w64 0#64) [],       -- 0: 0, 1: a-b, 2: ult, 3: a+b, 4: false, 5: b, 6: a
            .pure (.cmp .eq .w64) [1, 0],      -- 0: a==b, 1: 0, 2: a-b, 3: ult, 4: a+b, 5: false, 6: b, 7: a
            .pure .boolOr [3, 0],              -- 0: a <=u b, ..., 5: a+b, ..., 7: b, 8: a
            .pure (.select (.int .w64)) [0, 5, 8] ] -- 0: if a<=u b then a+b else a
        term := .ret [0] } ]

@[expose] def fnAdcSbbFlagsExpected : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.bin .add .w64) [1, 0],         -- 0: a+b, 1: b, 2: a
            .pure (.cmp .ule .w64) [2, 1],         -- 0: a<=u b, 1: a+b, 2: b, 3: a
            .pure (.select (.int .w64)) [0, 1, 3] ]
        term := .ret [0] } ]

theorem adc_sbb_flags_erased_eq :
    raise .erased fnAdcSbbFlags L2Hints.default = some fnAdcSbbFlagsExpected := by
  rfl

theorem adc_sbb_flags_traced_eq :
    raise .traced fnAdcSbbFlags L2Hints.default = some fnAdcSbbFlagsExpected := by
  rfl

theorem adc_sbb_flags_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) :
    FnRefines A lm ctx hPers fnAdcSbbFlagsExpected fnAdcSbbFlags := by
  cases lm
  · exact raise_sound_pure A .erased ctx hPers _ _ L2Hints.default rfl rfl adc_sbb_flags_erased_eq
  · exact raise_sound_pure A .traced ctx hPers _ _ L2Hints.default rfl rfl adc_sbb_flags_traced_eq

/-! ## 2. Cast & Partial-Register `insertBits` Folds (incl. `CiscFixture.shape2_movAlBl`) -/

/-- `raise` automatically lowers `CiscFixture.shape2_movAlBl_lo` to `CiscFixture.shape2_movAlBl_hi`
    in BOTH `.erased` and `.traced` modes! -/
theorem shape2_auto_raise_erased :
    raise .erased shape2_movAlBl_lo L2Hints.default = some shape2_movAlBl_hi := by
  rfl

theorem shape2_auto_raise_traced :
    raise .traced shape2_movAlBl_lo L2Hints.default = some shape2_movAlBl_hi := by
  rfl

theorem shape2_auto_checkRaise_traced :
    checkRaise .traced shape2_movAlBl_lo L2Hints.default shape2_movAlBl_hi = true := by
  decide

theorem shape2_auto_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) :
    FnRefines A lm ctx hPers shape2_movAlBl_hi shape2_movAlBl_lo := by
  cases lm
  · exact raise_sound_pure A .erased ctx hPers _ _ L2Hints.default rfl rfl shape2_auto_raise_erased
  · exact raise_sound_pure A .traced ctx hPers _ _ L2Hints.default rfl rfl shape2_auto_raise_traced

/-- Chained casts (`zext .w8 .w32` → `zext .w32 .w64`), redundant low-byte `& 0xff` mask, and
    overwritten `insertBits` all collapse cleanly in both `.erased` and `.traced` modes. -/
@[expose] def fnCastChainAndMask : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.trunc .w64 .w8) [0],          -- 0: b8
            .pure (.zext .w8 .w32) [0],           -- 0: z32
            .pure (.zext .w32 .w64) [0],          -- 0: z64 (= zext .w8 .w64 b8)
            .pure (.const .w64 0xff#64) [],       -- 0: mask, 1: z64
            .pure (.bin .and .w64) [1, 0],        -- 0: masked (= z64)
            .pure (.insertBits .w64 0 8) [6, 5],  -- 0: dead overwrite of low8
            .pure (.insertBits .w64 0 8) [0, 1],  -- 0: overwrite low8 with masked
            .pure (.trunc .w64 .w8) [0],          -- 0: back to b8
            .pure (.zext .w8 .w64) [0] ]          -- 0: zext .w8 .w64 b8
        term := .ret [0] } ]

@[expose] def fnCastChainAndMaskExpected : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.trunc .w64 .w8) [0],
            .pure (.zext .w8 .w64) [0] ]
        term := .ret [0] } ]

theorem cast_chain_mask_erased_eq :
    raise .erased fnCastChainAndMask L2Hints.default = some fnCastChainAndMaskExpected := by
  rfl

theorem cast_chain_mask_traced_eq :
    raise .traced fnCastChainAndMask L2Hints.default = some fnCastChainAndMaskExpected := by
  rfl

/-! ## 3. Algebraic Simplification & Constant-Folding Leakage Boundary (`div`) -/

/-- Pure algebraic identities (`x + 0`, `select c y y`, `x ^ x`, `neg (neg z)`) simplify in BOTH
    `.erased` and `.traced`, while constant `udiv` folds ONLY in `.erased` (preserving
    `LeakEvent.divOp` in `.traced`). -/
@[expose] def fnAlgebraicWithDiv : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.const .w64 100#64) [],       -- 0: 100, 1: y, 2: x
            .pure (.const .w64 7#64) [],         -- 0: 7, 1: 100, 2: y, 3: x
            .pure (.bin .udiv .w64) [1, 0],      -- 0: 100 /u 7 (= 14)
            .pure (.const .w64 0#64) [],         -- 0: 0, 1: q
            .pure (.bin .add .w64) [1, 0],       -- 0: q + 0 (= q)
            .pure (.constBool true) [],          -- 0: true, 1: q+0
            .pure (.select (.int .w64)) [0, 1, 1] ] -- 0: select true (q+0) (q+0) (= q)
        term := .ret [0] } ]

@[expose] def fnAlgebraicWithDivErased : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.const .w64 14#64) []]
        term := .ret [0] } ]

@[expose] def fnAlgebraicWithDivTraced : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.const .w64 100#64) [],
            .pure (.const .w64 7#64) [],
            .pure (.bin .udiv .w64) [1, 0] ]
        term := .ret [0] } ]

theorem algebraic_div_erased_folds :
    raise .erased fnAlgebraicWithDiv L2Hints.default = some fnAlgebraicWithDivErased := by
  rfl

theorem algebraic_div_traced_preserves_div_leak :
    raise .traced fnAlgebraicWithDiv L2Hints.default = some fnAlgebraicWithDivTraced := by
  rfl

theorem algebraic_div_traced_refines {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) :
    FnRefines A .traced ctx hPers fnAlgebraicWithDivTraced fnAlgebraicWithDiv :=
  raise_sound_pure A .traced ctx hPers _ _ L2Hints.default rfl rfl
    algebraic_div_traced_preserves_div_leak

/-! ## 4. `.rodata` Constant Inlining Under Persistent `□ (rodataCtx A ro)` -/

/-- Sample 8-byte `.rodata` table at `(sym := 10, addend := 0)` holding LE bytes
    `[0x11, 0x22, 0x33, 0x44, 0xaa, 0xbb, 0xcc, 0xdd]`. -/
@[expose] def sampleRodata : RodataTable :=
  [{ sym := 10, addend := 0, bytes := [0x11#8, 0x22#8, 0x33#8, 0x44#8, 0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8] }]

/-- Loads a `w32` at `(sym 10, +0)` and a sub-slice `w32` at `(sym 10, +4)` via `add`, then XORs
    them and adds parameter `x`. -/
@[expose] def fnRodataSubslice : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.symAddr 10 0) [],            -- 0: &tbl[0], 1: x
            .load .w32 0,                        -- 0: 0x44332211, 1: &tbl[0], 2: x
            .pure (.const .w64 4#64) [],         -- 0: 4, 1: v0, 2: &tbl[0], 3: x
            .pure (.bin .add .w64) [2, 0],       -- 0: &tbl[4], 1: 4, 2: v0, 3: &tbl[0], 4: x
            .load .w32 0,                        -- 0: 0xddccbbaa, 1: &tbl[4], 2: 4, 3: v0, 4: &tbl[0], 5: x
            .pure (.bin .xor .w32) [3, 0],       -- 0: 0x44332211 ^ 0xddccbbaa = 0x99ff99bb
            .pure (.zext .w32 .w64) [0],         -- 0: zext64 0x99ff99bb
            .pure (.bin .add .w64) [7, 0] ]      -- 0: x + 0x99ff99bb
        term := .ret [0] } ]

/-- In `.erased` mode, both `.rodata` loads inline, XOR + zext constant-fold to `0x99ff99bb#64`,
    and DCE removes all address computation! -/
@[expose] def fnRodataSubsliceErased : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.const .w64 0x99ff99bb#64) [],
            .pure (.bin .add .w64) [1, 0] ]
        term := .ret [0] } ]

@[expose] def rodataHints : L2Hints :=
  { L2Hints.default with rodata := sampleRodata }

theorem rodata_subslice_erased_inlines :
    raise .erased fnRodataSubslice rodataHints = some fnRodataSubsliceErased := by
  rfl

/-- In `.traced` mode, `.rodata` loads are NOT erased (preserving both `LeakEvent.memRead` events). -/
theorem rodata_subslice_traced_keeps_loads :
    raise .traced fnRodataSubslice rodataHints = some fnRodataSubslice := by
  rfl

/-- End-to-end `FnRefines` under persistent `□ (rodataCtx A sampleRodata)` for any `V4Arch`. -/
theorem rodata_subslice_erased_refines {Prop_ : Type} (A : V4Arch Prop_) :
    FnRefines A .erased (rodataCtx A sampleRodata) (rodataCtx_persistent A sampleRodata)
      fnRodataSubsliceErased fnRodataSubslice :=
  raise_sound_rodata A .erased fnRodataSubslice fnRodataSubsliceErased rodataHints
    (rawTableConsistent_empty A) rodata_subslice_erased_inlines

/-! ## 5. CT-Safe `StoreCoalesce` (Constant, Symbolic, Multi-Level, Dead Overwrite, & `.traced`) -/

/-- Two adjacent `w64` constant stores to `alloca 0` (`+0` and `+8`) coalesce into one `w128` store
    in `.erased` mode, and stay two `w64` stores in `.traced` mode. -/
@[expose] def fnStoreCoalesce64To128 : V4Fn where
  cc := 0
  entry := 0
  allocas := [{ size := 16, align := 16 }]
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.allocaAddr 0 0) [],                -- 0: p0
            .pure (.allocaAddr 0 8) [],                -- 0: p8, 1: p0
            .pure (.const .w64 0x0123456789abcdef#64) [], -- 0: lo, 1: p8, 2: p0
            .pure (.const .w64 0xfedcba9876543210#64) [], -- 0: hi, 1: lo, 2: p8, 3: p0
            .store .w64 3 1,
            .store .w64 2 0 ]
        term := .ret [4] } ]

@[expose] def fnStoreCoalesce64To128Erased : V4Fn where
  cc := 0
  entry := 0
  allocas := [{ size := 16, align := 16 }]
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.allocaAddr 0 0) [],
            .pure (.const128 ((0xfedcba9876543210#64) ++ (0x0123456789abcdef#64))) [],
            .store .w128 1 0 ]
        term := .ret [2] } ]

theorem store_coalesce_64to128_erased :
    raise .erased fnStoreCoalesce64To128 L2Hints.default = some fnStoreCoalesce64To128Erased := by
  rfl

/-- Even with `L2Hints.default` (`storeCoalesceEnabled := true`), `.traced` mode strictly disables
    `StoreCoalesce` so both `LeakEvent.memWrite _ .w64` observations remain intact! -/
theorem store_coalesce_64to128_traced_disabled :
    raise .traced fnStoreCoalesce64To128 L2Hints.default = some fnStoreCoalesce64To128 := by
  rfl

theorem store_coalesce_64to128_erased_refines {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) :
    FnRefines A .erased ctx hPers fnStoreCoalesce64To128Erased fnStoreCoalesce64To128 :=
  raise_sound_pure A .erased ctx hPers _ _ L2Hints.default rfl rfl store_coalesce_64to128_erased

/-- Four adjacent `w8` constant stores (`+0, +1, +2, +3`) coalesce multi-level (`4×w8 → 2×w16 → 1×w32`)
    in `.erased` mode, and stay 4× `w8` stores in `.traced` mode! -/
@[expose] def fnStoreCoalesce4x8To32 : V4Fn where
  cc := 0
  entry := 0
  allocas := [{ size := 8, align := 8 }]
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.allocaAddr 0 0) [],  -- 0: p0
            .pure (.const .w8 0x11#8) [],
            .store .w8 1 0,
            .pure (.allocaAddr 0 1) [],
            .pure (.const .w8 0x22#8) [],
            .store .w8 1 0,
            .pure (.allocaAddr 0 2) [],
            .pure (.const .w8 0x33#8) [],
            .store .w8 1 0,
            .pure (.allocaAddr 0 3) [],
            .pure (.const .w8 0x44#8) [],
            .store .w8 1 0 ]
        term := .ret [8] } ]

@[expose] def fnStoreCoalesce4x8To32Erased : V4Fn where
  cc := 0
  entry := 0
  allocas := [{ size := 8, align := 8 }]
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.allocaAddr 0 0) [],
            .pure (.const .w32 0x44332211#32) [],
            .store .w32 1 0 ]
        term := .ret [2] } ]

theorem store_coalesce_4x8to32_erased :
    raise .erased fnStoreCoalesce4x8To32 L2Hints.default = some fnStoreCoalesce4x8To32Erased := by
  rfl

theorem store_coalesce_4x8to32_traced_disabled :
    raise .traced fnStoreCoalesce4x8To32 L2Hints.default = some fnStoreCoalesce4x8To32 := by
  rfl

/-- Two adjacent symbolic `w32` stores (`base` and `base + 4`) coalesce into one `w64` store via
    `zext` + `insertBits` in `.erased`, while staying two `w32` stores in `.traced`. -/
@[expose] def fnStoreCoalesceSymbolic32To64 : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w32, .int .w32]
        -- initial env: [0: hi32, 1: lo32, 2: base]
        ops :=
          [ .pure (.const .w64 4#64) [],       -- 0: 4, 1: hi32, 2: lo32, 3: base
            .pure (.bin .add .w64) [3, 0],     -- 0: base+4, 1: 4, 2: hi32, 3: lo32, 4: base
            .store .w32 4 3,
            .store .w32 0 2 ]
        term := .ret [4] } ]

theorem store_coalesce_symbolic_erased_reduces_stores :
    let out := raiseFn .erased fnStoreCoalesceSymbolic32To64 L2Hints.default
    (out.blocks.head!.ops.filter fun | .store .w64 _ _ => true | _ => false).length = 1 ∧
    (out.blocks.head!.ops.filter fun | .store .w32 _ _ => true | _ => false).length = 0 := by
  decide

theorem store_coalesce_symbolic_traced_keeps_two_w32_stores :
    raise .traced fnStoreCoalesceSymbolic32To64 L2Hints.default = some fnStoreCoalesceSymbolic32To64 := by
  rfl

/-- Back-to-back dead same-address store overwrite drops the first store in `.erased`, and preserves
    both `LeakEvent.memWrite` observations in `.traced`. -/
@[expose] def fnDeadStoreOverwrite : V4Fn where
  cc := 0
  entry := 0
  allocas := [{ size := 8, align := 8 }]
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.allocaAddr 0 0) [],
            .pure (.const .w64 1#64) [],
            .pure (.const .w64 2#64) [],
            .store .w64 2 1,
            .store .w64 2 0 ]
        term := .ret [3] } ]

@[expose] def fnDeadStoreOverwriteErased : V4Fn where
  cc := 0
  entry := 0
  allocas := [{ size := 8, align := 8 }]
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.allocaAddr 0 0) [],
            .pure (.const .w64 2#64) [],
            .store .w64 1 0 ]
        term := .ret [2] } ]

theorem dead_store_overwrite_erased :
    raise .erased fnDeadStoreOverwrite L2Hints.default = some fnDeadStoreOverwriteErased := by
  rfl

theorem dead_store_overwrite_traced_keeps_both :
    raise .traced fnDeadStoreOverwrite L2Hints.default = some fnDeadStoreOverwrite := by
  rfl

/-! ## 6. CT-Safe DCE Across Leaking & Non-Leaking Ops (`.erased` vs `.traced`) -/

/-- Raw island table matching `CiscFixture.ciscIslandSpec.table`:
    - `0` (`rawAesRound`): `.pureDet`, `.ditSafe`, `[.v128]`
    - `1` (`rawDiv128Step`): `.pureDet`, `.leakInputs`, `[.int .w64, .int .w64]`
    - `2` (`rawFpAdd`): `.pureDet`, `.varTime`, `[.v128]` -/
@[expose] def ciscRawEntries : List RawTableEntry :=
  [ { id := rawAesRound,   eff := .pureDet, timing := .ditSafe,    retTys := [.v128] },
    { id := rawDiv128Step, eff := .pureDet, timing := .leakInputs, retTys := [.int .w64, .int .w64] },
    { id := rawFpAdd,      eff := .pureDet, timing := .varTime,    retTys := [.v128] } ]

theorem ciscRawEntries_consistent {Prop_ : Type} (L : IpmLogic Prop_) :
    RawTableConsistent (ciscArch L) (rawTableLookup ciscRawEntries) := by
  intro id entry h
  unfold rawTableLookup ciscRawEntries at h
  simp only [List.find?_cons, rawAesRound, rawDiv128Step, rawFpAdd] at h
  cases h0 : (0 == id)
  · simp only [h0] at h
    cases h1 : (1 == id)
    · simp only [h1] at h
      cases h2 : (2 == id)
      · simp [h2] at h
      · simp only [h2, Option.some.injEq] at h
        have hid : id = 2 := by simpa using (beq_iff_eq.mp h2).symm
        subst hid; subst h; rfl
    · simp only [h1, Option.some.injEq] at h
      have hid : id = 1 := by simpa using (beq_iff_eq.mp h1).symm
      subst hid; subst h; rfl
  · simp only [h0, Option.some.injEq] at h
    have hid : id = 0 := by simpa using (beq_iff_eq.mp h0).symm
    subst hid; subst h; rfl

/-- Exercises DCE on dead:
    1. non-div pure op (`add`) → dropped in BOTH `.erased` and `.traced`
    2. `undef .bool` → dropped in BOTH `.erased` and `.traced`
    3. `.ditSafe` `isaRaw` (`rawAesRound`) → dropped in BOTH `.erased` and `.traced`
    4. `bin .udiv` → dropped in `.erased`, KEPT in `.traced`
    5. `.leakInputs` `isaRaw` (`rawDiv128Step`) → dropped in `.erased`, KEPT in `.traced`
    6. `.varTime` `isaRaw` (`rawFpAdd`) → dropped in `.erased`, KEPT in `.traced`
    7. `load` and `assert` → KEPT in BOTH `.erased` and `.traced`! -/
@[expose] def fnDceLeakMatrix : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial env: [0: y, 1: x]
        ops :=
          [ .pure (.bin .add .w64) [1, 0],       -- dead non-div pure
            .undef .bool,                        -- dead undef
            .isaRaw rawAesRound [2],             -- dead ditSafe island (1 ret)
            .pure (.bin .udiv .w64) [4, 3],      -- dead div (leaks in .traced!)
            .isaRaw rawDiv128Step [5, 4],        -- dead leakInputs island (2 rets, leaks in .traced!)
            .isaRaw rawFpAdd [6],                -- dead varTime island (1 ret, leaks in .traced!)
            .load .w64 8,                        -- dead load (MUST stay in both modes!)
            .pure (.constBool true) [],          -- used by assert
            .assert 0 ]                          -- assert (MUST stay in both modes!)
        term := .ret [10] } ]                    -- returns x (idx 10 after 1+1+1+1+2+1+1+1=9 pushes)

@[expose] def dceRawHints : L2Hints :=
  { passes := [.deadCodeElim], rawTable := ciscRawEntries }

/-- In `.erased` mode, DCE drops `add`, `undef`, `rawAesRound`, `udiv`, `rawDiv128Step`, and
    `rawFpAdd`, while strictly keeping `load` and `assert`! -/
@[expose] def fnDceLeakMatrixErased : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .load .w64 1,
            .pure (.constBool true) [],
            .assert 0 ]
        term := .ret [3] } ]

/-- In `.traced` mode, DCE drops ONLY `add`, `undef`, and `.ditSafe` `rawAesRound`, while strictly
    preserving `udiv`, `.leakInputs` `rawDiv128Step`, `.varTime` `rawFpAdd`, `load`, and `assert`! -/
@[expose] def fnDceLeakMatrixTraced : V4Fn where
  cc := 1
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.bin .udiv .w64) [1, 0],
            .isaRaw rawDiv128Step [2, 1],
            .isaRaw rawFpAdd [3],
            .load .w64 5,
            .pure (.constBool true) [],
            .assert 0 ]
        term := .ret [7] } ]

theorem dce_leak_matrix_erased :
    raise .erased fnDceLeakMatrix dceRawHints = some fnDceLeakMatrixErased := by
  rfl

theorem dce_leak_matrix_traced :
    raise .traced fnDceLeakMatrix dceRawHints = some fnDceLeakMatrixTraced := by
  rfl

theorem dce_leak_matrix_cisc_refines_erased {Prop_ : Type} (L : IpmLogic Prop_) :
    FnRefines (ciscArch L) .erased L.emp (L.persistent_of_pers_eq L.emp L.pers_emp)
      fnDceLeakMatrixErased fnDceLeakMatrix :=
  raise_sound (ciscArch L) .erased L.emp (L.persistent_of_pers_eq L.emp L.pers_emp)
    fnDceLeakMatrix fnDceLeakMatrixErased dceRawHints
    (rodataCtxOk_nil _ _) (ciscRawEntries_consistent L) dce_leak_matrix_erased

theorem dce_leak_matrix_cisc_refines_traced {Prop_ : Type} (L : IpmLogic Prop_) :
    FnRefines (ciscArch L) .traced L.emp (L.persistent_of_pers_eq L.emp L.pers_emp)
      fnDceLeakMatrixTraced fnDceLeakMatrix :=
  raise_sound (ciscArch L) .traced L.emp (L.persistent_of_pers_eq L.emp L.pers_emp)
    fnDceLeakMatrix fnDceLeakMatrixTraced dceRawHints
    (rodataCtxOk_nil _ _) (ciscRawEntries_consistent L) dce_leak_matrix_traced

/-- DCE safely preserves ops before an unknown-arity `.call` while still eliminating dead pure ops
    after the `.call`. -/
@[expose] def fnDceWithCall : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.const .w64 7#64) [],       -- pre-call (kept conservatively)
            .call 99 0 [1],                    -- call barrier
            .pure (.const .w64 42#64) [],      -- post-call dead pure (dropped!)
            .undef .bool ]                     -- post-call dead undef (dropped!)
        term := .ret [2] } ]                   -- returns call result (idx 2 -> idx 0 after 2 drops)

@[expose] def fnDceWithCallExpected : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops :=
          [ .pure (.const .w64 7#64) [],
            .call 99 0 [1] ]
        term := .ret [0] } ]

theorem dce_with_call_erased_and_traced :
    raise .erased fnDceWithCall L2Hints.default = some fnDceWithCallExpected ∧
    raise .traced fnDceWithCall L2Hints.default = some fnDceWithCallExpected := by
  exact ⟨rfl, rfl⟩

/-! ## 7. Full Composed Multi-Pass Pipeline Test (All 6 Passes Together) -/

/-- Combines exploded flags + partial-register `insertBits` + `.rodata` load + algebraic identity +
    `StoreCoalesce` + DCE in a single function raised via one composed `raise` certificate! -/
@[expose] def fnFullPipeline : V4Fn where
  cc := 1
  entry := 0
  allocas := [{ size := 16, align := 8 }]
  blocks :=
    [ { params := [.int .w64, .int .w64]
        -- initial env: [0: b, 1: a]
        ops :=
          [ -- 1. Partial-reg low-byte insertBits round-trip on b
            .pure (.trunc .w64 .w8) [0],          -- 0: b8
            .pure (.zext .w8 .w64) [0],           -- 0: zb
            .pure (.insertBits .w64 0 8) [3, 0],  -- 0: a'
            .pure (.trunc .w64 .w8) [0],          -- 0: al' (= b8)
            .pure (.zext .w8 .w64) [0],           -- 0: lowB (= zb), 5: b, 6: a
            -- 2. Rodata load of 0x44332211 at (sym 10, 0) + algebraic `+ 0`
            .pure (.symAddr 10 0) [],             -- 0: &tbl, 1: lowB
            .load .w32 0,                         -- 0: ro32, 1: &tbl, 2: lowB
            .pure (.zext .w32 .w64) [0],          -- 0: ro64, ..., 3: lowB
            .pure (.const .w64 0#64) [],          -- 0: 0, 1: ro64, ..., 4: lowB
            .pure (.bin .add .w64) [1, 0],        -- 0: ro64+0, ..., 5: lowB, 10: b, 11: a
            -- 3. Adjacent constant stores to alloca 0 (+0, +8)
            .pure (.allocaAddr 0 0) [],           -- 0: sp0
            .pure (.allocaAddr 0 8) [],           -- 0: sp8, 1: sp0
            .pure (.const .w64 0x1111#64) [],     -- 0: c1, 1: sp8, 2: sp0
            .pure (.const .w64 0x2222#64) [],     -- 0: c2, 1: c1, 2: sp8, 3: sp0
            .store .w64 3 1,
            .store .w64 2 0,
            -- 4. Exploded-flag borrow check `!(ovf .subU a b)` → `cmp .uge a b`
            .pure (.ovf .subU .w64) [15, 14],     -- 0: borrow
            .pure .boolNot [0],                   -- 0: uge, ..., 6: ro64+0, 11: lowB
            .pure (.select (.int .w64)) [0, 6, 11] ]
        term := .ret [0] } ]

@[expose] def fnFullPipelineErased : V4Fn where
  cc := 1
  entry := 0
  allocas := [{ size := 16, align := 8 }]
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.trunc .w64 .w8) [0],
            .pure (.zext .w8 .w64) [0],
            .pure (.const .w64 0x44332211#64) [],
            .pure (.allocaAddr 0 0) [],
            .pure (.cmp .uge .w64) [5, 4],
            .pure (.select (.int .w64)) [0, 2, 3],
            .pure (.const128 ((0x2222#64) ++ (0x1111#64))) [],
            .store .w128 3 0 ]
        term := .ret [1] } ]

theorem full_pipeline_erased_eq :
    raise .erased fnFullPipeline rodataHints = some fnFullPipelineErased := by
  rfl

theorem full_pipeline_erased_checkRaise_kernel :
    checkRaise .erased fnFullPipeline rodataHints fnFullPipelineErased = true := by
  decide +kernel

theorem full_pipeline_erased_refines {Prop_ : Type} (A : V4Arch Prop_) :
    FnRefines A .erased (rodataCtx A sampleRodata) (rodataCtx_persistent A sampleRodata)
      fnFullPipelineErased fnFullPipeline :=
  raise_sound_rodata A .erased fnFullPipeline fnFullPipelineErased rodataHints
    (rawTableConsistent_empty A) full_pipeline_erased_eq

/-- In `.traced` mode, the full pipeline still fuses partial-reg `insertBits`, `+ 0`, and
    `!(ovf .subU)` → `cmp .uge`, while strictly preserving BOTH `.w64` stores AND the `.rodata`
    `Op.load .w32` (zero dropped leakage events!). -/
theorem full_pipeline_traced_preserves_mem_leaks :
    let out := raiseFn .traced fnFullPipeline rodataHints
    (out.blocks.head!.ops.filter fun | .load .w32 _ => true | _ => false).length = 1 ∧
    (out.blocks.head!.ops.filter fun | .store .w64 _ _ => true | _ => false).length = 2 ∧
    (out.blocks.head!.ops.filter fun | .store .w128 _ _ => true | _ => false).length = 0 ∧
    (out.blocks.head!.ops.filter fun | .pure (.cmp .uge .w64) _ => true | _ => false).length = 1 ∧
    (out.blocks.head!.ops.filter fun | .pure (.insertBits _ _ _) _ => true | _ => false).length = 0 := by
  decide

theorem full_pipeline_traced_refines {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hRo : RodataCtxOk A ctx sampleRodata) :
    FnRefines A .traced ctx hPers (raiseFn .traced fnFullPipeline rodataHints) fnFullPipeline :=
  raiseFn_refines A .traced ctx hPers fnFullPipeline rodataHints hRo (rawTableConsistent_empty A)

/-! ## 8. Linear-Time `L2` Block Decomposition & `v4_reduce_l2_block` Tests -/

theorem fact_resolveAlias_nil_simp (v : VarId) :
    Fact.resolveAlias [] v = v := by
  simp only [Fact.resolveAlias_nil]

/-- Helper building a store-free block with `n` dead + live arithmetic ops and `BitVec.ofNat`
constants (total `3 * n` ops before DCE). -/
@[expose] def mkStoreFreeArithOps : Nat → List Op
  | 0 => []
  | n + 1 =>
      .pure (.const .w32 (BitVec.ofNat 32 (n + 7))) [] ::
      .pure (.bin .xor .w32) [1, 0] ::
      .pure (.const .w32 (BitVec.ofNat 32 0xdead)) [] ::  -- dead constant dropped by DCE
      mkStoreFreeArithOps n

@[expose] def blkStoreFreeMedium : V4Block where
  params := [.int .w32]
  ops := mkStoreFreeArithOps 15
  term := .ret [1]

@[expose] def fnStoreFreeMedium : V4Fn where
  cc := 0
  entry := 0
  blocks := [blkStoreFreeMedium]

/-- Store-free blocks collapse all 4 `storeCoalesceBlockStep` iterations via `countStores = 0`. -/
theorem storeFreeMedium_storeCoalesce_id :
    storeCoalesceBlockStep blkStoreFreeMedium = blkStoreFreeMedium ∧
    storeCoalesceBlockStep (storeCoalesceBlockStep
      (storeCoalesceBlockStep (storeCoalesceBlockStep blkStoreFreeMedium))) = blkStoreFreeMedium :=
  ⟨storeCoalesceBlockStep_of_countStores_zero rfl, storeCoalesceBlock_of_countStores_zero rfl⟩

/-- `dceBlock_eq` proves linear-time DCE equality on a block with dead ops. -/
theorem dceBlock_eq_smoke :
    let blk : V4Block := {
      params := [.int .w64]
      ops := [.pure (.const .w64 (BitVec.ofNat 64 99)) [], .pure (.const .w64 (BitVec.ofNat 64 1)) []]
      term := .ret [0]
    }
    dceBlock .erased (rawTableLookup []) blk =
      { params := [.int .w64]
        ops := [.pure (.const .w64 (BitVec.ofNat 64 1)) []]
        term := .ret [0] } := by
  exact dceBlock_eq (plan := [false, true]) (maskEnd := [true, false])
    (ops' := [.pure (.const .w64 (BitVec.ofNat 64 1)) []]) (term' := .ret [0])
    rfl rfl rfl

/-- `raiseBlock_eq` chains explicit single-pass equalities linearly. -/
theorem raiseBlock_eq_smoke :
    let blk : V4Block := {
      params := []
      ops := [
        .pure (.const .w64 1#64) [],
        .pure (.const .w64 2#64) [],
        .pure (.bin .add .w64) [1, 0]
      ]
      term := .ret [0]
    }
    let hints : L2Hints := { passes := [.algebraicSimplify, .deadCodeElim] }
    raiseBlock .erased hints blk =
      { params := [], ops := [.pure (.const .w64 3#64) []], term := .ret [0] } := by
  intro blk hints
  refine raiseBlock_eq .erased hints (ps := [.algebraicSimplify, .deadCodeElim]) rfl ?_
  refine foldl_runL2PassBlock_cons .erased hints .algebraicSimplify [.deadCodeElim]
    (b1 := { params := []
             ops := [
               .pure (.const .w64 1#64) [],
               .pure (.const .w64 2#64) [],
               .pure (.const .w64 3#64) []
             ]
             term := .ret [0] }) rfl ?_
  refine foldl_runL2PassBlock_cons .erased hints .deadCodeElim []
    (b1 := { params := [], ops := [.pure (.const .w64 3#64) []], term := .ret [0] }) ?_
    (foldl_runL2PassBlock_nil .erased hints _)
  exact runL2PassBlock_dce_eq .erased hints
    (dceBlock_eq (plan := [false, false, true]) (maskEnd := [true, false, false])
      (ops' := [.pure (.const .w64 3#64) []]) (term' := .ret [0]) rfl rfl rfl)

/-- `v4_reduce_l2_block` reduces a 45-op store-free `L2.raiseFn` block linearly with canonical
`BitVec.ofNat` payloads. -/
theorem v4_reduce_l2_block_storeFree_medium :
    ∃ blkRed : V4Block,
      (raiseFn .erased fnStoreFreeMedium L2Hints.default).blocks[0]? = some blkRed := by
  apply Exists.intro
  v4_reduce_l2_block

/-- `v4_reduce_l2_block` reduces `fnFullPipeline` (with store coalescing, `.rodata`, exploded flags,
algebraic simplification, and DCE) linearly to `fnFullPipelineErased.blocks[0]!`. -/
theorem v4_reduce_l2_block_full_pipeline :
    (raiseFn .erased fnFullPipeline rodataHints).blocks[0]? =
      some (fnFullPipelineErased.blocks[0]!) := by
  v4_reduce_l2_block

/-- `v4_reduce_l2_block` also reduces standalone `L2.raiseBlock` equalities. -/
theorem v4_reduce_l2_block_raiseBlock :
    raiseBlock .erased rodataHints (fnFullPipeline.blocks[0]!) =
      fnFullPipelineErased.blocks[0]! := by
  v4_reduce_l2_block

end ProofLib.Core.Testing.V4.L2Tests
