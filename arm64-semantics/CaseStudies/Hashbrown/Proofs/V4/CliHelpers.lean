/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.Base
public import CaseStudies.Hashbrown.Proofs.Pure.CliModel
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtWrite
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Generated.V4.CliBytesEqV4
import CaseStudies.Hashbrown.Generated.V4.CliStripPrefixV4
import CaseStudies.Hashbrown.Generated.V4.CliSplitOnceSpaceV4
import CaseStudies.Hashbrown.Generated.V4.CliParseDecimalU64V4
import CaseStudies.Hashbrown.Generated.V4.CliParseCommandV4
meta import Lean

/-!
# CLI Line Parsing & `Stdout` Formatting Helpers (`CaseStudies.Hashbrown.Proofs.V4.CliHelpers`)

Layout-generic verification of the helper functions in `hashbrown_cli` via ProofLib V4 `Shallow`:
1. `bytes_eq` (`bytesEqAtom`, `@[fn_spec]`): byte-slice equality returning `1#64` iff `bsA == bsB`.
2. `strip_prefix` (`stripPrefixAtom`, `@[fn_spec]`): niche-optimized `Option<&[u8]>` return matching
   `Pure.stripBytePrefix pfx bs`.
3. `split_once_space` (`splitOnceSpaceAtom`, `@[fn_spec]`): indirect `Option<(&[u8], &[u8])>` return
   at `[x8]` matching `Pure.splitFirstByte 0x20#8 bs`.
4. `parse_decimal_u64` (`parseDecimalU64Atom`, `@[fn_spec]`): checked base-10 `u64` parser matching
   `Arm64.parseDecimalU64 bs`.
5. `parse_command` (`parseCommandAtom`, `@[fn_spec]`): 9-arm CLI command parser matching
   `Pure.parseCliCommand line` 1:1.
6. `core::fmt::write` literal fast path (`core_fmt_write_literal_stdout_ok`) and unified `StdoutCliOwn`
   state (`StdoutCliInvs`, `StdoutCliEnv`, `StdoutCliOwn`) across both cold-start (`sc = true`) and
   steady-state (`sc = false`) `Stdout`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open CaseStudies.Hashbrown.Generated.V4.CliBytesEqV4
open CaseStudies.Hashbrown.Generated.V4.CliStripPrefixV4
open CaseStudies.Hashbrown.Generated.V4.CliSplitOnceSpaceV4
open CaseStudies.Hashbrown.Generated.V4.CliParseDecimalU64V4
open CaseStudies.Hashbrown.Generated.V4.CliParseCommandV4

private abbrev atomIpm : AtomSep.IPM.IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep

open Lean Meta Elab Tactic in
/-- Reduce a `List` spine via `whnf`, mapping `f` over each element without descending into
    `BitVec` literals (keeping `0#64`, `1#64`, etc. intact). -/
private meta partial def whnfList (e : Expr) (f : Expr → MetaM Expr := pure) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  if e'.isAppOfArity ``List.cons 3 then
    let args := e'.getAppArgs
    let hd ← f args[1]!
    let tl ← whnfList args[2]! f
    return mkApp3 e'.getAppFn args[0]! hd tl
  else
    return e'

open Lean Meta Elab Tactic in
/-- Reduce a `CorePureOp` constructor and its enum arguments (`CmpPred`, `BinOp`, `UnOp`, `W`, etc.)
    without unfolding `BitVec` literals like `0#64` / `1#64`. -/
private meta def whnfCorePureOp (e : Expr) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  if fn.isConstOf ``ProofLib.V4.CorePureOp.const then
    -- Keep `BitVec` value untouched; only whnf the width `W`.
    if args.size == 2 then
      return mkApp2 fn (← withTransparency .default <| whnf args[0]!) args[1]!
    return e'
  else
    let args' ← args.mapM fun a => withTransparency .default <| whnf a
    return mkAppN fn args'

open Lean Meta Elab Tactic in
/-- Reduce an `Op` constructor and its `VarId` list spine without unfolding `BitVec` literals. -/
private meta def whnfOp (e : Expr) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  if fn.isConstOf ``ProofLib.V4.Op.pure && args.size == 2 then
    return mkApp2 fn (← whnfCorePureOp args[0]!) (← whnfList args[1]! (withTransparency .default <| whnf ·))
  else if fn.isConstOf ``ProofLib.V4.Op.call && args.size == 3 then
    return mkApp3 fn (← withTransparency .default <| whnf args[0]!)
      (← withTransparency .default <| whnf args[1]!)
      (← whnfList args[2]! (withTransparency .default <| whnf ·))
  else if fn.isConstOf ``ProofLib.V4.Op.isaRaw && args.size == 2 then
    return mkApp2 fn (← withTransparency .default <| whnf args[0]!)
      (← whnfList args[1]! (withTransparency .default <| whnf ·))
  else
    let args' ← args.mapM fun a => withTransparency .default <| whnf a
    return mkAppN fn args'

open Lean Meta Elab Tactic in
/-- Reduce a `Term` constructor and its `VarId` list spines without unfolding `BitVec` literals. -/
private meta def whnfTerm (e : Expr) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  if fn.isConstOf ``ProofLib.V4.Term.condBr && args.size == 5 then
    return mkAppN fn #[← withTransparency .default <| whnf args[0]!,
      ← withTransparency .default <| whnf args[1]!,
      ← whnfList args[2]! (withTransparency .default <| whnf ·),
      ← withTransparency .default <| whnf args[3]!,
      ← whnfList args[4]! (withTransparency .default <| whnf ·)]
  else if fn.isConstOf ``ProofLib.V4.Term.br && args.size == 2 then
    return mkApp2 fn (← withTransparency .default <| whnf args[0]!)
      (← whnfList args[1]! (withTransparency .default <| whnf ·))
  else if fn.isConstOf ``ProofLib.V4.Term.ret && args.size == 1 then
    return mkApp fn (← whnfList args[0]! (withTransparency .default <| whnf ·))
  else
    return e'

open Lean Meta Elab Tactic in
/-- Enter a `wpBlockTerm` on a `raiseFn`-defined `*_l2` function by reducing the looked-up
    `V4Block`'s `ops` spine and `term` constructor (preserving `BitVec` literals), then run
    `wp_erased_steps`. -/
local elab "wp_l2_enter" : tactic => do
  let g ← getMainGoal
  let ok ← g.withContext do
    let tgt ← whnfR (← g.getType)
    let rhs := (← whnfR tgt.appArg!).consumeMData
    if rhs.getAppFn.constName? != some ``ProofLib.V4.wpBlockTerm then return false
    let args := rhs.getAppArgs
    if args.size != 12 then return false
    let fnExpr := args[5]!
    let blkIdExpr := args[10]!
    let blocksExpr := mkApp (mkConst ``ProofLib.V4.V4Fn.blocks) fnExpr
    let lookupExpr ← mkAppM ``GetElem?.getElem? #[blocksExpr, blkIdExpr]
    let lookupWhnf ← withTransparency .default <| whnf lookupExpr
    if !lookupWhnf.isAppOfArity ``Option.some 2 then return false
    let blkWhnf ← withTransparency .default <| whnf lookupWhnf.getAppArgs[1]!
    if !blkWhnf.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then return false
    let bArgs := blkWhnf.getAppArgs
    let opsRed ← whnfList bArgs[1]! whnfOp
    let termRed ← whnfTerm bArgs[2]!
    let blkRed := mkApp3 blkWhnf.getAppFn bArgs[0]! opsRed termRed
    let someRed ← mkAppM ``Option.some #[blkRed]
    let eqTy ← mkEq lookupExpr someRed
    let hBlk ← mkExpectedTypeHint (← mkEqRefl someRed) eqTy
    let lhs := tgt.appFn!.appArg!
    let pf ← mkAppOptM ``ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      #[some args[0]!, some args[1]!, some args[3]!, some args[4]!, some fnExpr,
        some args[6]!, some args[7]!, some args[8]!, some args[9]!, some blkIdExpr,
        some blkRed, some args[11]!, some lhs, some hBlk]
    let newGoals ← g.apply pf
    replaceMainGoal newGoals
    return true
  if !ok then throwError "wp_l2_enter: expected `P ⊢ wpBlockTerm ...`"
  evalTactic (← `(tactic| dsimp only [List.reverse, List.reverseAux]))

local macro "wp_l2_steps" : tactic => `(tactic| (wp_l2_enter; wp_erased_steps))

public section

/-! ## 1. `.rodata` Atom Abbreviations, Static Placement, & Persistent Context -/

abbrev falseLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_1Atom
abbrev trueLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_2Atom
abbrev insertPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_3Atom
abbrev removePfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_4Atom
abbrev getPfxAtom : ObjDataAtom := hashbrown_cli_bin_cst4Atom
abbrev containsPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_6Atom
abbrev withCapPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_7Atom
abbrev lenCmdAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_8Atom
abbrev isEmptyCmdAtom : ObjDataAtom := hashbrown_cli_bin_cst8Atom
abbrev clearCmdAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_10Atom
abbrev invalidCmdMsgAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_11Atom
abbrev noneLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_12Atom
abbrev lineTooLongMsgAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_13Atom
abbrev u64FmtTemplateAtom : ObjDataAtom := hashbrown_cli_bin_str1_1Atom

/-- Static symbol-to-atom and direct-call non-veneer conditions for `CliHelpers`. -/
structure CliHelpersPlacement (pl : LinkPlacement) : Prop where
  sym_bytes_eq : pl.symAddr bytesEqSym = pl.atomAddr bytesEqAtom.id := by decide
  sym_strip_prefix : pl.symAddr stripPrefixSym = pl.atomAddr stripPrefixAtom.id := by decide
  sym_split_once_space : pl.symAddr splitOnceSpaceSym = pl.atomAddr splitOnceSpaceAtom.id := by decide
  sym_parse_decimal_u64 : pl.symAddr parseDecimalU64Sym = pl.atomAddr parseDecimalU64Atom.id := by decide
  sym_parse_command : pl.symAddr parseCommandSym = pl.atomAddr parseCommandAtom.id := by decide
  sym_print_u64 : pl.symAddr printU64Sym = pl.atomAddr printU64Atom.id := by decide
  sym_print_bool : pl.symAddr printBoolSym = pl.atomAddr printBoolAtom.id := by decide
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64 := by decide
  ven_strip_beq : pl.veneerAt stripPrefixAtom.id 0x24 = none := by decide
  ven_pc_sp_ins : pl.veneerAt parseCommandAtom.id 0x2c = none := by decide
  ven_pc_split : pl.veneerAt parseCommandAtom.id 0x38 = none := by decide
  ven_pc_dec_ik : pl.veneerAt parseCommandAtom.id 0x4c = none := by decide
  ven_pc_dec_iv : pl.veneerAt parseCommandAtom.id 0x60 = none := by decide
  ven_pc_sp_rem : pl.veneerAt parseCommandAtom.id 0x88 = none := by decide
  ven_pc_dec_rem : pl.veneerAt parseCommandAtom.id 0x90 = none := by decide
  ven_pc_sp_get : pl.veneerAt parseCommandAtom.id 0xb4 = none := by decide
  ven_pc_dec_get : pl.veneerAt parseCommandAtom.id 0xbc = none := by decide
  ven_pc_sp_con : pl.veneerAt parseCommandAtom.id 0xe0 = none := by decide
  ven_pc_dec_con : pl.veneerAt parseCommandAtom.id 0xe8 = none := by decide
  ven_pc_sp_wc : pl.veneerAt parseCommandAtom.id 0x110 = none := by decide
  ven_pc_dec_wc : pl.veneerAt parseCommandAtom.id 0x118 = none := by decide
  ven_pc_beq_len : pl.veneerAt parseCommandAtom.id 0x144 = none := by decide
  ven_pc_beq_emp : pl.veneerAt parseCommandAtom.id 0x168 = none := by decide
  ven_pc_beq_clr : pl.veneerAt parseCommandAtom.id 0x18c = none := by decide
  ven_print_u64 : pl.veneerAt printU64Atom.id 0x2c = none := by decide
  ven_print_bool_t : pl.veneerAt printBoolAtom.id 0x10 = none := by decide
  ven_print_bool_f : pl.veneerAt printBoolAtom.id 0x20 = none := by decide

/-- Persistent code and `.rodata` context for `CliHelpers`. -/
@[expose] def CliHelpersCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bytesEqAtom pl ∗
  CodeAtomLoaded stripPrefixAtom pl ∗
  CodeAtomLoaded splitOnceSpaceAtom pl ∗
  CodeAtomLoaded parseDecimalU64Atom pl ∗
  CodeAtomLoaded parseCommandAtom pl ∗
  CodeAtomLoaded printBoolAtom pl ∗
  CodeAtomLoaded printU64Atom pl ∗
  RODataAtomLoaded falseLitAtom pl ∗
  RODataAtomLoaded trueLitAtom pl ∗
  RODataAtomLoaded insertPfxAtom pl ∗
  RODataAtomLoaded removePfxAtom pl ∗
  RODataAtomLoaded getPfxAtom pl ∗
  RODataAtomLoaded containsPfxAtom pl ∗
  RODataAtomLoaded withCapPfxAtom pl ∗
  RODataAtomLoaded lenCmdAtom pl ∗
  RODataAtomLoaded isEmptyCmdAtom pl ∗
  RODataAtomLoaded clearCmdAtom pl ∗
  RODataAtomLoaded invalidCmdMsgAtom pl ∗
  RODataAtomLoaded noneLitAtom pl ∗
  RODataAtomLoaded lineTooLongMsgAtom pl ∗
  RODataAtomLoaded u64FmtTemplateAtom pl

instance instSepPersistentCliHelpersCodeCtx (pl : LinkPlacement) :
    SepPersistent (CliHelpersCodeCtx pl) := by
  unfold CliHelpersCodeCtx; infer_instance

/-- Extract `.discarded` read-only bytes and 64-bit upper address bound from a relocation-free
    `ObjDataAtom`. -/
theorem roDataAtom_ptsTo_and_bound (atom : ObjDataAtom) (pl : LinkPlacement)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have hdup : RODataAtomLoaded atom pl ⊢ RODataAtomLoaded atom pl ∗ RODataAtomLoaded atom pl := by
    rw [← pers_dup (RODataAtomLoaded atom pl)]; exact Entails.rfl
  refine Entails.trans hdup (sepConj_mono ?_ (roDataAtomLoaded_noRelocs hnorel hlen))
  refine Entails.trans (roDataAtomLoaded_bounds atom pl) ?_
  apply pure_elim; rintro ⟨_hal, hbnd⟩
  apply pure_intro
  rw [hlen]
  have h48 : (2 : Nat) ^ 48 ≤ 2 ^ 64 := by decide
  omega

/-- Introduce a relocation-free `.rodata` atom's bytes and 64-bit bound into a `Reaches` goal. -/
theorem reaches_with_roDataAtom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ (ctx ∗ P)) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  have h1 : ctx ∗ P ⊢
      (⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ∗ (ctx ∗ P) := by
    conv => lhs; rw [pers_dup ctx]
    refine Entails.trans (by sep_perm : (ctx ∗ ctx) ∗ P ⊢ ctx ∗ (ctx ∗ P)) ?_
    exact sepConj_mono_left _ (Entails.trans hro (roDataAtom_ptsTo_and_bound atom pl hnorel hlen))
  refine Reaches.mono_pre h1 ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left hk

/-! ## Private `Shallow` & Bitvector Helpers -/

private theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  change n = 0 at ht
  omega

private theorem bv64_ofNat_add_one (ptr : BitVec 64) (i : Nat) :
    ptr + BitVec.ofNat 64 i + 1#64 = ptr + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_ofNat_sub_one {rem : Nat} (hpos : 0 < rem) :
    BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := by
  cases rem with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel, BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl,
      BitVec.add_sub_cancel]

private theorem u8_eq_of_zext32_eq {a b : BitVec 8}
    (h : BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := a.isLt; omega),
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := b.isLt; omega)] at ht
  exact BitVec.eq_of_toNat_eq ht

private theorem drop_take_one_eq {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    (bs.drop i).take 1 = [bs[i]] := by
  rw [List.drop_eq_getElem_cons hi]; rfl

private theorem val_decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  simp [Val.decodeLE]

private theorem list_drop_eq_iff_head_tail {bsA bsB : List (BitVec 8)} {i : Nat}
    (hiA : i < bsA.length) (hiB : i < bsB.length) :
    (bsA.drop i == bsB.drop i) = (bsA[i] == bsB[i] && (bsA.drop (i + 1) == bsB.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons hiA, List.drop_eq_getElem_cons hiB]
  rfl

private theorem resolves_origin_byte {st : MemState} {oid : OriginId} {o : Origin} {i : Nat}
    (ho : st.origins[oid]? = some (some o)) (hnw : o.ext.NoWrap) (hi : i < o.ext.len) :
    Resolves st.origins (o.ext.base + BitVec.ofNat 64 i) 1 ⟨oid, i, 1⟩ :=
  ⟨rfl, o, ho, hnw, by dsimp only; omega, rfl⟩

private theorem resolves_subslice_noWrap {os : Origins} {addr : BitVec 64} {n : Nat} {s : Slice}
    (hRes : Resolves os addr n s) : addr.toNat + n ≤ 2 ^ 64 := by
  rcases hRes with ⟨rfl, o, _, hnw, hle, rfl⟩
  unfold Extent.NoWrap at hnw
  have hbaseLt := o.ext.base.isLt
  by_cases h0 : s.len = 0
  · rw [h0]; have := (o.ext.base + BitVec.ofNat 64 s.off).isLt; omega
  · have hlt : s.off < 2 ^ 64 := by omega
    have hsum : o.ext.base.toNat + s.off < 2 ^ 64 := by omega
    have hadd : (o.ext.base + BitVec.ofNat 64 s.off).toNat = o.ext.base.toNat + s.off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum]
    omega

private theorem sepConj_drop_right (P F : SepProp) : (P ∗ F) ⊢ P :=
  Entails.trans (sepConj_mono_right P (affine_elim F)) (Entails.of_eq (sepConj_emp P))

/-! ## 2. `bytes_eq` (`bytesEqAtom`, `@[fn_spec]`) -/

/-- AAPCS64 contract for `hashbrown_cli::bytes_eq(ptrA, bsA.length, ptrB, bsB.length) -> bool`. -/
@[expose] def bytesEqSpec (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptrA ∧
      rb.x1 = BitVec.ofNat 64 bsA.length ∧
      rb.x2 = ptrB ∧
      rb.x3 = BitVec.ofNat 64 bsB.length ∧
      ptrA.toNat + bsA.length ≤ 2 ^ 64 ∧
      bsA.length < 2 ^ 64 ∧
      ptrB.toNat + bsB.length ≤ 2 ^ 64 ∧
      bsB.length < 2 ^ 64⌝ ∗
    ptsTo ptrA dqA bsA ∗
    ptsTo ptrB dqB bsB
  post := fun _ rb' =>
    ⌜rb'.x0 = (if bsA == bsB then 1#64 else 0#64)⌝ ∗
    ptsTo ptrA dqA bsA ∗
    ptsTo ptrB dqB bsB

#derive_abi_frames bytesEqSpec

/-- `bytesEqAtom` satisfies `bytesEqSpec` (proved via `ProofLib.V4.Shallow`:
    `abiCallOk_of_regionLiftTerm_noTpidr_noAllocas`, `mkMem2` immutable origins,
    `regionLiftTerm_loop`, `wpOps_load_world`, and `wp_erased_steps`). -/
theorem bytes_eq_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.atomAddr bytesEqAtom.id) ctx
      (bytesEqSpec ptrA dqA bsA ptrB dqB bsB) := by
  have hVen : ctx ⊢ AtomVeneersLoaded bytesEqAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        dsimp only [bytesEqAtom, rNvCsgSBH4q8JdHO_13hashbrown_cli8bytes_eqAtom] at hr
        cases hr
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  have hLower := cliBytesEq_lowerSound onExit pl ctx envCtx hcode hVen
  let oA : Origin := ⟨.immut dqA, ⟨ptrA, bsA.length⟩⟩
  let oB : Origin := ⟨.immut dqB, ⟨ptrB, bsB.length⟩⟩
  let st0 : MemState := mkMem2 oA bsA oB bsB
  let w0 : WorldState SepProp := ⟨st0, emp⟩
  have hWs : st0.WellSized := wellSized_mkMem2 rfl rfl
  let entryPre : MachineRegs → List Val → WorldState SepProp → Prop :=
    fun _ args w =>
      args = [.int .w64 ptrA, .int .w64 (BitVec.ofNat 64 bsA.length),
              .int .w64 ptrB, .int .w64 (BitVec.ofNat 64 bsB.length)] ∧
      w = w0 ∧
      ptrA.toNat + bsA.length ≤ 2 ^ 64 ∧ bsA.length < 2 ^ 64 ∧
      ptrB.toNat + bsB.length ≤ 2 ^ 64 ∧ bsB.length < 2 ^ 64
  refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (stSpec := sepPropState)
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4], exits := [] })
    (pre := entryPre) (exitPost := fun _ _ _ => False)
    rfl rfl rfl (Nat.le_refl 0) hLower ?_ fun rb ab => ?_
  · intro rb
    dsimp only [bytesEqSpec]
    apply pure_sepConj_elim_left
    rintro ⟨hx0, hx1, hx2, hx3, hnwA, hltA, hnwB, hltB⟩
    refine Entails.trans ?_ (sepExists_intro (fun w => ⌜entryPre rb (readCallConvArgs cliBytesEq_cc rb) w⌝ ∗
      interpWorld (L := atomIpm) sepPropState w) w0)
    refine pure_sepConj_intro_left ?_ ?_
    · exact ⟨by change [Val.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] = _
                simp [hx0, hx1, hx2, hx3],
             rfl, hnwA, hltA, hnwB, hltB⟩
    · rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
      exact Entails.rfl
  · -- Prove entry block `0` and loop region `[1, 2, 3]` via `regionLiftTerm_loop`.
    intro args w F ⟨hArgs, hw, hnwA, hltA, hnwB, hltB⟩ _hExit
    subst hArgs; subst hw
    have hRetPost : ∀ (res : BitVec 64),
        res = (if bsA == bsB then 1#64 else 0#64) →
        (interpWorld (L := atomIpm) sepPropState w0 ∗ F) ⊢
          ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliBytesEq_cc rb' = [.int .w64 res]⌝ -∗
            (bytesEqSpec ptrA dqA bsA ptrB dqB bsB).post rb rb' := by
      intro res hres
      refine retPost_intro fun rb' hrb' => ?_
      have hx0 : rb'.x0 = res := by
        change [Val.int .w64 rb'.x0] = [.int .w64 res] at hrb'
        injection (List.cons.inj hrb').1
      dsimp only [bytesEqSpec]
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
      refine Entails.trans (sepConj_drop_right _ F) ?_
      exact pure_sepConj_intro_left (by rw [hx0, hres]) Entails.rfl
    wp_l2_steps
    wp_erased_split hNe
    · -- Lengths differ -> block 4 returns 0.
      have hLenNe : bsA.length ≠ bsB.length := by
        intro heq
        simp [heq] at hNe
      have hBeqFalse : (bsA == bsB) = false := by
        cases hc : (bsA == bsB) with
        | false => rfl
        | true => exact absurd (congrArg List.length (beq_iff_eq.mp hc)) hLenNe
      wp_l2_steps
      exact hRetPost 0#64 (by simp [hBeqFalse])
    · -- Lengths equal -> enter loop at block 1 via `regionLiftTerm_loop`.
      have hLenEq : bsA.length = bsB.length := by
        have hEqBv : BitVec.ofNat 64 bsA.length = BitVec.ofNat 64 bsB.length := by
          simpa using hNe
        have ht := congrArg BitVec.toNat hEqBv
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltB] at ht
        exact ht
      let loopInv : List Val → WorldState SepProp → Prop :=
        fun largs lw =>
          ∃ i : Nat, i ≤ bsA.length ∧
            largs = [.int .w64 (ptrA + BitVec.ofNat 64 i),
                     .int .w64 (BitVec.ofNat 64 (bsA.length - i)),
                     .int .w64 (ptrB + BitVec.ofNat 64 i)] ∧
            lw = w0 ∧
            (bsA == bsB) = (bsA.drop i == bsB.drop i)
      let loopMeas : List Val → WorldState SepProp → Nat :=
        fun largs _ =>
          match largs with
          | [_, .int .w64 rem, _] => rem.toNat
          | _ => 0
      have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          cliBytesEq_l2 ab
          (fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliBytesEq_cc rb' = rets⌝ -∗
            (bytesEqSpec ptrA dqA bsA ptrB dqB bsB).post rb rb')
          (fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliBytesEq_cc rb' = rets⌝ -∗
            (bytesEqSpec ptrA dqA bsA ptrB dqB bsB).post rb rb')
          (fun out _ => onExit out) sepPropState
          { entry := 1, bodyBlocks := [1, 2, 3], exits := [] }
          loopInv (fun _ _ _ => False) := by
        refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m => ?_
        intro largs lw F' ⟨⟨i, hiLe, hLargs, hLw, hEqDrop⟩, hMeas⟩ hBack
        subst hLargs; subst hLw
        have hRemLt : bsA.length - i < 2 ^ 64 := by omega
        have hMeasEq : m = bsA.length - i := by
          have := hMeas
          dsimp only [loopMeas] at this
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this
          exact this.symm
        wp_l2_steps
        wp_erased_split hZero
        · -- `rem = 0`, so `i = bsA.length`: drop is empty on both sides -> returns 1.
          have hiEq : i = bsA.length := by
            have h0 : BitVec.ofNat 64 (bsA.length - i) = 0#64 := by simpa using hZero
            have ht := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at ht
            change bsA.length - i = 0 at ht
            omega
          have hBeqTrue : (bsA == bsB) = true := by
            rw [hEqDrop, hiEq, List.drop_length, hLenEq, List.drop_length]; rfl
          wp_l2_steps
          refine Entails.trans (Q := ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) (by
              change (interpWorld (L := atomIpm) sepPropState w0 ∗ F') ⊢ _
              rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
              exact sepConj_drop_right _ F') ?_
          refine retPost_intro fun rb' hrb' => ?_
          have hx0 : rb'.x0 = 1#64 := by
            change [Val.int .w64 rb'.x0] = _ at hrb'
            have h1 : BitVec.ofNat 64 (bsA.length - i) = 0#64 := by simpa using hZero
            simp [h1] at hrb'
            exact hrb'
          dsimp only [bytesEqSpec]
          exact pure_sepConj_intro_left (by rw [hx0, hBeqTrue]; rfl) Entails.rfl
        · -- `rem ≠ 0`, so `i < bsA.length`: enter block 2 and load bytes via `wpOps_load_world`.
          have hiLt : i < bsA.length := by
            have hne : BitVec.ofNat 64 (bsA.length - i) ≠ 0#64 := by simpa using hZero
            apply Classical.byContradiction; intro hge
            apply hne
            have : bsA.length - i = 0 := by omega
            rw [this]
          have hiLtB : i < bsB.length := by omega
          wp_l2_steps
          refine wpOps_load_world (s := ⟨0, i, 1⟩) (o := oA) rfl rfl
            (resolves_origin_byte (oid := 0) (o := oA) rfl hnwA hiLt) hWs ?_
          have hReadA : st0.readSlice ⟨0, i, 1⟩ = [bsA[i]] := drop_take_one_eq hiLt
          rw [hReadA, val_decodeLE_w8_singleton]
          wp_erased_steps
          refine wpOps_load_world (s := ⟨1, i, 1⟩) (o := oB) rfl rfl
            (resolves_origin_byte (oid := 1) (o := oB) rfl hnwB hiLtB) hWs ?_
          have hReadB : st0.readSlice ⟨1, i, 1⟩ = [bsB[i]] := drop_take_one_eq hiLtB
          rw [hReadB, val_decodeLE_w8_singleton]
          wp_erased_steps
          wp_erased_split hByteEq
          · -- Bytes match: jump back to block 1 with `i + 1`.
            have hbEq : bsA[i] = bsB[i] := u8_eq_of_zext32_eq (by simpa using hByteEq)
            have hNextEq : (bsA == bsB) = (bsA.drop (i + 1) == bsB.drop (i + 1)) := by
              rw [hEqDrop, list_drop_eq_iff_head_tail hiLt hiLtB, hbEq, beq_self_eq_true, Bool.true_and]
            have hSubEq : BitVec.ofNat 64 (bsA.length - i) - 1#64 = BitVec.ofNat 64 (bsA.length - (i + 1)) := by
              rw [bv64_ofNat_sub_one (by omega), Nat.sub_sub]
            have hRemNextLt : bsA.length - (i + 1) < 2 ^ 64 := by omega
            have hMeasLt : loopMeas
                [.int .w64 (ptrA + BitVec.ofNat 64 i + 1#64),
                 .int .w64 (BitVec.ofNat 64 (bsA.length - i) - 1#64),
                 .int .w64 (ptrB + BitVec.ofNat 64 i + 1#64)] w0 < m := by
              dsimp only [loopMeas]
              rw [hSubEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemNextLt]
              omega
            exact hBack 1 _ w0 (by simp) (Or.inl ⟨rfl, ⟨i + 1, by omega, by
              rw [bv64_ofNat_add_one, bv64_ofNat_add_one, hSubEq], rfl, hNextEq⟩, hMeasLt⟩)
          · -- Bytes differ: exit to block 3 returning 0.
            have hbNe : bsA[i] ≠ bsB[i] := by
              intro h; rw [h, beq_self_eq_true] at hByteEq; cases hByteEq
            have hBeqFalse : (bsA == bsB) = false := by
              rw [hEqDrop, list_drop_eq_iff_head_tail hiLt hiLtB, beq_false_of_ne hbNe, Bool.false_and]
            wp_l2_steps
            refine Entails.trans (Q := ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) (by
                change (interpWorld (L := atomIpm) sepPropState w0 ∗ F') ⊢ _
                rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
                exact sepConj_drop_right _ F') ?_
            refine retPost_intro fun rb' hrb' => ?_
            have hx0 : rb'.x0 = 0#64 := by
              change [Val.int .w64 rb'.x0] = _ at hrb'
              have hne : BitVec.ofNat 64 (bsA.length - i) ≠ 0#64 := by simpa using hZero
              simp [hne] at hrb'
              exact hrb'
            dsimp only [bytesEqSpec]
            exact pure_sepConj_intro_left (by rw [hx0, hBeqFalse]; rfl) Entails.rfl
      exact hLoop [.int .w64 ptrA, .int .w64 (BitVec.ofNat 64 bsA.length), .int .w64 ptrB] w0 F
        ⟨0, Nat.zero_le _, by simp, rfl, by simp⟩
        (fun _ _ _ hm _ => by cases hm)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli8bytes_eq"]
theorem bytes_eq_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.symAddr bytesEqSym) ctx (bytesEqSpec ptrA dqA bsA ptrB dqB bsB) := by
  rw [hpl.sym_bytes_eq]
  exact bytes_eq_atom_ok ptrA dqA bsA ptrB dqB bsB hcode

/-- Lift `bytes_eq_atom_ok` into `FnSpecAt` for `V4CallSpec.ofShallowSummaryAt ccId bytesEqSummary`
    over any well-sized `MemState` and two slices on distinct origins. -/
private theorem fnSpecAt_bytesEqSummary {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ccId : CallConvId) (st : MemState) (s0 s1 : Slice) (o0 o1 : Origin)
    (ho0 : st.origins[s0.origin]? = some (some o0)) (hnw0 : o0.ext.NoWrap) (hle0 : s0.off + s0.len ≤ o0.ext.len)
    (ho1 : st.origins[s1.origin]? = some (some o1)) (hnw1 : o1.ext.NoWrap) (hle1 : s1.off + s1.len ≤ o1.ext.len)
    (hWs : st.WellSized) (hNe : s0.origin ≠ s1.origin)
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bytesEqAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 4 1 0 .sysv)
        (V4CallSpec.ofShallowSummaryAt ccId bytesEqSummary st [s0, s1])) := by
  let addr0 := o0.ext.base + BitVec.ofNat 64 s0.off
  let addr1 := o1.ext.base + BitVec.ofNat 64 s1.off
  let bs0 := st.readSlice s0
  let bs1 := st.readSlice s1
  have hRes0 : Resolves st.origins addr0 s0.len s0 := ⟨rfl, o0, ho0, hnw0, hle0, rfl⟩
  have hRes1 : Resolves st.origins addr1 s1.len s1 := ⟨rfl, o1, ho1, hnw1, hle1, rfl⟩
  have hLen0 : bs0.length = s0.len := readSlice_length_of_resolves hRes0 hWs
  have hLen1 : bs1.length = s1.len := readSlice_length_of_resolves hRes1 hWs
  have hBnd0 := resolves_subslice_noWrap hRes0
  have hBnd1 := resolves_subslice_noWrap hRes1
  have hExt0 : sliceExtent st.origins s0 = ⟨addr0, s0.len⟩ := sliceExtent_of_resolves hRes0
  have hExt1 : sliceExtent st.origins s1 = ⟨addr1, s1.len⟩ := sliceExtent_of_resolves hRes1
  let wand : SepProp :=
    ptsTo addr0 o0.kind.dq bs0 -∗ ptsTo addr1 o1.kind.dq bs1 -∗ interp (L := atomIpm) st
  have hFoc : interp (L := atomIpm) st ⊢
      ptsTo addr0 o0.kind.dq bs0 ∗ ptsTo addr1 o1.kind.dq bs1 ∗ wand :=
    interp_focus_read_two_distinct (L := atomIpm) ho0 hRes0 ho1 hRes1 hWs hNe
  have hAbi := (bytes_eq_atom_ok (onExit := onExit) addr0 o0.kind.dq bs0 addr1 o1.kind.dq bs1 hcode).frame wand
  refine fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_aapcs64C 4 1 0 .sysv)
    (Nat.le_refl 0) ?_ ?_ hAbi
  · intro rb
    dsimp only [V4CallSpec.ofShallowSummaryAt, bytesEqSummary, bytesEqSpec, AbiSpec.frame,
      sliceExtents, List.map]
    rw [hExt0, hExt1]
    apply pure_sepConj_elim_left
    rintro ⟨_, hA0, hL0, hA1, hL1⟩
    change rb.x0 = addr0 at hA0
    change rb.x1.toNat = s0.len at hL0
    change rb.x2 = addr1 at hA1
    change rb.x3.toNat = s1.len at hL1
    have hX1 : rb.x1 = BitVec.ofNat 64 bs0.length := by
      rw [hLen0, ← hL0, BitVec.ofNat_toNat]; rfl
    have hX3 : rb.x3 = BitVec.ofNat 64 bs1.length := by
      rw [hLen1, ← hL1, BitVec.ofNat_toNat]; rfl
    refine Entails.trans hFoc ?_
    refine Entails.trans (Q := (ptsTo addr0 o0.kind.dq bs0 ∗ ptsTo addr1 o1.kind.dq bs1) ∗ wand)
      (by sep_perm) ?_
    refine sepConj_mono_left wand (pure_sepConj_intro_left ?_ Entails.rfl)
    exact ⟨hA0, hX1, hA1, hX3, by rw [hLen0]; exact hBnd0, by rw [hLen0, ← hL0]; exact rb.x1.isLt,
           by rw [hLen1]; exact hBnd1, by rw [hLen1, ← hL1]; exact rb.x3.isLt⟩
  · intro rb rb'
    dsimp only [V4CallSpec.ofShallowSummaryAt, bytesEqSummary, bytesEqSpec, AbiSpec.frame,
      sliceExtents, List.map]
    refine Entails.trans (by sep_perm :
      ((⌜rb'.x0 = (if bs0 == bs1 then 1#64 else 0#64)⌝ ∗ ptsTo addr0 o0.kind.dq bs0 ∗
        ptsTo addr1 o1.kind.dq bs1) ∗ wand) ⊢
      ⌜rb'.x0 = (if bs0 == bs1 then 1#64 else 0#64)⌝ ∗
        ((wand ∗ ptsTo addr0 o0.kind.dq bs0) ∗ ptsTo addr1 o1.kind.dq bs1)) ?_
    refine pure_sepConj_elim_left fun hRet => ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_elim Entails.rfl)) ?_
    refine Entails.trans (sepImp_elim Entails.rfl) ?_
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left ?_ Entails.rfl
    exact ⟨by change [Val.int .w64 rb'.x0] = _; simp [hRet, bs0, bs1], rfl, rfl⟩

/-! ## 3. `strip_prefix` (`stripPrefixAtom`, `@[fn_spec]`) -/

theorem stripBytePrefix_of_lt {pfx bs : List (BitVec 8)} (hlt : bs.length < pfx.length) :
    Pure.stripBytePrefix pfx bs = none := by
  induction pfx generalizing bs with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs' =>
      dsimp only [Pure.stripBytePrefix]
      split
      · exact ih (by simp only [List.length_cons] at hlt; omega)
      · rfl

theorem stripBytePrefix_eq_if_take {pfx bs : List (BitVec 8)} (hle : pfx.length ≤ bs.length) :
    Pure.stripBytePrefix pfx bs =
      if bs.take pfx.length == pfx then some (bs.drop pfx.length) else none := by
  induction pfx generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    cases bs with
    | nil => cases hle
    | cons b bs' =>
      dsimp only [Pure.stripBytePrefix, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      have hle' : ps.length ≤ bs'.length := by simp only [List.length_cons] at hle; omega
      by_cases hpb : p = b
      · subst hpb
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih hle']
        have hbeq : ((p :: bs'.take ps.length) == (p :: ps)) = (bs'.take ps.length == ps) := by
          change (p == p && (bs'.take ps.length == ps)) = _
          rw [beq_self_eq_true, Bool.true_and]
        simp only [hbeq]
        rfl
      · have hbp : (b == p) = false := beq_false_of_ne (Ne.symm hpb)
        have hpb' : (p == b) = false := beq_false_of_ne hpb
        have hbeq : ((b :: bs'.take ps.length) == (p :: ps)) = false := by
          change (b == p && (bs'.take ps.length == ps)) = false
          rw [hbp]; rfl
        simp only [hpb', hbeq, Bool.false_eq_true, ↓reduceIte]

/-- AAPCS64 contract for `hashbrown_cli::strip_prefix(bsPtr, bs.length, pfxPtr, pfx.length) -> Option<&[u8]>`. -/
@[expose] def stripPrefixSpec (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = pfxPtr ∧
      rb.x3 = BitVec.ofNat 64 pfx.length ∧
      bsPtr ≠ 0#64 ∧
      bsPtr.toNat + bs.length < 2 ^ 64 ∧
      pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧
      pfx.length < 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsTo pfxPtr dqPfx pfx
  post := fun _ rb' =>
    ⌜match Pure.stripBytePrefix pfx bs with
      | some rest =>
        rb'.x0 = bsPtr + BitVec.ofNat 64 pfx.length ∧
        rb'.x0 ≠ 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 rest.length ∧
        rest = bs.drop pfx.length
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsTo pfxPtr dqPfx pfx

#derive_abi_frames stripPrefixSpec

/-- `stripPrefixAtom` satisfies `stripPrefixSpec` (proved via `ProofLib.V4.Shallow`:
    `abiCallOk_of_regionLiftTerm_noTpidrWith_noAllocas`, `mkMem2`, `bytesEqSummary`,
    `V4CallSpec.ofShallowSummaryAt`, `InstOk.of_params2_immut_immut`,
    `wpOps_call_world_summary`, and `v4_frame`). -/
theorem strip_prefix_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.atomAddr stripPrefixAtom.id) ctx
      (stripPrefixSpec bsPtr dqBs bs pfxPtr dqPfx pfx) := by
  have hVen : ctx ⊢ AtomVeneersLoaded stripPrefixAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        dsimp only [stripPrefixAtom, rNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefixAtom] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        exact hpl.ven_strip_beq
  let oBs : Origin := ⟨.immut dqBs, ⟨bsPtr, bs.length⟩⟩
  let oPfx : Origin := ⟨.immut dqPfx, ⟨pfxPtr, pfx.length⟩⟩
  let st0 : MemState := mkMem2 oBs bs oPfx pfx
  let w0 : WorldState SepProp := ⟨st0, emp⟩
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = 1 ∧
        bsPtr.toNat + bs.length ≤ 2 ^ 64 ∧ pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧
        pfx.length ≤ bs.length ∧
        spec = V4CallSpec.ofShallowSummaryAt 1 bytesEqSummary st0
          [⟨0, 0, pfx.length⟩, ⟨1, 0, pfx.length⟩]
      callsInd := fun _ _ _ => False }
  have hLower := cliStripPrefix_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
    hcode hVen (by intro d hd; simp [cliStripPrefix_hints] at hd; subst hd; exact Nat.le_refl 0)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [cliStripPrefix_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      rcases hCall with ⟨_, _, hnwBs, hnwPfx, hle, rfl⟩
      have hCc : calleeCc = aapcs64CallConv 4 1 0 0 := by
        simp [cliStripPrefix_ccTable, cliStripPrefix_ccEntries] at hLk
        exact hLk.symm
      subst hCc
      have hSigEq : sig = CallSig.c 4 1 0 .sysv := by
        rw [callConvToCallSig?_aapcs64C 4 1 0 .sysv] at hSig
        exact (Option.some.inj hSig).symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      rw [LinkPlacement.resolveTarget_zero]
      change ctx ⊢ FnSpecAt onExit (pl.atomAddr bytesEqAtom.id + 0#64) _
      rw [BitVec.add_zero]
      exact fnSpecAt_bytesEqSummary 1 st0 ⟨0, 0, pfx.length⟩ ⟨1, 0, pfx.length⟩ oBs oPfx
        rfl hnwBs (by dsimp only [oBs]; omega) rfl hnwPfx (by dsimp only [oPfx]; omega)
        (wellSized_mkMem2 rfl rfl) Nat.zero_ne_one hcode_beq)
  let entryPre : MachineRegs → List Val → WorldState SepProp → Prop :=
    fun _ args w =>
      args = [.int .w64 bsPtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 pfxPtr, .int .w64 (BitVec.ofNat 64 pfx.length)] ∧
      w = w0 ∧
      bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
      pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧ pfx.length < 2 ^ 64
  refine abiCallOk_of_regionLiftTerm_noTpidrWith_noAllocas
    (stSpec := sepPropState)
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4], exits := [] })
    (pre := entryPre) (exitPost := fun _ _ _ => False)
    rfl rfl rfl (Nat.le_refl 48) hLower ?_ fun rb ab _hAb => ?_
  · intro rb
    dsimp only [stripPrefixSpec]
    apply pure_sepConj_elim_left
    rintro ⟨hx0, hx1, hx2, hx3, hne0, hlt64, hpfxB, hpfxLt⟩
    refine Entails.trans ?_ (sepExists_intro (fun w => ⌜entryPre rb (readCallConvArgs cliStripPrefix_cc rb) w⌝ ∗
      interpWorld (L := atomIpm) sepPropState w) w0)
    refine pure_sepConj_intro_left ?_ ?_
    · exact ⟨by change [Val.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] = _
                simp [hx0, hx1, hx2, hx3],
             rfl, hne0, hlt64, hpfxB, hpfxLt⟩
    · rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
      exact Entails.rfl
  · intro args w F ⟨hArgs, hw, hbs_ne0, hbs_lt64, hpfx_bnd, hpfx_lt64⟩ _hExit
    subst hArgs; subst hw
    have hbs_lt : bs.length < 2 ^ 64 := by omega
    have hClose : ∀ (r0 r1 : BitVec 64),
        (match Pure.stripBytePrefix pfx bs with
         | some rest => r0 = bsPtr + BitVec.ofNat 64 pfx.length ∧ r0 ≠ 0#64 ∧
             r1 = BitVec.ofNat 64 rest.length ∧ rest = bs.drop pfx.length
         | none => r0 = 0#64) →
        (interpWorld (L := atomIpm) sepPropState w0 ∗ F) ⊢
          ∀ₛ rb' : MachineRegs,
            ⌜readCallConvRets cliStripPrefix_cc rb' = [.int .w64 r0, .int .w64 r1]⌝ -∗
            (stripPrefixSpec bsPtr dqBs bs pfxPtr dqPfx pfx).post rb rb' := by
      intro r0 r1 hMatch
      refine retPost_intro fun rb' hrb' => ?_
      have h01 : rb'.x0 = r0 ∧ rb'.x1 = r1 := by
        change [Val.int .w64 rb'.x0, .int .w64 rb'.x1] = [.int .w64 r0, .int .w64 r1] at hrb'
        exact ⟨by injection (List.cons.inj hrb').1,
               by injection (List.cons.inj (List.cons.inj hrb').2).1⟩
      dsimp only [stripPrefixSpec]
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
      refine Entails.trans (sepConj_drop_right _ F) ?_
      exact pure_sepConj_intro_left (by rw [h01.1, h01.2]; exact hMatch) Entails.rfl
    wp_l2_steps
    wp_erased_split hLt
    · -- `bs.length < pfx.length`: returns `none` (`x0 = 0`).
      have hlt_nat : bs.length < pfx.length := by
        simpa [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
          Nat.mod_eq_of_lt hpfx_lt64] using hLt
      wp_l2_steps
      wp_l2_steps
      exact hClose _ _ (by rw [stripBytePrefix_of_lt hlt_nat]; simp)
    · -- `pfx.length ≤ bs.length`: call `bytes_eq` via `wpOps_call_world_summary`!
      have hle : pfx.length ≤ bs.length := by
        have hnot : ¬ (bs.length < pfx.length) := by
          simpa [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
            Nat.mod_eq_of_lt hpfx_lt64] using hLt
        omega
      wp_l2_steps
      refine wpOps_call_world_summary (S := bytesEqSummary)
        (σ := [⟨0, 0, pfx.length⟩, ⟨1, 0, pfx.length⟩])
        ⟨rfl, rfl, by omega, hpfx_bnd, hle, rfl⟩
        (InstOk.of_params2_immut_immut _ _ rfl rfl) ?_ ?_
      · dsimp only [bytesEqSummary, envGetList, envGet, sliceExtents, sliceExtent, sliceExtentAux,
          List.map, w0, st0, mkMem2, oBs, oPfx]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64, BitVec.zero_or]
      · intro rets outs fresh hPost
        simp only [bytesEqSummary, MemState.readSlice, List.map, w0, st0, mkMem2,
          List.drop_zero, List.take_length] at hPost
        rcases hPost with ⟨rfl, rfl, rfl⟩
        have hEqW : w0.withMem (w0.mem.applyCall bytesEqSummary.params
            [⟨0, 0, pfx.length⟩, ⟨1, 0, pfx.length⟩] [] bytesEqSummary.consumed []) = w0 := by
          v4_frame
        rw [hEqW]
        wp_erased_steps
        wp_erased_split hZero
        · have hfalse : (bs.take pfx.length == pfx) = false := by
            cases hc : (bs.take pfx.length == pfx)
            · rfl
            · rw [hc] at hZero; simp at hZero
          wp_l2_steps
          wp_l2_steps
          exact hClose _ _ (by rw [stripBytePrefix_eq_if_take hle, hfalse]; simp)
        · have htrue : (bs.take pfx.length == pfx) = true := by
            cases hc : (bs.take pfx.length == pfx)
            · rw [hc] at hZero; simp at hZero
            · rfl
          have hadd_ne0 : bsPtr + BitVec.ofNat 64 pfx.length ≠ 0#64 := by
            intro h0
            have ht := congrArg BitVec.toNat h0
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64,
              Nat.mod_eq_of_lt (by omega)] at ht
            have hbs_nz : bsPtr.toNat ≠ 0 := fun h => hbs_ne0 (BitVec.eq_of_toNat_eq h)
            change bsPtr.toNat + pfx.length = 0 at ht
            omega
          have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pfx.length =
              BitVec.ofNat 64 (bs.drop pfx.length).length := by
            apply BitVec.eq_of_toNat_eq
            have hle_bv : BitVec.ofNat 64 pfx.length ≤ BitVec.ofNat 64 bs.length := by
              rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
              exact hle
            rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64,
              List.length_drop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          wp_l2_steps
          wp_l2_steps
          exact hClose _ _ (by
            rw [stripBytePrefix_eq_if_take hle, htrue]
            simp only [↓reduceIte, BitVec.zero_or]
            exact ⟨trivial, hadd_ne0, hsub, trivial⟩)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefix"]
theorem strip_prefix_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.symAddr stripPrefixSym) ctx
      (stripPrefixSpec bsPtr dqBs bs pfxPtr dqPfx pfx) := by
  rw [hpl.sym_strip_prefix]
  exact strip_prefix_atom_ok bsPtr dqBs bs pfxPtr dqPfx pfx hpl hcode hcode_beq

/-! ## 4. `split_once_space` (`splitOnceSpaceAtom`, `@[fn_spec]`) -/

/-- 32-byte indirect return slot layout for `Option<(&[u8], &[u8])>` written by `split_once_space`. -/
@[expose] def SplitOnceSlotOwn (outPtr bsPtr : BitVec 64)
    (res : Option (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  match res with
  | none =>
    ptsToU64 outPtr .full 0#64 ∗
    ptsToUninit (outPtr + 8#64) 24
  | some (lhs, rhs) =>
    ptsToU64 outPtr .full bsPtr ∗
    ptsTo (outPtr + 8#64) .full
      (leBytes64 (BitVec.ofNat 64 lhs.length) ++
        leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) ∗
    ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 rhs.length)

/-- AAPCS64 contract for `hashbrown_cli::split_once_space(bsPtr, bs.length)` writing to `[x8]`. -/
@[expose] def splitOnceSpaceSpec (outPtr bsPtr : BitVec 64) (dqBs : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x8 = outPtr ∧
      bsPtr ≠ 0#64 ∧
      bsPtr.toNat + bs.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsToUninit outPtr 32
  post := fun _ _ =>
    ptsTo bsPtr dqBs bs ∗
    SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 bs)

#derive_abi_frames splitOnceSpaceSpec

theorem splitFirstByte_of_prefix_not_mem (sep : BitVec 8) :
    ∀ (pre suf : List (BitVec 8)),
      sep ∉ pre →
      Pure.splitFirstByte sep (pre ++ suf) =
        (Pure.splitFirstByte sep suf).map (fun p => (pre ++ p.1, p.2))
  | [], suf, _hnot => by
    dsimp only [List.nil_append]
    cases Pure.splitFirstByte sep suf <;> rfl
  | p :: ps, suf, hnot => by
    have hp : p ≠ sep := fun h => hnot (h ▸ List.Mem.head ps)
    have hps : sep ∉ ps := fun h => hnot (List.Mem.tail p h)
    dsimp only [List.cons_append, Pure.splitFirstByte]
    simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]
    rw [splitFirstByte_of_prefix_not_mem sep ps suf hps]
    cases Pure.splitFirstByte sep suf <;> rfl

private theorem mvn_add_rest_len {p r : Nat} (hlt : p + 1 + r < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 p) + BitVec.ofNat 64 (p + 1 + r) = BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  have hp : (BitVec.ofNat 64 p).toNat = p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpr : (BitVec.ofNat 64 (p + 1 + r)).toNat = p + 1 + r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hr : (BitVec.ofNat 64 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnot : (~~~(BitVec.ofNat 64 p)).toNat = 2 ^ 64 - 1 - p := by
    rw [BitVec.toNat_not, hp]
  rw [BitVec.toNat_add, hnot, hpr, hr]
  have hsum : 2 ^ 64 - 1 - p + (p + 1 + r) = 2 ^ 64 + r := by omega
  rw [hsum, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem spliceBytes_length {bs newBs : Bytes} {off len : Nat}
    (hle : off + len ≤ bs.length) (hnew : newBs.length = len) :
    (spliceBytes bs off len newBs).length = bs.length := by
  simp only [spliceBytes, List.length_append, List.length_take, List.length_drop, hnew]
  omega

private theorem memState_wellSized_writeSlice {st : MemState} {s : Slice} {newBs : Bytes}
    (hWs : st.WellSized) (hRes : ∀ o, st.origins[s.origin]? = some (some o) → s.off + s.len ≤ o.ext.len)
    (hLen : newBs.length = s.len) :
    (st.writeSlice s newBs).WellSized := by
  intro i o ho
  dsimp only [MemState.writeSlice, MemState.writeOrigin] at ho ⊢
  by_cases hEq : i = s.origin
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    have hOld := hWs s.origin o ho
    rw [spliceBytes_length (by rw [hOld]; exact hRes o ho) hLen, hOld]
  · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
    exact hWs i o ho

private theorem writeSlice_writeOrigin_same (st : MemState) (oid : OriginId) (bs0 newBs : Bytes)
    (off len : Nat) :
    (st.writeOrigin oid bs0).writeSlice ⟨oid, off, len⟩ newBs =
      st.writeOrigin oid (spliceBytes bs0 off len newBs) := by
  cases st
  simp only [MemState.writeSlice, MemState.writeOrigin, beq_self_eq_true, ↓reduceIte]
  congr 1; funext i
  by_cases h : i = oid <;> simp [h]

private theorem writeSlice_eq_writeOrigin (st : MemState) (oid : OriginId) (off len : Nat)
    (newBs : Bytes) :
    st.writeSlice ⟨oid, off, len⟩ newBs =
      st.writeOrigin oid (spliceBytes (st.bytes oid) off len newBs) := rfl

private theorem spliceBytes_four8 (bs b0 b1 b2 b3 : Bytes)
    (hbs : bs.length = 32) (h0 : b0.length = 8) (h1 : b1.length = 8)
    (h2 : b2.length = 8) :
    spliceBytes (spliceBytes (spliceBytes (spliceBytes bs 0 8 b0) 8 8 b1) 16 8 b2) 24 8 b3 =
      b0 ++ b1 ++ b2 ++ b3 := by
  have s0 : spliceBytes bs 0 8 b0 = b0 ++ bs.drop 8 := by simp [spliceBytes]
  have s1 : spliceBytes (b0 ++ bs.drop 8) 8 8 b1 = b0 ++ b1 ++ bs.drop 16 := by
    unfold spliceBytes
    rw [List.take_left' h0, List.drop_append, h0, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_drop]
  have s2 : spliceBytes (b0 ++ b1 ++ bs.drop 16) 16 8 b2 = b0 ++ b1 ++ b2 ++ bs.drop 24 := by
    have h01 : (b0 ++ b1).length = 16 := by simp [h0, h1]
    unfold spliceBytes
    rw [List.take_left' h01, List.drop_append, h01, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_drop]
  have s3 : spliceBytes (b0 ++ b1 ++ b2 ++ bs.drop 24) 24 8 b3 = b0 ++ b1 ++ b2 ++ b3 := by
    have h012 : (b0 ++ b1 ++ b2).length = 24 := by simp [h0, h1, h2]
    unfold spliceBytes
    rw [List.take_left' h012, List.drop_append, h012, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_drop, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [s0, s1, s2, s3]

private theorem val_encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  rfl

private theorem splitOnce_pack_none (outPtr bsPtr : BitVec 64) (bs0 : Bytes)
    (hbs : bs0.length = 32) :
    ptsTo outPtr .full (spliceBytes bs0 0 8 (leBytes64 0#64)) ⊢
      |==> SplitOnceSlotOwn outPtr bsPtr none := by
  have hEq : spliceBytes bs0 0 8 (leBytes64 0#64) = leBytes64 0#64 ++ bs0.drop 8 := by
    simp [spliceBytes]
  rw [hEq, ptsTo_append (by simp [AsmCore.leBytes64, hbs])]
  have h8 : (leBytes64 0#64).length = 8 := by simp [AsmCore.leBytes64]
  have h24 : (bs0.drop 8).length = 24 := by simp [hbs]
  rw [h8]
  dsimp only [SplitOnceSlotOwn, ptsToU64]
  have hUninit : ptsTo (outPtr + 8#64) .full (bs0.drop 8) ⊢ |==> ptsToUninit (outPtr + 8#64) 24 := by
    simpa [h24] using ptsTo_uninit_of_full (outPtr + 8#64) (bs0.drop 8)
  exact Entails.trans (sepConj_mono_right _ hUninit) (bupd_frame_l _ _)

private theorem splitOnce_pack_some (outPtr bsPtr : BitVec 64) (lhs rhs : List (BitVec 8)) :
    ptsTo outPtr .full
        (leBytes64 bsPtr ++ leBytes64 (BitVec.ofNat 64 lhs.length) ++
          leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1)) ++
          leBytes64 (BitVec.ofNat 64 rhs.length)) ⊢
      |==> SplitOnceSlotOwn outPtr bsPtr (some (lhs, rhs)) := by
  dsimp only [SplitOnceSlotOwn, ptsToU64]
  have hL : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => by simp [AsmCore.leBytes64]
  rw [show leBytes64 bsPtr ++ leBytes64 (BitVec.ofNat 64 lhs.length) ++
      leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1)) ++
      leBytes64 (BitVec.ofNat 64 rhs.length) =
      leBytes64 bsPtr ++ ((leBytes64 (BitVec.ofNat 64 lhs.length) ++
        leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) ++
        leBytes64 (BitVec.ofNat 64 rhs.length)) by simp [List.append_assoc]]
  rw [ptsTo_append (by simp [hL]), hL,
      ptsTo_append (by simp [hL]), List.length_append, hL, hL]
  have ha24 : (outPtr + 8#64) + BitVec.ofNat 64 (8 + 8) = outPtr + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha24]
  exact bupd_intro _

/-- `splitOnceSpaceAtom` satisfies `splitOnceSpaceSpec` (proved via `ProofLib.V4.Shallow`:
    `reaches_materialize_flatSlab`, `reaches_of_regionLiftTerm_noTpidr_bupd`, `mkMem2`
    (`.immut` input + `.mut` 32B `sret` out-slot), `regionLiftTerm_loop`, `wpOps_load_world`,
    and `wpOps_store_world`). -/
theorem split_once_space_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl) :
    AbiCallOk onExit (pl.atomAddr splitOnceSpaceAtom.id) ctx
      (splitOnceSpaceSpec outPtr bsPtr dqBs bs) := by
  have hVen : ctx ⊢ AtomVeneersLoaded splitOnceSpaceAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        dsimp only [splitOnceSpaceAtom, rNvCsgSBH4q8JdHO_13hashbrown_cli16split_once_spaceAtom] at hr
        cases hr
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  have hLower := cliSplitOnceSpace_lowerSound onExit pl ctx envCtx hcode hVen
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [splitOnceSpaceSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = bsPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x8 = outPtr ∧ bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit outPtr 32 ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo bsPtr dqBs bs)))
    (by sep_perm) ?_
  refine Reaches.pure_left ?_
  rintro ⟨hx0, hx1, hx8, hbs_ne0, hbs_lt64, hout_al, hout_nw⟩
  refine reaches_materialize_flatSlab outPtr 32 hout_nw fun sOut hsBase hsLen => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (ptsTo bsPtr dqBs bs ∗ sOut.interp (L := atomIpm))) (by sep_perm) ?_
  let oBs : Origin := ⟨.immut dqBs, ⟨bsPtr, bs.length⟩⟩
  let oOut : Origin := ⟨.mut, ⟨outPtr, 32⟩⟩
  let st0 : MemState := mkMem2 oBs bs oOut sOut.toBytes
  let w0 : WorldState SepProp := ⟨st0, emp⟩
  have hsToLen : sOut.toBytes.length = 32 := by rw [sOut.toBytes_length, hsLen]
  have hWs0 : st0.WellSized := wellSized_mkMem2 rfl hsToLen
  have hnwBs : oBs.ext.NoWrap := by dsimp only [oBs, Extent.NoWrap]; omega
  have hnwOut : oOut.ext.NoWrap := hout_nw
  have hbs_lt : bs.length < 2 ^ 64 := by omega
  let entryPre : List Val → WorldState SepProp → Prop :=
    fun args w =>
      args = [.int .w64 bsPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 outPtr] ∧
      w = w0
  refine reaches_of_regionLiftTerm_noTpidr_bupd (stSpec := sepPropState)
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], exits := [] })
    (pre := entryPre) (exitPost := fun _ _ _ => False)
    rfl rfl rfl hsp hcap hLower ?_ fun ab => ?_
  · refine Entails.trans ?_ (sepExists_intro (fun w => ⌜entryPre (readCallConvArgs cliSplitOnceSpace_cc rb) w⌝ ∗
      interpWorld (L := atomIpm) sepPropState w) w0)
    refine pure_sepConj_intro_left ⟨?_, rfl⟩ ?_
    · change [Val.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] = _
      simp [hx0, hx1, hx8]
    · rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
      change (ptsTo bsPtr dqBs bs ∗ ptsTo sOut.base .full sOut.toBytes) ⊢ _
      rw [hsBase]; exact Entails.rfl
  · intro args w F ⟨hArgs, hw⟩ _hExit
    subst hArgs; subst hw
    have hCloseNone : ∀ (F' : SepProp),
        Pure.splitFirstByte 0x20#8 bs = none →
        (interpWorld (L := atomIpm) sepPropState
          (w0.withMem (w0.mem.writeSlice ⟨1, 0, 8⟩ (Val.encodeLE .w64 (.int .w64 0#64)))) ∗ F') ⊢
          |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliSplitOnceSpace_cc rb' = []⌝ -∗
            (ptsTo bsPtr dqBs bs ∗ SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 bs))) := by
      intro F' hNone
      rw [hNone, val_encodeLE_w64]
      refine Entails.trans (sepConj_drop_right _ F') ?_
      rw [interpWorld_atom_eq, sepPropState_interp]
      dsimp only [WorldState.withMem, w0]
      rw [sepConj_emp]
      change (ptsTo bsPtr dqBs bs ∗ (ptsTo outPtr .full (spliceBytes sOut.toBytes 0 8 (leBytes64 0#64)) ∗ emp)) ⊢ _
      rw [sepConj_emp]
      refine Entails.trans (sepConj_mono_right _ (splitOnce_pack_none outPtr bsPtr sOut.toBytes hsToLen)) ?_
      refine Entails.trans (bupd_frame_l _ _) (bupd_mono (retPost_intro fun _ _ => Entails.rfl))
    have hWrOut : ∀ off, off + 8 ≤ 32 → Writable st0.origins ⟨1, off, 8⟩ := fun off hle =>
      ⟨oOut, rfl, rfl, hnwOut, by dsimp only [oOut]; omega⟩
    have hResOut : ∀ off, off + 8 ≤ 32 →
        Resolves st0.origins (outPtr + BitVec.ofNat 64 off) 8 ⟨1, off, 8⟩ := fun off hle =>
      ⟨rfl, oOut, rfl, hnwOut, by dsimp only [oOut]; omega, rfl⟩
    wp_l2_steps
    wp_erased_split hEmpty
    · -- `bs.length = 0`: block 4 stores 0 at `outPtr` and returns.
      have hNil : bs = [] := by
        have h0 : BitVec.ofNat 64 bs.length = 0#64 := by simpa using hEmpty
        have ht := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht
        exact List.eq_nil_of_length_eq_zero ht
      wp_l2_steps
      refine wpOps_store_world (s := ⟨1, 0, 8⟩) rfl (hWrOut 0 (by decide))
        (by simpa using hResOut 0 (by decide)) hWs0 ?_
      wp_erased_steps
      exact hCloseNone F (by rw [hNil]; rfl)
    · -- `bs.length > 0`: enter block 1 -> block 2 loop via `regionLiftTerm_loop`.
      have hPos : 0 < bs.length := by
        have hne : BitVec.ofNat 64 bs.length ≠ 0#64 := by simpa using hEmpty
        apply Classical.byContradiction; intro h0
        apply hne; have : bs.length = 0 := by omega
        rw [this]
      wp_l2_steps
      let loopInv : List Val → WorldState SepProp → Prop :=
        fun largs lw =>
          ∃ i : Nat, i < bs.length ∧
            largs = [.int .w64 bsPtr, .int .w64 (BitVec.ofNat 64 bs.length),
                     .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 i)] ∧
            lw = w0 ∧
            0x20#8 ∉ bs.take i
      let loopMeas : List Val → WorldState SepProp → Nat :=
        fun largs _ =>
          match largs with
          | [_, _, _, .int .w64 idx] => bs.length - idx.toNat
          | _ => 0
      have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          cliSplitOnceSpace_l2 ab
          (fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliSplitOnceSpace_cc rb' = rets⌝ -∗
            (ptsTo bsPtr dqBs bs ∗ SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 bs))))
          (fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliSplitOnceSpace_cc rb' = rets⌝ -∗
            (ptsTo bsPtr dqBs bs ∗ SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 bs))))
          (fun out _ => onExit out) sepPropState
          { entry := 2, bodyBlocks := [2, 3, 4, 5, 6, 7, 8, 9], exits := [] }
          loopInv (fun _ _ _ => False) := by
        refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m => ?_
        intro largs lw F' ⟨⟨i, hiLt, hLargs, hLw, hNotMem⟩, hMeas⟩ hBack
        subst hLargs; subst hLw
        have hiLt64 : i < 2 ^ 64 := by omega
        have hMeasEq : m = bs.length - i := by
          have := hMeas
          dsimp only [loopMeas] at this
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt64] at this
          exact this.symm
        wp_l2_steps
        refine wpOps_load_world (s := ⟨0, i, 1⟩) (o := oBs) rfl rfl
          (resolves_origin_byte (oid := 0) (o := oBs) rfl hnwBs hiLt) hWs0 ?_
        have hReadI : st0.readSlice ⟨0, i, 1⟩ = [bs[i]] := drop_take_one_eq hiLt
        rw [hReadI, val_decodeLE_w8_singleton]
        wp_erased_steps
        wp_erased_split hSpace
        · -- Found `0x20#8` at index `i`: `b5` -> `b7` -> `b9`, store 4 `u64`s via `wpOps_store_world`!
          have hbSpace : bs[i] = 0x20#8 := u8_eq_of_zext32_eq (by simpa using hSpace)
          have hSplitEq : Pure.splitFirstByte 0x20#8 bs = some (bs.take i, bs.drop (i + 1)) := by
            conv => lhs; rw [← List.take_append_drop i bs, List.drop_eq_getElem_cons hiLt]
            rw [splitFirstByte_of_prefix_not_mem 0x20#8 (bs.take i) (bs[i] :: bs.drop (i + 1)) hNotMem]
            simp [Pure.splitFirstByte, hbSpace]
          have hNeLen : BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 i := by
            intro hEq
            have ht := congrArg BitVec.toNat hEq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt64] at ht
            omega
          have hUle : (BitVec.ofNat 64 i).ule (BitVec.ofNat 64 bs.length) = true := by
            simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt64,
              Nat.mod_eq_of_lt hbs_lt, Nat.le_of_lt hiLt]
          wp_l2_steps
          -- `wp_l2_steps` on `b5` already folded `i ≤ bs.length` and jumped to `b7`.
          wp_l2_steps
          wp_erased_split hEqLen
          · exfalso; exact hNeLen (by simpa using hEqLen)
          · -- Enters `b9`: 4 `wpOps_store_world` stores to Origin 1 at offsets `0, 8, 16, 24`!
            have hWsStep : ∀ (st : MemState) (off : Nat) (v : Val),
                st.origins = st0.origins → st.WellSized → off + 8 ≤ 32 →
                (st.writeSlice ⟨1, off, 8⟩ (Val.encodeLE .w64 v)).WellSized := by
              intro st off v hOr hW hle
              refine memState_wellSized_writeSlice hW (fun o ho => ?_) (Val.encodeLE_length .w64 v)
              rw [hOr] at ho; simp [st0, mkMem2] at ho; subst ho; dsimp only [oOut]; omega
            wp_l2_steps
            refine wpOps_store_world (s := ⟨1, 0, 8⟩) rfl (hWrOut 0 (by decide))
              (by simpa using hResOut 0 (by decide)) hWs0 ?_
            wp_erased_steps
            refine wpOps_store_world (s := ⟨1, 8, 8⟩) rfl (hWrOut 8 (by decide))
              (hResOut 8 (by decide)) (hWsStep _ 0 _ rfl hWs0 (by decide)) ?_
            wp_erased_steps
            refine wpOps_store_world (s := ⟨1, 16, 8⟩) rfl (hWrOut 16 (by decide))
              (hResOut 16 (by decide)) (hWsStep _ 8 _ rfl (hWsStep _ 0 _ rfl hWs0 (by decide)) (by decide)) ?_
            wp_erased_steps
            refine wpOps_store_world (s := ⟨1, 24, 8⟩)
              (by dsimp only [envGet, Val.as64]; rw [BitVec.add_assoc]; rfl)
              (hWrOut 24 (by decide)) (hResOut 24 (by decide))
              (hWsStep _ 16 _ rfl (hWsStep _ 8 _ rfl (hWsStep _ 0 _ rfl hWs0 (by decide)) (by decide)) (by decide)) ?_
            wp_erased_steps
            refine Entails.trans (sepConj_drop_right _ F') ?_
            rw [interpWorld_atom_eq, sepPropState_interp]
            dsimp only [WorldState.withMem, w0]
            rw [sepConj_emp, hSplitEq]
            have hLenTake : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hiLt)
            have hLenDrop : (bs.drop (i + 1)).length = bs.length - (i + 1) := List.length_drop
            have hRhsPtr : bsPtr + BitVec.ofNat 64 i + 1#64 = bsPtr + BitVec.ofNat 64 (i + 1) :=
              bv64_ofNat_add_one bsPtr i
            have hRhsLen : ~~~(BitVec.ofNat 64 i) + BitVec.ofNat 64 bs.length =
                BitVec.ofNat 64 (bs.length - (i + 1)) := by
              have hSum : i + 1 + (bs.length - (i + 1)) = bs.length := by omega
              simpa [hSum] using mvn_add_rest_len (p := i) (r := bs.length - (i + 1)) (by omega)
            have hFinalBytes :
                spliceBytes (spliceBytes (spliceBytes (spliceBytes sOut.toBytes 0 8 (leBytes64 bsPtr))
                  8 8 (leBytes64 (BitVec.ofNat 64 i)))
                  16 8 (leBytes64 (bsPtr + BitVec.ofNat 64 i + 1#64)))
                  24 8 (leBytes64 (~~~BitVec.ofNat 64 i + BitVec.ofNat 64 bs.length)) =
                leBytes64 bsPtr ++ leBytes64 (BitVec.ofNat 64 (bs.take i).length) ++
                  leBytes64 (bsPtr + BitVec.ofNat 64 ((bs.take i).length + 1)) ++
                  leBytes64 (BitVec.ofNat 64 (bs.drop (i + 1)).length) := by
              rw [spliceBytes_four8 sOut.toBytes _ _ _ _ hsToLen
                (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64])
                (by simp [AsmCore.leBytes64]),
                hLenTake, hLenDrop, hRhsPtr, hRhsLen]
            have hStEq :
                ((((st0.writeSlice ⟨1, 0, 8⟩ (leBytes64 bsPtr)).writeSlice
                    ⟨1, 8, 8⟩ (leBytes64 (BitVec.ofNat 64 i))).writeSlice
                    ⟨1, 16, 8⟩ (leBytes64 (bsPtr + BitVec.ofNat 64 i + 1#64))).writeSlice
                    ⟨1, 24, 8⟩ (leBytes64 (~~~BitVec.ofNat 64 i + BitVec.ofNat 64 bs.length))) =
                  st0.writeOrigin 1 (spliceBytes (spliceBytes (spliceBytes (spliceBytes sOut.toBytes
                    0 8 (leBytes64 bsPtr)) 8 8 (leBytes64 (BitVec.ofNat 64 i)))
                    16 8 (leBytes64 (bsPtr + BitVec.ofNat 64 i + 1#64)))
                    24 8 (leBytes64 (~~~BitVec.ofNat 64 i + BitVec.ofNat 64 bs.length))) := by
              rw [writeSlice_eq_writeOrigin (st := st0), writeSlice_writeOrigin_same,
                writeSlice_writeOrigin_same, writeSlice_writeOrigin_same]; rfl
            rw [hStEq]
            change (ptsTo bsPtr dqBs bs ∗ (ptsTo outPtr .full _ ∗ emp)) ⊢ _
            rw [sepConj_emp, hFinalBytes]
            refine Entails.trans (sepConj_mono_right _ (splitOnce_pack_some outPtr bsPtr _ _)) ?_
            exact Entails.trans (bupd_frame_l _ _) (bupd_mono (retPost_intro fun _ _ => Entails.rfl))
        · -- `bs[i] ≠ 0x20#8`: enter `b3`, increment `i + 1`.
          have hbNe : bs[i] ≠ 0x20#8 := by
            intro h; rw [h] at hSpace; revert hSpace; decide
          have hNotMemNext : 0x20#8 ∉ bs.take (i + 1) := by
            rw [List.take_add_one, List.getElem?_eq_getElem hiLt, Option.toList_some]
            intro hm
            rcases List.mem_append.mp hm with hm1 | hm2
            · exact hNotMem hm1
            · simp only [List.mem_singleton] at hm2
              exact hbNe hm2.symm
          have hIdxNext : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
            rw [BitVec.ofNat_add]
          wp_l2_steps
          wp_erased_split hMore
          · -- `i + 1 ≠ bs.length`, so `i + 1 < bs.length`: back-edge to `b2`!
            have hiNextLt : i + 1 < bs.length := by
              have hne : BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 (i + 1) := by
                simpa [hIdxNext] using hMore
              apply Classical.byContradiction; intro hge
              apply hne; congr 1; omega
            have hMeasLt : loopMeas
                [.int .w64 bsPtr, .int .w64 (BitVec.ofNat 64 bs.length),
                 .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 i + 1#64)] w0 < m := by
              dsimp only [loopMeas]
              rw [hIdxNext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
              omega
            exact hBack 2 _ w0 (by simp)
              (Or.inl ⟨rfl, ⟨i + 1, hiNextLt, by rw [hIdxNext], rfl, hNotMemNext⟩, hMeasLt⟩)
          · -- `i + 1 = bs.length`: `0x20#8 ∉ bs`, enter `b4` and store 0!
            have hiNextEq : i + 1 = bs.length := by
              have hEq : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (i + 1) := by
                simpa [hIdxNext] using hMore
              have ht := congrArg BitVec.toNat hEq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at ht
              omega
            have hNone : Pure.splitFirstByte 0x20#8 bs = none := by
              have hNotAll : 0x20#8 ∉ bs := by
                simpa [hiNextEq, List.take_length] using hNotMemNext
              have hSp := splitFirstByte_of_prefix_not_mem 0x20#8 bs [] hNotAll
              simpa [Pure.splitFirstByte] using hSp
            wp_l2_steps
            refine wpOps_store_world (s := ⟨1, 0, 8⟩) rfl (hWrOut 0 (by decide))
              (by simpa using hResOut 0 (by decide)) hWs0 ?_
            wp_erased_steps
            exact hCloseNone F' hNone
      exact hLoop [.int .w64 bsPtr, .int .w64 (BitVec.ofNat 64 bs.length),
                   .int .w64 outPtr, .int .w64 0#64] w0 F
        ⟨0, hPos, rfl, rfl, by simp⟩
        (fun _ _ _ hm _ => by cases hm)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli16split_once_space"]
theorem split_once_space_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl) :
    AbiCallOk onExit (pl.symAddr splitOnceSpaceSym) ctx
      (splitOnceSpaceSpec outPtr bsPtr dqBs bs) := by
  rw [hpl.sym_split_once_space]
  exact split_once_space_atom_ok outPtr bsPtr dqBs bs hcode

/-! ## 5. `parse_decimal_u64` (`parseDecimalU64Atom`, `@[fn_spec]`) -/

private def decimalStep (acc : Nat) (b : BitVec 8) : Option Nat :=
  if 0x30#8 ≤ b && b ≤ 0x39#8 then
    some (acc * 10 + (b.toNat - 0x30))
  else none

private def parseDecimalLoop (acc : BitVec 64) : List (BitVec 8) → Option (BitVec 64)
  | [] => some acc
  | b :: rest =>
    if 0x30#8 ≤ b && b ≤ 0x39#8 then
      let next := acc.toNat * 10 + (b.toNat - 0x30)
      if next < 2 ^ 64 then
        parseDecimalLoop (BitVec.ofNat 64 next) rest
      else none
    else none

private theorem foldlM_decimalStep_ge (acc : Nat) (rest : List (BitVec 8)) :
    ∀ {n : Nat}, List.foldlM decimalStep acc rest = some n → acc ≤ n := by
  induction rest generalizing acc with
  | nil =>
    intro n h; injection h with h'; omega
  | cons b rest' ih =>
    intro n h
    change (decimalStep acc b >>= fun y => List.foldlM decimalStep y rest') = some n at h
    unfold decimalStep at h
    split at h
    · change List.foldlM decimalStep (acc * 10 + (b.toNat - 0x30)) rest' = some n at h
      have hge := ih _ h; omega
    · cases h

private theorem parseDecimalLoop_eq_foldlM (acc : BitVec 64) (rest : List (BitVec 8)) :
    (match List.foldlM decimalStep acc.toNat rest with
     | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
     | none => none) = parseDecimalLoop acc rest := by
  induction rest generalizing acc with
  | nil =>
    change (if acc.toNat < 2 ^ 64 then some (BitVec.ofNat 64 acc.toNat) else none) = some acc
    simp only [acc.isLt, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | cons b rest' ih =>
    dsimp only [parseDecimalLoop]
    change (match (decimalStep acc.toNat b >>= fun y => List.foldlM decimalStep y rest') with
            | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
            | none => none) = _
    unfold decimalStep
    by_cases hdig : (0x30#8 ≤ b && b ≤ 0x39#8) = true
    · simp only [hdig, ↓reduceIte]
      change (match List.foldlM decimalStep (acc.toNat * 10 + (b.toNat - 0x30)) rest' with
              | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
              | none => none) = _
      by_cases hlt : acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64
      · simp only [hlt, ↓reduceIte]
        have hmod : (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))).toNat =
            acc.toNat * 10 + (b.toNat - 0x30) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [← ih (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))), hmod]
      · simp only [hlt, ↓reduceIte]
        cases hfm : List.foldlM decimalStep (acc.toNat * 10 + (b.toNat - 0x30)) rest' with
        | none => rfl
        | some n =>
          have hge := foldlM_decimalStep_ge _ _ hfm
          have hnot : ¬ n < 2 ^ 64 := by omega
          simp only [hnot, ↓reduceIte]
    · have hdig_f : (0x30#8 ≤ b && b ≤ 0x39#8) = false := Bool.eq_false_iff.mpr hdig
      simp only [hdig_f, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem parseDecimalU64_cons_eq_loop (b : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.parseDecimalU64 (b :: rest) = parseDecimalLoop 0#64 (b :: rest) := by
  unfold Arm64.parseDecimalU64 Arm64.parseDecimalUInt Arm64.parseDecimalNat
  dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  exact parseDecimalLoop_eq_foldlM 0#64 (b :: rest)

private theorem subDigit32_toNat (b : BitVec 8) :
    (BitVec.zeroExtend 32 b - 0x30#32).toNat = (b.toNat + (2 ^ 32 - 48)) % 2 ^ 32 := by
  have hb32 : b.toNat < 2 ^ 32 := by have := b.isLt; omega
  rw [BitVec.toNat_sub, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hb32, show (0x30#32).toNat = 48 from rfl, Nat.add_comm (2 ^ 32 - 48)]

private theorem isDigit_false_of_gt9 (b : BitVec 8)
    (hhi : 9 < (BitVec.zeroExtend 32 b - 0x30#32).toNat) :
    (0x30#8 ≤ b && b ≤ 0x39#8) = false := by
  rw [subDigit32_toNat] at hhi
  have hb256 : b.toNat < 256 := b.isLt
  apply Bool.eq_false_iff.mpr
  intro hboth
  rcases Bool.and_eq_true_iff.mp hboth with ⟨hle1, hle2⟩
  have h1 : 0x30 ≤ b.toNat := by simpa [BitVec.le_def] using hle1
  have h2 : b.toNat ≤ 0x39 := by simpa [BitVec.le_def] using hle2
  have hsum : b.toNat + (2 ^ 32 - 48) = 2 ^ 32 + (b.toNat - 48) := by omega
  have hmod : (2 ^ 32 + (b.toNat - 48)) % 2 ^ 32 = b.toNat - 48 := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsum, hmod] at hhi
  omega

private theorem isDigit_true_and_uxtb_of_le9 (b : BitVec 8)
    (hle9 : (BitVec.zeroExtend 32 b - 0x30#32).toNat ≤ 9) :
    (0x30#8 ≤ b && b ≤ 0x39#8) = true ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 8
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32)))).toNat = b.toNat - 0x30 := by
  rw [subDigit32_toNat] at hle9
  have hb256 : b.toNat < 256 := b.isLt
  have hge30 : 0x30 ≤ b.toNat := by
    apply Classical.byContradiction; intro hlt30
    have hlt : b.toNat + (2 ^ 32 - 48) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hle9; omega
  have hsum : b.toNat + (2 ^ 32 - 48) = 2 ^ 32 + (b.toNat - 48) := by omega
  have hmod : (2 ^ 32 + (b.toNat - 48)) % 2 ^ 32 = b.toNat - 48 := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsum, hmod] at hle9
  have hle39 : b.toNat ≤ 0x39 := by omega
  refine ⟨?_, ?_⟩
  · apply Bool.and_eq_true_iff.mpr
    exact ⟨by simpa [BitVec.le_def] using hge30, by simpa [BitVec.le_def] using hle39⟩
  · have hd32 : (BitVec.zeroExtend 32 b - 0x30#32).toNat = b.toNat - 48 := by
      rw [subDigit32_toNat, hsum, hmod]
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hd32,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem mul10_shift_toNat_of_lt (acc : BitVec 64) (hlt : acc.toNat * 10 < 2 ^ 64) :
    (((acc + (acc <<< 2)) <<< 1)).toNat = acc.toNat * 10 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have hsh2 : acc.toNat <<< 2 = acc.toNat * 4 := Nat.shiftLeft_eq acc.toNat 2
  have h4 : acc.toNat * 4 < 2 ^ 64 := by omega
  have h5 : acc.toNat + acc.toNat * 4 < 2 ^ 64 := by omega
  rw [hsh2, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5, Nat.shiftLeft_eq]
  have h10 : (acc.toNat + acc.toNat * 4) * 2 ^ 1 = acc.toNat * 10 := by omega
  rw [h10, Nat.mod_eq_of_lt hlt]

/-- AAPCS64 contract for `hashbrown_cli::parse_decimal_u64(bsPtr, bs.length) -> Option<u64>`. -/
@[expose] def parseDecimalU64Spec (bsPtr : BitVec 64) (dqBs : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      bsPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs
  post := fun _ rb' =>
    ⌜match Arm64.parseDecimalU64 bs with
      | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo bsPtr dqBs bs

#derive_abi_frames parseDecimalU64Spec

/-- `parseDecimalU64Atom` satisfies `parseDecimalU64Spec` (proved via `ProofLib.V4.Shallow`:
    `abiCallOk_of_regionLiftTerm_noTpidr_noAllocas`, `mkMem1` immutable origin,
    `regionLiftTerm_loop`, `wpOps_load_world`, and `wp_arm64_isaRaw`). -/
theorem parse_decimal_u64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl) :
    AbiCallOk onExit (pl.atomAddr parseDecimalU64Atom.id) ctx
      (parseDecimalU64Spec bsPtr dqBs bs) := by
  have hVen : ctx ⊢ AtomVeneersLoaded parseDecimalU64Atom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        dsimp only [parseDecimalU64Atom, rNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64Atom] at hr
        cases hr
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  have hLower := cliParseDecimalU64_lowerSound onExit pl ctx envCtx hcode hVen
  let oBs : Origin := ⟨.immut dqBs, ⟨bsPtr, bs.length⟩⟩
  let st0 : MemState := mkMem1 oBs bs
  let w0 : WorldState SepProp := ⟨st0, emp⟩
  have hWs : st0.WellSized := wellSized_mkMem1 rfl
  let entryPre : MachineRegs → List Val → WorldState SepProp → Prop :=
    fun _ args w =>
      args = [.int .w64 bsPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
      w = w0 ∧ bsPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64
  refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (stSpec := sepPropState)
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], exits := [] })
    (pre := entryPre) (exitPost := fun _ _ _ => False)
    rfl rfl rfl (Nat.le_refl 0) hLower ?_ fun rb ab => ?_
  · intro rb
    dsimp only [parseDecimalU64Spec]
    apply pure_sepConj_elim_left
    rintro ⟨hx0, hx1, hnw, hlt⟩
    refine Entails.trans ?_ (sepExists_intro (fun w => ⌜entryPre rb (readCallConvArgs cliParseDecimalU64_cc rb) w⌝ ∗
      interpWorld (L := atomIpm) sepPropState w) w0)
    refine pure_sepConj_intro_left ⟨?_, rfl, hnw, hlt⟩ ?_
    · change [Val.int .w64 rb.x0, .int .w64 rb.x1] = _
      simp [hx0, hx1]
    · rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, sepConj_emp]
      exact Entails.rfl
  · intro args w F ⟨hArgs, hw, hnwBs, hbs_lt⟩ _hExit
    subst hArgs; subst hw
    have hClose : ∀ (F' : SepProp) (r0 r1 : BitVec 64),
        (match Arm64.parseDecimalU64 bs with
         | some v => r0 = 1#64 ∧ r1 = v
         | none => r0 = 0#64) →
        (interpWorld (L := atomIpm) sepPropState w0 ∗ F') ⊢
          ∀ₛ rb' : MachineRegs,
            ⌜readCallConvRets cliParseDecimalU64_cc rb' = [.int .w64 r0, .int .w64 r1]⌝ -∗
            (parseDecimalU64Spec bsPtr dqBs bs).post rb rb' := by
      intro F' r0 r1 hMatch
      refine Entails.trans (Q := ptsTo bsPtr dqBs bs) (by
          change (interpWorld (L := atomIpm) sepPropState w0 ∗ F') ⊢ _
          rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, sepConj_emp]
          exact sepConj_drop_right _ F') ?_
      refine retPost_intro fun rb' hrb' => ?_
      have h01 : rb'.x0 = r0 ∧ rb'.x1 = r1 := by
        change [Val.int .w64 rb'.x0, .int .w64 rb'.x1] = [.int .w64 r0, .int .w64 r1] at hrb'
        exact ⟨by injection (List.cons.inj hrb').1,
               by injection (List.cons.inj (List.cons.inj hrb').2).1⟩
      dsimp only [parseDecimalU64Spec]
      exact pure_sepConj_intro_left (by rw [h01.1, h01.2]; exact hMatch) Entails.rfl
    wp_l2_steps
    wp_erased_split hEmpty
    · -- `bs.length = 0`: enters `b8` returning `[0#64, _]`.
      have hNil : bs = [] := by
        have h0 : BitVec.ofNat 64 bs.length = 0#64 := by simpa using hEmpty
        have ht := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht
        exact List.eq_nil_of_length_eq_zero ht
      wp_l2_steps
      wp_l2_steps
      exact hClose F _ _ (by rw [hNil]; rfl)
    · -- `bs.length > 0`: enters `b1` -> `b2` loop via `regionLiftTerm_loop`.
      have hPos : 0 < bs.length := by
        have hne : BitVec.ofNat 64 bs.length ≠ 0#64 := by simpa using hEmpty
        apply Classical.byContradiction; intro h0
        apply hne; have : bs.length = 0 := by omega
        rw [this]
      have hParseInit : Arm64.parseDecimalU64 bs = parseDecimalLoop 0#64 bs := by
        cases hBs : bs with
        | nil => simp [hBs] at hPos
        | cons b rest => exact parseDecimalU64_cons_eq_loop b rest
      wp_l2_steps
      let loopInv : List Val → WorldState SepProp → Prop :=
        fun largs lw =>
          ∃ (i : Nat) (acc : BitVec 64), i ≤ bs.length ∧
            largs = [.int .w64 (bsPtr + BitVec.ofNat 64 i),
                     .int .w64 acc,
                     .int .w64 (BitVec.ofNat 64 (bs.length - i)),
                     .int .w64 10#64] ∧
            lw = w0 ∧
            Arm64.parseDecimalU64 bs = parseDecimalLoop acc (bs.drop i)
      let loopMeas : List Val → WorldState SepProp → Nat :=
        fun largs _ =>
          match largs with
          | [_, _, .int .w64 rem, _] => rem.toNat
          | _ => 0
      have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          cliParseDecimalU64_l2 ab
          (fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliParseDecimalU64_cc rb' = rets⌝ -∗
            (parseDecimalU64Spec bsPtr dqBs bs).post rb rb')
          (fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliParseDecimalU64_cc rb' = rets⌝ -∗
            (parseDecimalU64Spec bsPtr dqBs bs).post rb rb')
          (fun out _ => onExit out) sepPropState
          { entry := 2, bodyBlocks := [2, 3, 4, 5, 6, 7, 8, 9], exits := [] }
          loopInv (fun _ _ _ => False) := by
        refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m => ?_
        intro largs lw F' ⟨⟨i, acc, hiLe, hLargs, hLw, hParseEq⟩, hMeas⟩ hBack
        subst hLargs; subst hLw
        have hRemLt : bs.length - i < 2 ^ 64 := by omega
        have hMeasEq : m = bs.length - i := by
          have := hMeas
          dsimp only [loopMeas] at this
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this
          exact this.symm
        wp_l2_steps
        wp_erased_split hDone
        · -- `rem = 0` (`i = bs.length`): enters `b9` returning `[1#64, acc]`.
          have hiEq : i = bs.length := by
            have h0 : BitVec.ofNat 64 (bs.length - i) = 0#64 := by simpa using hDone
            have ht := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at ht
            change bs.length - i = 0 at ht
            omega
          have hSome : Arm64.parseDecimalU64 bs = some acc := by
            rw [hParseEq, hiEq, List.drop_length]; rfl
          wp_l2_steps
          exact hClose F' 1#64 acc (by rw [hSome]; exact ⟨rfl, rfl⟩)
        · -- `i < bs.length`: enter `b3`, load `bs[i]` via `wpOps_load_world`.
          have hiLt : i < bs.length := by
            have hne : BitVec.ofNat 64 (bs.length - i) ≠ 0#64 := by simpa using hDone
            apply Classical.byContradiction; intro hge
            apply hne; have : bs.length - i = 0 := by omega
            rw [this]
          wp_l2_steps
          refine wpOps_load_world (s := ⟨0, i, 1⟩) (o := oBs) rfl rfl
            (resolves_origin_byte (oid := 0) (o := oBs) rfl hnwBs hiLt) hWs ?_
          have hReadI : st0.readSlice ⟨0, i, 1⟩ = [bs[i]] := drop_take_one_eq hiLt
          rw [hReadI, val_decodeLE_w8_singleton]
          wp_erased_steps
          wp_erased_split hBadDigit
          · -- Non-digit: enters `b7` -> `b8` returning `[0#64, _]`.
            have hGt9 : 9 < (BitVec.zeroExtend 32 bs[i] - 0x30#32).toNat := by
              simpa [BitVec.ult] using hBadDigit
            have hNotDig := isDigit_false_of_gt9 bs[i] hGt9
            have hNone : Arm64.parseDecimalU64 bs = none := by
              rw [hParseEq, List.drop_eq_getElem_cons hiLt]
              simp [parseDecimalLoop, hNotDig]
            wp_l2_steps
            wp_l2_steps
            exact hClose F' _ _ (by rw [hNone]; simp)
          · -- Valid digit: enters `b4`; `wp_l2_steps` steps `UMULH` automatically!
            have hLe9 : (BitVec.zeroExtend 32 bs[i] - 0x30#32).toNat ≤ 9 := by
              have hnot : ¬ (9 < (BitVec.zeroExtend 32 bs[i] - 0x30#32).toNat) := by
                simpa [BitVec.ult] using hBadDigit
              omega
            obtain ⟨hIsDig, hDigVal⟩ := isDigit_true_and_uxtb_of_le9 bs[i] hLe9
            have hUmulhLt : acc.toNat * 10 / 2 ^ 64 < 2 ^ 64 := by
              have := acc.isLt; omega
            wp_l2_steps
            wp_erased_split hMulOvf
            · -- `acc * 10 ≥ 2^64` (mul overflow): enters `b8` returning `[0#64, _]`.
              have hMulGe : ¬ (acc.toNat * 10 < 2 ^ 64) := by
                intro hlt
                have hdiv : acc.toNat * (10#64).toNat / 2 ^ W.w64.bits = 0 :=
                  Nat.div_eq_of_lt hlt
                rw [hdiv] at hMulOvf
                simp at hMulOvf
              have hNone : Arm64.parseDecimalU64 bs = none := by
                rw [hParseEq, List.drop_eq_getElem_cons hiLt]
                simp only [parseDecimalLoop, hIsDig, ↓reduceIte]
                have hge : ¬ (acc.toNat * 10 + (bs[i].toNat - 0x30) < 2 ^ 64) := by omega
                simp [hge]
              wp_l2_steps
              exact hClose F' _ _ (by rw [hNone]; simp)
            · -- `acc * 10 < 2^64`: enters `b5`, checks add overflow.
              have hMulLt : acc.toNat * 10 < 2 ^ 64 := by
                apply Classical.byContradiction; intro hge
                have hPosDiv : 0 < acc.toNat * 10 / 2 ^ 64 := by omega
                have hNe : BitVec.ofNat W.w64.bits (acc.toNat * (10#64).toNat / 2 ^ W.w64.bits) ≠ 0#64 :=
                  bv64_ofNat_ne_zero hPosDiv hUmulhLt
                have hbeq : (0#64 == BitVec.ofNat W.w64.bits
                    (acc.toNat * (10#64).toNat / 2 ^ W.w64.bits)) = false :=
                  beq_false_of_ne (Ne.symm hNe)
                rw [hbeq] at hMulOvf
                simp at hMulOvf
              have hMul10 := mul10_shift_toNat_of_lt acc hMulLt
              let d64 := BitVec.zeroExtend 64 (BitVec.truncate 8
                (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 bs[i] - 0x30#32)))
              let mul10 := (acc + (acc <<< 2)) <<< 1
              wp_l2_steps
              wp_erased_split hNoAddOvf
              · -- No add overflow: `next < 2^64`, jump back to `b2` with `i + 1`!
                have hNextLt : acc.toNat * 10 + (bs[i].toNat - 0x30) < 2 ^ 64 := by
                  have hNoOvf : ¬ (2 ^ 64 ≤ mul10.toNat + d64.toNat) := by
                    intro hovf
                    have hT : evalOvfPred OvfPred.addU W.w64 mul10 d64 = true := by
                      simp only [evalOvfPred, W.bits, decide_eq_true_eq]
                      omega
                    change (BitVec.zeroExtend 64
                      (if (!evalOvfPred OvfPred.addU W.w64 mul10 d64) = true then 0#32 else 1#32) &&&
                      1#64 == 0#64) = true at hNoAddOvf
                    rw [hT] at hNoAddOvf
                    simp at hNoAddOvf
                  dsimp only [mul10, d64] at hNoOvf
                  rw [hMul10, hDigVal] at hNoOvf
                  omega
                have hAccNext : mul10 + d64 = BitVec.ofNat 64 (acc.toNat * 10 + (bs[i].toNat - 0x30)) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNextLt]
                  dsimp only [mul10, d64]
                  rw [hMul10, hDigVal, Nat.mod_eq_of_lt hNextLt]
                have hNextParse : Arm64.parseDecimalU64 bs =
                    parseDecimalLoop (mul10 + d64) (bs.drop (i + 1)) := by
                  rw [hParseEq, List.drop_eq_getElem_cons hiLt]
                  simp only [parseDecimalLoop, hIsDig, ↓reduceIte, hNextLt, hAccNext]
                have hSubEq : BitVec.ofNat 64 (bs.length - i) - 1#64 =
                    BitVec.ofNat 64 (bs.length - (i + 1)) := by
                  rw [bv64_ofNat_sub_one (by omega), Nat.sub_sub]
                have hRemNextLt : bs.length - (i + 1) < 2 ^ 64 := by omega
                have hMeasLt : loopMeas
                    [.int .w64 (bsPtr + BitVec.ofNat 64 i + 1#64),
                     .int .w64 (mul10 + d64),
                     .int .w64 (BitVec.ofNat 64 (bs.length - i) - 1#64),
                     .int .w64 10#64] w0 < m := by
                  dsimp only [loopMeas]
                  rw [hSubEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemNextLt]
                  omega
                exact hBack 2 _ w0 (by simp) (Or.inl ⟨rfl, ⟨i + 1, mul10 + d64, by omega, by
                  rw [bv64_ofNat_add_one, hSubEq], rfl, hNextParse⟩, hMeasLt⟩)
              · -- Add overflow: enters `b6` -> `b8` returning `[0#64, _]`.
                have hNextGe : ¬ (acc.toNat * 10 + (bs[i].toNat - 0x30) < 2 ^ 64) := by
                  intro hlt
                  have hF : evalOvfPred OvfPred.addU W.w64 mul10 d64 = false := by
                    simp only [evalOvfPred, W.bits, decide_eq_false_iff_not]
                    dsimp only [mul10, d64]
                    rw [hMul10, hDigVal]
                    omega
                  change (BitVec.zeroExtend 64
                    (if (!evalOvfPred OvfPred.addU W.w64 mul10 d64) = true then 0#32 else 1#32) &&&
                    1#64 == 0#64) = false at hNoAddOvf
                  rw [hF] at hNoAddOvf
                  simp at hNoAddOvf
                have hNone : Arm64.parseDecimalU64 bs = none := by
                  rw [hParseEq, List.drop_eq_getElem_cons hiLt]
                  simp [parseDecimalLoop, hIsDig, hNextGe]
                wp_l2_steps
                wp_l2_steps
                exact hClose F' _ _ (by rw [hNone]; simp)
      simp only [BitVec.zero_or, show BitVec.zeroExtend W.w64.bits 10#32 = 10#64 from rfl]
      exact hLoop [.int .w64 bsPtr, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 10#64]
        w0 F ⟨0, 0#64, Nat.zero_le _, by simp, rfl, by simpa using hParseInit⟩
        (fun _ _ _ hm _ => by cases hm)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64"]
theorem parse_decimal_u64_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl) :
    AbiCallOk onExit (pl.symAddr parseDecimalU64Sym) ctx
      (parseDecimalU64Spec bsPtr dqBs bs) := by
  rw [hpl.sym_parse_decimal_u64]
  exact parse_decimal_u64_atom_ok bsPtr dqBs bs hcode

/-! ## 6. `parse_command` (`parseCommandAtom`, `@[fn_spec]`) -/

/-- 24-byte indirect return slot layout for `Option<PureCliCmd>` written by `parse_command`. -/
@[expose] def CliCmdSlotOwn (outPtr : BitVec 64) (cmd : Option Pure.PureCliCmd) : SepProp :=
  match cmd with
  | some (.insert k v) =>
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToU64 (outPtr + 16#64) .full v
  | some (.get k) =>
    ptsToU64 outPtr .full 1#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.remove k) =>
    ptsToU64 outPtr .full 2#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.contains k) =>
    ptsToU64 outPtr .full 3#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.withCapacity cap) =>
    ptsToU64 outPtr .full 4#64 ∗
    ptsToU64 (outPtr + 8#64) .full cap ∗
    ptsToUninit (outPtr + 16#64) 8
  | some .len =>
    ptsToU64 outPtr .full 5#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | some .isEmpty =>
    ptsToU64 outPtr .full 6#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | some .clear =>
    ptsToU64 outPtr .full 7#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | none =>
    ptsToU64 outPtr .full 0xffffffffffffffff#64 ∗
    ptsToUninit (outPtr + 8#64) 16

private theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

/-- Reclaim any `CliCmdSlotOwn outPtr cmd` back to `ptsToUninit outPtr 24` inside `Reaches`. -/
theorem reaches_reclaim_cliCmdSlot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (outPtr : BitVec 64) (cmd : Option Pure.PureCliCmd)
    (hperm : P ⊢ CliCmdSlotOwn outPtr cmd ∗ R)
    (h : Reaches onExit pc (ptsToUninit outPtr 24 ∗ R) post) :
    Reaches onExit pc P post := by
  have h8_16 : ptsToUninit outPtr 24 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16) :=
    ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)
  have h8_8 : ptsToUninit (outPtr + 8#64) 16 =
      (ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)]
    have hadd : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd]
  refine Reaches.mono_pre hperm ?_
  cases cmd with
  | none =>
    dsimp only [CliCmdSlotOwn]; unfold ptsToU64
    refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
    refine Reaches.mono_pre ?_ h; rw [h8_16]; sep_cancel
  | some c =>
    cases c with
    | insert k v =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 8#64) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 16#64) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16, h8_8]; sep_cancel
    | get k | remove k | contains k | withCapacity k =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 8#64) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16, h8_8]; sep_cancel
    | len | isEmpty | clear =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16]; sep_cancel

/-- AAPCS64 contract for `hashbrown_cli::parse_command(linePtr, line.length)` writing to `[x8]`. -/
@[expose] def parseCommandSpec (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0 = linePtr ∧
      rb.x1 = BitVec.ofNat 64 line.length ∧
      rb.x8 = outPtr ∧
      linePtr ≠ 0#64 ∧
      linePtr.toNat + line.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo linePtr dqLine line ∗
    ptsToUninit outPtr 24
  post := fun _ _ =>
    ptsTo linePtr dqLine line ∗
    CliCmdSlotOwn outPtr (Pure.parseCliCommand line)

#derive_abi_frames parseCommandSpec

private def parseFromLen (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  if line == lenCmdAtom.bytes then some .len
  else if line == isEmptyCmdAtom.bytes then some .isEmpty
  else if line == clearCmdAtom.bytes then some .clear
  else none

private def parseFromWithCap (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix withCapPfxAtom.bytes line with
  | some rest =>
    match Arm64.parseDecimalU64 rest with
    | some cap => if cap.toNat ≤ Pure.PureMaxWithCapacity then some (.withCapacity cap) else none
    | none => none
  | none => parseFromLen line

private def parseFromContains (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix containsPfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .contains
  | none => parseFromWithCap line

private def parseFromGet (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix getPfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .get
  | none => parseFromContains line

private def parseFromRemove (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix removePfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .remove
  | none => parseFromGet line

private theorem parseCliCommand_of_insert_some {line rest : List (BitVec 8)}
    (h : Pure.stripBytePrefix insertPfxAtom.bytes line = some rest) :
    Pure.parseCliCommand line =
      match Pure.splitFirstByte 0x20#8 rest with
      | none => none
      | some (ks, vs) =>
        match Arm64.parseDecimalU64 ks with
        | none => none
        | some k =>
          match Arm64.parseDecimalU64 vs with
          | none => none
          | some v => some (.insert k v) := by
  have hpfx : bytesOfString "insert " = insertPfxAtom.bytes := rfl
  unfold Pure.parseCliCommand
  rw [hpfx, h]
  simp only [Option.bind_eq_bind]
  cases hsp : Pure.splitFirstByte 0x20#8 rest with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ks, vs⟩
    simp only [Option.bind_some]
    cases hpk : Arm64.parseDecimalU64 ks with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      cases hpv : Arm64.parseDecimalU64 vs <;> rfl

private theorem parseCliCommand_of_insert_none {line : List (BitVec 8)}
    (h : Pure.stripBytePrefix insertPfxAtom.bytes line = none) :
    Pure.parseCliCommand line = parseFromRemove line := by
  have hi : bytesOfString "insert " = insertPfxAtom.bytes := rfl
  have hr : bytesOfString "remove " = removePfxAtom.bytes := rfl
  have hg : bytesOfString "get " = getPfxAtom.bytes := rfl
  have hc : bytesOfString "contains " = containsPfxAtom.bytes := rfl
  have hw : bytesOfString "with_capacity " = withCapPfxAtom.bytes := rfl
  have hl : bytesOfString "len" = lenCmdAtom.bytes := rfl
  have he : bytesOfString "is_empty" = isEmptyCmdAtom.bytes := rfl
  have hcl : bytesOfString "clear" = clearCmdAtom.bytes := rfl
  unfold Pure.parseCliCommand parseFromRemove parseFromGet parseFromContains parseFromWithCap parseFromLen
  rw [hi, hr, hg, hc, hw, hl, he, hcl, h]
  cases hrem : Pure.stripBytePrefix removePfxAtom.bytes line with
  | some r =>
    dsimp only [Option.bind_eq_bind]
    cases Arm64.parseDecimalU64 r <;> rfl
  | none =>
    cases hget : Pure.stripBytePrefix getPfxAtom.bytes line with
    | some r =>
      dsimp only [Option.bind_eq_bind]
      cases Arm64.parseDecimalU64 r <;> rfl
    | none =>
      cases hcon : Pure.stripBytePrefix containsPfxAtom.bytes line with
      | some r =>
        dsimp only [Option.bind_eq_bind]
        cases Arm64.parseDecimalU64 r <;> rfl
      | none =>
        cases hwc : Pure.stripBytePrefix withCapPfxAtom.bytes line with
        | some r =>
          dsimp only [Option.bind_eq_bind]
          cases hpr : Arm64.parseDecimalU64 r with
          | none => rfl
          | some cap =>
            dsimp only [Option.bind_some, guard]
            by_cases hle : cap.toNat ≤ Pure.PureMaxWithCapacity <;> simp only [hle, ↓reduceIte] <;> rfl
        | none =>
          cases line == lenCmdAtom.bytes <;> cases line == isEmptyCmdAtom.bytes <;>
            cases line == clearCmdAtom.bytes <;> rfl

private theorem splitOnceSlotOwn_to_uninit (slotPtr bsPtr : BitVec 64)
    (res : Option (List (BitVec 8) × List (BitVec 8))) :
    SplitOnceSlotOwn slotPtr bsPtr res ⊢ |==> ptsToUninit slotPtr 32 := by
  have h8_24 : ptsToUninit slotPtr 32 = (ptsToUninit slotPtr 8 ∗ ptsToUninit (slotPtr + 8#64) 24) :=
    ptsToUninit_add (addr := slotPtr) (m := 8) (n := 24) (by decide)
  have h16_8 : ptsToUninit (slotPtr + 8#64) 24 =
      (ptsToUninit (slotPtr + 8#64) 16 ∗ ptsToUninit (slotPtr + 24#64) 8) := by
    rw [ptsToUninit_add (addr := slotPtr + 8#64) (m := 16) (n := 8) (by decide)]
    have hadd : (slotPtr + 8#64) + 16#64 = slotPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd]
  cases res with
  | none =>
    dsimp only [SplitOnceSlotOwn, ptsToU64]
    have hu0 : ptsTo slotPtr .full (leBytes64 0#64) ⊢ |==> ptsToUninit slotPtr 8 := by
      simpa using ptsTo_uninit_of_full slotPtr (leBytes64 0#64)
    refine Entails.trans (sepConj_mono_left _ hu0) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    rw [h8_24]; exact Entails.rfl
  | some p =>
    rcases p with ⟨lhs, rhs⟩
    dsimp only [SplitOnceSlotOwn, ptsToU64]
    have hu0 : ptsTo slotPtr .full (leBytes64 bsPtr) ⊢ |==> ptsToUninit slotPtr 8 := by
      simpa using ptsTo_uninit_of_full slotPtr (leBytes64 bsPtr)
    have hu12 : ptsTo (slotPtr + 8#64) .full
        (leBytes64 (BitVec.ofNat 64 lhs.length) ++
          leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) ⊢
        |==> ptsToUninit (slotPtr + 8#64) 16 := by
      simpa using ptsTo_uninit_of_full (slotPtr + 8#64)
        (leBytes64 (BitVec.ofNat 64 lhs.length) ++
          leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1)))
    have hu3 : ptsTo (slotPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rhs.length)) ⊢
        |==> ptsToUninit (slotPtr + 24#64) 8 := by
      simpa using ptsTo_uninit_of_full (slotPtr + 24#64) (leBytes64 (BitVec.ofNat 64 rhs.length))
    refine Entails.trans (sepConj_mono hu0 (sepConj_mono hu12 hu3)) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    rw [h8_24, h16_8]; exact Entails.rfl

private theorem stripBytePrefix_eq_append {pfx bs rest : List (BitVec 8)}
    (h : Pure.stripBytePrefix pfx bs = some rest) : bs = pfx ++ rest := by
  by_cases hlt : bs.length < pfx.length
  · rw [stripBytePrefix_of_lt hlt] at h; cases h
  · have hle : pfx.length ≤ bs.length := Nat.not_lt.mp hlt
    rw [stripBytePrefix_eq_if_take hle] at h
    split at h
    · next htk =>
      injection h with hrest
      have htake_eq : bs.take pfx.length = pfx := beq_iff_eq.mp htk
      rw [← hrest]
      conv => lhs; rw [← List.take_append_drop pfx.length bs]
      rw [htake_eq]
    · cases h

private theorem splitFirstByte_eq_append {sep : BitVec 8} {rest ks vs : List (BitVec 8)}
    (h : Pure.splitFirstByte sep rest = some (ks, vs)) : rest = ks ++ [sep] ++ vs := by
  induction rest generalizing ks vs with
  | nil => cases h
  | cons b bs ih =>
    dsimp only [Pure.splitFirstByte] at h
    by_cases hb : b == sep
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [beq_iff_eq.mp hb]; rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      cases hsp : Pure.splitFirstByte sep bs with
      | none => rw [hsp] at h; cases h
      | some p =>
        rw [hsp] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [ih hsp]; rfl

/-- Niche-accurate `CallSummary` for `strip_prefix`: leaves `x1` unspecified when returning `none`
    (`x0 = 0`), matching `stripPrefixSpec` and the compiled AArch64 binary. -/
private def stripPrefixNicheSummary : CallSummary RegWidth where
  params := [false, false]
  pre := fun args exts _ =>
    match args, exts with
    | [.int .w64 sPtr, .int .w64 sLen, .int .w64 pPtr, .int .w64 pLen], [es, ep] =>
        sPtr = es.base ∧ sLen.toNat = es.len ∧ pPtr = ep.base ∧ pLen.toNat = ep.len
    | _, _ => False
  post := fun _ exts ins rets outs fresh =>
    match exts, ins with
    | [es, _], [bsS, bsP] =>
        outs = [] ∧ fresh = [] ∧
        match Pure.stripBytePrefix bsP bsS with
        | some rest =>
          rets = [.int .w64 (es.base + BitVec.ofNat 64 bsP.length),
                  .int .w64 (BitVec.ofNat 64 rest.length)] ∧
          es.base + BitVec.ofNat 64 bsP.length ≠ 0#64
        | none => ∃ r1, rets = [.int .w64 0#64, .int .w64 r1]
    | _, _ => False

/-- Shallow `CallSummary` for `parse_decimal_u64(sPtr, sLen)` (`params := [false]`). -/
private def parseDecimalU64Summary : CallSummary RegWidth where
  params := [false]
  pre := fun args exts _ =>
    match args, exts with
    | [.int .w64 sPtr, .int .w64 sLen], [es] =>
        sPtr = es.base ∧ sLen.toNat = es.len
    | _, _ => False
  post := fun _ _ ins rets outs fresh =>
    match ins with
    | [bsS] =>
        outs = [] ∧ fresh = [] ∧
        match Arm64.parseDecimalU64 bsS with
        | some v => rets = [.int .w64 1#64, .int .w64 v]
        | none => ∃ r1, rets = [.int .w64 0#64, .int .w64 r1]
    | _ => False

/-- Shallow `CallSummary` for `split_once_space(sPtr, sLen, outPtr)` framing `w.mem` by `rfl`
    while transitioning `ptsToUninit outPtr 32` to `SplitOnceSlotOwn` in `w.user`. -/
private def splitOnceSpaceSummary (outPtr : BitVec 64) : CallSummary RegWidth where
  params := [false]
  pre := fun args exts _ =>
    match args, exts with
    | [.int .w64 sPtr, .int .w64 sLen, .int .w64 x8], [es] =>
        sPtr = es.base ∧ sLen.toNat = es.len ∧ x8 = outPtr
    | _, _ => False
  post := fun _ _ _ rets outs fresh =>
    rets = [] ∧ outs = [] ∧ fresh = []

/-- `V4CallSpec` pairing `V4CallSpec.ofShallowSummaryAt` for `splitOnceSpaceSummary` with the
    32-byte `sret` stack slot transition `ptsToUninit outPtr 32 ↦ SplitOnceSlotOwn`. -/
private def splitOnceSpaceWorldSpec (ccId : CallConvId) (outPtr : BitVec 64)
    (st : MemState) (s : Slice) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    (V4CallSpec.ofShallowSummaryAt ccId (splitOnceSpaceSummary outPtr) st [s]).pre args ∗
    ptsToUninit outPtr 32
  post := fun _ rets =>
    ⌜rets = []⌝ ∗ interp (L := atomIpm) st ∗
    SplitOnceSlotOwn outPtr (sliceExtent st.origins s).base
      (Pure.splitFirstByte 0x20#8 (st.readSlice s))

/-- Step a `.call` to `splitOnceSpaceWorldSpec` on `interpWorld sepPropState ⟨st, ptsToUninit outPtr 32⟩ ∗ F`,
    framing all origins in `st` untouched by `rfl`. -/
private theorem wpOps_call_splitOnceSpace_world
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {st : MemState} {outPtr : BitVec 64} {s : Slice} {F : SepProp}
    (hCall : envCtx.calls sym cc (splitOnceSpaceWorldSpec cc outPtr st s))
    (hInst : InstOk st (splitOnceSpaceSummary outPtr) [s])
    (hPre : (splitOnceSpaceSummary outPtr).pre (envGetList env argVars)
      (sliceExtents st.origins [s]) ([s].map st.readSlice))
    (hCont : (interpWorld (L := atomIpm) sepPropState
        ⟨st, SplitOnceSlotOwn outPtr (sliceExtent st.origins s).base
          (Pure.splitFirstByte 0x20#8 (st.readSlice s))⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld (L := atomIpm) sepPropState ⟨st, ptsToUninit outPtr 32⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall (F := F) ?_ fun rets => ?_
  · dsimp only [splitOnceSpaceWorldSpec, V4CallSpec.ofShallowSummaryAt]
    rw [interpWorld_atom_eq, sepPropState_interp]
    refine Entails.trans (Q := ((interp (L := atomIpm) st ∗ ptsToUninit outPtr 32) ∗ F))
      (by sep_perm) ?_
    refine sepConj_mono_left F (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hInst, hPre⟩ Entails.rfl))
  · dsimp only [splitOnceSpaceWorldSpec]
    let slot := SplitOnceSlotOwn outPtr (sliceExtent st.origins s).base
      (Pure.splitFirstByte 0x20#8 (st.readSlice s))
    change ((⌜rets = []⌝ ∗ interp (L := atomIpm) st ∗ slot) ∗ F) ⊢ _
    refine Entails.trans (by rw [interpWorld_atom_eq, sepPropState_interp]; sep_perm :
      ((⌜rets = []⌝ ∗ interp (L := atomIpm) st ∗ slot) ∗ F) ⊢
      ⌜rets = []⌝ ∗ (interpWorld (L := atomIpm) sepPropState ⟨st, slot⟩ ∗ F)) ?_
    refine pure_sepConj_elim_left fun hr => ?_
    subst hr
    exact hCont

private theorem fnSpecAt_stripPrefixNicheSummary {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ccId : CallConvId) (st : MemState) (s0 s1 : Slice) (o0 o1 : Origin)
    (ho0 : st.origins[s0.origin]? = some (some o0)) (hnw0 : o0.ext.NoWrap) (hle0 : s0.off + s0.len ≤ o0.ext.len)
    (hNe0 : o0.ext.base + BitVec.ofNat 64 s0.off ≠ 0#64)
    (hLt0 : (o0.ext.base + BitVec.ofNat 64 s0.off).toNat + s0.len < 2 ^ 64)
    (ho1 : st.origins[s1.origin]? = some (some o1)) (hnw1 : o1.ext.NoWrap) (hle1 : s1.off + s1.len ≤ o1.ext.len)
    (hWs : st.WellSized) (hNe : s0.origin ≠ s1.origin)
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr stripPrefixAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 4 2 48 .sysv)
        (V4CallSpec.ofShallowSummaryAt ccId stripPrefixNicheSummary st [s0, s1])) := by
  let addr0 := o0.ext.base + BitVec.ofNat 64 s0.off
  let addr1 := o1.ext.base + BitVec.ofNat 64 s1.off
  let bs0 := st.readSlice s0
  let bs1 := st.readSlice s1
  have hRes0 : Resolves st.origins addr0 s0.len s0 := ⟨rfl, o0, ho0, hnw0, hle0, rfl⟩
  have hRes1 : Resolves st.origins addr1 s1.len s1 := ⟨rfl, o1, ho1, hnw1, hle1, rfl⟩
  have hLen0 : bs0.length = s0.len := readSlice_length_of_resolves hRes0 hWs
  have hLen1 : bs1.length = s1.len := readSlice_length_of_resolves hRes1 hWs
  have hBnd1 := resolves_subslice_noWrap hRes1
  have hExt0 : sliceExtent st.origins s0 = ⟨addr0, s0.len⟩ := sliceExtent_of_resolves hRes0
  have hExt1 : sliceExtent st.origins s1 = ⟨addr1, s1.len⟩ := sliceExtent_of_resolves hRes1
  let wand : SepProp :=
    ptsTo addr0 o0.kind.dq bs0 -∗ ptsTo addr1 o1.kind.dq bs1 -∗ interp (L := atomIpm) st
  have hFoc : interp (L := atomIpm) st ⊢
      ptsTo addr0 o0.kind.dq bs0 ∗ ptsTo addr1 o1.kind.dq bs1 ∗ wand :=
    interp_focus_read_two_distinct (L := atomIpm) ho0 hRes0 ho1 hRes1 hWs hNe
  have hAbi := (strip_prefix_atom_ok (onExit := onExit) addr0 o0.kind.dq bs0 addr1 o1.kind.dq bs1
    hpl hcode hcode_beq).frame wand
  refine fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_aapcs64C 4 2 48 .sysv)
    (Nat.le_refl 48) ?_ ?_ hAbi
  · intro rb
    dsimp only [V4CallSpec.ofShallowSummaryAt, stripPrefixNicheSummary, stripPrefixSpec,
      AbiSpec.frame, sliceExtents, List.map]
    rw [hExt0, hExt1]
    apply pure_sepConj_elim_left
    rintro ⟨_, hA0, hL0, hA1, hL1⟩
    change rb.x0 = addr0 at hA0; change rb.x1.toNat = s0.len at hL0
    change rb.x2 = addr1 at hA1; change rb.x3.toNat = s1.len at hL1
    have hX1 : rb.x1 = BitVec.ofNat 64 bs0.length := by rw [hLen0, ← hL0, BitVec.ofNat_toNat]; rfl
    have hX3 : rb.x3 = BitVec.ofNat 64 bs1.length := by rw [hLen1, ← hL1, BitVec.ofNat_toNat]; rfl
    refine Entails.trans hFoc ?_
    refine Entails.trans (Q := (ptsTo addr0 o0.kind.dq bs0 ∗ ptsTo addr1 o1.kind.dq bs1) ∗ wand)
      (by sep_perm) ?_
    refine sepConj_mono_left wand (pure_sepConj_intro_left ?_ Entails.rfl)
    exact ⟨hA0, hX1, hA1, hX3, hNe0, by rw [hLen0]; exact hLt0,
           by rw [hLen1]; exact hBnd1, by rw [hLen1, ← hL1]; exact rb.x3.isLt⟩
  · intro rb rb'
    dsimp only [V4CallSpec.ofShallowSummaryAt, stripPrefixNicheSummary, stripPrefixSpec,
      AbiSpec.frame, sliceExtents, List.map]
    rw [hExt0, sepConj_assoc]
    refine pure_sepConj_elim_left fun hMatch => ?_
    refine Entails.trans (by sep_perm :
      ((ptsTo addr0 o0.kind.dq bs0 ∗ ptsTo addr1 o1.kind.dq bs1) ∗ wand) ⊢
      (wand ∗ ptsTo addr0 o0.kind.dq bs0) ∗ ptsTo addr1 o1.kind.dq bs1) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_elim Entails.rfl)) ?_
    refine Entails.trans (sepImp_elim Entails.rfl) ?_
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left ?_ Entails.rfl
    refine ⟨rfl, rfl, ?_⟩
    cases hsp : Pure.stripBytePrefix bs1 bs0 with
    | none =>
      rw [hsp] at hMatch
      refine ⟨rb'.x1, ?_⟩
      change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1] = _
      rw [hMatch]
    | some rest =>
      rw [hsp] at hMatch
      rcases hMatch with ⟨hx0, hne0, hx1, _⟩
      refine ⟨?_, by rw [← hx0]; exact hne0⟩
      change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1] = _
      rw [hx0, hx1]

private theorem fnSpecAt_parseDecimalU64Summary {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ccId : CallConvId) (st : MemState) (s0 : Slice) (o0 : Origin)
    (ho0 : st.origins[s0.origin]? = some (some o0)) (hnw0 : o0.ext.NoWrap) (hle0 : s0.off + s0.len ≤ o0.ext.len)
    (hWs : st.WellSized)
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr parseDecimalU64Atom.id)
      (V4CallSpec.toCallSpec (CallSig.c 2 2 0 .sysv)
        (V4CallSpec.ofShallowSummaryAt ccId parseDecimalU64Summary st [s0])) := by
  let addr0 := o0.ext.base + BitVec.ofNat 64 s0.off
  let bs0 := st.readSlice s0
  have hRes0 : Resolves st.origins addr0 s0.len s0 := ⟨rfl, o0, ho0, hnw0, hle0, rfl⟩
  have hLen0 : bs0.length = s0.len := readSlice_length_of_resolves hRes0 hWs
  have hBnd0 := resolves_subslice_noWrap hRes0
  have hExt0 : sliceExtent st.origins s0 = ⟨addr0, s0.len⟩ := sliceExtent_of_resolves hRes0
  let wand : SepProp := ptsTo addr0 o0.kind.dq bs0 -∗ interp (L := atomIpm) st
  have hFoc : interp (L := atomIpm) st ⊢ ptsTo addr0 o0.kind.dq bs0 ∗ wand :=
    interp_focus_read (L := atomIpm) ho0 hRes0 hWs
  have hAbi := (parse_decimal_u64_atom_ok (onExit := onExit) addr0 o0.kind.dq bs0 hcode).frame wand
  refine fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_aapcs64C 2 2 0 .sysv)
    (Nat.le_refl 0) ?_ ?_ hAbi
  · intro rb
    dsimp only [V4CallSpec.ofShallowSummaryAt, parseDecimalU64Summary, parseDecimalU64Spec,
      AbiSpec.frame, sliceExtents, List.map]
    rw [hExt0]
    apply pure_sepConj_elim_left
    rintro ⟨_, hA0, hL0⟩
    change rb.x0 = addr0 at hA0; change rb.x1.toNat = s0.len at hL0
    have hX1 : rb.x1 = BitVec.ofNat 64 bs0.length := by rw [hLen0, ← hL0, BitVec.ofNat_toNat]; rfl
    refine Entails.trans hFoc ?_
    refine sepConj_mono_left wand (pure_sepConj_intro_left ?_ Entails.rfl)
    exact ⟨hA0, hX1, by rw [hLen0]; exact hBnd0, by rw [hLen0, ← hL0]; exact rb.x1.isLt⟩
  · intro rb rb'
    dsimp only [V4CallSpec.ofShallowSummaryAt, parseDecimalU64Summary, parseDecimalU64Spec,
      AbiSpec.frame, sliceExtents, List.map]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hMatch => ?_
    refine Entails.trans (by sep_perm :
      (ptsTo addr0 o0.kind.dq bs0 ∗ wand) ⊢ wand ∗ ptsTo addr0 o0.kind.dq bs0) ?_
    refine Entails.trans (sepImp_elim Entails.rfl) ?_
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left ?_ Entails.rfl
    refine ⟨rfl, rfl, ?_⟩
    cases hpd : Arm64.parseDecimalU64 bs0 with
    | none =>
      rw [hpd] at hMatch
      refine ⟨rb'.x1, ?_⟩
      change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1] = _
      rw [hMatch]
    | some v =>
      rw [hpd] at hMatch
      rcases hMatch with ⟨hx0, hx1⟩
      change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1] = _
      rw [hx0, hx1]

private theorem fnSpecAt_splitOnceSpaceWorld {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ccId : CallConvId) (outPtr : BitVec 64) (st : MemState) (s0 : Slice) (o0 : Origin)
    (ho0 : st.origins[s0.origin]? = some (some o0)) (hnw0 : o0.ext.NoWrap) (hle0 : s0.off + s0.len ≤ o0.ext.len)
    (hNe0 : o0.ext.base + BitVec.ofNat 64 s0.off ≠ 0#64)
    (hLt0 : (o0.ext.base + BitVec.ofNat 64 s0.off).toNat + s0.len < 2 ^ 64)
    (hOutAl : outPtr.toNat % 8 = 0) (hOutNw : outPtr.toNat + 32 ≤ 2 ^ 64)
    (hWs : st.WellSized)
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr splitOnceSpaceAtom.id)
      (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 0 .sysv)
        (splitOnceSpaceWorldSpec ccId outPtr st s0)) := by
  let addr0 := o0.ext.base + BitVec.ofNat 64 s0.off
  let bs0 := st.readSlice s0
  have hRes0 : Resolves st.origins addr0 s0.len s0 := ⟨rfl, o0, ho0, hnw0, hle0, rfl⟩
  have hLen0 : bs0.length = s0.len := readSlice_length_of_resolves hRes0 hWs
  have hExt0 : sliceExtent st.origins s0 = ⟨addr0, s0.len⟩ := sliceExtent_of_resolves hRes0
  let wand : SepProp := ptsTo addr0 o0.kind.dq bs0 -∗ interp (L := atomIpm) st
  have hFoc : interp (L := atomIpm) st ⊢ ptsTo addr0 o0.kind.dq bs0 ∗ wand :=
    interp_focus_read (L := atomIpm) ho0 hRes0 hWs
  have hAbi := (split_once_space_atom_ok (onExit := onExit) outPtr addr0 o0.kind.dq bs0 hcode).frame wand
  refine fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_aapcs64Sret 2 0 .sysv)
    (Nat.le_refl 0) ?_ ?_ hAbi
  · intro rb
    dsimp only [splitOnceSpaceWorldSpec, V4CallSpec.ofShallowSummaryAt, splitOnceSpaceSummary,
      splitOnceSpaceSpec, AbiSpec.frame, sliceExtents, List.map]
    rw [hExt0, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hA0, hL0, hX8⟩ => ?_
    change rb.x0 = addr0 at hA0; change rb.x1.toNat = s0.len at hL0; change rb.x8 = outPtr at hX8
    have hX1 : rb.x1 = BitVec.ofNat 64 bs0.length := by rw [hLen0, ← hL0, BitVec.ofNat_toNat]; rfl
    refine Entails.trans (sepConj_mono_left _ hFoc) ?_
    refine Entails.trans (Q := (ptsTo addr0 o0.kind.dq bs0 ∗ ptsToUninit outPtr 32) ∗ wand)
      (by sep_perm) ?_
    refine sepConj_mono_left wand (pure_sepConj_intro_left ?_ Entails.rfl)
    exact ⟨hA0, hX1, hX8, hNe0, by rw [hLen0]; exact hLt0, hOutAl, hOutNw⟩
  · intro rb rb'
    dsimp only [splitOnceSpaceWorldSpec, splitOnceSpaceSpec, AbiSpec.frame]
    rw [hExt0]
    refine Entails.trans (by sep_perm :
      ((ptsTo addr0 o0.kind.dq bs0 ∗ SplitOnceSlotOwn outPtr addr0 (Pure.splitFirstByte 0x20#8 bs0)) ∗ wand) ⊢
      (wand ∗ ptsTo addr0 o0.kind.dq bs0) ∗ SplitOnceSlotOwn outPtr addr0 (Pure.splitFirstByte 0x20#8 bs0)) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_elim Entails.rfl)) ?_
    exact pure_sepConj_intro_left rfl Entails.rfl

private theorem spliceBytes_three8 (bs b0 b1 b2 : Bytes)
    (hbs : bs.length = 24) (h0 : b0.length = 8) (h1 : b1.length = 8) :
    spliceBytes (spliceBytes (spliceBytes bs 0 8 b0) 8 8 b1) 16 8 b2 = b0 ++ b1 ++ b2 := by
  have s0 : spliceBytes bs 0 8 b0 = b0 ++ bs.drop 8 := by simp [spliceBytes]
  have s1 : spliceBytes (b0 ++ bs.drop 8) 8 8 b1 = b0 ++ b1 ++ bs.drop 16 := by
    unfold spliceBytes
    rw [List.take_left' h0, List.drop_append, h0, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_drop]
  have s2 : spliceBytes (b0 ++ b1 ++ bs.drop 16) 16 8 b2 = b0 ++ b1 ++ b2 := by
    have h01 : (b0 ++ b1).length = 16 := by simp [h0, h1]
    unfold spliceBytes
    rw [List.take_left' h01, List.drop_append, h01, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_drop, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [s0, s1, s2]

private theorem spliceBytes_two8 (bs b0 b1 : Bytes) (h0 : b0.length = 8) :
    spliceBytes (spliceBytes bs 0 8 b0) 8 8 b1 = b0 ++ b1 ++ bs.drop 16 := by
  have s0 : spliceBytes bs 0 8 b0 = b0 ++ bs.drop 8 := by simp [spliceBytes]
  rw [s0]; unfold spliceBytes
  rw [List.take_left' h0, List.drop_append, h0, List.drop_eq_nil_of_le (by omega),
    List.nil_append, List.drop_drop]

private theorem cliCmd_pack_tag1 (outPtr : BitVec 64) (bs0 : Bytes) (hbs : bs0.length = 24)
    (tag : BitVec 64) (cmd : Option Pure.PureCliCmd)
    (hCmd : (tag = 5#64 ∧ cmd = some .len) ∨ (tag = 6#64 ∧ cmd = some .isEmpty) ∨
            (tag = 7#64 ∧ cmd = some .clear) ∨ (tag = 0xffffffffffffffff#64 ∧ cmd = none)) :
    ptsTo outPtr .full (spliceBytes bs0 0 8 (leBytes64 tag)) ⊢
      |==> CliCmdSlotOwn outPtr cmd := by
  have hEq : spliceBytes bs0 0 8 (leBytes64 tag) = leBytes64 tag ++ bs0.drop 8 := by
    simp [spliceBytes]
  have h8 : (leBytes64 tag).length = 8 := by simp [AsmCore.leBytes64]
  have h16 : (bs0.drop 8).length = 16 := by simp [hbs]
  rw [hEq, ptsTo_append (by omega), h8]
  have hUn : ptsTo (outPtr + 8#64) .full (bs0.drop 8) ⊢ |==> ptsToUninit (outPtr + 8#64) 16 := by
    simpa [h16] using ptsTo_uninit_of_full (outPtr + 8#64) (bs0.drop 8)
  rcases hCmd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Entails.trans (sepConj_mono_right _ hUn) (bupd_frame_l _ _)

private theorem cliCmd_pack_tag2 (outPtr : BitVec 64) (bs0 : Bytes) (hbs : bs0.length = 24)
    (tag k : BitVec 64) (cmd : Option Pure.PureCliCmd)
    (hCmd : (tag = 1#64 ∧ cmd = some (.get k)) ∨ (tag = 2#64 ∧ cmd = some (.remove k)) ∨
            (tag = 3#64 ∧ cmd = some (.contains k)) ∨ (tag = 4#64 ∧ cmd = some (.withCapacity k))) :
    ptsTo outPtr .full (spliceBytes (spliceBytes bs0 0 8 (leBytes64 tag)) 8 8 (leBytes64 k)) ⊢
      |==> CliCmdSlotOwn outPtr cmd := by
  have h8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => by simp [AsmCore.leBytes64]
  have hDrop8 : (bs0.drop 16).length = 8 := by simp [hbs]
  rw [spliceBytes_two8 bs0 _ _ (h8 tag), List.append_assoc,
      ptsTo_append (by simp [h8, hDrop8]), h8,
      ptsTo_append (by simp [h8, hDrop8]), h8]
  have ha16 : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, ha16]
  have hUn : ptsTo (outPtr + 16#64) .full (bs0.drop 16) ⊢ |==> ptsToUninit (outPtr + 16#64) 8 := by
    simpa [hDrop8] using ptsTo_uninit_of_full (outPtr + 16#64) (bs0.drop 16)
  rcases hCmd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hUn))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

private theorem cliCmd_pack_insert (outPtr : BitVec 64) (bs0 : Bytes) (hbs : bs0.length = 24)
    (k v : BitVec 64) :
    ptsTo outPtr .full (spliceBytes (spliceBytes (spliceBytes bs0 0 8 (leBytes64 0#64))
        8 8 (leBytes64 k)) 16 8 (leBytes64 v)) ⊢
      |==> CliCmdSlotOwn outPtr (some (.insert k v)) := by
  have h8 : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => by simp [AsmCore.leBytes64]
  rw [spliceBytes_three8 bs0 _ _ _ hbs (h8 0#64) (h8 k), List.append_assoc,
      ptsTo_append (by simp [h8]), h8,
      ptsTo_append (by simp [h8]), h8]
  have ha16 : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, ha16]
  exact bupd_intro _

/-- 10-origin `MemState` for `parse_command`:
    Origin 0 = `.immut dqLine` (`line`), Origin 1 = `.mut` (24B `sret` `outPtr`),
    Origins 2..9 = `.immut .discarded` (`.rodata` command literals). -/
private def pcMemState (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (outPtr : BitVec 64) (outBytes : Bytes) : MemState where
  origins := [
    some ⟨.immut dqLine, ⟨linePtr, line.length⟩⟩,
    some ⟨.mut, ⟨outPtr, 24⟩⟩,
    some ⟨.immut .discarded, ⟨pl.atomAddr insertPfxAtom.id, insertPfxAtom.bytes.length⟩⟩,
    some ⟨.immut .discarded, ⟨pl.atomAddr removePfxAtom.id, removePfxAtom.bytes.length⟩⟩,
    some ⟨.immut .discarded, ⟨pl.atomAddr getPfxAtom.id, getPfxAtom.bytes.length⟩⟩,
    some ⟨.immut .discarded, ⟨pl.atomAddr containsPfxAtom.id, containsPfxAtom.bytes.length⟩⟩,
    some ⟨.immut .discarded, ⟨pl.atomAddr withCapPfxAtom.id, withCapPfxAtom.bytes.length⟩⟩,
    some ⟨.immut .discarded, ⟨pl.atomAddr lenCmdAtom.id, lenCmdAtom.bytes.length⟩⟩,
    some ⟨.immut .discarded, ⟨pl.atomAddr isEmptyCmdAtom.id, isEmptyCmdAtom.bytes.length⟩⟩,
    some ⟨.immut .discarded, ⟨pl.atomAddr clearCmdAtom.id, clearCmdAtom.bytes.length⟩⟩
  ]
  bytes
    | 0 => line
    | 1 => outBytes
    | 2 => insertPfxAtom.bytes
    | 3 => removePfxAtom.bytes
    | 4 => getPfxAtom.bytes
    | 5 => containsPfxAtom.bytes
    | 6 => withCapPfxAtom.bytes
    | 7 => lenCmdAtom.bytes
    | 8 => isEmptyCmdAtom.bytes
    | 9 => clearCmdAtom.bytes
    | _ => []

private theorem pcMemState_wellSized (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (outPtr : BitVec 64) (outBytes : Bytes) (hOut : outBytes.length = 24) :
    (pcMemState pl linePtr dqLine line outPtr outBytes).WellSized := by
  intro i o ho
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [pcMemState, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq] at ho
  all_goals first | (subst ho; rfl) | (subst ho; exact hOut) | cases ho

private structure PcRoBounds (pl : LinkPlacement) : Prop where
  ins : (pl.atomAddr insertPfxAtom.id).toNat + insertPfxAtom.bytes.length ≤ 2 ^ 64
  rem : (pl.atomAddr removePfxAtom.id).toNat + removePfxAtom.bytes.length ≤ 2 ^ 64
  get : (pl.atomAddr getPfxAtom.id).toNat + getPfxAtom.bytes.length ≤ 2 ^ 64
  con : (pl.atomAddr containsPfxAtom.id).toNat + containsPfxAtom.bytes.length ≤ 2 ^ 64
  wc  : (pl.atomAddr withCapPfxAtom.id).toNat + withCapPfxAtom.bytes.length ≤ 2 ^ 64
  len : (pl.atomAddr lenCmdAtom.id).toNat + lenCmdAtom.bytes.length ≤ 2 ^ 64
  emp : (pl.atomAddr isEmptyCmdAtom.id).toNat + isEmptyCmdAtom.bytes.length ≤ 2 ^ 64
  clr : (pl.atomAddr clearCmdAtom.id).toNat + clearCmdAtom.bytes.length ≤ 2 ^ 64

/-- `Arm64EnvCtx` for `parse_command`: binds the 8 `.rodata` symbol addresses and all 4 callee
    `CallSummary` specs (`strip_prefix`, `split_once_space`, `parse_decimal_u64`, `bytes_eq`). -/
private def pcEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr
    | 0  => pl.atomAddr insertPfxAtom.id
    | 4  => pl.atomAddr removePfxAtom.id
    | 5  => pl.atomAddr getPfxAtom.id
    | 6  => pl.atomAddr containsPfxAtom.id
    | 7  => pl.atomAddr withCapPfxAtom.id
    | 8  => pl.atomAddr lenCmdAtom.id
    | 10 => pl.atomAddr isEmptyCmdAtom.id
    | 11 => pl.atomAddr clearCmdAtom.id
    | _  => 0#64
  calls sym ccId spec :=
    (sym = 1 ∧ ccId = 1 ∧ ∃ (st : MemState) (s0 s1 : Slice) (o0 o1 : Origin),
      st.origins[s0.origin]? = some (some o0) ∧ o0.ext.NoWrap ∧ s0.off + s0.len ≤ o0.ext.len ∧
      o0.ext.base + BitVec.ofNat 64 s0.off ≠ 0#64 ∧
      (o0.ext.base + BitVec.ofNat 64 s0.off).toNat + s0.len < 2 ^ 64 ∧
      st.origins[s1.origin]? = some (some o1) ∧ o1.ext.NoWrap ∧ s1.off + s1.len ≤ o1.ext.len ∧
      st.WellSized ∧ s0.origin ≠ s1.origin ∧
      spec = V4CallSpec.ofShallowSummaryAt 1 stripPrefixNicheSummary st [s0, s1]) ∨
    (sym = 2 ∧ ccId = 2 ∧ ∃ (outPtr : BitVec 64) (st : MemState) (s0 : Slice) (o0 : Origin),
      st.origins[s0.origin]? = some (some o0) ∧ o0.ext.NoWrap ∧ s0.off + s0.len ≤ o0.ext.len ∧
      o0.ext.base + BitVec.ofNat 64 s0.off ≠ 0#64 ∧
      (o0.ext.base + BitVec.ofNat 64 s0.off).toNat + s0.len < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧ st.WellSized ∧
      spec = splitOnceSpaceWorldSpec 2 outPtr st s0) ∨
    (sym = 3 ∧ ccId = 3 ∧ ∃ (st : MemState) (s0 : Slice) (o0 : Origin),
      st.origins[s0.origin]? = some (some o0) ∧ o0.ext.NoWrap ∧ s0.off + s0.len ≤ o0.ext.len ∧
      st.WellSized ∧
      spec = V4CallSpec.ofShallowSummaryAt 3 parseDecimalU64Summary st [s0]) ∨
    (sym = 9 ∧ ccId = 4 ∧ ∃ (st : MemState) (s0 s1 : Slice) (o0 o1 : Origin),
      st.origins[s0.origin]? = some (some o0) ∧ o0.ext.NoWrap ∧ s0.off + s0.len ≤ o0.ext.len ∧
      st.origins[s1.origin]? = some (some o1) ∧ o1.ext.NoWrap ∧ s1.off + s1.len ≤ o1.ext.len ∧
      st.WellSized ∧ s0.origin ≠ s1.origin ∧
      spec = V4CallSpec.ofShallowSummaryAt 4 bytesEqSummary st [s0, s1])
  callsInd := fun _ _ _ => False

private theorem pc_ab0_align8 {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout 80 [.localAlloca 0 32, .saved, .saved, .saved, .saved, .saved, .saved] ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases hAb with ⟨sp0, hsp0, rfl⟩
  change (sp0 + BitVec.ofInt 64 (-80)).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have h80 : (((-80 : Int) % (2 ^ 64 : Int)).toNat) % 8 = 0 := by decide
  omega

/-- Bundled invariant context for modular `parse_command` block proofs over the 10-origin `pcMemState`. -/
private structure PcCtx where
  pl : LinkPlacement
  outPtr : BitVec 64
  linePtr : BitVec 64
  dqLine : Dfrac
  line : List (BitVec 8)
  outBytes : Bytes
  ab : AllocaId → BitVec 64
  onExit : ProcessOutcome → Prop
  hline_ne0 : linePtr ≠ 0#64
  hline_lt : linePtr.toNat + line.length < 2 ^ 64
  hout_nw : outPtr.toNat + 24 ≤ 2 ^ 64
  hout_len : outBytes.length = 24
  hAbAl : (ab 0).toNat % 8 = 0
  hAbNw : (ab 0).toNat + 32 ≤ 2 ^ 64
  hro : PcRoBounds pl

private def PcCtx.st0 (c : PcCtx) : MemState :=
  pcMemState c.pl c.linePtr c.dqLine c.line c.outPtr c.outBytes

private theorem PcCtx.ws0 (c : PcCtx) : c.st0.WellSized :=
  pcMemState_wellSized c.pl c.linePtr c.dqLine c.line c.outPtr c.outBytes c.hout_len

private theorem PcCtx.nwLine (c : PcCtx) :
    (⟨.immut c.dqLine, ⟨c.linePtr, c.line.length⟩⟩ : Origin).ext.NoWrap := by
  dsimp only [Extent.NoWrap]; have := c.hline_lt; omega

private theorem PcCtx.lineLt64 (c : PcCtx) : c.line.length < 2 ^ 64 := by
  have := c.hline_lt; omega

private theorem PcCtx.wrOut (c : PcCtx) (off : Nat) (hle : off + 8 ≤ 24) :
    Writable c.st0.origins ⟨1, off, 8⟩ :=
  ⟨⟨.mut, ⟨c.outPtr, 24⟩⟩, rfl, rfl, c.hout_nw, by dsimp only; omega⟩

private theorem PcCtx.resOut (c : PcCtx) (off : Nat) (hle : off + 8 ≤ 24) :
    Resolves c.st0.origins (c.outPtr + BitVec.ofNat 64 off) 8 ⟨1, off, 8⟩ :=
  ⟨rfl, ⟨.mut, ⟨c.outPtr, 24⟩⟩, rfl, c.hout_nw, by dsimp only; omega, rfl⟩

private theorem PcCtx.wsStep (c : PcCtx) (st : MemState) (off : Nat) (v : Val)
    (hOr : st.origins = c.st0.origins) (hW : st.WellSized) (hle : off + 8 ≤ 24) :
    (st.writeSlice ⟨1, off, 8⟩ (Val.encodeLE .w64 v)).WellSized := by
  refine memState_wellSized_writeSlice hW (fun o ho => ?_) (Val.encodeLE_length .w64 v)
  rw [hOr] at ho; simp [PcCtx.st0, pcMemState] at ho; subst ho; omega

private def PcCtx.retPost (c : PcCtx) : List Val → SepProp := fun rets =>
  |==> (allocaRes cliParseCommand_l2.allocas c.ab ∗
    ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cliParseCommand_cc rb' = rets⌝ -∗
      (ptsTo c.linePtr c.dqLine c.line ∗ CliCmdSlotOwn c.outPtr (Pure.parseCliCommand c.line)))

private theorem pc_b27 (c : PcCtx) (F : SepProp) (outBs : Bytes) (u : SepProp)
    (hPackOut : ptsTo c.outPtr .full outBs ⊢ |==> CliCmdSlotOwn c.outPtr (Pure.parseCliCommand c.line))
    (hReclaimU : u ⊢ |==> ptsToUninit (c.ab 0) 32) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0.writeOrigin 1 outBs, u⟩ ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 }
      cliParseCommand_l2 c.ab c.retPost c.retPost (fun out _ => c.onExit out) 27 [] := by
  wp_l2_steps
  refine Entails.trans (sepConj_drop_right _ F) ?_
  rw [interpWorld_atom_eq, sepPropState_interp]
  have hDropRo : interp (L := atomIpm) (c.st0.writeOrigin 1 outBs) ⊢
      (ptsTo c.linePtr c.dqLine c.line ∗ ptsTo c.outPtr .full outBs) := by
    change (ptsTo c.linePtr c.dqLine c.line ∗ ptsTo c.outPtr .full outBs ∗ _) ⊢ _
    exact sepConj_mono_right _ (sepConj_drop_right _ _)
  refine Entails.trans (sepConj_mono hDropRo hReclaimU) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hPackOut)) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_frame_l _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  change ((ptsTo c.linePtr c.dqLine c.line ∗ CliCmdSlotOwn c.outPtr (Pure.parseCliCommand c.line)) ∗
      ptsToUninit (c.ab 0) 32) ⊢ allocaRes [{ size := 32, align := 16 }] c.ab ∗ _
  rw [allocaRes_singleton, sepConj_emp]
  refine Entails.trans (by sep_perm :
    ((ptsTo c.linePtr c.dqLine c.line ∗ CliCmdSlotOwn c.outPtr (Pure.parseCliCommand c.line)) ∗
      ptsToUninit (c.ab 0) 32) ⊢
    ptsToUninit (c.ab 0) 32 ∗ (ptsTo c.linePtr c.dqLine c.line ∗ CliCmdSlotOwn c.outPtr (Pure.parseCliCommand c.line))) ?_
  exact sepConj_mono (pure_sepConj_intro_left c.hAbNw Entails.rfl) (retPost_intro fun _ _ => Entails.rfl)

private theorem pc_b26 (c : PcCtx) (F : SepProp) (tag : BitVec 64) (u : SepProp)
    (hTag : (tag = 5#64 ∧ Pure.parseCliCommand c.line = some .len) ∨
            (tag = 6#64 ∧ Pure.parseCliCommand c.line = some .isEmpty) ∨
            (tag = 7#64 ∧ Pure.parseCliCommand c.line = some .clear) ∨
            (tag = 0xffffffffffffffff#64 ∧ Pure.parseCliCommand c.line = none))
    (hReclaimU : u ⊢ |==> ptsToUninit (c.ab 0) 32) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, u⟩ ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 }
      cliParseCommand_l2 c.ab c.retPost c.retPost (fun out _ => c.onExit out) 26
      [.int .w64 tag, .int .w64 c.outPtr] := by
  wp_l2_enter
  refine wpOps_store_world (s := ⟨1, 0, 8⟩) rfl (c.wrOut 0 (by decide))
    (by simpa using c.resOut 0 (by decide)) c.ws0 ?_
  wp_erased_steps
  exact pc_b27 c F (spliceBytes c.outBytes 0 8 (leBytes64 tag)) u
    (cliCmd_pack_tag1 c.outPtr c.outBytes c.hout_len tag (Pure.parseCliCommand c.line) hTag) hReclaimU

private theorem pc_b25 (c : PcCtx) (F : SepProp) (u : SepProp)
    (hNone : Pure.parseCliCommand c.line = none)
    (hReclaimU : u ⊢ |==> ptsToUninit (c.ab 0) 32) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, u⟩ ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 }
      cliParseCommand_l2 c.ab c.retPost c.retPost (fun out _ => c.onExit out) 25
      [.int .w64 c.outPtr] := by
  wp_l2_steps
  exact pc_b26 c F 0xffffffffffffffff#64 u (Or.inr (Or.inr (Or.inr ⟨rfl, hNone⟩))) hReclaimU

private theorem pc_b14 (c : PcCtx) (F : SepProp) (val tag : BitVec 64)
    (hTag : (tag = 1#64 ∧ Pure.parseCliCommand c.line = some (.get val)) ∨
            (tag = 2#64 ∧ Pure.parseCliCommand c.line = some (.remove val)) ∨
            (tag = 3#64 ∧ Pure.parseCliCommand c.line = some (.contains val)) ∨
            (tag = 4#64 ∧ Pure.parseCliCommand c.line = some (.withCapacity val))) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 }
      cliParseCommand_l2 c.ab c.retPost c.retPost (fun out _ => c.onExit out) 14
      [.int .w64 val, .int .w64 tag, .int .w64 c.outPtr] := by
  wp_l2_enter
  refine wpOps_store_world (s := ⟨1, 0, 8⟩) rfl (c.wrOut 0 (by decide))
    (by simpa using c.resOut 0 (by decide)) c.ws0 ?_
  wp_erased_steps
  refine wpOps_store_world (s := ⟨1, 8, 8⟩) rfl (c.wrOut 8 (by decide))
    (c.resOut 8 (by decide)) (c.wsStep _ 0 _ rfl c.ws0 (by decide)) ?_
  wp_erased_steps
  have hStEq : ((c.st0.writeSlice ⟨1, 0, 8⟩ (leBytes64 tag)).writeSlice ⟨1, 8, 8⟩ (leBytes64 val)) =
      c.st0.writeOrigin 1 (spliceBytes (spliceBytes c.outBytes 0 8 (leBytes64 tag)) 8 8 (leBytes64 val)) := by
    rw [writeSlice_eq_writeOrigin (st := c.st0), writeSlice_writeOrigin_same]; rfl
  dsimp only [WorldState.withMem]
  rw [hStEq]
  exact pc_b27 c F _ (ptsToUninit (c.ab 0) 32)
    (cliCmd_pack_tag2 c.outPtr c.outBytes c.hout_len tag val (Pure.parseCliCommand c.line) hTag)
    (bupd_intro _)

private theorem pc_call_beq (c : PcCtx) (F : SepProp) (oid : OriginId) (atom : ObjDataAtom)
    (ho : c.st0.origins[oid]? = some (some ⟨.immut .discarded, ⟨c.pl.atomAddr atom.id, atom.bytes.length⟩⟩))
    (hBytes : c.st0.bytes oid = atom.bytes)
    (hBnd : (c.pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64)
    (hAtomLt : atom.bytes.length < 2 ^ 64) (hNe0 : (0 : OriginId) ≠ oid)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 c.linePtr, .int .w64 (BitVec.ofNat 64 c.line.length),
       .int .w64 (c.pl.atomAddr atom.id), .int .w64 (BitVec.ofNat 64 atom.bytes.length)])
    (hCont : (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 } c.ab (fun out _ => c.onExit out) rest
        (.int .w64 (if c.line == atom.bytes then 1#64 else 0#64) :: env) k) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 } c.ab (fun out _ => c.onExit out)
        (.call 9 4 argVars :: rest) env k := by
  have hCall : (pcEnvCtx c.pl).calls 9 4
      (V4CallSpec.ofShallowSummaryAt 4 bytesEqSummary c.st0 [⟨0, 0, c.line.length⟩, ⟨oid, 0, atom.bytes.length⟩]) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, c.st0, ⟨0, 0, c.line.length⟩, ⟨oid, 0, atom.bytes.length⟩,
      ⟨.immut c.dqLine, ⟨c.linePtr, c.line.length⟩⟩,
      ⟨.immut .discarded, ⟨c.pl.atomAddr atom.id, atom.bytes.length⟩⟩,
      rfl, c.nwLine, by dsimp only; omega, ho, hBnd, by dsimp only; omega, c.ws0, hNe0, rfl⟩))
  refine wpOps_call_world_summary (S := bytesEqSummary)
    (σ := [⟨0, 0, c.line.length⟩, ⟨oid, 0, atom.bytes.length⟩])
    hCall (InstOk.of_params2_immut_immut _ _ rfl rfl) ?_ ?_
  · rw [hArgs]
    have hE0 : sliceExtent c.st0.origins ⟨0, 0, c.line.length⟩ = ⟨c.linePtr, c.line.length⟩ := by
      simp [sliceExtent, sliceExtentAux, PcCtx.st0, pcMemState]
    have hE1 : sliceExtent c.st0.origins ⟨oid, 0, atom.bytes.length⟩ =
        ⟨c.pl.atomAddr atom.id, atom.bytes.length⟩ := by
      simp [sliceExtent, sliceExtentAux, ho]
    dsimp only [bytesEqSummary, sliceExtents, List.map]
    rw [hE0, hE1]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.lineLt64, Nat.mod_eq_of_lt hAtomLt, and_self]
  · intro rets outs fresh hPost
    have hR0 : c.st0.readSlice ⟨0, 0, c.line.length⟩ = c.line := by
      simp [MemState.readSlice, PcCtx.st0, pcMemState]
    have hR1 : c.st0.readSlice ⟨oid, 0, atom.bytes.length⟩ = atom.bytes := by
      simp [MemState.readSlice, hBytes]
    dsimp only [bytesEqSummary, List.map] at hPost
    rw [hR0, hR1] at hPost
    rcases hPost with ⟨rfl, rfl, rfl⟩
    have hEqW : (⟨c.st0, ptsToUninit (c.ab 0) 32⟩ : WorldState SepProp).withMem
        (c.st0.applyCall bytesEqSummary.params [⟨0, 0, c.line.length⟩, ⟨oid, 0, atom.bytes.length⟩]
          [] bytesEqSummary.consumed []) = ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ := by v4_frame
    rw [hEqW]
    exact hCont

private theorem pc_call_strip (c : PcCtx) (F : SepProp) (oid : OriginId) (atom : ObjDataAtom)
    (ho : c.st0.origins[oid]? = some (some ⟨.immut .discarded, ⟨c.pl.atomAddr atom.id, atom.bytes.length⟩⟩))
    (hBytes : c.st0.bytes oid = atom.bytes)
    (hBnd : (c.pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64)
    (hAtomLt : atom.bytes.length < 2 ^ 64) (hNe0 : (0 : OriginId) ≠ oid)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 c.linePtr, .int .w64 (BitVec.ofNat 64 c.line.length),
       .int .w64 (c.pl.atomAddr atom.id), .int .w64 (BitVec.ofNat 64 atom.bytes.length)])
    (hCont : ∀ r0 r1 : BitVec 64,
      (match Pure.stripBytePrefix atom.bytes c.line with
       | some r => r0 = c.linePtr + BitVec.ofNat 64 atom.bytes.length ∧ r0 ≠ 0#64 ∧
           r1 = BitVec.ofNat 64 r.length
       | none => r0 = 0#64) →
      (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
        wpOps arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 } c.ab (fun out _ => c.onExit out) rest
          (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 } c.ab (fun out _ => c.onExit out)
        (.call 1 1 argVars :: rest) env k := by
  have hCall : (pcEnvCtx c.pl).calls 1 1
      (V4CallSpec.ofShallowSummaryAt 1 stripPrefixNicheSummary c.st0
        [⟨0, 0, c.line.length⟩, ⟨oid, 0, atom.bytes.length⟩]) :=
    Or.inl ⟨rfl, rfl, c.st0, ⟨0, 0, c.line.length⟩, ⟨oid, 0, atom.bytes.length⟩,
      ⟨.immut c.dqLine, ⟨c.linePtr, c.line.length⟩⟩,
      ⟨.immut .discarded, ⟨c.pl.atomAddr atom.id, atom.bytes.length⟩⟩,
      rfl, c.nwLine, by dsimp only; omega, by simpa using c.hline_ne0, by simpa using c.hline_lt,
      ho, hBnd, by dsimp only; omega, c.ws0, hNe0, rfl⟩
  have hE0 : sliceExtent c.st0.origins ⟨0, 0, c.line.length⟩ = ⟨c.linePtr, c.line.length⟩ := by
    simp [sliceExtent, sliceExtentAux, PcCtx.st0, pcMemState]
  have hE1 : sliceExtent c.st0.origins ⟨oid, 0, atom.bytes.length⟩ =
      ⟨c.pl.atomAddr atom.id, atom.bytes.length⟩ := by
    simp [sliceExtent, sliceExtentAux, ho]
  refine wpOps_call_world_summary (S := stripPrefixNicheSummary)
    (σ := [⟨0, 0, c.line.length⟩, ⟨oid, 0, atom.bytes.length⟩])
    hCall (InstOk.of_params2_immut_immut _ _ rfl rfl) ?_ ?_
  · rw [hArgs]
    dsimp only [stripPrefixNicheSummary, sliceExtents, List.map]
    rw [hE0, hE1]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.lineLt64, Nat.mod_eq_of_lt hAtomLt, and_self]
  · intro rets outs fresh hPost
    have hR0 : c.st0.readSlice ⟨0, 0, c.line.length⟩ = c.line := by
      simp [MemState.readSlice, PcCtx.st0, pcMemState]
    have hR1 : c.st0.readSlice ⟨oid, 0, atom.bytes.length⟩ = atom.bytes := by
      simp [MemState.readSlice, hBytes]
    dsimp only [stripPrefixNicheSummary, sliceExtents, List.map] at hPost
    rw [hE0, hR0, hR1] at hPost
    rcases hPost with ⟨rfl, rfl, hSp⟩
    have hEqW : (⟨c.st0, ptsToUninit (c.ab 0) 32⟩ : WorldState SepProp).withMem
        (c.st0.applyCall stripPrefixNicheSummary.params
          [⟨0, 0, c.line.length⟩, ⟨oid, 0, atom.bytes.length⟩]
          [] stripPrefixNicheSummary.consumed []) = ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ := by v4_frame
    rw [hEqW]
    cases hMatch : Pure.stripBytePrefix atom.bytes c.line with
    | none =>
      rw [hMatch] at hSp; rcases hSp with ⟨r1, rfl⟩
      exact hCont 0#64 r1 (by rw [hMatch])
    | some restBs =>
      rw [hMatch] at hSp; rcases hSp with ⟨rfl, hne0⟩
      exact hCont _ _ (by rw [hMatch]; exact ⟨rfl, hne0, rfl⟩)

private theorem pc_call_dec (c : PcCtx) (F : SepProp) (off : Nat) (sub : List (BitVec 8))
    (u : SepProp) (hBound : off + sub.length ≤ c.line.length)
    (hSliceEq : (c.line.drop off).take sub.length = sub)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (c.linePtr + BitVec.ofNat 64 off), .int .w64 (BitVec.ofNat 64 sub.length)])
    (hCont : ∀ r0 r1 : BitVec 64,
      (match Arm64.parseDecimalU64 sub with
       | some v => r0 = 1#64 ∧ r1 = v
       | none => r0 = 0#64) →
      (interpWorld (L := atomIpm) sepPropState ⟨c.st0, u⟩ ∗ F) ⊢
        wpOps arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 } c.ab (fun out _ => c.onExit out) rest
          (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, u⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 } c.ab (fun out _ => c.onExit out)
        (.call 3 3 argVars :: rest) env k := by
  have hCall : (pcEnvCtx c.pl).calls 3 3
      (V4CallSpec.ofShallowSummaryAt 3 parseDecimalU64Summary c.st0 [⟨0, off, sub.length⟩]) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, c.st0, ⟨0, off, sub.length⟩,
      ⟨.immut c.dqLine, ⟨c.linePtr, c.line.length⟩⟩, rfl, c.nwLine, by dsimp only; omega, c.ws0, rfl⟩))
  refine wpOps_call_world_summary (S := parseDecimalU64Summary)
    (σ := [⟨0, off, sub.length⟩])
    hCall (InstOk.of_params1_immut _ rfl rfl) ?_ ?_
  · rw [hArgs]
    have hSubLt : sub.length < 2 ^ 64 := by have := c.lineLt64; omega
    have hE0 : sliceExtent c.st0.origins ⟨0, off, sub.length⟩ =
        ⟨c.linePtr + BitVec.ofNat 64 off, sub.length⟩ := by
      simp [sliceExtent, sliceExtentAux, PcCtx.st0, pcMemState]
    dsimp only [parseDecimalU64Summary, sliceExtents, List.map]
    rw [hE0]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSubLt, and_self]
  · intro rets outs fresh hPost
    have hR0 : c.st0.readSlice ⟨0, off, sub.length⟩ = sub := hSliceEq
    dsimp only [parseDecimalU64Summary, List.map] at hPost
    rw [hR0] at hPost
    rcases hPost with ⟨rfl, rfl, hPd⟩
    have hEqW : (⟨c.st0, u⟩ : WorldState SepProp).withMem
        (c.st0.applyCall parseDecimalU64Summary.params [⟨0, off, sub.length⟩]
          [] parseDecimalU64Summary.consumed []) = ⟨c.st0, u⟩ := by v4_frame
    rw [hEqW]
    cases hMatch : Arm64.parseDecimalU64 sub with
    | none =>
      rw [hMatch] at hPd; rcases hPd with ⟨r1, rfl⟩
      exact hCont 0#64 r1 (by rw [hMatch])
    | some v =>
      rw [hMatch] at hPd; subst hPd
      exact hCont 1#64 v (by rw [hMatch]; exact ⟨rfl, rfl⟩)

private theorem pc_b19 (c : PcCtx) (F : SepProp) (hCmdEq : Pure.parseCliCommand c.line = parseFromLen c.line) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 }
      cliParseCommand_l2 c.ab c.retPost c.retPost (fun out _ => c.onExit out) 19
      [.int .w64 c.outPtr, .int .w64 (BitVec.ofNat 64 c.line.length), .int .w64 c.linePtr] := by
  wp_l2_steps
  refine pc_call_beq c F 7 lenCmdAtom rfl rfl c.hro.len (by decide) (by decide)
    (by simp [envGetList, envGet, arm64V4Arch, pcEnvCtx, BitVec.zero_or]; decide) ?_
  wp_erased_steps
  wp_erased_split hNotLen
  · have hLenF : (c.line == lenCmdAtom.bytes) = false := by
      cases hc : (c.line == lenCmdAtom.bytes) <;> simp [hc] at hNotLen ⊢
    wp_l2_steps
    refine pc_call_beq c F 8 isEmptyCmdAtom rfl rfl c.hro.emp (by decide) (by decide)
      (by simp [envGetList, envGet, arm64V4Arch, pcEnvCtx, BitVec.zero_or]; decide) ?_
    wp_erased_steps
    wp_erased_split hNotEmp
    · have hEmpF : (c.line == isEmptyCmdAtom.bytes) = false := by
        cases hc : (c.line == isEmptyCmdAtom.bytes) <;> simp [hc] at hNotEmp ⊢
      wp_l2_steps
      refine pc_call_beq c F 9 clearCmdAtom rfl rfl c.hro.clr (by decide) (by decide)
        (by simp [envGetList, envGet, arm64V4Arch, pcEnvCtx, BitVec.zero_or]; decide) ?_
      wp_erased_steps
      wp_erased_split hNotClr
      · have hClrF : (c.line == clearCmdAtom.bytes) = false := by
          cases hc : (c.line == clearCmdAtom.bytes) <;> simp [hc] at hNotClr ⊢
        exact pc_b25 c F (ptsToUninit (c.ab 0) 32)
          (by rw [hCmdEq]; simp [parseFromLen, hLenF, hEmpF, hClrF]) (bupd_intro _)
      · have hClrT : (c.line == clearCmdAtom.bytes) = true := by
          cases hc : (c.line == clearCmdAtom.bytes) <;> simp [hc] at hNotClr ⊢
        wp_l2_steps
        exact pc_b26 c F 7#64 (ptsToUninit (c.ab 0) 32)
          (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hCmdEq]; simp [parseFromLen, hLenF, hEmpF, hClrT]⟩)))
          (bupd_intro _)
    · have hEmpT : (c.line == isEmptyCmdAtom.bytes) = true := by
        cases hc : (c.line == isEmptyCmdAtom.bytes) <;> simp [hc] at hNotEmp ⊢
      wp_l2_steps
      exact pc_b26 c F 6#64 (ptsToUninit (c.ab 0) 32)
        (Or.inr (Or.inl ⟨rfl, by rw [hCmdEq]; simp [parseFromLen, hLenF, hEmpT]⟩))
        (bupd_intro _)
  · have hLenT : (c.line == lenCmdAtom.bytes) = true := by
      cases hc : (c.line == lenCmdAtom.bytes) <;> simp [hc] at hNotLen ⊢
    wp_l2_steps
    exact pc_b26 c F 5#64 (ptsToUninit (c.ab 0) 32)
      (Or.inl ⟨rfl, by rw [hCmdEq]; simp [parseFromLen, hLenT]⟩) (bupd_intro _)

private theorem pc_b15 (c : PcCtx) (F : SepProp) (hCmdEq : Pure.parseCliCommand c.line = parseFromWithCap c.line) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 }
      cliParseCommand_l2 c.ab c.retPost c.retPost (fun out _ => c.onExit out) 15
      [.int .w64 c.outPtr, .int .w64 (BitVec.ofNat 64 c.line.length), .int .w64 c.linePtr] := by
  wp_l2_steps
  refine pc_call_strip c F 6 withCapPfxAtom rfl rfl c.hro.wc (by decide) (by decide)
    (by simp [envGetList, envGet, arm64V4Arch, pcEnvCtx, BitVec.zero_or]; decide) fun r0 r1 hSp => ?_
  wp_erased_steps
  wp_erased_split hNoWc
  · have hSpNone : Pure.stripBytePrefix withCapPfxAtom.bytes c.line = none := by
      cases hm : Pure.stripBytePrefix withCapPfxAtom.bytes c.line with
      | none => rfl
      | some _ => rw [hm] at hSp; exfalso; exact hSp.2.1 (by simpa using hNoWc)
    exact pc_b19 c F (by rw [hCmdEq]; simp [parseFromWithCap, hSpNone])
  · cases hm : Pure.stripBytePrefix withCapPfxAtom.bytes c.line with
    | none => rw [hm] at hSp; simp [hSp] at hNoWc
    | some restBs =>
      rw [hm] at hSp; rcases hSp with ⟨rfl, _, rfl⟩
      have hApp := stripBytePrefix_eq_append hm
      have hLenApp : c.line.length = withCapPfxAtom.bytes.length + restBs.length := by
        rw [hApp, List.length_append]
      have hSl : (c.line.drop withCapPfxAtom.bytes.length).take restBs.length = restBs := by
        rw [hApp, List.drop_left, List.take_length]
      wp_l2_enter
      refine pc_call_dec c F withCapPfxAtom.bytes.length restBs (ptsToUninit (c.ab 0) 32)
        (by omega) hSl (by simp [envGetList, envGet]) fun d0 d1 hPd => ?_
      wp_erased_steps
      wp_erased_split hBadCap
      · have hPdNone : Arm64.parseDecimalU64 restBs = none := by
          cases hp : Arm64.parseDecimalU64 restBs with
          | none => rfl
          | some _ => rw [hp] at hPd; simp [hPd.1] at hBadCap
        exact pc_b25 c F (ptsToUninit (c.ab 0) 32)
          (by rw [hCmdEq]; simp [parseFromWithCap, hm, hPdNone]) (bupd_intro _)
      · cases hp : Arm64.parseDecimalU64 restBs with
        | none => rw [hp] at hPd; simp [hPd] at hBadCap
        | some capVal =>
          rw [hp] at hPd; rcases hPd with ⟨rfl, rfl⟩
          wp_l2_steps
          wp_erased_split hCapTooBig
          · have hGt : Pure.PureMaxWithCapacity < d1.toNat := by
              simpa [Pure.PureMaxWithCapacity, BitVec.ult] using hCapTooBig
            exact pc_b25 c F (ptsToUninit (c.ab 0) 32)
              (by rw [hCmdEq]; simp [parseFromWithCap, hm, hp, Nat.not_le.mpr hGt]) (bupd_intro _)
          · have hLe : d1.toNat ≤ Pure.PureMaxWithCapacity := by
              have hnot : ¬ (Pure.PureMaxWithCapacity < d1.toNat) := by
                simpa [Pure.PureMaxWithCapacity, BitVec.ult] using hCapTooBig
              omega
            wp_l2_steps
            exact pc_b14 c F d1 4#64 (Or.inr (Or.inr (Or.inr
              ⟨rfl, by rw [hCmdEq]; simp [parseFromWithCap, hm, hp, hLe]⟩)))

private theorem pc_u64_arm (c : PcCtx) (F : SepProp)
    (blkCheck blkNext : BlockId) (oid : OriginId)
    (atom : ObjDataAtom) (tag : BitVec 64) (ctor : BitVec 64 → Pure.PureCliCmd)
    (ho : c.st0.origins[oid]? = some (some ⟨.immut .discarded, ⟨c.pl.atomAddr atom.id, atom.bytes.length⟩⟩))
    (hBytes : c.st0.bytes oid = atom.bytes)
    (hBnd : (c.pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64)
    (hAtomLt : atom.bytes.length < 2 ^ 64) (hNe0 : (0 : OriginId) ≠ oid)
    (hCase : (blkCheck = 11 ∧ blkNext = 15 ∧ oid = 5 ∧ atom = containsPfxAtom ∧ tag = 3#64 ∧ ctor = .contains) ∨
             (blkCheck = 8 ∧ blkNext = 11 ∧ oid = 4 ∧ atom = getPfxAtom ∧ tag = 1#64 ∧ ctor = .get) ∨
             (blkCheck = 5 ∧ blkNext = 8 ∧ oid = 3 ∧ atom = removePfxAtom ∧ tag = 2#64 ∧ ctor = .remove))
    (hSome : ∀ rest, Pure.stripBytePrefix atom.bytes c.line = some rest →
      Pure.parseCliCommand c.line = (Arm64.parseDecimalU64 rest).map ctor)
    (hNext : Pure.stripBytePrefix atom.bytes c.line = none →
      (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 }
        cliParseCommand_l2 c.ab c.retPost c.retPost (fun out _ => c.onExit out) blkNext
        [.int .w64 c.outPtr, .int .w64 (BitVec.ofNat 64 c.line.length), .int .w64 c.linePtr]) :
    (interpWorld (L := atomIpm) sepPropState ⟨c.st0, ptsToUninit (c.ab 0) 32⟩ ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased (pcEnvCtx c.pl) { tlsBase := 0#64 }
      cliParseCommand_l2 c.ab c.retPost c.retPost (fun out _ => c.onExit out) blkCheck
      [.int .w64 c.outPtr, .int .w64 (BitVec.ofNat 64 c.line.length), .int .w64 c.linePtr] := by
  rcases hCase with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    wp_l2_steps
    refine pc_call_strip c F _ _ ho hBytes hBnd hAtomLt hNe0
      (by simp [envGetList, envGet, arm64V4Arch, pcEnvCtx, BitVec.zero_or]; decide) fun r0 r1 hSp => ?_
    wp_erased_steps
    wp_erased_split hNoPfx
    · refine hNext ?_
      split at hSp
      · exfalso; exact hSp.2.1 (by simpa using hNoPfx)
      · assumption
    · split at hSp
      · rename_i restBs hm
        rcases hSp with ⟨rfl, _, rfl⟩
        have hApp := stripBytePrefix_eq_append hm
        have hLenApp := congrArg List.length hApp
        rw [List.length_append] at hLenApp
        wp_l2_enter
        try wp_erased_steps
        refine pc_call_dec c F _ restBs (ptsToUninit (c.ab 0) 32)
          ?_ ?_ (by simp [envGetList, envGet]; rfl) fun d0 d1 hPd => ?_
        · omega
        · rw [hApp, List.drop_left, List.take_length]
        wp_erased_steps
        wp_erased_split hBadVal
        · have hPdNone : Arm64.parseDecimalU64 restBs = none := by
            cases hp : Arm64.parseDecimalU64 restBs with
            | none => rfl
            | some _ => rw [hp] at hPd; simp [hPd.1] at hBadVal
          exact pc_b25 c F (ptsToUninit (c.ab 0) 32)
            (by rw [hSome restBs hm, hPdNone]; rfl) (bupd_intro _)
        · cases hp : Arm64.parseDecimalU64 restBs with
          | none => rw [hp] at hPd; simp [hPd] at hBadVal
          | some v =>
            rw [hp] at hPd; rcases hPd with ⟨rfl, rfl⟩
            wp_l2_steps
            refine pc_b14 c F d1 _ ?_
            first
              | exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hSome restBs hm, hp]; rfl⟩))
              | exact Or.inl ⟨rfl, by rw [hSome restBs hm, hp]; rfl⟩
              | exact Or.inr (Or.inl ⟨rfl, by rw [hSome restBs hm, hp]; rfl⟩)
      · simp [hSp] at hNoPfx

/-- `parseCommandAtom` satisfies `parseCommandSpec`, matching `Pure.parseCliCommand line` 1:1
    (proved via `ProofLib.V4.Shallow`: `reaches_materialize_flatSlab`,
    `reaches_of_regionLiftTerm_noTpidrWith`, 10-origin `Origins` `MemState`, `CallSummary` + `InstOk`
    + `wpOps_call_world_summary` + `v4_frame`, and `wpOps_store_world`). -/
theorem parse_command_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr parseCommandAtom.id) ctx
      (parseCommandSpec outPtr linePtr dqLine line) := by
  have hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_split : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hVen : ctx ⊢ AtomVeneersLoaded parseCommandAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => by
        dsimp only [parseCommandAtom, rNvCsgSBH4q8JdHO_13hashbrown_cli13parse_commandAtom] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact hpl.ven_pc_sp_ins | exact hpl.ven_pc_split
          | exact hpl.ven_pc_dec_ik | exact hpl.ven_pc_dec_iv
          | exact hpl.ven_pc_sp_rem | exact hpl.ven_pc_dec_rem
          | exact hpl.ven_pc_sp_get | exact hpl.ven_pc_dec_get
          | exact hpl.ven_pc_sp_con | exact hpl.ven_pc_dec_con
          | exact hpl.ven_pc_sp_wc  | exact hpl.ven_pc_dec_wc
          | exact hpl.ven_pc_beq_len | exact hpl.ven_pc_beq_emp | exact hpl.ven_pc_beq_clr
          | (rcases hkind with hk | hk <;> cases hk)
  let cStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 1 then 48 else 0
  have hLower := cliParseCommand_lowerSoundWith onExit pl ctx (pcEnvCtx pl) 48 cStack
    hcode hVen
    (by intro d hd; simp only [cliParseCommand_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> decide)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [cliParseCommand_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · -- `strip_prefix` (`sym = 1, ccId = 1`)
        rcases hCall with ⟨_, _, st, s0, s1, o0, o1, ho0, hnw0, hle0, hne0, hlt0, ho1, hnw1, hle1, hws, hne, rfl⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · have hCc : calleeCc = aapcs64CallConv 4 2 0 0 := by
            simp [cliParseCommand_ccTable, cliParseCommand_ccEntries] at hLk; exact hLk.symm
          subst hCc
          have hSigEq : sig = CallSig.c 4 2 48 .sysv := by
            simp [cStack] at hSig; exact hSig.symm
          subst hSigEq
          refine ⟨rfl, ?_⟩
          rw [LinkPlacement.resolveTarget_zero]
          change ctx ⊢ FnSpecAt onExit (pl.atomAddr stripPrefixAtom.id + 0#64) _
          rw [BitVec.add_zero]
          exact fnSpecAt_stripPrefixNicheSummary 1 st s0 s1 o0 o1 ho0 hnw0 hle0 hne0 hlt0
            ho1 hnw1 hle1 hws hne hpl hcode_sp hcode_beq
        · cases h
        · cases h
        · cases h
      · -- `split_once_space` (`sym = 2, ccId = 2`)
        rcases hCall with ⟨h, _⟩ |
          ⟨_, _, sOutPtr, st, s0, o0, ho0, hnw0, hle0, hne0, hlt0, hal, hnwOut, hws, rfl⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · have hCc : calleeCc = aapcs64Sret 2 := by
            simp [cliParseCommand_ccTable, cliParseCommand_ccEntries] at hLk; exact hLk.symm
          subst hCc
          have hSigEq : sig = aapcs64SretCallSig 2 0 .sysv := by
            simp [cStack] at hSig; exact hSig.symm
          subst hSigEq
          refine ⟨rfl, ?_⟩
          rw [LinkPlacement.resolveTarget_zero]
          change ctx ⊢ FnSpecAt onExit (pl.atomAddr splitOnceSpaceAtom.id + 0#64) _
          rw [BitVec.add_zero]
          exact fnSpecAt_splitOnceSpaceWorld 2 sOutPtr st s0 o0 ho0 hnw0 hle0 hne0 hlt0
            hal hnwOut hws hcode_split
        · cases h
        · cases h
      · -- `parse_decimal_u64` (`sym = 3, ccId = 3`)
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, st, s0, o0, ho0, hnw0, hle0, hws, rfl⟩ | ⟨h, _⟩
        · cases h
        · cases h
        · have hCc : calleeCc = aapcs64CallConv 2 2 0 0 := by
            simp [cliParseCommand_ccTable, cliParseCommand_ccEntries] at hLk; exact hLk.symm
          subst hCc
          have hSigEq : sig = CallSig.c 2 2 0 .sysv := by
            simp [cStack] at hSig; exact hSig.symm
          subst hSigEq
          refine ⟨rfl, ?_⟩
          rw [LinkPlacement.resolveTarget_zero]
          change ctx ⊢ FnSpecAt onExit (pl.atomAddr parseDecimalU64Atom.id + 0#64) _
          rw [BitVec.add_zero]
          exact fnSpecAt_parseDecimalU64Summary 3 st s0 o0 ho0 hnw0 hle0 hws hcode_dec
        · cases h
      · -- `bytes_eq` (`sym = 9, ccId = 4`)
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, st, s0, s1, o0, o1, ho0, hnw0, hle0, ho1, hnw1, hle1, hws, hne, rfl⟩
        · cases h
        · cases h
        · cases h
        · have hCc : calleeCc = aapcs64CallConv 4 1 0 0 := by
            simp [cliParseCommand_ccTable, cliParseCommand_ccEntries] at hLk; exact hLk.symm
          subst hCc
          have hSigEq : sig = CallSig.c 4 1 0 .sysv := by
            simp [cStack] at hSig; exact hSig.symm
          subst hSigEq
          refine ⟨rfl, ?_⟩
          rw [LinkPlacement.resolveTarget_zero]
          change ctx ⊢ FnSpecAt onExit (pl.atomAddr bytesEqAtom.id + 0#64) _
          rw [BitVec.add_zero]
          exact fnSpecAt_bytesEqSummary 4 st s0 s1 o0 o1 ho0 hnw0 hle0 ho1 hnw1 hle1 hws hne hcode_beq)
    (by intro desc hMem
        simp only [cliParseCommand_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp [pcEnvCtx, LinkPlacement.resolveTarget]; rfl))
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [parseCommandSpec]
  -- Extract the 8 `.rodata` atoms from persistent `ctx` and materialize `ptsToUninit outPtr 24` into `FlatSlab`.
  refine Reaches.mono_pre (P' := ⌜rb.x0 = linePtr ∧ rb.x1 = BitVec.ofNat 64 line.length ∧
      rb.x8 = outPtr ∧ linePtr ≠ 0#64 ∧ linePtr.toNat + line.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ (ptsToUninit outPtr 24 ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo linePtr dqLine line)))
    (by sep_perm) ?_
  refine Reaches.pure_left ?_
  rintro ⟨hx0, hx1, hx8, hline_ne0, hline_lt, _hout_al, hout_nw⟩
  refine reaches_with_roDataAtom insertPfxAtom pl
    (Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)) rfl (by decide) fun hb_ins => ?_
  refine Reaches.mono_pre (by sep_perm) <| reaches_with_roDataAtom removePfxAtom pl
    (Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)) rfl (by decide) fun hb_rem => ?_
  refine Reaches.mono_pre (by sep_perm) <| reaches_with_roDataAtom getPfxAtom pl
    (Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)) rfl (by decide) fun hb_get => ?_
  refine Reaches.mono_pre (by sep_perm) <| reaches_with_roDataAtom containsPfxAtom pl
    (Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)) rfl (by decide) fun hb_con => ?_
  refine Reaches.mono_pre (by sep_perm) <| reaches_with_roDataAtom withCapPfxAtom pl
    (Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)) rfl (by decide) fun hb_wc => ?_
  refine Reaches.mono_pre (by sep_perm) <| reaches_with_roDataAtom lenCmdAtom pl
    (Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)) rfl (by decide) fun hb_len => ?_
  refine Reaches.mono_pre (by sep_perm) <| reaches_with_roDataAtom isEmptyCmdAtom pl
    (Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)) rfl (by decide) fun hb_emp => ?_
  refine Reaches.mono_pre (by sep_perm) <| reaches_with_roDataAtom clearCmdAtom pl
    (Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)) rfl (by decide) fun hb_clr => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _) ?_
  refine reaches_materialize_flatSlab outPtr 24 hout_nw fun sOut hsBase hsLen => ?_
  let st0 := pcMemState pl linePtr dqLine line outPtr sOut.toBytes
  have hsToLen : sOut.toBytes.length = 24 := by rw [sOut.toBytes_length, hsLen]
  have hInterpSt0 :
      (ptsTo linePtr dqLine line ∗ sOut.interp (L := atomIpm) ∗
        ptsTo (pl.atomAddr insertPfxAtom.id) .discarded insertPfxAtom.bytes ∗
        ptsTo (pl.atomAddr removePfxAtom.id) .discarded removePfxAtom.bytes ∗
        ptsTo (pl.atomAddr getPfxAtom.id) .discarded getPfxAtom.bytes ∗
        ptsTo (pl.atomAddr containsPfxAtom.id) .discarded containsPfxAtom.bytes ∗
        ptsTo (pl.atomAddr withCapPfxAtom.id) .discarded withCapPfxAtom.bytes ∗
        ptsTo (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes ∗
        ptsTo (pl.atomAddr isEmptyCmdAtom.id) .discarded isEmptyCmdAtom.bytes ∗
        ptsTo (pl.atomAddr clearCmdAtom.id) .discarded clearCmdAtom.bytes) ⊢
      interp (L := atomIpm) st0 := by
    change _ ⊢ ptsTo linePtr dqLine line ∗ ptsTo outPtr .full sOut.toBytes ∗
      ptsTo (pl.atomAddr insertPfxAtom.id) .discarded insertPfxAtom.bytes ∗
      ptsTo (pl.atomAddr removePfxAtom.id) .discarded removePfxAtom.bytes ∗
      ptsTo (pl.atomAddr getPfxAtom.id) .discarded getPfxAtom.bytes ∗
      ptsTo (pl.atomAddr containsPfxAtom.id) .discarded containsPfxAtom.bytes ∗
      ptsTo (pl.atomAddr withCapPfxAtom.id) .discarded withCapPfxAtom.bytes ∗
      ptsTo (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes ∗
      ptsTo (pl.atomAddr isEmptyCmdAtom.id) .discarded isEmptyCmdAtom.bytes ∗
      ptsTo (pl.atomAddr clearCmdAtom.id) .discarded clearCmdAtom.bytes ∗ emp
    have hOutEq : sOut.interp (L := atomIpm) = ptsTo outPtr .full sOut.toBytes := by
      unfold FlatSlab.interp; rw [hsBase]; rfl
    rw [hOutEq]; sep_perm
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ interp (L := atomIpm) st0)
    (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hInterpSt0)))) ?_
  let entryPre : (AllocaId → BitVec 64) → List Val → WorldState SepProp → Prop :=
    fun ab args w =>
      args = [.int .w64 linePtr, .int .w64 (BitVec.ofNat 64 line.length), .int .w64 outPtr] ∧
      w = ⟨st0, ptsToUninit (ab 0) 32⟩ ∧
      (ab 0).toNat + 32 ≤ 2 ^ 64
  refine reaches_of_regionLiftTerm_noTpidrWith (stSpec := sepPropState)
    (rv := { entry := 0, bodyBlocks := List.range 28, exits := [] })
    (pre := entryPre) (exitPost := fun _ _ _ => False)
    rfl rfl hsp hcap hLower ?_ fun ab hAb => ?_
  · intro ab _hAb
    change (interp (L := atomIpm) st0 ∗ allocaRes [{ size := 32, align := 16 }] ab) ⊢ _
    rw [allocaRes_singleton, sepConj_emp]
    refine Entails.trans (by rw [interpWorld_atom_eq, sepPropState_interp]; sep_perm :
      (interp (L := atomIpm) st0 ∗ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32)) ⊢
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ interpWorld (L := atomIpm) sepPropState ⟨st0, ptsToUninit (ab 0) 32⟩) ?_
    refine pure_sepConj_elim_left fun hAbNw => ?_
    refine Entails.trans ?_ (sepExists_intro _ ⟨st0, ptsToUninit (ab 0) 32⟩)
    refine pure_sepConj_intro_left ⟨?_, rfl, hAbNw⟩ Entails.rfl
    change [Val.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] = _
    simp [hx0, hx1, hx8]
  · intro args w F ⟨hArgs, hw, hAbNw⟩ _hExit
    subst hArgs; subst hw
    let c : PcCtx :=
      { pl, outPtr, linePtr, dqLine, line, outBytes := sOut.toBytes, ab, onExit,
        hline_ne0, hline_lt, hout_nw, hout_len := hsToLen,
        hAbAl := pc_ab0_align8 hAb, hAbNw,
        hro := ⟨hb_ins, hb_rem, hb_get, hb_con, hb_wc, hb_len, hb_emp, hb_clr⟩ }
    -- Entry `b0`: try `strip_prefix(line, "insert ")`, then `insert` arm (`b1..b4`) or `b5..b19` cascade!
    wp_l2_steps
    refine pc_call_strip c F 2 insertPfxAtom rfl rfl hb_ins (by decide) (by decide)
      (by simp [c, envGetList, envGet, arm64V4Arch, pcEnvCtx, BitVec.zero_or]; decide) fun r0 r1 hSp => ?_
    wp_erased_steps
    wp_erased_split hNotIns
    · have hSpNone : Pure.stripBytePrefix insertPfxAtom.bytes line = none := by
        cases hm : Pure.stripBytePrefix insertPfxAtom.bytes line with
        | none => rfl
        | some _ => rw [hm] at hSp; exfalso; exact hSp.2.1 (by simpa using hNotIns)
      have hRem := parseCliCommand_of_insert_none hSpNone
      simp only [BitVec.zero_or]
      exact pc_u64_arm c F 5 8 3 removePfxAtom 2#64 .remove rfl rfl hb_rem (by decide) (by decide)
        (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
        (fun rest hm => by rw [hRem]; simp [c, parseFromRemove, hm])
        (fun hRemNone =>
          have hGet : Pure.parseCliCommand line = parseFromGet line := by
            rw [hRem]; simp [c, parseFromRemove, hRemNone]
          pc_u64_arm c F 8 11 4 getPfxAtom 1#64 .get rfl rfl hb_get (by decide) (by decide)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
            (fun rest hm => by rw [hGet]; simp [c, parseFromGet, hm])
            (fun hGetNone =>
              have hCon : Pure.parseCliCommand line = parseFromContains line := by
                rw [hGet]; simp [c, parseFromGet, hGetNone]
              pc_u64_arm c F 11 15 5 containsPfxAtom 3#64 .contains rfl rfl hb_con (by decide) (by decide)
                (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
                (fun rest hm => by rw [hCon]; simp [c, parseFromContains, hm])
                (fun hConNone =>
                  pc_b15 c F (by rw [hCon]; simp [c, parseFromContains, hConNone]))))
    · cases hm : Pure.stripBytePrefix insertPfxAtom.bytes line with
      | none => rw [hm] at hSp; simp [hSp] at hNotIns
      | some restBs =>
        rw [hm] at hSp; rcases hSp with ⟨rfl, hRestNe0, rfl⟩
        have hCmdIns := parseCliCommand_of_insert_some hm
        have hApp := stripBytePrefix_eq_append hm
        have hLenApp : line.length = insertPfxAtom.bytes.length + restBs.length := by
          rw [hApp, List.length_append]
        have hSlRest : (line.drop insertPfxAtom.bytes.length).take restBs.length = restBs := by
          rw [hApp, List.drop_left, List.take_length]
        have hRestBnd : (linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length).toNat + restBs.length < 2 ^ 64 := by
          have h7lt : insertPfxAtom.bytes.length < 2 ^ 64 := by omega
          have hsum : linePtr.toNat + insertPfxAtom.bytes.length < 2 ^ 64 := by omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h7lt, Nat.mod_eq_of_lt hsum]
          omega
        wp_l2_steps
        -- `b1`: call `split_once_space(restPtr, restLen, ab 0)` framing all 10 origins in `c.st0` by `rfl`!
        have hCallSp : (pcEnvCtx pl).calls 2 2
            (splitOnceSpaceWorldSpec 2 (ab 0) c.st0 ⟨0, insertPfxAtom.bytes.length, restBs.length⟩) :=
          Or.inr (Or.inl ⟨rfl, rfl, ab 0, c.st0, ⟨0, insertPfxAtom.bytes.length, restBs.length⟩,
            ⟨.immut dqLine, ⟨linePtr, line.length⟩⟩, rfl, c.nwLine, by dsimp only; omega,
            hRestNe0, hRestBnd, c.hAbAl, hAbNw, c.ws0, rfl⟩)
        refine wpOps_call_splitOnceSpace_world hCallSp
          (InstOk.of_params1_immut _ rfl rfl) ?_ ?_
        · have hRestLt : restBs.length < 2 ^ 64 := by omega
          simp [splitOnceSpaceSummary, envGetList, envGet, sliceExtents, sliceExtent,
            sliceExtentAux, c, PcCtx.st0, pcMemState, Nat.mod_eq_of_lt hRestLt]
        · have hReadRest : c.st0.readSlice ⟨0, insertPfxAtom.bytes.length, restBs.length⟩ = restBs :=
            hSlRest
          have hBaseRest : (sliceExtent c.st0.origins ⟨0, insertPfxAtom.bytes.length, restBs.length⟩).base =
              linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length := rfl
          rw [hReadRest, hBaseRest]
          let restPtr := linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length
          cases hSplit : Pure.splitFirstByte 0x20#8 restBs with
          | none =>
            have hSlotEq : interpWorld (L := atomIpm) sepPropState
                ⟨c.st0, SplitOnceSlotOwn (ab 0) restPtr none⟩ =
                (interp (L := atomIpm) c.st0 ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 24) := by
              rw [interpWorld_atom_eq, sepPropState_interp]; rfl
            rw [hSlotEq]
            wp_erased_steps
            wp_erased_split hZeroSp
            · rw [← hSlotEq, BitVec.zero_or]
              exact pc_b25 c F (SplitOnceSlotOwn (ab 0) restPtr none)
                (by rw [hCmdIns, hSplit]) (splitOnceSlotOwn_to_uninit (ab 0) restPtr none)
            · exfalso; simp at hZeroSp
          | some pair =>
            rcases pair with ⟨ks, vs⟩
            have hAppSp := splitFirstByte_eq_append hSplit
            have hLenSp : restBs.length = ks.length + 1 + vs.length := by
              rw [hAppSp]; simp [List.length_append]; omega
            have hSlKs : (line.drop insertPfxAtom.bytes.length).take ks.length = ks := by
              rw [hApp, List.drop_left, hAppSp, List.append_assoc, List.take_left]
            have hSlVs : (line.drop (insertPfxAtom.bytes.length + (ks.length + 1))).take vs.length = vs := by
              rw [hApp, hAppSp]
              have hEqA : insertPfxAtom.bytes ++ (ks ++ [0x20#8] ++ vs) =
                  (insertPfxAtom.bytes ++ (ks ++ [0x20#8])) ++ vs := by simp [List.append_assoc]
              have hLenA : (insertPfxAtom.bytes ++ (ks ++ [0x20#8])).length =
                  insertPfxAtom.bytes.length + (ks.length + 1) := by simp [List.length_append]
              rw [hEqA, ← hLenA, List.drop_left, List.take_length]
            have hSlotSplit :
                SplitOnceSlotOwn (ab 0) restPtr (some (ks, vs)) =
                  (ptsToU64 (ab 0) .full restPtr ∗
                    ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ks.length) ∗
                    ptsToU64 (ab 0 + 16#64) .full (restPtr + BitVec.ofNat 64 (ks.length + 1)) ∗
                    ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 vs.length)) := by
              dsimp only [SplitOnceSlotOwn, ptsToU64]
              rw [ptsTo_append (by simp [AsmCore.leBytes64])]
              have h8 : (leBytes64 (BitVec.ofNat 64 ks.length)).length = 8 := by simp [AsmCore.leBytes64]
              have ha16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
              rw [h8, show BitVec.ofNat 64 8 = 8#64 from rfl, ha16]
              sep_perm
            have hWorldSplit : interpWorld (L := atomIpm) sepPropState
                ⟨c.st0, SplitOnceSlotOwn (ab 0) restPtr (some (ks, vs))⟩ =
                (interp (L := atomIpm) c.st0 ∗
                  ptsToU64 (ab 0) .full restPtr ∗
                  ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ks.length) ∗
                  ptsToU64 (ab 0 + 16#64) .full (restPtr + BitVec.ofNat 64 (ks.length + 1)) ∗
                  ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 vs.length)) := by
              rw [interpWorld_atom_eq, sepPropState_interp, hSlotSplit]
            rw [hWorldSplit]
            wp_erased_steps
            -- `wp_erased_steps` resolved `restPtr == 0#64` to `false` via `hRestNe0` and entered `b2`!
            rw [BitVec.zero_or]
            wp_l2_steps
            refine Entails.trans (Q := interpWorld (L := atomIpm) sepPropState
                ⟨c.st0, SplitOnceSlotOwn (ab 0) restPtr (some (ks, vs))⟩ ∗ F)
              (by rw [hWorldSplit]; sep_perm) ?_
            refine pc_call_dec c F insertPfxAtom.bytes.length ks
              (SplitOnceSlotOwn (ab 0) restPtr (some (ks, vs))) (by dsimp only [c]; omega) hSlKs
              (by simp [c, envGetList, envGet, restPtr]) fun k0 k1 hPk => ?_
            wp_erased_steps
            wp_erased_split hBadK
            · have hPkNone : Arm64.parseDecimalU64 ks = none := by
                cases hp : Arm64.parseDecimalU64 ks with
                | none => rfl
                | some _ => rw [hp] at hPk; simp [hPk.1] at hBadK
              exact pc_b25 c F (SplitOnceSlotOwn (ab 0) restPtr (some (ks, vs)))
                (by simp [c, hCmdIns, hSplit, hPkNone])
                (splitOnceSlotOwn_to_uninit (ab 0) restPtr (some (ks, vs)))
            · cases hpK : Arm64.parseDecimalU64 ks with
              | none => rw [hpK] at hPk; simp [hPk] at hBadK
              | some kVal =>
                rw [hpK] at hPk; rcases hPk with ⟨rfl, rfl⟩
                -- `b3`: call `parse_decimal_u64(vs)`!
                wp_l2_steps
                have hVsPtr : restPtr + BitVec.ofNat 64 (ks.length + 1) =
                    linePtr + BitVec.ofNat 64 (insertPfxAtom.bytes.length + (ks.length + 1)) := by
                  dsimp only [restPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                refine pc_call_dec c F (insertPfxAtom.bytes.length + (ks.length + 1)) vs
                  (SplitOnceSlotOwn (ab 0) restPtr (some (ks, vs))) (by dsimp only [c]; omega) hSlVs
                  (by simp [c, envGetList, envGet, BitVec.zero_or, hVsPtr]) fun v0 v1 hPv => ?_
                wp_erased_steps
                wp_erased_split hBadV
                · have hPvNone : Arm64.parseDecimalU64 vs = none := by
                    cases hp : Arm64.parseDecimalU64 vs with
                    | none => rfl
                    | some _ => rw [hp] at hPv; simp [hPv.1] at hBadV
                  exact pc_b25 c F (SplitOnceSlotOwn (ab 0) restPtr (some (ks, vs)))
                    (by simp [c, hCmdIns, hSplit, hpK, hPvNone])
                    (splitOnceSlotOwn_to_uninit (ab 0) restPtr (some (ks, vs)))
                · cases hpV : Arm64.parseDecimalU64 vs with
                  | none => rw [hpV] at hPv; simp [hPv] at hBadV
                  | some vVal =>
                    rw [hpV] at hPv; rcases hPv with ⟨rfl, rfl⟩
                    -- `b4`: store 3 `u64`s (`0, kVal, vVal`) to Origin 1 (`outPtr`) via `wpOps_store_world`!
                    wp_l2_steps
                    refine wpOps_store_world (s := ⟨1, 0, 8⟩) rfl (c.wrOut 0 (by decide))
                      (by simpa using c.resOut 0 (by decide)) c.ws0 ?_
                    wp_erased_steps
                    refine wpOps_store_world (s := ⟨1, 8, 8⟩) rfl (c.wrOut 8 (by decide))
                      (c.resOut 8 (by decide)) (c.wsStep _ 0 _ rfl c.ws0 (by decide)) ?_
                    wp_erased_steps
                    refine wpOps_store_world (s := ⟨1, 16, 8⟩) rfl (c.wrOut 16 (by decide))
                      (c.resOut 16 (by decide))
                      (c.wsStep _ 8 _ rfl (c.wsStep _ 0 _ rfl c.ws0 (by decide)) (by decide)) ?_
                    wp_erased_steps
                    have hStEq :
                        (((c.st0.writeSlice ⟨1, 0, 8⟩ (leBytes64 0#64)).writeSlice
                            ⟨1, 8, 8⟩ (leBytes64 k1)).writeSlice
                            ⟨1, 16, 8⟩ (leBytes64 v1)) =
                          c.st0.writeOrigin 1 (spliceBytes (spliceBytes (spliceBytes sOut.toBytes
                            0 8 (leBytes64 0#64)) 8 8 (leBytes64 k1)) 16 8 (leBytes64 v1)) := by
                      rw [writeSlice_eq_writeOrigin (st := c.st0), writeSlice_writeOrigin_same,
                        writeSlice_writeOrigin_same]; rfl
                    dsimp only [WorldState.withMem]
                    simp only [BitVec.zero_or]
                    rw [hStEq]
                    exact pc_b27 c F _ (SplitOnceSlotOwn (ab 0) restPtr (some (ks, vs)))
                      (by simp only [c, hCmdIns, hSplit, hpK, hpV]
                          exact cliCmd_pack_insert outPtr sOut.toBytes hsToLen k1 v1)
                      (splitOnceSlotOwn_to_uninit (ab 0) restPtr (some (ks, vs)))

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli13parse_command"]
theorem parse_command_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr parseCommandSym) ctx
      (parseCommandSpec outPtr linePtr dqLine line) := by
  rw [hpl.sym_parse_command]
  exact parse_command_atom_ok outPtr linePtr dqLine line hpl hctx

/-! ## 7. `Stdout` Literal Fast Path, `print_bool`, & `print_u64` -/

/-- Lift `StdoutFmtWriteDeps` to a stronger persistent context `ctx ⊢ ctx0`. -/
theorem liftStdoutFmtWriteDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx0 ctx : SepProp} [SepPersistent ctx0] [SepPersistent ctx]
    {outBytes : List (BitVec 8)}
    (hctx : ctx ⊢ ctx0) (d : StdoutFmtWriteDeps onExit pl ctx0 outBytes) :
    StdoutFmtWriteDeps onExit pl ctx outBytes where
  hvtab_adapt := Entails.trans hctx d.hvtab_adapt
  hcode_astr  := Entails.trans hctx d.hcode_astr
  hcode_lwa   := Entails.trans hctx d.hcode_lwa
  hcode_mr    := Entails.trans hctx d.hcode_mr
  hcode_fl    := Entails.trans hctx d.hcode_fl
  hcode_uw    := Entails.trans hctx d.hcode_uw
  hgot_os     := Entails.trans hctx d.hgot_os
  hsym_lwa    := d.hsym_lwa
  hsym_mr     := d.hsym_mr
  hven_astr   := d.hven_astr
  hven_mr     := d.hven_mr
  hven_mc1    := d.hven_mc1
  hven_fl     := d.hven_fl
  hven_mc2    := d.hven_mc2
  hven_uw     := d.hven_uw
  hven_mc3    := d.hven_mc3
  hven_fl_wr  := d.hven_fl_wr
  hven_fl_mm  := d.hven_fl_mm
  hven_uw_wr  := d.hven_uw_wr
  hwrite      := fun dq bs out => AbiCallOk.mono_ctx hctx (d.hwrite dq bs out)
  hmemcpy     := fun dq s => AbiCallOk.mono_ctx hctx (d.hmemcpy dq s)
  hmemmove    := AbiCallOk.mono_ctx hctx d.hmemmove
  hsym_fw     := d.hsym_fw
  hcode_fw    := Entails.trans hctx d.hcode_fw
  hcode_disp  := Entails.trans hctx d.hcode_disp
  hcode_inner := Entails.trans hctx d.hcode_inner
  hlut        := Entails.trans hctx d.hlut
  hsym_pad    := d.hsym_pad
  hcode_pad   := Entails.trans hctx d.hcode_pad
  hcode_wp    := Entails.trans hctx d.hcode_wp
  hven_inner  := d.hven_inner
  hven_pad    := d.hven_pad
  hven_wp     := d.hven_wp

/-- Thread and `STDOUT` global invariants shared across all CLI `Stdout` calls. -/
structure StdoutCliInvs (pl : LinkPlacement) (tp tid : BitVec 64) : Prop where
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64
  tid_nonnull : tid ≠ 0#64
  tls_align : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0

/-- Read-only runtime environment (`OUTPUT_CAPTURE_USED`, `tpidr_el0`, TLS thread ID, LSE flag)
    preserved verbatim across every CLI `Stdout` call. -/
@[expose] def StdoutCliEnv (pl : LinkPlacement) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) : SepProp :=
  ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
  tpidrOwn dqTp tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag

/-- Unified `Stdout` global + stream ownership across cold-start (`sc = true`: uninitialized
    `RWDataAtomInit stdoutGlobalAtom pl`) and steady-state (`sc = false`: initialized
    `StdoutInstanceReady pl m []` with empty `LineWriter` buffer). -/
@[expose] def StdoutCliOwn {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (sc : Bool) (outBytes : List (BitVec 8)) : SepProp :=
  (if sc then RWDataAtomInit stdoutGlobalAtom pl else StdoutInstanceReady pl m []) ∗
  stdoutStream outBytes

/-- Stack budget upper-bounding both cold-start and steady-state `stdio::_print` calls. -/
@[expose] def stdioPrintCliStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (rs : RustStdIface onExit pl m) : Nat :=
  96 + Nat.max (176 + rs.allocStackNeed) 576

private theorem lineWriterStep_empty_of_last_newline (outBytes bs : List (BitVec 8))
    (hne : 0 < bs.length)
    (hlast : RustStd.Pure.findLastByte bs RustStd.Pure.NEWLINE_BYTE = some (bs.length - 1)) :
    RustStd.Pure.lineWriterStep outBytes [] bs = (outBytes ++ bs, []) := by
  rw [RustStd.Pure.lineWriterStep_of_some hlast]
  have h1 : bs.length - 1 + 1 = bs.length := by omega
  rw [h1, List.nil_append, List.take_length, List.drop_length]

private theorem fw_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rc : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rc ∗ R)
    (hk : ∀ rc0 : MachineRegs, rc0 = rc → Reaches onExit pc (regsOwn rc0 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (hk rc rfl)

private theorem step_atom_tail_call_br_framed {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx]
    {rb rb_cur : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {callerPost : MachineRegs → SepProp}
    (hpre : P ⊢ spec.pre rb_cur ∗ ctx ∗ StackBelow rb.sp cap ∗ R)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.br rn))
    (htarget : rb_cur.readReg64 rn = entry)
    (hcs : CalleeSavedPreserved rb rb_cur)
    (hx30 : rb_cur.x30 = rb.x30)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' →
      spec.post rb_cur rb' ∗ R ⊢ callerPost rb') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (regsOwn rb_cur ∗ P)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ callerPost rb') := by
  refine Reaches.mono_pre ?_
    (step_atom_tail_call_br hcode hoff_align hoff_bound hnone halign_atom hdec
      htarget hcs hx30 hsp hcap hok hpost)
  refine Entails.trans (sepConj_mono_right (regsOwn rb_cur) hpre) ?_
  sep_perm

/-- `core::fmt::write` fast path (`x3 = 2 * bs.length + 1`, odd `as_str()` representation) on
    `Adapter<StdoutLock>` for newline-terminated static byte slices of length `5` or `6`
    (`"true\n"`, `"false\n"`, `"none\n"`), flushing `bs` directly to `stdoutStream`. -/
theorem core_fmt_write_literal_stdout_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr lockPtr bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8))
    (hlen_cases : bs.length = 5 ∨ bs.length = 6)
    (hlast : RustStd.Pure.findLastByte bs RustStd.Pure.NEWLINE_BYTE = some (bs.length - 1))
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hab : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl)
        strPtr (BitVec.ofNat 64 (2 * bs.length + 1)) 256
        (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
          ptsTo strPtr dq bs ∗ stdoutStream outBytes)
        (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
          ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs))
        0#32) := by
  rw [hdeps.hsym_fw]
  have hcode_fw := hdeps.hcode_fw
  have hws_ok := adapter_stdout_lock_write_str_of_deps adapterPtr .full lockPtr .full
    (stdoutGlobalAddr pl) 1024#64 bufPtr strPtr dq bs [] outBytes
    (RustStd.Pure.LineWriterBufInv_init _) hdeps
  rcases hab with ⟨hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hcap_err⟩
  have hfit : ([] : List (BitVec 8)).length + bs.length < (1024#64 : BitVec 64).toNat := by
    rcases hlen_cases with h | h <;> rw [h] <;> decide
  have hlws := lineWriterStep_empty_of_last_newline outBytes bs (by omega) hlast
  have hbit0 : (BitVec.ofNat 64 (2 * bs.length + 1)).getLsbD 0 = true := by
    rcases hlen_cases with h | h <;> rw [h] <;> decide
  have hshr1 : (BitVec.ofNat 64 (2 * bs.length + 1)) >>> 1 = BitVec.ofNat 64 bs.length := by
    rcases hlen_cases with h | h <;> rw [h] <;> decide
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [coreFmtWriteTargetSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = adapterPtr ∧ rb.x1 = adapterStdoutLockVtableAddr pl ∧
      rb.x2 = strPtr ∧ rb.x3 = BitVec.ofNat 64 (2 * bs.length + 1))
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3⟩
  apply Reaches.assert_pure (φ := (adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0)
    (Entails.trans (by sep_frame : _ ⊢ ctx)
      (Entails.trans hdeps.hvtab_adapt (adapterVtable_slot24_align pl)))
  intro hvt_slot_align
  have hvtab_slot : ctx ⊢ ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
      (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)) :=
    Entails.trans hdeps.hvtab_adapt (adapterStdoutLockVtable_write_str_slot pl)
  sym_stack_alloc 112
  sym_block 10
  simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  sym_branch htbnz
  · apply Reaches.with_ctx_ptsTo_discarded hvtab_slot
    sym_block 11
    norm_regs
    sym_stack_free
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
    refine step_atom_tail_call_br_framed
      (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom)
      (pl := pl) (off := 0x188) (rn := .gpr 3#5)
      (entry := pl.atomAddr adapterStdoutLockWriteStrAtom.id)
      (ctx := ctx)
      (R := ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
        (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)))
      (rb := rb) (rb_cur := rc) (cap := 256)
      (spec := adapterStdoutLockWriteStrSpec adapterPtr .full lockPtr .full
        (stdoutGlobalAddr pl) 1024#64 bufPtr strPtr dq bs [] outBytes)
      ?_ hcode_fw (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by subst hrc; rfl)
      (by subst hrc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrc; rfl) hsp (Nat.le_refl 256) hws_ok ?_
    · dsimp only [adapterStdoutLockWriteStrSpec]
      have hx_rc : rc.x0 = adapterPtr ∧ rc.x1 = strPtr ∧ rc.x2 = BitVec.ofNat 64 bs.length := by
        subst hrc
        exact ⟨rfl, rfl, by simpa using hshr1⟩
      have hp : (rc.x0 = adapterPtr ∧ rc.x1 = strPtr ∧ rc.x2 = BitVec.ofNat 64 bs.length ∧
          adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 56 ≤ 2 ^ 64 ∧
          bufPtr.toNat + (1024#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          (1024#64 : BitVec 64).toNat < MuslRust.syscallErrThreshold.toNat ∧
          ([] : List (BitVec 8)).length + bs.length < (1024#64 : BitVec 64).toNat) = True :=
        propext ⟨fun _ => trivial, fun _ =>
          ⟨hx_rc.1, hx_rc.2.1, hx_rc.2.2, hadapt_al, hlock_al, hr_al, hr_bnd,
           hbuf_bnd, hstr_bnd, hcap_err, hfit⟩⟩
      rw [hp, pure_true]; sep_cancel
    · intro rb' _hcs'
      dsimp only [adapterStdoutLockWriteStrSpec]
      rw [hlws]
      simp only [sepConj_assoc]
      apply pure_sepConj_elim_left; intro hx0_ret
      have htr : (rb'.x0.truncate 32 = 0#32) = True :=
        propext ⟨fun _ => trivial, fun _ => by rw [hx0_ret]; rfl⟩
      rw [htr, pure_true]; sep_frame

end

end CaseStudies.Hashbrown.Proofs.V4
