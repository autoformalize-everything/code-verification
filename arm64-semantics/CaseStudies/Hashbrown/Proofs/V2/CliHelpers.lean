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
import ProofLib.VDec.V2
import CaseStudies.Hashbrown.Generated.BytesEqDecomp
import CaseStudies.Hashbrown.Generated.StripPrefixDecomp
import CaseStudies.Hashbrown.Generated.SplitOnceSpaceDecomp
import CaseStudies.Hashbrown.Generated.ParseDecimalU64Decomp
import CaseStudies.Hashbrown.Generated.ParseCommandDecomp

/-!
# CLI Line Parsing & `Stdout` Formatting Helpers (`CaseStudies.Hashbrown.Proofs.CliHelpers`)

Layout-generic verification of the helper functions in `hashbrown_cli` via VDec V2 + IPM:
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

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.BytesEqDecomp
open CaseStudies.Hashbrown.Generated.StripPrefixDecomp
open CaseStudies.Hashbrown.Generated.SplitOnceSpaceDecomp
open CaseStudies.Hashbrown.Generated.ParseDecimalU64Decomp
open CaseStudies.Hashbrown.Generated.ParseCommandDecomp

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

/-! ## 2. `bytes_eq` (`bytesEqAtom`, `@[fn_spec]`) -/

private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := by
  by_cases hab : a = b
  · exact hab
  · rw [bne_iff_ne.mpr hab] at h; cases h

private theorem ptr_add1_len_le {ptr : BitVec 64} {b : BitVec 8} {rest : List (BitVec 8)}
    (hbnd : ptr.toNat + (b :: rest).length ≤ 2 ^ 64) :
    (ptr + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
  have hbnd1 : ptr.toNat + (rest.length + 1) ≤ 2 ^ 64 := hbnd
  rcases Nat.eq_zero_or_pos rest.length with hz | hpos
  · rw [hz]; have := (ptr + 1#64).isLt; omega
  · have hp : (ptr + 1#64).toNat = ptr.toNat + 1 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change ptr.toNat + 1 < 2 ^ 64; omega)
    omega

private theorem list_beq_false_of_length_ne {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hne : xs.length ≠ ys.length) :
    (xs == ys) = false := by
  cases h : xs == ys
  · rfl
  · exfalso; exact hne (congrArg List.length (beq_iff_eq.mp h))

private theorem ptsTo_cons_eq (ptr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hbnd : ptr.toNat + (b :: rest).length ≤ 2 ^ 64) :
    ptsTo ptr dq (b :: rest) = (ptsTo ptr dq [b] ∗ ptsTo (ptr + 1#64) dq rest) := by
  have h1 : ([b] : List (BitVec 8)).length + rest.length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil] at hbnd ⊢; omega
  change ptsTo ptr dq ([b] ++ rest) = (ptsTo ptr dq [b] ∗ ptsTo (ptr + 1#64) dq rest)
  rw [ptsTo_append h1]
  rfl

private theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  change n = 0 at ht
  omega

private theorem bv64_ofNat_succ_sub_one (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]

private theorem u8_eq_of_zext32_eq {a b : BitVec 8}
    (h : BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := a.isLt; omega),
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := b.isLt; omega)] at ht
  exact BitVec.eq_of_toNat_eq ht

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

private abbrev bytesEqCallSpec (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8)) : CallSpec :=
  CallSpec.fn4 0
    (pre := fun x0 x1 x2 x3 =>
      ⌜x0 = ptrA ∧ x1 = BitVec.ofNat 64 bsA.length ∧
        x2 = ptrB ∧ x3 = BitVec.ofNat 64 bsB.length ∧
        ptrA.toNat + bsA.length ≤ 2 ^ 64 ∧ bsA.length < 2 ^ 64 ∧
        ptrB.toNat + bsB.length ≤ 2 ^ 64 ∧ bsB.length < 2 ^ 64⌝ ∗
      ptsTo ptrA dqA bsA ∗
      ptsTo ptrB dqB bsB)
    (post := fun _ _ _ _ ret =>
      ⌜ret = (if bsA == bsB then 1#64 else 0#64)⌝ ∗
      ptsTo ptrA dqA bsA ∗
      ptsTo ptrB dqB bsB)

private theorem bytes_eq_loop_v2 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (dqA dqB : Dfrac) :
    ∀ (bsA bsB : List (BitVec 8)) (ptrA ptrB : BitVec 64) (Frame : SepProp),
      bsA.length = bsB.length →
      ptrA.toNat + bsA.length ≤ 2 ^ 64 →
      bsA.length < 2 ^ 64 →
      ptrB.toNat + bsB.length ≤ 2 ^ 64 →
      (∀ r : BitVec 64, r = (if bsA == bsB then 1#64 else 0#64) →
        (Frame ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢ post [.i64 r]) →
      (Frame ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢
      VDec.V2.wpBlock onExit cfg cliBytesEqIR allocaBase post 1
        [.i64 (BitVec.ofNat 64 bsA.length), .i64 ptrA, .i64 ptrB] tailPost
  | [], [], ptrA, ptrB, Frame, _, _, _, _, hret => by
    ipm enter as [hF, hA, hB]
    wp_steps
    wp_branch hzero
    · wp_steps
      wp_ret_raw
      refine EnvsEntails.conseq_goal (hret _ (by decide)) ?_
      ipm frame!
    · exfalso; cases hzero
  | [], _ :: _, _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by cases hlen
  | a :: restA, b :: restB, ptrA, ptrB, Frame, hlen, hbndA, hltA, hbndB, hret => by
    have hlen' : restA.length = restB.length := Nat.succ.inj hlen
    have hltA' : restA.length + 1 < 2 ^ 64 := hltA
    have hne0 : BitVec.ofNat 64 (restA.length + 1) ≠ 0#64 :=
      bv64_ofNat_ne_zero (Nat.succ_pos _) hltA'
    have hsplitA := ptsTo_cons_eq ptrA dqA a restA hbndA
    have hsplitB := ptsTo_cons_eq ptrB dqB b restB hbndB
    ipm enter as [hF, hA, hB]
    wp_steps
    wp_branch hzero
    · exfalso
      simp only [List.length_cons] at hzero
      exact hne0 (beq_iff_eq.mp hzero)
    · rw [hsplitA, hsplitB]
      ipm have [ha, hrestA] from hyp hA
      ipm have [hb, hrestB] from hyp hB
      wp_steps
      wp_branch heq
      · rw [conditionHolds_EQ_subPState, beq_iff_eq] at heq
        have hab : a = b := u8_eq_of_zext32_eq heq
        subst hab
        rw [List.length_cons, bv64_ofNat_succ_sub_one]
        have hret' : ∀ r : BitVec 64, r = (if restA == restB then 1#64 else 0#64) →
            ((Frame ∗ ptsTo ptrA dqA [a] ∗ ptsTo ptrB dqB [a]) ∗
              ptsTo (ptrA + 1#64) dqA restA ∗ ptsTo (ptrB + 1#64) dqB restB) ⊢ post [.i64 r] := by
          intro r hr
          have hcons : ((a :: restA) == (a :: restB)) = (restA == restB) := by
            change (a == a && (restA == restB)) = _; rw [beq_self_eq_true, Bool.true_and]
          refine Entails.trans ?_ (hret r (by rw [hcons]; exact hr))
          rw [hsplitA, hsplitB]; sep_perm
        refine EnvsEntails.conseq_goal
          (bytes_eq_loop_v2 dqA dqB restA restB (ptrA + 1#64) (ptrB + 1#64)
            (Frame ∗ ptsTo ptrA dqA [a] ∗ ptsTo ptrB dqB [a])
            hlen' (ptr_add1_len_le hbndA) (by omega) (ptr_add1_len_le hbndB) hret') ?_
        ipm frame!
      · rw [conditionHolds_EQ_subPState] at heq
        have hab : a ≠ b := fun h => by
          subst h; simp only [beq_self_eq_true, Bool.true_eq_false] at heq
        wp_steps
        wp_ret_raw
        have hcons : ((a :: restA) == (b :: restB)) = false := by
          change (a == b && (restA == restB)) = false
          rw [beq_false_of_ne hab]; rfl
        rw [List.length_cons, conditionHolds_NE_subPState,
          show (if (BitVec.ofNat 64 (restA.length + 1) != 0#64) = true then 0#32 else 0#32 + 1#32) = 0#32 by
            simp [hne0]]
        refine EnvsEntails.conseq_goal (hret _ (by rw [hcons]; decide)) ?_
        rw [hsplitA, hsplitB]
        ipm frame!

/-- `bytesEqAtom` satisfies `bytesEqSpec`. -/
theorem bytes_eq_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.atomAddr bytesEqAtom.id) ctx (bytesEqSpec ptrA dqA bsA ptrB dqB bsB) := by
  refine VDec.V2.liftFn_abiCallOk_decompiled_noRelocs bytesEqAtom cliBytesEqMachCFG
    cliBytesEqHints cliBytesEqIR (bytesEqCallSpec ptrA dqA bsA ptrB dqB bsB)
    hcode cliBytesEq_decompiled ?_ (hrel := cliBytesEq_relocs_eq)
    (hchkSpec := by dsimp only [bytesEqCallSpec, CallSpec.fn4]; decide)
  dsimp only [bytesEqCallSpec]
  v2_start as [#hctx [%hpre hA hB]]
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hbndA, hltA, hbndB, hltB⟩
  subst a0 a1 a2 a3
  wp_steps
  wp_branch hne
  · rw [conditionHolds_NE_subPState, bne_iff_ne] at hne
    have hlen_ne : bsA.length ≠ bsB.length := fun h => hne (by rw [h])
    wp_steps
    wp_ret
    intro h
    exact hlen_ne (congrArg List.length h)
  · have hlen : bsA.length = bsB.length := by
      rw [conditionHolds_NE_subPState] at hne
      simp only [bne_eq_false_iff_eq] at hne
      have ht := congrArg BitVec.toNat hne
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltB] at ht
      exact ht
    have hret : ∀ r : BitVec 64, r = (if bsA == bsB then 1#64 else 0#64) →
        (emp ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢
          ((⌜r = (if bsA == bsB then 1#64 else 0#64)⌝ ∗
            ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ∗ emp) := by
      intro r hr
      ipm enter as [hemp, hA, hB]
      ipm goal split left [hA, hB]
      · ipm goal split
        · exact hr
        · ipm frame!
      · ipm goal exact hemp
    refine EnvsEntails.conseq_goal
      (bytes_eq_loop_v2 dqA dqB bsA bsB ptrA ptrB emp hlen hbndA hltA hbndB hret) ?_
    ipm frame!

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

private abbrev stripPrefixCallSpec (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8)) : CallSpec :=
  CallSpec.fn4_pair 48
    (pre := fun x0 x1 x2 x3 =>
      ⌜x0 = bsPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
        x2 = pfxPtr ∧ x3 = BitVec.ofNat 64 pfx.length ∧
        bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
        pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧ pfx.length < 2 ^ 64⌝ ∗
      ptsTo bsPtr dqBs bs ∗
      ptsTo pfxPtr dqPfx pfx)
    (post := fun _ _ _ _ r0 r1 =>
      ⌜match Pure.stripBytePrefix pfx bs with
        | some rest =>
          r0 = bsPtr + BitVec.ofNat 64 pfx.length ∧
          r0 ≠ 0#64 ∧
          r1 = BitVec.ofNat 64 rest.length ∧
          rest = bs.drop pfx.length
        | none => r0 = 0#64⌝ ∗
      ptsTo bsPtr dqBs bs ∗
      ptsTo pfxPtr dqPfx pfx)

/-- `stripPrefixAtom` satisfies `stripPrefixSpec`. -/
theorem strip_prefix_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.atomAddr stripPrefixAtom.id) ctx
      (stripPrefixSpec bsPtr dqBs bs pfxPtr dqPfx pfx) := by
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded stripPrefixAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        rw [cliStripPrefix_relocs_eq] at hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hpl.ven_strip_beq
  refine VDec.V2.liftFn_abiCallOk_decompiled stripPrefixAtom cliStripPrefixMachCFG
    cliStripPrefixHints cliStripPrefixIR (stripPrefixCallSpec bsPtr dqBs bs pfxPtr dqPfx pfx)
    hcode hvenLoaded cliStripPrefix_decompiled ?_
    (hchkSpec := by dsimp only [stripPrefixCallSpec, CallSpec.fn4_pair]; decide)
  dsimp only [stripPrefixCallSpec]
  v2_start as [#hctx [%hpre hbs hpfx]]
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hbs_ne0, hbs_lt64, hpfx_bnd, hpfx_lt64⟩
  subst a0 a1 a2 a3
  have hbs_lt : bs.length < 2 ^ 64 := by omega
  wp_steps
  wp_branch hlt
  · simp only [conditionHolds_CC_subPState, decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hpfx_lt64] at hlt
    wp_steps
    wp_jump
    wp_steps
    rw [stripBytePrefix_of_lt hlt]
    wp_ret
  · simp only [conditionHolds_CC_subPState, decide_eq_false_iff_not, BitVec.not_lt, BitVec.le_def,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hpfx_lt64] at hlt
    have hle : pfx.length ≤ bs.length := hlt
    wp_steps
    have htake_len : (bs.take pfx.length).length = pfx.length := by
      rw [List.length_take]; exact Nat.min_eq_left hle
    have hsplit_bs : ptsTo bsPtr dqBs bs =
        (ptsTo bsPtr dqBs (bs.take pfx.length) ∗
          ptsTo (bsPtr + BitVec.ofNat 64 pfx.length) dqBs (bs.drop pfx.length)) := by
      conv => lhs; rw [← List.take_append_drop pfx.length bs]
      rw [ptsTo_append (by rw [List.length_take, List.length_drop]; omega), htake_len]
    rw [hsplit_bs]
    ipm have [hbs_take, hbs_drop] from hyp hbs
    have hbeqV2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli8bytes_eqAtomId)
        (bytesEqCallSpec bsPtr dqBs (bs.take pfx.length) pfxPtr dqPfx pfx) :=
      fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
        (bytes_eq_atom_ok bsPtr dqBs (bs.take pfx.length) pfxPtr dqPfx pfx hcode_beq)
    ipm have pers hbeqSpec borrowing hctx by hbeqV2
    have htake_bnd : bsPtr.toNat + (bs.take pfx.length).length ≤ 2 ^ 64 := by omega
    have htake_lt : (bs.take pfx.length).length < 2 ^ 64 := by omega
    have htake_bv : BitVec.ofNat 64 pfx.length = BitVec.ofNat 64 (bs.take pfx.length).length := by
      rw [htake_len]
    wp_call (bytesEqCallSpec bsPtr dqBs (bs.take pfx.length) pfxPtr dqPfx pfx)
    ipm goal split
    · exact ⟨trivial, htake_bv, trivial, trivial, htake_bnd, htake_lt, hpfx_bnd, hpfx_lt64⟩
    ipm intro r0, hCallPost
    ipm have [pure hret, hbs_take, hpfx] from hyp hCallPost
    wp_branch hbit0
    · simp only [hret] at hbit0
      have hfalse : (bs.take pfx.length == pfx) = false := by
        cases hc : (bs.take pfx.length == pfx)
        · rfl
        · rw [hc] at hbit0; cases hbit0
      wp_steps
      wp_jump
      wp_steps
      rw [stripBytePrefix_eq_if_take hle, hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_ret
    · simp only [hret] at hbit0
      have htrue : (bs.take pfx.length == pfx) = true := by
        cases hc : (bs.take pfx.length == pfx)
        · rw [hc] at hbit0; cases hbit0
        · rfl
      wp_steps
      wp_jump
      wp_steps
      rw [stripBytePrefix_eq_if_take hle, htrue]
      simp only [↓reduceIte]
      wp_ret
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
      exact ⟨hadd_ne0, by simpa [List.length_drop] using hsub⟩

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

private abbrev splitOnceSpaceCallSpec (outPtr bsPtr : BitVec 64) (dqBs : Dfrac)
    (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.sret2 0
    (pre := fun sret x0 x1 =>
      ⌜x0 = bsPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧ sret = outPtr ∧
        bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo bsPtr dqBs bs ∗
      ptsToUninit outPtr 32)
    (post := fun _ _ _ =>
      ptsTo bsPtr dqBs bs ∗
      SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 bs))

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

private theorem splitOnceSlotOwn_some_of_four (outPtr bsPtr : BitVec 64)
    (lhs rhs : List (BitVec 8)) :
    (ptsTo outPtr .full (leBytes64 bsPtr) ∗
      ptsTo (outPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 lhs.length)) ∗
      ptsTo (outPtr + 16#64) .full (leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) ∗
      ptsTo (outPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rhs.length))) ⊢
      SplitOnceSlotOwn outPtr bsPtr (some (lhs, rhs)) := by
  dsimp only [SplitOnceSlotOwn, ptsToU64]
  have hmerge :
      (ptsTo (outPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 lhs.length)) ∗
        ptsTo (outPtr + 16#64) .full (leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1)))) =
      ptsTo (outPtr + 8#64) .full
        (leBytes64 (BitVec.ofNat 64 lhs.length) ++
          leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) := by
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
    have h16 : (outPtr + 8#64) + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lhs.length)).length =
        outPtr + 16#64 := by
      change (outPtr + 8#64) + 8#64 = outPtr + 16#64
      rw [BitVec.add_assoc]; rfl
    rw [h16]
  rw [← hmerge]
  sep_perm

private theorem split_once_space_loop_v2 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) :
    ∀ (suf pre : List (BitVec 8)),
      suf ≠ [] →
      0x20#8 ∉ pre →
      bsPtr.toNat + (pre ++ suf).length < 2 ^ 64 →
      ((ptsTo bsPtr dqBs (pre ++ suf) ∗
        SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 (pre ++ suf))) ⊢ post []) →
      (ptsTo bsPtr dqBs pre ∗
        ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs suf ∗
        ptsToUninit outPtr 32) ⊢
      VDec.V2.wpBlock onExit cfg cliSplitOnceSpaceIR allocaBase post 2
        [.i64 bsPtr, .i64 (BitVec.ofNat 64 pre.length),
          .i64 (BitVec.ofNat 64 (pre ++ suf).length), .i64 outPtr] tailPost
  | [], _, hne, _, _, _ => absurd rfl hne
  | b :: rest, pre, _, hnot, hbnd, hret => by
    have hlen_tot : (pre ++ b :: rest).length = pre.length + 1 + rest.length := by
      rw [List.length_append, List.length_cons]; omega
    have hbnd_suf : (bsPtr + BitVec.ofNat 64 pre.length).toNat + (b :: rest).length ≤ 2 ^ 64 := by
      have hp_lt : pre.length < 2 ^ 64 := by omega
      have hadd : (bsPtr + BitVec.ofNat 64 pre.length).toNat = bsPtr.toNat + pre.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt,
          Nat.mod_eq_of_lt (by omega)]
      simp only [List.length_cons]; omega
    have hsplit_suf := ptsTo_cons_eq (bsPtr + BitVec.ofNat 64 pre.length) dqBs b rest hbnd_suf
    have hmerge_all :
        (ptsTo bsPtr dqBs pre ∗ ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs [b] ∗
          ptsTo ((bsPtr + BitVec.ofNat 64 pre.length) + 1#64) dqBs rest) ⊢
        ptsTo bsPtr dqBs (pre ++ b :: rest) := by
      have h1 : (ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs [b] ∗
          ptsTo ((bsPtr + BitVec.ofNat 64 pre.length) + 1#64) dqBs rest) =
          ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs (b :: rest) := hsplit_suf.symm
      rw [h1, ← ptsTo_append (by simp only [List.length_cons]; omega)]
      exact Entails.rfl
    ipm enter as [hpre, hsuf, hout]
    rw [hsplit_suf]
    ipm have [hb, hrest] from hyp hsuf
    wp_steps
    wp_branch hsp
    · -- Found space byte `b = 0x20#8`
      rw [conditionHolds_EQ_subPState, beq_iff_eq] at hsp
      have hb_eq : b = 0x20#8 := u8_eq_of_zext32_eq hsp
      have hpre_lt : pre.length < 2 ^ 64 := by omega
      have htot_lt : (pre ++ b :: rest).length < 2 ^ 64 := by omega
      wp_steps
      wp_branch hcs
      · wp_steps
        wp_branch hne
        · -- Block 9: store 2 × 16 bytes into `outPtr`
          rw [ptsToUninit_add (addr := outPtr) (m := 16) (n := 16) (by decide)]
          ipm have [ho01, ho23] from hyp hout
          wp_steps
          wp_ret_raw
          have hsp_eq : Pure.splitFirstByte 0x20#8 (pre ++ b :: rest) = some (pre, rest) := by
            rw [splitFirstByte_of_prefix_not_mem 0x20#8 pre (b :: rest) hnot, hb_eq]
            simp only [Pure.splitFirstByte, beq_self_eq_true, ↓reduceIte, Option.map_some,
              List.append_nil]
          have hptr_rhs : (bsPtr + BitVec.ofNat 64 pre.length) + 1#64 =
              bsPtr + BitVec.ofNat 64 (pre.length + 1) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hlen_rhs : ~~~BitVec.ofNat 64 pre.length +
              BitVec.ofNat 64 (pre ++ b :: rest).length = BitVec.ofNat 64 rest.length := by
            rw [hlen_tot]
            exact mvn_add_rest_len (by omega)
          have h24 : (outPtr + 16#64) + 8#64 = outPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
          have hfin :
              ((ptsTo bsPtr dqBs pre ∗ ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs [b] ∗
                ptsTo (bsPtr + BitVec.ofNat 64 (pre.length + 1)) dqBs rest) ∗
               (ptsTo outPtr .full (leBytes64 bsPtr) ∗
                ptsTo (outPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 pre.length)) ∗
                ptsTo (outPtr + 16#64) .full (leBytes64 (bsPtr + BitVec.ofNat 64 (pre.length + 1))) ∗
                ptsTo (outPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)))) ⊢ post [] := by
            rw [← hptr_rhs]
            refine Entails.trans (sepConj_mono hmerge_all (by
              rw [hptr_rhs]; exact splitOnceSlotOwn_some_of_four outPtr bsPtr pre rest)) ?_
            rw [← hsp_eq]; exact hret
          rw [hlen_rhs]
          refine EnvsEntails.conseq_goal hfin ?_
          rw [← hptr_rhs]
          ipm frame!
        · exfalso
          rw [conditionHolds_NE_subPState] at hne
          simp only [bne_eq_false_iff_eq] at hne
          have ht := congrArg BitVec.toNat hne
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot_lt,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpre_lt] at ht
          omega
      · exfalso
        simp only [conditionHolds_CS_subPState, decide_eq_false_iff_not, BitVec.not_le,
          BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hpre_lt, Nat.mod_eq_of_lt htot_lt] at hcs
        omega
    · -- Non-space byte `b ≠ 0x20#8`
      rw [conditionHolds_EQ_subPState] at hsp
      have hb_ne : b ≠ 0x20#8 := fun h => by subst h; revert hsp; decide
      wp_steps
      have hidx_succ : BitVec.ofNat 64 pre.length + 1#64 = BitVec.ofNat 64 (pre.length + 1) := by
        rw [BitVec.ofNat_add]
      have htot_lt : (pre ++ b :: rest).length < 2 ^ 64 := by omega
      have hsucc_lt : pre.length + 1 < 2 ^ 64 := by omega
      wp_branch hne
      · rw [conditionHolds_NE_subPState, bne_iff_ne] at hne
        have hbv_ne : BitVec.ofNat 64 (pre ++ b :: rest).length ≠ BitVec.ofNat 64 pre.length + 1#64 :=
          hne
        cases rest with
        | nil =>
          exfalso
          simp only [List.length_nil, Nat.add_zero] at hlen_tot
          apply hbv_ne
          rw [hidx_succ, hlen_tot]
        | cons b' rest' =>
          have hpre'_len : (pre ++ [b]).length = pre.length + 1 := by
            rw [List.length_append, List.length_singleton]
          have hpre'_assoc : (pre ++ [b]) ++ (b' :: rest') = pre ++ b :: b' :: rest' := by
            rw [List.append_assoc, List.singleton_append]
          have hpre'_not : 0x20#8 ∉ pre ++ [b] := by
            simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hnot, Ne.symm hb_ne⟩
          have hptr_next : (bsPtr + BitVec.ofNat 64 pre.length) + 1#64 =
              bsPtr + BitVec.ofNat 64 (pre ++ [b]).length := by
            rw [hpre'_len, BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [hidx_succ, ← hpre'_len, ← hpre'_assoc]
          refine EnvsEntails.conseq_goal
            (split_once_space_loop_v2 outPtr bsPtr dqBs (b' :: rest') (pre ++ [b])
              (List.cons_ne_nil _ _) hpre'_not (by rw [hpre'_assoc]; exact hbnd)
              (by rw [hpre'_assoc]; exact hret)) ?_
          ipm have hpre' := combine [hpre, hb]
          rw [← hptr_next]
          ipm frame!
      · rw [conditionHolds_NE_subPState] at hne
        have hbv_eq := hne
        have hrest_nil : rest = [] := by
          rw [hidx_succ] at hbv_eq
          simp only [bne_eq_false_iff_eq] at hbv_eq
          have ht := congrArg BitVec.toNat hbv_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot_lt,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsucc_lt] at ht
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hrest_nil
        rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 24) (by decide)]
        ipm have [ho0, ho_rest] from hyp hout
        wp_steps
        wp_ret_raw
        have hsp_none : Pure.splitFirstByte 0x20#8 (pre ++ [b]) = none := by
          rw [splitFirstByte_of_prefix_not_mem 0x20#8 pre [b] hnot]
          dsimp only [Pure.splitFirstByte]
          rw [beq_false_of_ne hb_ne]; rfl
        have hfin :
            ((ptsTo bsPtr dqBs pre ∗ ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs [b]) ∗
             (ptsTo outPtr .full (leBytes64 0#64) ∗ ptsToUninit (outPtr + 8#64) 24)) ⊢ post [] := by
          refine Entails.trans ?_ hret
          rw [hsp_none]
          have hma : (ptsTo bsPtr dqBs pre ∗ ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs [b]) ⊢
              ptsTo bsPtr dqBs (pre ++ [b]) := by
            refine Entails.trans ?_ hmerge_all
            rw [ptsTo_nil]; sep_perm
          exact sepConj_mono hma Entails.rfl
        rw [ptsTo_nil]
        refine EnvsEntails.conseq_goal hfin ?_
        ipm frame!

/-- `splitOnceSpaceAtom` satisfies `splitOnceSpaceSpec`. -/
theorem split_once_space_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl) :
    AbiCallOk onExit (pl.atomAddr splitOnceSpaceAtom.id) ctx
      (splitOnceSpaceSpec outPtr bsPtr dqBs bs) := by
  refine VDec.V2.liftFn_abiCallOk_decompiled_noRelocs splitOnceSpaceAtom cliSplitOnceSpaceMachCFG
    cliSplitOnceSpaceHints cliSplitOnceSpaceIR (splitOnceSpaceCallSpec outPtr bsPtr dqBs bs)
    hcode cliSplitOnceSpace_decompiled ?_ (hrel := cliSplitOnceSpace_relocs_eq)
    (hchkSpec := by dsimp only [splitOnceSpaceCallSpec, CallSpec.sret2]; decide)
  dsimp only [splitOnceSpaceCallSpec]
  v2_start as [#hctx [%hpre hbs hout]]
  rcases hpre with ⟨hx0, hx1, hx8, _hbs_ne0, hbs_lt64, _hout_al, _hout_bnd⟩
  subst a0 a1 a2
  cases bs with
  | nil =>
    wp_steps
    wp_branch hzero
    · rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 24) (by decide)]
      ipm have [ho0, ho_rest] from hyp hout
      wp_steps
      wp_ret
      dsimp only [Pure.splitFirstByte, SplitOnceSlotOwn, ptsToU64]
      ipm frame!
    · exfalso; cases hzero
  | cons b rest =>
    have hlt' : (b :: rest).length < 2 ^ 64 := by omega
    have hne0 : BitVec.ofNat 64 (b :: rest).length ≠ 0#64 :=
      bv64_ofNat_ne_zero (Nat.succ_pos _) hlt'
    wp_steps
    wp_branch hzero
    · exfalso
      exact hne0 (beq_iff_eq.mp hzero)
    · wp_steps
      wp_jump
      refine EnvsEntails.conseq_goal
        (split_once_space_loop_v2 outPtr bsPtr dqBs (b :: rest) []
          (List.cons_ne_nil _ _) (List.not_mem_nil) hbs_lt64
          (by dsimp only [List.nil_append]; sep_perm)) ?_
      have hnil : ptsTo bsPtr dqBs [] = emp := ptsTo_nil bsPtr dqBs
      have hadd0 : bsPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length = bsPtr := by
        change bsPtr + 0#64 = bsPtr; exact BitVec.add_zero bsPtr
      rw [hnil, hadd0]
      ipm frame!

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
    intro n h
    injection h with h'
    omega
  | cons b rest' ih =>
    intro n h
    change (decimalStep acc b >>= fun y => List.foldlM decimalStep y rest') = some n at h
    unfold decimalStep at h
    split at h
    · change List.foldlM decimalStep (acc * 10 + (b.toNat - 0x30)) rest' = some n at h
      have hge := ih _ h
      omega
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
    · have hdig_f : (0x30#8 ≤ b && b ≤ 0x39#8) = false :=
        Bool.eq_false_iff.mpr hdig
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
    apply Classical.byContradiction
    intro hlt30
    have hlt : b.toNat + (2 ^ 32 - 48) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hle9
    omega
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

private theorem umulh10_eq_zero_iff (acc : BitVec 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * BitVec.zeroExtend 128 10#64) >>> 64) = 0#64 ↔
      acc.toNat * 10 < 2 ^ 64 := by
  have hacc : acc.toNat < 2 ^ 64 := acc.isLt
  have hpow : (2 : Nat) ^ 64 * 10 ≤ 2 ^ 128 := by decide
  have hacc128 : acc.toNat < 2 ^ 128 := by omega
  have hprod_lt : acc.toNat * 10 < 2 ^ 128 := by omega
  have h10 : BitVec.zeroExtend 128 (10#64 : BitVec 64) = 10#128 := rfl
  rw [h10]
  have hmul : (BitVec.zeroExtend 128 acc * 10#128).toNat = acc.toNat * 10 := by
    rw [BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hacc128, show (10#128).toNat = 10 from rfl, Nat.mod_eq_of_lt hprod_lt]
  have hshr : (BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * 10#128) >>> 64)).toNat =
      (acc.toNat * 10) / 2 ^ 64 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hmul,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro hz
    have ht := congrArg BitVec.toNat hz
    rw [hshr] at ht
    change (acc.toNat * 10) / 2 ^ 64 = 0 at ht
    omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [hshr]
    change (acc.toNat * 10) / 2 ^ 64 = 0
    exact Nat.div_eq_of_lt hlt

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

private abbrev parseDecimalU64CallSpec (bsPtr : BitVec 64) (dqBs : Dfrac)
    (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn2_pair 0
    (pre := fun x0 x1 =>
      ⌜x0 = bsPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
        bsPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
      ptsTo bsPtr dqBs bs)
    (post := fun _ _ r0 r1 =>
      ⌜match Arm64.parseDecimalU64 bs with
        | some v => r0 = 1#64 ∧ r1 = v
        | none => r0 = 0#64⌝ ∗
      ptsTo bsPtr dqBs bs)

private theorem parse_decimal_u64_loop_v2 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (dqBs : Dfrac) :
    ∀ (bs : List (BitVec 8)) (ptr acc : BitVec 64) (Frame : SepProp),
      ptr.toNat + bs.length ≤ 2 ^ 64 →
      bs.length < 2 ^ 64 →
      (∀ r0 r1 : BitVec 64,
        (match parseDecimalLoop acc bs with
          | some v => r0 = 1#64 ∧ r1 = v
          | none => r0 = 0#64) →
        (Frame ∗ ptsTo ptr dqBs bs) ⊢ post [.i64 r0, .i64 r1]) →
      (Frame ∗ ptsTo ptr dqBs bs) ⊢
      VDec.V2.wpBlock onExit cfg cliParseDecimalU64IR allocaBase post 2
        [.i64 (BitVec.ofNat 64 bs.length), .i64 acc, .i64 ptr, .i64 10#64] tailPost
  | [], ptr, acc, Frame, _, _, hret => by
    ipm enter as [hF, hbs]
    wp_steps
    wp_branch hzero
    · wp_steps
      wp_ret_raw
      refine EnvsEntails.conseq_goal (hret _ _ ⟨by decide, rfl⟩) ?_
      ipm frame!
    · exfalso; cases hzero
  | b :: rest, ptr, acc, Frame, hbnd, hlt, hret => by
    have hlt' : rest.length + 1 < 2 ^ 64 := hlt
    have hne0 : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 :=
      bv64_ofNat_ne_zero (Nat.succ_pos _) hlt'
    have hsplit := ptsTo_cons_eq ptr dqBs b rest hbnd
    ipm enter as [hF, hbs]
    wp_steps
    wp_branch hzero
    · exfalso
      simp only [List.length_cons] at hzero
      exact hne0 (beq_iff_eq.mp hzero)
    · rw [hsplit]
      ipm have [hb, hrest] from hyp hbs
      wp_steps
      wp_branch hhi
      · -- Non-digit byte: blk 7 -> blk 8 -> ret [0, _]
        simp only [conditionHolds_HI_subPState, decide_eq_true_eq, BitVec.lt_def,
          show (0x9#32 : BitVec 32).toNat = 9 from rfl] at hhi
        have hndig := isDigit_false_of_gt9 b hhi
        wp_steps
        wp_jump
        wp_steps
        wp_ret_raw
        refine EnvsEntails.conseq_goal (hret _ _ (by
          dsimp only [parseDecimalLoop]; simp only [hndig, Bool.false_eq_true, ↓reduceIte])) ?_
        rw [hsplit]; ipm frame!
      · -- Valid ASCII digit `'0'..'9'`
        simp only [conditionHolds_HI_subPState, decide_eq_false_iff_not, BitVec.not_lt,
          BitVec.le_def, show (0x9#32 : BitVec 32).toNat = 9 from rfl] at hhi
        obtain ⟨hdig, huxtb⟩ := isDigit_true_and_uxtb_of_le9 b hhi
        wp_steps
        wp_branch hmul
        · -- Multiplication overflow (`umulh acc 10 ≠ 0`): blk 8 -> ret [0, _]
          have hhi_ne : BitVec.truncate 64
              ((BitVec.zeroExtend 128 acc * BitVec.zeroExtend 128 10#64) >>> 64) ≠ 0#64 := by
            rw [conditionHolds_EQ_subPState] at hmul
            simp only [beq_iff_eq] at hmul
            split at hmul
            · exfalso; revert hmul; decide
            · rename_i hne_m; exact Ne.symm hne_m
          have hge64 : ¬ acc.toNat * 10 < 2 ^ 64 := fun h =>
            hhi_ne ((umulh10_eq_zero_iff acc).mpr h)
          have hnot_next : ¬ acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64 := by omega
          wp_steps
          wp_ret_raw
          refine EnvsEntails.conseq_goal (hret _ _ (by
            dsimp only [parseDecimalLoop]; simp only [hdig, ↓reduceIte, hnot_next])) ?_
          rw [hsplit]; ipm frame!
        · -- No multiplication overflow (`acc * 10 < 2^64`): blk 5
          have hhi_eq : BitVec.truncate 64
              ((BitVec.zeroExtend 128 acc * BitVec.zeroExtend 128 10#64) >>> 64) = 0#64 := by
            rw [conditionHolds_EQ_subPState] at hmul
            simp only [beq_iff_eq] at hmul
            split at hmul
            · rename_i heq_m; exact heq_m.symm
            · exfalso; revert hmul; decide
          have hmul_lt : acc.toNat * 10 < 2 ^ 64 := (umulh10_eq_zero_iff acc).mp hhi_eq
          have hmul10_nat := mul10_shift_toNat_of_lt acc hmul_lt
          have hsub8_nat : (BitVec.zeroExtend 64 (b - 48#8)).toNat = b.toNat - 48 := by
            have hb48 : 48 ≤ b.toNat := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at hdig
              exact hdig.1
            have hblt : b.toNat < 256 := b.isLt
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_sub]
            change (256 - 48 + b.toNat) % 256 = b.toNat - 48
            omega
          have hsub_eq : BitVec.zeroExtend 64
              (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 48#32))) =
              BitVec.zeroExtend 64 (b - 48#8) := by
            apply BitVec.eq_of_toNat_eq; rw [huxtb, hsub8_nat]
          wp_steps
          wp_branch hadd
          · -- No addition overflow (`acc * 10 + d < 2^64`): recurse on `rest`
            have hnext_lt : acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64 := by
              rw [hsub_eq, conditionHolds_CC_addPState] at hadd
              simp only [decide_eq_true_eq] at hadd
              split at hadd
              · rename_i hlt_a; rw [hmul10_nat, hsub8_nat] at hlt_a; exact hlt_a
              · exfalso; revert hadd; decide
            have hnext_eq :
                (((acc + (acc <<< 2)) <<< 1) + BitVec.zeroExtend 64 (b - 48#8)) =
                BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30)) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, hmul10_nat, hsub8_nat,
                Nat.mod_eq_of_lt hnext_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext_lt]
            rw [List.length_cons, bv64_ofNat_succ_sub_one, hsub_eq, hnext_eq]
            have hret' : ∀ r0 r1 : BitVec 64,
                (match parseDecimalLoop (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))) rest with
                  | some v => r0 = 1#64 ∧ r1 = v
                  | none => r0 = 0#64) →
                ((Frame ∗ ptsTo ptr dqBs [b]) ∗ ptsTo (ptr + 1#64) dqBs rest) ⊢
                  post [.i64 r0, .i64 r1] := by
              intro r0 r1 hr
              refine Entails.trans ?_ (hret r0 r1 (by
                dsimp only [parseDecimalLoop]; simp only [hdig, ↓reduceIte, hnext_lt]; exact hr))
              rw [hsplit]; sep_perm
            refine EnvsEntails.conseq_goal
              (parse_decimal_u64_loop_v2 dqBs rest (ptr + 1#64)
                (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30)))
                (Frame ∗ ptsTo ptr dqBs [b]) (ptr_add1_len_le hbnd) (by omega) hret') ?_
            ipm frame!
          · -- Addition overflow (`acc * 10 + d ≥ 2^64`): blk 6 -> blk 8 -> ret [0, _]
            have hnot_next : ¬ acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64 := by
              rw [hsub_eq, conditionHolds_CC_addPState] at hadd
              simp only [decide_eq_true_eq] at hadd
              split at hadd
              · exfalso; revert hadd; decide
              · rename_i hge_a; rw [hmul10_nat, hsub8_nat] at hge_a; exact hge_a
            wp_steps
            wp_jump
            wp_steps
            wp_ret_raw
            refine EnvsEntails.conseq_goal (hret _ _ (by
              dsimp only [parseDecimalLoop]; simp only [hdig, ↓reduceIte, hnot_next])) ?_
            rw [hsplit]; ipm frame!

/-- `parseDecimalU64Atom` satisfies `parseDecimalU64Spec`. -/
theorem parse_decimal_u64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl) :
    AbiCallOk onExit (pl.atomAddr parseDecimalU64Atom.id) ctx
      (parseDecimalU64Spec bsPtr dqBs bs) := by
  refine VDec.V2.liftFn_abiCallOk_decompiled_noRelocs parseDecimalU64Atom
    cliParseDecimalU64MachCFG cliParseDecimalU64Hints cliParseDecimalU64IR
    (parseDecimalU64CallSpec bsPtr dqBs bs)
    hcode cliParseDecimalU64_decompiled ?_ (hrel := cliParseDecimalU64_relocs_eq)
    (hchkSpec := by dsimp only [parseDecimalU64CallSpec, CallSpec.fn2_pair]; decide)
  dsimp only [parseDecimalU64CallSpec]
  v2_start as [#hctx [%hpre hbs]]
  rcases hpre with ⟨hx0, hx1, hbnd, hlt⟩
  subst a0 a1
  cases bs with
  | nil =>
    wp_steps
    wp_branch hzero
    · wp_steps
      wp_jump
      wp_steps
      wp_ret
      trivial
    · exfalso; cases hzero
  | cons b rest =>
    have hne0 : BitVec.ofNat 64 (b :: rest).length ≠ 0#64 :=
      bv64_ofNat_ne_zero (Nat.succ_pos _) hlt
    wp_steps
    wp_branch hzero
    · exfalso
      exact hne0 (beq_iff_eq.mp hzero)
    · wp_steps
      wp_jump
      have hret : ∀ r0 r1 : BitVec 64,
          (match parseDecimalLoop 0#64 (b :: rest) with
            | some v => r0 = 1#64 ∧ r1 = v
            | none => r0 = 0#64) →
          (emp ∗ ptsTo bsPtr dqBs (b :: rest)) ⊢
            ((⌜match Arm64.parseDecimalU64 (b :: rest) with
              | some v => r0 = 1#64 ∧ r1 = v
              | none => r0 = 0#64⌝ ∗ ptsTo bsPtr dqBs (b :: rest)) ∗ emp) := by
        intro r0 r1 hr
        rw [parseDecimalU64_cons_eq_loop]
        ipm enter as [hemp, hbs]
        ipm goal split left [hbs]
        · ipm goal split
          · exact hr
          · ipm goal exact hbs
        · ipm goal exact hemp
      refine EnvsEntails.conseq_goal
        (parse_decimal_u64_loop_v2 dqBs (b :: rest) bsPtr 0#64 emp hbnd hlt hret) ?_
      ipm frame!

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

private abbrev parseCommandCallSpec (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) : CallSpec :=
  CallSpec.sret2 128
    (pre := fun sret x0 x1 =>
      ⌜x0 = linePtr ∧ x1 = BitVec.ofNat 64 line.length ∧ sret = outPtr ∧
        linePtr ≠ 0#64 ∧ linePtr.toNat + line.length < 2 ^ 64 ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsTo linePtr dqLine line ∗
      ptsToUninit outPtr 24)
    (post := fun _ _ _ =>
      ptsTo linePtr dqLine line ∗
      CliCmdSlotOwn outPtr (Pure.parseCliCommand line))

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
    have hu0_lem : ptsTo slotPtr .full (leBytes64 0#64) ⊢ |==> ptsToUninit slotPtr 8 := by
      simpa using ptsTo_uninit_of_full slotPtr (leBytes64 0#64)
    ipm enter as [h0, hrest]
    ipm update hu0 consuming h0 by hu0_lem
    ipm update intro
    rw [h8_24]; ipm frame!
  | some p =>
    rcases p with ⟨lhs, rhs⟩
    dsimp only [SplitOnceSlotOwn, ptsToU64]
    have hu0_lem : ptsTo slotPtr .full (leBytes64 bsPtr) ⊢ |==> ptsToUninit slotPtr 8 := by
      simpa using ptsTo_uninit_of_full slotPtr (leBytes64 bsPtr)
    have hu12_lem : ptsTo (slotPtr + 8#64) .full
        (leBytes64 (BitVec.ofNat 64 lhs.length) ++
          leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) ⊢
        |==> ptsToUninit (slotPtr + 8#64) 16 := by
      simpa using ptsTo_uninit_of_full (slotPtr + 8#64)
        (leBytes64 (BitVec.ofNat 64 lhs.length) ++
          leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1)))
    have hu3_lem : ptsTo (slotPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rhs.length)) ⊢
        |==> ptsToUninit (slotPtr + 24#64) 8 := by
      simpa using ptsTo_uninit_of_full (slotPtr + 24#64) (leBytes64 (BitVec.ofNat 64 rhs.length))
    ipm enter as [h0, h12, h3]
    ipm update hu0 consuming h0 by hu0_lem
    ipm update hu12 consuming h12 by hu12_lem
    ipm update hu3 consuming h3 by hu3_lem
    ipm update intro
    rw [h8_24, h16_8]; ipm frame!

private theorem ptr_add_pfx_bounds {linePtr : BitVec 64} {pfx rest line : List (BitVec 8)}
    (hline : line = pfx ++ rest) (hbnd : linePtr.toNat + line.length < 2 ^ 64) :
    (linePtr + BitVec.ofNat 64 pfx.length).toNat + rest.length < 2 ^ 64 ∧
      (linePtr + BitVec.ofNat 64 pfx.length).toNat + rest.length ≤ 2 ^ 64 ∧
      rest.length < 2 ^ 64 := by
  have hlen : line.length = pfx.length + rest.length := by rw [hline, List.length_append]
  have hpfx_lt : pfx.length < 2 ^ 64 := by omega
  have hpfx_sum : linePtr.toNat + pfx.length < 2 ^ 64 := by omega
  have hadd : (linePtr + BitVec.ofNat 64 pfx.length).toNat = linePtr.toNat + pfx.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt, Nat.mod_eq_of_lt hpfx_sum]
  exact ⟨by omega, by omega, by omega⟩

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

private theorem pc_cfg_symAddr (pl : LinkPlacement) :
    let cfg := VDec.V2.CallCfg.ofFn pl cliParseCommandMachCFG cliParseCommandHints
      ((CallSig.sret 2 128).stackNeed - cliParseCommandHints.layout.frameSize)
      (CallSig.sret 2 128).flavor
    pl.atomAddr stripPrefixAtom.id + 0#64 = pl.atomAddr stripPrefixAtom.id ∧
    pl.atomAddr splitOnceSpaceAtom.id + 0#64 = pl.atomAddr splitOnceSpaceAtom.id ∧
    pl.atomAddr parseDecimalU64Atom.id + 0#64 = pl.atomAddr parseDecimalU64Atom.id ∧
    pl.atomAddr bytesEqAtom.id + 0#64 = pl.atomAddr bytesEqAtom.id ∧
    cfg.symAddr 4 = pl.atomAddr insertPfxAtom.id ∧
    cfg.symAddr 5 = pl.atomAddr removePfxAtom.id ∧
    cfg.symAddr 6 = pl.atomAddr getPfxAtom.id ∧
    cfg.symAddr 7 = pl.atomAddr containsPfxAtom.id ∧
    cfg.symAddr 8 = pl.atomAddr withCapPfxAtom.id ∧
    cfg.symAddr 9 = pl.atomAddr lenCmdAtom.id ∧
    cfg.symAddr 10 = pl.atomAddr isEmptyCmdAtom.id ∧
    cfg.symAddr 11 = pl.atomAddr clearCmdAtom.id := by
  refine ⟨BitVec.add_zero _, BitVec.add_zero _, BitVec.add_zero _, BitVec.add_zero _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, cliParseCommandMachCFG,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      LinkPlacement.targetBase, BitVec.add_zero]; rfl)

private theorem pc_blk26_ok {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (outPtr tag : BitVec 64) (Frame : SepProp)
    (hret : (Frame ∗ ptsToU64 outPtr .full tag ∗ ptsToUninit (outPtr + 8#64) 16) ⊢ post []) :
    (Frame ∗ ptsToUninit outPtr 24) ⊢
    VDec.V2.wpBlock onExit cfg cliParseCommandIR allocaBase post 26 [.i64 outPtr, .i64 tag] tailPost := by
  ipm enter as [hF, hout]
  rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
  ipm have [ho0, ho_rest] from hyp hout
  wp_steps
  wp_jump
  wp_steps
  wp_ret_raw
  refine EnvsEntails.conseq_goal hret ?_
  unfold ptsToU64; ipm frame!

private theorem pc_blk25_ok {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (outPtr : BitVec 64) (Frame : SepProp)
    (hret : (Frame ∗ CliCmdSlotOwn outPtr none) ⊢ post []) :
    (Frame ∗ ptsToUninit outPtr 24) ⊢
    VDec.V2.wpBlock onExit cfg cliParseCommandIR allocaBase post 25 [.i64 outPtr] tailPost := by
  ipm enter as [hF, hout]
  wp_steps
  wp_jump
  refine EnvsEntails.conseq_goal (pc_blk26_ok outPtr 0xffffffffffffffff#64 Frame (by
    refine Entails.trans ?_ hret
    dsimp only [CliCmdSlotOwn]; sep_perm)) ?_
  ipm frame!

private theorem pc_blk14_ok {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (outPtr tag val : BitVec 64) (Frame : SepProp)
    (hret : (Frame ∗ ptsToU64 outPtr .full tag ∗ ptsToU64 (outPtr + 8#64) .full val ∗
      ptsToUninit (outPtr + 16#64) 8) ⊢ post []) :
    (Frame ∗ ptsToUninit outPtr 24) ⊢
    VDec.V2.wpBlock onExit cfg cliParseCommandIR allocaBase post 14
      [.i64 outPtr, .i64 tag, .i64 val] tailPost := by
  ipm enter as [hF, hout]
  have huninit : ptsToUninit outPtr 24 ⊢
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)]
    have h16 : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16]; sep_perm
  ipm have [ho0, ho1, ho2] consuming hout by huninit
  wp_steps
  wp_jump
  wp_steps
  wp_ret_raw
  refine EnvsEntails.conseq_goal hret ?_
  unfold ptsToU64; ipm frame!

private theorem pc_blk19_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (Frame : SepProp)
    (hline_lt : linePtr.toNat + line.length < 2 ^ 64)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hret : (Frame ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (parseFromLen line)) ⊢ post []) :
    (ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliParseCommandMachCFG cliParseCommandHints
        ((CallSig.sret 2 128).stackNeed - cliParseCommandHints.layout.frameSize)
        (CallSig.sret 2 128).flavor)
      cliParseCommandIR allocaBase post 19
      [.i64 linePtr, .i64 (BitVec.ofNat 64 line.length), .i64 outPtr] tailPost := by
  have hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_len : ctx ⊢ RODataAtomLoaded lenCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_emp : ctx ⊢ RODataAtomLoaded isEmptyCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_clr : ctx ⊢ RODataAtomLoaded clearCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hsyms := pc_cfg_symAddr pl
  have hbeqV2 : ∀ atom : ObjDataAtom,
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli8bytes_eqAtomId)
        (bytesEqCallSpec linePtr dqLine line (pl.atomAddr atom.id) .discarded atom.bytes) := fun atom =>
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (bytes_eq_atom_ok linePtr dqLine line (pl.atomAddr atom.id) .discarded atom.bytes hcode_beq)
  ipm enter as [pers hctx_p, hF, hline, hout]
  ipm have [pure hlen_bnd, pers hlen_bs] borrowing hctx_p by
    Entails.trans hro_len (roDataAtom_ptsTo_and_bound lenCmdAtom pl (by rfl) (by decide))
  wp_steps
  ipm have pers hbeq_len borrowing hctx_p by (hbeqV2 lenCmdAtom)
  wp_call (bytesEqCallSpec linePtr dqLine line (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes)
  ipm goal split
  · exact ⟨trivial, trivial, hsyms.2.2.2.2.2.2.2.2.2.1, by decide, by omega, by omega, hlen_bnd, by decide⟩
  ipm intro r0, hCallPost
  ipm have [pure hr_len, hline, _] from hyp hCallPost
  wp_branch hbit_len
  · -- `line != "len"`: blk 21 (`is_empty`)
    simp only [hr_len] at hbit_len
    have hne_len : (line == lenCmdAtom.bytes) = false := by
      cases hc : (line == lenCmdAtom.bytes)
      · rfl
      · rw [hc] at hbit_len; cases hbit_len
    ipm have [pure hemp_bnd, pers hemp_bs] borrowing hctx_p by
      Entails.trans hro_emp (roDataAtom_ptsTo_and_bound isEmptyCmdAtom pl (by rfl) (by decide))
    wp_steps
    ipm have pers hbeq_emp borrowing hctx_p by (hbeqV2 isEmptyCmdAtom)
    wp_call (bytesEqCallSpec linePtr dqLine line (pl.atomAddr isEmptyCmdAtom.id) .discarded isEmptyCmdAtom.bytes)
    ipm goal split
    · exact ⟨trivial, trivial, hsyms.2.2.2.2.2.2.2.2.2.2.1, by decide, by omega, by omega, hemp_bnd, by decide⟩
    ipm intro r0, hCallPost
    ipm have [pure hr_emp, hline, _] from hyp hCallPost
    wp_branch hbit_emp
    · -- `line != "is_empty"`: blk 23 (`clear`)
      simp only [hr_emp] at hbit_emp
      have hne_emp : (line == isEmptyCmdAtom.bytes) = false := by
        cases hc : (line == isEmptyCmdAtom.bytes)
        · rfl
        · rw [hc] at hbit_emp; cases hbit_emp
      ipm have [pure hclr_bnd, pers hclr_bs] borrowing hctx_p by
        Entails.trans hro_clr (roDataAtom_ptsTo_and_bound clearCmdAtom pl (by rfl) (by decide))
      wp_steps
      ipm have pers hbeq_clr borrowing hctx_p by (hbeqV2 clearCmdAtom)
      wp_call (bytesEqCallSpec linePtr dqLine line (pl.atomAddr clearCmdAtom.id) .discarded clearCmdAtom.bytes)
      ipm goal split
      · exact ⟨trivial, trivial, hsyms.2.2.2.2.2.2.2.2.2.2.2, by decide, by omega, by omega, hclr_bnd, by decide⟩
      ipm intro r0, hCallPost
      ipm have [pure hr_clr, hline, _] from hyp hCallPost
      wp_branch hbit_clr
      · -- `line != "clear"`: blk 25 (`none`)
        simp only [hr_clr] at hbit_clr
        have hne_clr : (line == clearCmdAtom.bytes) = false := by
          cases hc : (line == clearCmdAtom.bytes)
          · rfl
          · rw [hc] at hbit_clr; cases hbit_clr
        refine EnvsEntails.conseq_goal (pc_blk25_ok outPtr (Frame ∗ ptsTo linePtr dqLine line) (by
          refine Entails.trans ?_ hret
          dsimp only [parseFromLen]
          simp only [hne_len, hne_emp, hne_clr, Bool.false_eq_true, ↓reduceIte]; sep_perm)) ?_
        ipm frame!
      · -- `line == "clear"`: blk 24 -> blk 26 (tag 7)
        simp only [hr_clr] at hbit_clr
        have heq_clr : (line == clearCmdAtom.bytes) = true := by
          cases hc : (line == clearCmdAtom.bytes)
          · rw [hc] at hbit_clr; cases hbit_clr
          · rfl
        wp_steps
        wp_jump
        refine EnvsEntails.conseq_goal (pc_blk26_ok outPtr 7#64 (Frame ∗ ptsTo linePtr dqLine line) (by
          refine Entails.trans ?_ hret
          dsimp only [parseFromLen]
          simp only [hne_len, hne_emp, heq_clr, Bool.false_eq_true, ↓reduceIte, CliCmdSlotOwn]
          sep_perm)) ?_
        ipm frame!
    · -- `line == "is_empty"`: blk 22 -> blk 26 (tag 6)
      simp only [hr_emp] at hbit_emp
      have heq_emp : (line == isEmptyCmdAtom.bytes) = true := by
        cases hc : (line == isEmptyCmdAtom.bytes)
        · rw [hc] at hbit_emp; cases hbit_emp
        · rfl
      wp_steps
      wp_jump
      refine EnvsEntails.conseq_goal (pc_blk26_ok outPtr 6#64 (Frame ∗ ptsTo linePtr dqLine line) (by
        refine Entails.trans ?_ hret
        dsimp only [parseFromLen]
        simp only [hne_len, heq_emp, Bool.false_eq_true, ↓reduceIte, CliCmdSlotOwn]
        sep_perm)) ?_
      ipm frame!
  · -- `line == "len"`: blk 20 -> blk 26 (tag 5)
    simp only [hr_len] at hbit_len
    have heq_len : (line == lenCmdAtom.bytes) = true := by
      cases hc : (line == lenCmdAtom.bytes)
      · rw [hc] at hbit_len; cases hbit_len
      · rfl
    wp_steps
    wp_jump
    refine EnvsEntails.conseq_goal (pc_blk26_ok outPtr 5#64 (Frame ∗ ptsTo linePtr dqLine line) (by
      refine Entails.trans ?_ hret
      dsimp only [parseFromLen]
      simp only [heq_len, ↓reduceIte, CliCmdSlotOwn]
      sep_perm)) ?_
    ipm frame!

private theorem pc_blk15_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (Frame : SepProp)
    (hline_ne0 : linePtr ≠ 0#64) (hline_lt : linePtr.toNat + line.length < 2 ^ 64)
    (hpl : CliHelpersPlacement pl) (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hret : (Frame ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (parseFromWithCap line)) ⊢ post []) :
    (ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliParseCommandMachCFG cliParseCommandHints
        ((CallSig.sret 2 128).stackNeed - cliParseCommandHints.layout.frameSize)
        (CallSig.sret 2 128).flavor)
      cliParseCommandIR allocaBase post 15
      [.i64 linePtr, .i64 (BitVec.ofNat 64 line.length), .i64 outPtr] tailPost := by
  have hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_wc : ctx ⊢ RODataAtomLoaded withCapPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hsyms := pc_cfg_symAddr pl
  have hspV2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefixAtomId)
      (stripPrefixCallSpec linePtr dqLine line (pl.atomAddr withCapPfxAtom.id) .discarded withCapPfxAtom.bytes) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (strip_prefix_atom_ok linePtr dqLine line (pl.atomAddr withCapPfxAtom.id) .discarded
        withCapPfxAtom.bytes hpl hcode_sp hcode_beq)
  ipm enter as [pers hctx_p, hF, hline, hout]
  ipm have [pure hwc_bnd, pers hwc_bs] borrowing hctx_p by
    Entails.trans hro_wc (roDataAtom_ptsTo_and_bound withCapPfxAtom pl (by rfl) (by decide))
  wp_steps
  ipm have pers hspSpec borrowing hctx_p by hspV2
  wp_call (stripPrefixCallSpec linePtr dqLine line (pl.atomAddr withCapPfxAtom.id) .discarded withCapPfxAtom.bytes)
  ipm goal split
  · exact ⟨trivial, trivial, hsyms.2.2.2.2.2.2.2.2.1, by decide, hline_ne0, hline_lt, hwc_bnd, by decide⟩
  ipm intro r0, r1, hCallPost
  ipm have [pure hsp_res, hline, _] from hyp hCallPost
  cases hstrip : Pure.stripBytePrefix withCapPfxAtom.bytes line with
  | none =>
    rw [hstrip] at hsp_res
    wp_branch hzero
    · refine EnvsEntails.conseq_goal (pc_blk19_ok outPtr linePtr dqLine line Frame hline_lt hctx (by
        dsimp only [parseFromWithCap] at hret; rw [hstrip] at hret; exact hret)) ?_
      ipm frame!
    · exfalso
      simp only [hsp_res, beq_self_eq_true] at hzero
      cases hzero
  | some rest =>
    rw [hstrip] at hsp_res
    rcases hsp_res with ⟨hr0, hr0_ne0, hr1, _⟩
    wp_branch hzero
    · exfalso
      exact hr0_ne0 (beq_iff_eq.mp hzero)
    · have hline_eq := stripBytePrefix_eq_append hstrip
      have hrbnds := ptr_add_pfx_bounds hline_eq hline_lt
      have hsplit_line : ptsTo linePtr dqLine line =
          (ptsTo linePtr dqLine withCapPfxAtom.bytes ∗
            ptsTo (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) := by
        conv => lhs; rw [hline_eq]
        exact ptsTo_append (by rw [← List.length_append, ← hline_eq]; omega)
      rw [hsplit_line]
      ipm have [hl_pfx, hl_rest] from hyp hline
      have hdecV2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64AtomId)
          (parseDecimalU64CallSpec (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) :=
        fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
          (parse_decimal_u64_atom_ok (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest hcode_dec)
      wp_steps
      ipm have pers hdecSpec borrowing hctx_p by hdecV2
      wp_call (parseDecimalU64CallSpec (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest)
      ipm goal split
      · exact ⟨hr0, hr1, hrbnds.2.1, hrbnds.2.2⟩
      ipm intro r0_1, r1_1, hCallPost
      ipm have [pure hdec_res, hl_rest] from hyp hCallPost
      cases hparse : Arm64.parseDecimalU64 rest with
      | none =>
        rw [hparse] at hdec_res
        wp_branch hbit0
        · refine EnvsEntails.conseq_goal
            (pc_blk25_ok outPtr (Frame ∗ ptsTo linePtr dqLine withCapPfxAtom.bytes ∗
              ptsTo (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) (by
              dsimp only [parseFromWithCap] at hret
              simp only [hstrip, hparse] at hret
              rw [hsplit_line] at hret
              refine Entails.trans ?_ hret; sep_perm)) ?_
          ipm frame!
        · exfalso; rw [hdec_res] at hbit0; cases hbit0
      | some cap =>
        rw [hparse] at hdec_res
        rcases hdec_res with ⟨hd0, hd1⟩
        wp_branch hbit0
        · exfalso; rw [hd0] at hbit0; cases hbit0
        · wp_steps
          wp_branch hhi
          · -- `cap > 0x1000` (`PureMaxWithCapacity`): blk 25 (`none`)
            simp only [conditionHolds_HI_subPState, decide_eq_true_eq, BitVec.lt_def, hd1] at hhi
            have hnot_le : ¬ cap.toNat ≤ Pure.PureMaxWithCapacity := by
              change 4096 < cap.toNat at hhi; unfold Pure.PureMaxWithCapacity; omega
            refine EnvsEntails.conseq_goal
              (pc_blk25_ok outPtr (Frame ∗ ptsTo linePtr dqLine withCapPfxAtom.bytes ∗
                ptsTo (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) (by
                dsimp only [parseFromWithCap] at hret
                simp only [hstrip, hparse, hnot_le, ↓reduceIte] at hret
                rw [hsplit_line] at hret
                refine Entails.trans ?_ hret; sep_perm)) ?_
            ipm frame!
          · -- `cap ≤ 0x1000`: blk 18 -> blk 14 (tag 4, cap)
            simp only [conditionHolds_HI_subPState, decide_eq_false_iff_not, BitVec.not_lt,
              BitVec.le_def, hd1] at hhi
            have hle : cap.toNat ≤ Pure.PureMaxWithCapacity := hhi
            wp_steps
            wp_jump
            rw [hd1]
            refine EnvsEntails.conseq_goal
              (pc_blk14_ok outPtr 4#64 cap (Frame ∗ ptsTo linePtr dqLine withCapPfxAtom.bytes ∗
                ptsTo (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) (by
                dsimp only [parseFromWithCap] at hret
                simp only [hstrip, hparse, hle, ↓reduceIte, CliCmdSlotOwn] at hret
                rw [hsplit_line] at hret
                refine Entails.trans ?_ hret; sep_perm)) ?_
            ipm frame!

private theorem pc_u64_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (Frame : SepProp)
    (hline_ne0 : linePtr ≠ 0#64) (hline_lt : linePtr.toNat + line.length < 2 ^ 64)
    (hpl : CliHelpersPlacement pl) (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (pfxAtom : ObjDataAtom) (symIdx : Nat) (bidCheck bidParse bidTag bidFail : VDec.IR.BlockId)
    (tagVal : BitVec 64) (ctor : BitVec 64 → Pure.PureCliCmd)
    (fallback : Option Pure.PureCliCmd)
    (hro : ctx ⊢ RODataAtomLoaded pfxAtom pl)
    (hnorel : pfxAtom.relocs = [] := by rfl)
    (hasize : pfxAtom.bytes.length = pfxAtom.size := by decide)
    (hpfx_lt32 : pfxAtom.bytes.length < 2 ^ 32 := by decide)
    (hsym_pfx : (VDec.V2.CallCfg.ofFn pl cliParseCommandMachCFG cliParseCommandHints
      ((CallSig.sret 2 128).stackNeed - cliParseCommandHints.layout.frameSize)
      (CallSig.sret 2 128).flavor).symAddr symIdx = pl.atomAddr pfxAtom.id)
    (hblk_check : cliParseCommandIR.blocks[bidCheck]? = some
      { params := [.i64, .i64, .i64],
        ops := [
          .pure (.symAddr symIdx 0) [],
          .pure (.const64 0x0#64) [],
          .pure .or64 [0, 4],
          .pure (.const64 0x0#64) [],
          .pure .or64 [0, 5],
          .pure (.const32 (BitVec.ofNat 32 pfxAtom.bytes.length)) [],
          .pure .zext32to64 [0],
          .call 0 [4, 2, 6, 0] 2],
        term := .condBr (.eqZero64 1) bidFail [11, 10, 9] bidParse [1, 0, 9] })
    (hblk_parse : cliParseCommandIR.blocks[bidParse]? = some
      { params := [.i64, .i64, .i64],
        ops := [.call 2 [2, 1] 2],
        term := .condBr (.bitZero64 1 0) 25 [2] bidTag [2, 0] })
    (hblk_tag : cliParseCommandIR.blocks[bidTag]? = some
      { params := [.i64, .i64],
        ops := [.pure (.const32 (tagVal.truncate 32)) [], .pure .zext32to64 [0]],
        term := .jump 14 [3, 0, 2] })
    (htag_zext : BitVec.zeroExtend 64 (tagVal.truncate 32) = tagVal)
    (hslot_ctor : ∀ k, CliCmdSlotOwn outPtr (some (ctor k)) =
      (ptsToU64 outPtr .full tagVal ∗ ptsToU64 (outPtr + 8#64) .full k ∗
        ptsToUninit (outPtr + 16#64) 8))
    (hret : (Frame ∗ ptsTo linePtr dqLine line ∗
      CliCmdSlotOwn outPtr
        (match Pure.stripBytePrefix pfxAtom.bytes line with
         | some rest => (Arm64.parseDecimalU64 rest).map ctor
         | none => fallback)) ⊢ post [])
    (hfail : ((Frame ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr fallback) ⊢ post []) →
      (ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliParseCommandMachCFG cliParseCommandHints
          ((CallSig.sret 2 128).stackNeed - cliParseCommandHints.layout.frameSize)
          (CallSig.sret 2 128).flavor)
        cliParseCommandIR allocaBase post bidFail
        [.i64 linePtr, .i64 (BitVec.ofNat 64 line.length), .i64 outPtr] tailPost) :
    (ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliParseCommandMachCFG cliParseCommandHints
        ((CallSig.sret 2 128).stackNeed - cliParseCommandHints.layout.frameSize)
        (CallSig.sret 2 128).flavor)
      cliParseCommandIR allocaBase post bidCheck
      [.i64 linePtr, .i64 (BitVec.ofNat 64 line.length), .i64 outPtr] tailPost := by
  have hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hsyms := pc_cfg_symAddr pl
  have hspV2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefixAtomId)
      (stripPrefixCallSpec linePtr dqLine line (pl.atomAddr pfxAtom.id) .discarded pfxAtom.bytes) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (strip_prefix_atom_ok linePtr dqLine line (pl.atomAddr pfxAtom.id) .discarded
        pfxAtom.bytes hpl hcode_sp hcode_beq)
  have hpfx_zext : BitVec.zeroExtend 64 (BitVec.ofNat 32 pfxAtom.bytes.length) =
      BitVec.ofNat 64 pfxAtom.bytes.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hpfx_lt32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ipm enter as [pers hctx_p, hF, hline, hout]
  ipm have [pure hpfx_bnd, pers hpfx_bs] borrowing hctx_p by
    Entails.trans hro (roDataAtom_ptsTo_and_bound pfxAtom pl hnorel hasize)
  refine EnvsEntails.conseq_goal (VDec.V2.wpBlock_step hblk_check) ?_
  wp_steps
  ipm have pers hspSpec borrowing hctx_p by hspV2
  wp_call (stripPrefixCallSpec linePtr dqLine line (pl.atomAddr pfxAtom.id) .discarded pfxAtom.bytes)
  ipm goal split
  · exact ⟨trivial, trivial, hsym_pfx, hpfx_zext, hline_ne0, hline_lt, hpfx_bnd, by omega⟩
  ipm intro r0, r1, hCallPost
  ipm have [pure hsp_res, hline, _] from hyp hCallPost
  cases hstrip : Pure.stripBytePrefix pfxAtom.bytes line with
  | none =>
    rw [hstrip] at hsp_res
    wp_branch hzero
    · refine EnvsEntails.conseq_goal (hfail (by rw [hstrip] at hret; exact hret)) ?_
      ipm frame!
    · exfalso
      simp only [hsp_res, beq_self_eq_true] at hzero
      cases hzero
  | some rest =>
    rw [hstrip] at hsp_res
    rcases hsp_res with ⟨hr0, hr0_ne0, hr1, _⟩
    wp_branch hzero
    · exfalso
      exact hr0_ne0 (beq_iff_eq.mp hzero)
    · have hline_eq := stripBytePrefix_eq_append hstrip
      have hrbnds := ptr_add_pfx_bounds hline_eq hline_lt
      have hsplit_line : ptsTo linePtr dqLine line =
          (ptsTo linePtr dqLine pfxAtom.bytes ∗
            ptsTo (linePtr + BitVec.ofNat 64 pfxAtom.bytes.length) dqLine rest) := by
        conv => lhs; rw [hline_eq]
        exact ptsTo_append (by rw [← List.length_append, ← hline_eq]; omega)
      rw [hsplit_line]
      ipm have [hl_pfx, hl_rest] from hyp hline
      have hdecV2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64AtomId)
          (parseDecimalU64CallSpec (linePtr + BitVec.ofNat 64 pfxAtom.bytes.length) dqLine rest) :=
        fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
          (parse_decimal_u64_atom_ok (linePtr + BitVec.ofNat 64 pfxAtom.bytes.length) dqLine rest hcode_dec)
      refine EnvsEntails.conseq_goal (VDec.V2.wpBlock_step hblk_parse) ?_
      wp_steps
      ipm have pers hdecSpec borrowing hctx_p by hdecV2
      wp_call (parseDecimalU64CallSpec (linePtr + BitVec.ofNat 64 pfxAtom.bytes.length) dqLine rest)
      ipm goal split
      · exact ⟨hr0, hr1, hrbnds.2.1, hrbnds.2.2⟩
      ipm intro r0_1, r1_1, hCallPost
      ipm have [pure hdec_res, hl_rest] from hyp hCallPost
      cases hparse : Arm64.parseDecimalU64 rest with
      | none =>
        rw [hparse] at hdec_res
        wp_branch hbit0
        · refine EnvsEntails.conseq_goal
            (pc_blk25_ok outPtr (Frame ∗ ptsTo linePtr dqLine pfxAtom.bytes ∗
              ptsTo (linePtr + BitVec.ofNat 64 pfxAtom.bytes.length) dqLine rest) (by
              simp only [hstrip, hparse, Option.map_none] at hret
              rw [hsplit_line] at hret
              refine Entails.trans ?_ hret; sep_perm)) ?_
          ipm frame!
        · exfalso; rw [hdec_res] at hbit0; cases hbit0
      | some k =>
        rw [hparse] at hdec_res
        rcases hdec_res with ⟨hd0, hd1⟩
        wp_branch hbit0
        · exfalso; rw [hd0] at hbit0; cases hbit0
        · refine EnvsEntails.conseq_goal (VDec.V2.wpBlock_step hblk_tag) ?_
          wp_steps
          wp_jump
          rw [htag_zext, hd1]
          refine EnvsEntails.conseq_goal
            (pc_blk14_ok outPtr tagVal k (Frame ∗ ptsTo linePtr dqLine pfxAtom.bytes ∗
              ptsTo (linePtr + BitVec.ofNat 64 pfxAtom.bytes.length) dqLine rest) (by
              simp only [hstrip, hparse, Option.map_some] at hret
              rw [hsplit_line, hslot_ctor k] at hret
              refine Entails.trans ?_ hret; sep_perm)) ?_
          ipm frame!

private theorem pc_blk5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (Frame : SepProp)
    (hline_ne0 : linePtr ≠ 0#64) (hline_lt : linePtr.toNat + line.length < 2 ^ 64)
    (hpl : CliHelpersPlacement pl) (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hret : (Frame ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (parseFromRemove line)) ⊢ post []) :
    (ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliParseCommandMachCFG cliParseCommandHints
        ((CallSig.sret 2 128).stackNeed - cliParseCommandHints.layout.frameSize)
        (CallSig.sret 2 128).flavor)
      cliParseCommandIR allocaBase post 5
      [.i64 linePtr, .i64 (BitVec.ofNat 64 line.length), .i64 outPtr] tailPost := by
  have hsyms := pc_cfg_symAddr pl
  have hro_rem : ctx ⊢ RODataAtomLoaded removePfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_get : ctx ⊢ RODataAtomLoaded getPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_con : ctx ⊢ RODataAtomLoaded containsPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  exact pc_u64_arm_ok (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
    outPtr linePtr dqLine line Frame hline_ne0 hline_lt hpl hctx
    removePfxAtom 5 5 6 7 8 2#64 .remove (parseFromGet line) hro_rem
    (by rfl) (by decide) (by decide) hsyms.2.2.2.2.2.1
    (by rfl) (by rfl) (by rfl) rfl (fun _ => rfl) hret fun hret_get =>
    pc_u64_arm_ok (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
      outPtr linePtr dqLine line Frame hline_ne0 hline_lt hpl hctx
      getPfxAtom 6 8 9 10 11 1#64 .get (parseFromContains line) hro_get
      (by rfl) (by decide) (by decide) hsyms.2.2.2.2.2.2.1
      (by rfl) (by rfl) (by rfl) rfl (fun _ => rfl) hret_get fun hret_con =>
      pc_u64_arm_ok (allocaBase := allocaBase) (post := post) (tailPost := tailPost)
        outPtr linePtr dqLine line Frame hline_ne0 hline_lt hpl hctx
        containsPfxAtom 7 11 12 13 15 3#64 .contains (parseFromWithCap line) hro_con
        (by rfl) (by decide) (by decide) hsyms.2.2.2.2.2.2.2.1
        (by rfl) (by rfl) (by rfl) rfl (fun _ => rfl) hret_con fun hret_wc =>
        pc_blk15_ok outPtr linePtr dqLine line Frame hline_ne0 hline_lt hpl hctx hret_wc

/-- `parseCommandAtom` satisfies `parseCommandSpec`, matching `Pure.parseCliCommand line` 1:1. -/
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
  have hro_ins : ctx ⊢ RODataAtomLoaded insertPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded parseCommandAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind =>
        cliParseCommand_noVen pl (sym := r.target) (by
          intro off hoff
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl
          · exact hpl.ven_pc_sp_ins
          · exact hpl.ven_pc_split
          · exact hpl.ven_pc_dec_ik
          · exact hpl.ven_pc_dec_iv
          · exact hpl.ven_pc_sp_rem
          · exact hpl.ven_pc_dec_rem
          · exact hpl.ven_pc_sp_get
          · exact hpl.ven_pc_dec_get
          · exact hpl.ven_pc_sp_con
          · exact hpl.ven_pc_dec_con
          · exact hpl.ven_pc_sp_wc
          · exact hpl.ven_pc_dec_wc
          · exact hpl.ven_pc_beq_len
          · exact hpl.ven_pc_beq_emp
          · exact hpl.ven_pc_beq_clr) r hr hkind rfl
  have hsyms := pc_cfg_symAddr pl
  refine VDec.V2.liftFn_abiCallOk_decompiled_mod16 parseCommandAtom cliParseCommandMachCFG
    cliParseCommandHints cliParseCommandIR (parseCommandCallSpec outPtr linePtr dqLine line)
    hcode hvenLoaded cliParseCommand_decompiled ?_
    (hchkSpec := by dsimp only [parseCommandCallSpec, CallSpec.sret2]; decide)
  dsimp only [parseCommandCallSpec]
  v2_start as [#hctx_p [%hpre hline hout] halloca]
  rcases hpre with ⟨hx0, hx1, hx8, hline_ne0, hline_lt, _hout_al, _hout_bnd⟩
  subst a0 a1 a2
  have halloca_al : (allocaBase 0).toNat % 8 = 0 :=
    hab.align8 (i := 0) (off := 0) (by decide) (by decide)
  have halloca_bnd : (allocaBase 0).toNat + 32 ≤ 2 ^ 64 := by
    have hva := hab.vaBound (i := 0) (sz := 32) (by decide)
    have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  ipm have [pure hins_bnd, pers hins_bs] borrowing hctx_p by
    Entails.trans hro_ins (roDataAtom_ptsTo_and_bound insertPfxAtom pl (by rfl) (by decide))
  have hspV2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefixAtomId)
      (stripPrefixCallSpec linePtr dqLine line (pl.atomAddr insertPfxAtom.id) .discarded insertPfxAtom.bytes) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (strip_prefix_atom_ok linePtr dqLine line (pl.atomAddr insertPfxAtom.id) .discarded
        insertPfxAtom.bytes hpl hcode_sp hcode_beq)
  wp_steps
  ipm have pers hspSpec borrowing hctx_p by hspV2
  wp_call (stripPrefixCallSpec linePtr dqLine line (pl.atomAddr insertPfxAtom.id) .discarded insertPfxAtom.bytes)
  ipm goal split
  · exact ⟨trivial, trivial, hsyms.2.2.2.2.1, by decide, hline_ne0, hline_lt, hins_bnd, by decide⟩
  ipm intro r0, r1, hCallPost
  ipm have [pure hsp_res, hline, _] from hyp hCallPost
  cases hstrip : Pure.stripBytePrefix insertPfxAtom.bytes line with
  | none =>
    rw [hstrip] at hsp_res
    wp_branch hzero
    · refine EnvsEntails.conseq_goal
        (pc_blk5_ok outPtr linePtr dqLine line (ptsToUninit (allocaBase 0) 32)
          hline_ne0 hline_lt hpl hctx (by
            rw [parseCliCommand_of_insert_none hstrip]; sep_perm)) ?_
      ipm frame!
    · exfalso
      simp only [hsp_res, beq_self_eq_true] at hzero
      cases hzero
  | some rest =>
    rw [hstrip] at hsp_res
    rcases hsp_res with ⟨hr0, hr0_ne0, hr1, _⟩
    wp_branch hzero
    · exfalso
      exact hr0_ne0 (beq_iff_eq.mp hzero)
    · have hline_eq := stripBytePrefix_eq_append hstrip
      have hrbnds := ptr_add_pfx_bounds hline_eq hline_lt
      let restPtr := linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length
      have hsplit_line : ptsTo linePtr dqLine line =
          (ptsTo linePtr dqLine insertPfxAtom.bytes ∗ ptsTo restPtr dqLine rest) := by
        conv => lhs; rw [hline_eq]
        exact ptsTo_append (by rw [← List.length_append, ← hline_eq]; omega)
      rw [hsplit_line]
      ipm have [hl_pfx, hl_rest] from hyp hline
      have hsplitV2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli16split_once_spaceAtomId)
          (splitOnceSpaceCallSpec (allocaBase 0) restPtr dqLine rest) :=
        fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
          (split_once_space_atom_ok (allocaBase 0) restPtr dqLine rest hcode_split)
      wp_steps
      ipm have pers hsplitSpec borrowing hctx_p by hsplitV2
      wp_call (splitOnceSpaceCallSpec (allocaBase 0) restPtr dqLine rest)
      ipm goal split
      · exact ⟨hr0, hr1, trivial, by dsimp only [restPtr]; rw [← hr0]; exact hr0_ne0,
          hrbnds.1, halloca_al, halloca_bnd⟩
      ipm intro hCallPost
      ipm have [hl_rest, hslot] from hyp hCallPost
      cases hsp_sp : Pure.splitFirstByte 0x20#8 rest with
      | none =>
        have hopen_none :
            SplitOnceSlotOwn (allocaBase 0) restPtr none ⊢
            (ptsTo (allocaBase 0) .full (leBytes64 0#64) ∗ ptsToUninit (allocaBase 0 + 8#64) 24) :=
          Entails.rfl
        ipm have [hs0, hs_rest] consuming hslot by hopen_none
        wp_steps
        wp_branch hzero2
        · have hreclaim_none :
              (ptsTo (allocaBase 0) .full (leBytes64 0#64) ∗ ptsToUninit (allocaBase 0 + 8#64) 24) ⊢
              |==> ptsToUninit (allocaBase 0) 32 :=
            splitOnceSlotOwn_to_uninit (allocaBase 0) restPtr none
          ipm update halloca' consuming [hs0, hs_rest] by hreclaim_none
          refine EnvsEntails.conseq_goal
            (pc_blk25_ok outPtr
              (ptsToUninit (allocaBase 0) 32 ∗ ptsTo linePtr dqLine insertPfxAtom.bytes ∗
                ptsTo restPtr dqLine rest) (by
                simp only [parseCliCommand_of_insert_some hstrip, hsp_sp]; sep_perm)) ?_
          ipm frame!
        · exfalso; cases hzero2
      | some pair =>
        rcases pair with ⟨ks, vs⟩
        have hopen_some :
            SplitOnceSlotOwn (allocaBase 0) restPtr (some (ks, vs)) ⊢
            (ptsTo (allocaBase 0) .full (leBytes64 restPtr) ∗
              ptsTo (allocaBase 0 + 8#64) .full
                (leBytes64 (BitVec.ofNat 64 ks.length) ++
                  leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
              ptsTo (allocaBase 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 vs.length))) :=
          Entails.rfl
        ipm have [hs0, hs12, hs3] consuming hslot by hopen_some
        wp_steps
        wp_branch hzero2
        · exfalso
          have hrest_ne0 : restPtr ≠ 0#64 := by dsimp only [restPtr]; rw [← hr0]; exact hr0_ne0
          exact hrest_ne0 (beq_iff_eq.mp hzero2)
        · wp_step; wp_step; wp_step; wp_step
          have hhs12_split :
              ptsTo (allocaBase 0 + 8#64) .full
                (leBytes64 (BitVec.ofNat 64 ks.length) ++
                  leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) =
              (ptsTo (allocaBase 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                ptsTo ((allocaBase 0 + 8#64) + 8#64) .full
                  (leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1)))) := by
            rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl
          rw [hhs12_split]
          ipm have [hs1, hs2] from hyp hs12
          wp_steps
          have hrest_eq := splitFirstByte_eq_append hsp_sp
          have hrest_len : rest.length = ks.length + 1 + vs.length := by
            rw [hrest_eq, List.length_append, List.length_append, List.length_singleton]
          have hsplit_rest : ptsTo restPtr dqLine rest =
              (ptsTo restPtr dqLine ks ∗
                ptsTo (restPtr + BitVec.ofNat 64 ks.length) dqLine [0x20#8] ∗
                ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dqLine vs) := by
            conv => lhs; rw [hrest_eq]
            rw [ptsTo_append (by rw [List.length_append, List.length_singleton]; omega),
              ptsTo_append (by rw [List.length_singleton]; omega), sepConj_assoc]
            simp only [List.length_append, List.length_singleton]
          rw [hsplit_rest]
          ipm have [hks, hsp_byte, hvs] from hyp hl_rest
          have hdecK_V2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64AtomId)
              (parseDecimalU64CallSpec restPtr dqLine ks) :=
            fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
              (parse_decimal_u64_atom_ok restPtr dqLine ks hcode_dec)
          ipm have pers hdecK borrowing hctx_p by hdecK_V2
          have hrest_bnd : restPtr.toNat + rest.length < 2 ^ 64 := hrbnds.1
          wp_call (parseDecimalU64CallSpec restPtr dqLine ks)
          ipm goal split
          · exact ⟨trivial, trivial, by omega, by omega⟩
          ipm intro r0_1, r1_1, hCallPost
          ipm have [pure hdk_res, hks] from hyp hCallPost
          have hreclaim_alloca :
              (ptsTo (allocaBase 0) .full (leBytes64 restPtr) ∗
                ptsTo (allocaBase 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                ptsTo (allocaBase 0 + BitVec.ofNat 64 (8 + 8)) .full
                  (leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
                ptsTo (allocaBase 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 vs.length))) ⊢
              |==> ptsToUninit (allocaBase 0) 32 := by
            refine Entails.trans ?_ (splitOnceSlotOwn_to_uninit (allocaBase 0) restPtr (some (ks, vs)))
            dsimp only [SplitOnceSlotOwn, ptsToU64]
            rw [hhs12_split]
            have hadd16 : (allocaBase 0 + 8#64) + 8#64 = allocaBase 0 + BitVec.ofNat 64 (8 + 8) := by
              rw [BitVec.add_assoc]; rfl
            rw [hadd16]; sep_perm
          ipm update halloca' consuming [hs0, hs1, hs2, hs3] by hreclaim_alloca
          cases hpk : Arm64.parseDecimalU64 ks with
          | none =>
            rw [hpk] at hdk_res
            wp_branch hbit_k
            · refine EnvsEntails.conseq_goal
                (pc_blk25_ok outPtr
                  (ptsToUninit (allocaBase 0) 32 ∗ ptsTo linePtr dqLine insertPfxAtom.bytes ∗
                    ptsTo restPtr dqLine ks ∗
                    ptsTo (restPtr + BitVec.ofNat 64 ks.length) dqLine [0x20#8] ∗
                    ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dqLine vs) (by
                    simp only [parseCliCommand_of_insert_some hstrip, hsp_sp, hpk]
                    sep_perm)) ?_
              ipm frame!
            · exfalso; rw [hdk_res] at hbit_k; cases hbit_k
          | some k =>
            rw [hpk] at hdk_res
            rcases hdk_res with ⟨hdk0, hdk1⟩
            wp_branch hbit_k
            · exfalso; rw [hdk0] at hbit_k; cases hbit_k
            · wp_steps
              let vsPtr := restPtr + BitVec.ofNat 64 (ks.length + 1)
              have hvs_bnd : vsPtr.toNat + vs.length ≤ 2 ^ 64 := by
                have hadd : vsPtr.toNat = restPtr.toNat + (ks.length + 1) := by
                  dsimp only [vsPtr]
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]
                omega
              have hdecV_V2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64AtomId)
                  (parseDecimalU64CallSpec vsPtr dqLine vs) :=
                fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
                  (parse_decimal_u64_atom_ok vsPtr dqLine vs hcode_dec)
              ipm have pers hdecV borrowing hctx_p by hdecV_V2
              wp_call (parseDecimalU64CallSpec vsPtr dqLine vs)
              ipm goal split
              · exact ⟨rfl, trivial, hvs_bnd, by omega⟩
              ipm intro r0_2, r1_2, hCallPost
              ipm have [pure hdv_res, hvs] from hyp hCallPost
              cases hpv : Arm64.parseDecimalU64 vs with
              | none =>
                rw [hpv] at hdv_res
                wp_branch hbit_v
                · refine EnvsEntails.conseq_goal
                    (pc_blk25_ok outPtr
                      (ptsToUninit (allocaBase 0) 32 ∗ ptsTo linePtr dqLine insertPfxAtom.bytes ∗
                        ptsTo restPtr dqLine ks ∗
                        ptsTo (restPtr + BitVec.ofNat 64 ks.length) dqLine [0x20#8] ∗
                        ptsTo vsPtr dqLine vs) (by
                        simp only [parseCliCommand_of_insert_some hstrip, hsp_sp, hpk, hpv]
                        sep_perm)) ?_
                  ipm frame!
                · exfalso; rw [hdv_res] at hbit_v; cases hbit_v
              | some v =>
                rw [hpv] at hdv_res
                rcases hdv_res with ⟨hdv0, hdv1⟩
                wp_branch hbit_v
                · exfalso; rw [hdv0] at hbit_v; cases hbit_v
                · have huninit : ptsToUninit outPtr 24 ⊢
                      (ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 8) := by
                    rw [ptsToUninit_add (addr := outPtr) (m := 16) (n := 8) (by decide)]
                    exact Entails.rfl
                  ipm have [ho01, ho2] consuming hout by huninit
                  wp_steps
                  wp_jump
                  wp_steps
                  wp_ret_raw
                  simp only [parseCliCommand_of_insert_some hstrip, hsp_sp, hpk, hpv,
                    CliCmdSlotOwn, ptsToU64]
                  rw [hdk1, hdv1]
                  ipm frame!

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

end CaseStudies.Hashbrown.Proofs.V2

end
