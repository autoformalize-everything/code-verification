/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.CliPrint
public import CaseStudies.Hashbrown.Proofs.V4.Stderr
public import CaseStudies.Hashbrown.Proofs.MapSpecs

/-!
# Specification, Pure Bridges, & Spatial Helpers for `hashbrown_cli::main` (`CaseStudies.Hashbrown.Proofs.V4.RustMain`)

Layout-generic (`D16.A` — zero `*Placement.lean` imports) specification and supporting pure/spatial
lemmas for `_RNvCsgSBH4q8JdHO_13hashbrown_cli4main` (`rustMainAtom`, 896 B), consumed by
`CaseStudies.Hashbrown.Proofs.V4.Main` and the ProofLib V4 machine-code proof in
`CaseStudies.Hashbrown.Proofs.V4.RustMainTop`:
1. `RustMainPlacement`, `RustMainCodeCtx`, stack/heap budgets, and top-level `rustMainSpec`.
2. Pure equivalence between `Pure.*` (`CliModel.lean`) and `Spec.Top` (`parseCommand`, `splitLines`,
   `evalLines`), byte-scan lemmas, and `CliLoopPureInv` accounting helpers.
3. 128-bit `RawMapHdr` / `U64MapOwn` / `CliCmdSlotOwn` spatial bridges, heap lifecycle transitions,
   and `stderr_write_all_ro_ok`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd

/-! ## 1. Static Placement, Persistent Code Context, & Stack/Heap Budgets -/

/-- Static symbol-to-atom, non-null global, and direct-call (`veneerAt = none`) conditions for
    `rustMainAtom` (`_RNvCsgSBH4q8JdHO_13hashbrown_cli4main`). -/
structure RustMainPlacement (pl : LinkPlacement) : Prop where
  sym_rust_main : pl.symAddr rustMainSym = pl.atomAddr rustMainAtom.id := by decide
  sym_stderr_instance :
    pl.symAddr "_RNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stderr8INSTANCE" =
      pl.atomAddr stderrInstanceDataAtom.id := by decide
  stdin_nonnull : stdinInstanceAddr pl ≠ 0#64 := by decide
  ven_rm_stdin : pl.veneerAt rustMainAtom.id 0x02c = none := by decide
  ven_rm_read_to_end : pl.veneerAt rustMainAtom.id 0x03c = none := by decide
  ven_rm_dealloc : pl.veneerAt rustMainAtom.id 0x08c = none := by decide
  ven_rm_new : pl.veneerAt rustMainAtom.id 0x144 = none := by decide
  ven_rm_remove : pl.veneerAt rustMainAtom.id 0x178 = none := by decide
  ven_rm_parse_cmd : pl.veneerAt rustMainAtom.id 0x1d8 = none := by decide
  ven_rm_is_empty : pl.veneerAt rustMainAtom.id 0x204 = none := by decide
  ven_rm_print_bool1 : pl.veneerAt rustMainAtom.id 0x208 = none := by decide
  ven_rm_err_inv : pl.veneerAt rustMainAtom.id 0x230 = none := by decide
  ven_rm_get : pl.veneerAt rustMainAtom.id 0x274 = none := by decide
  ven_rm_contains : pl.veneerAt rustMainAtom.id 0x294 = none := by decide
  ven_rm_print_bool2 : pl.veneerAt rustMainAtom.id 0x298 = none := by decide
  ven_rm_len : pl.veneerAt rustMainAtom.id 0x2a0 = none := by decide
  ven_rm_print_u64 : pl.veneerAt rustMainAtom.id 0x2a4 = none := by decide
  ven_rm_insert : pl.veneerAt rustMainAtom.id 0x2b4 = none := by decide
  ven_rm_clear : pl.veneerAt rustMainAtom.id 0x2bc = none := by decide
  ven_rm_drop_wc : pl.veneerAt rustMainAtom.id 0x2d4 = none := by decide
  ven_rm_with_cap : pl.veneerAt rustMainAtom.id 0x2e0 = none := by decide
  ven_rm_print_none : pl.veneerAt rustMainAtom.id 0x2f8 = none := by decide
  ven_rm_drop_exit : pl.veneerAt rustMainAtom.id 0x30c = none := by decide
  ven_rm_err_long : pl.veneerAt rustMainAtom.id 0x340 = none := by decide
  ven_rm_drop_err1 : pl.veneerAt rustMainAtom.id 0x070 = none := by decide
  ven_rm_drop_err2 : pl.veneerAt rustMainAtom.id 0x25c = none := by decide
  ven_rm_drop_err3 : pl.veneerAt rustMainAtom.id 0x374 = none := by decide

/-- Persistent code and `.rodata` context required by `hashbrown_cli::main`. -/
@[expose] def RustMainCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rustMainAtom pl ∗
  CliHelpersCodeCtx pl ∗
  StderrCodeCtx pl

instance instSepPersistentRustMainCodeCtx (pl : LinkPlacement) :
    SepPersistent (RustMainCodeCtx pl) := by
  unfold RustMainCodeCtx; infer_instance

/-- Initial physical-memory budget required at entry to `hashbrown_cli::main` (`ta.InitHeap 0`). -/
@[expose] def hashbrownMainPhysNeed (stdinLen : Nat) : Nat :=
  Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP +
  Pure.hashbrownStdinPhysBound stdinLen +
  Pure.HASHBROWN_POOL_OVERHEAD +
  Pure.hashbrownNetBudget stdinLen

/-- Initial VA-slot budget required at entry to `hashbrown_cli::main` (`ta.InitHeap 0`). -/
@[expose] def hashbrownMainSlotsNeed : Nat :=
  Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP +
  RustStd.Pure.stdinReadSlotsBudget +
  2048

/-- Maximum callee `stackNeed` across every `bl` inside `hashbrown_cli::main`. -/
@[expose] def rustMainCallStackMax {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : Nat :=
  Nat.max (336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed)
    (Nat.max (192 + ta.allocStackNeed)
      (Nat.max (48 + stdioPrintCliStackNeed rs)
        (Nat.max (256 + Nat.max m.mallocStackNeed m.freeStackNeed)
          (Nat.max rs.deallocStackNeed 256))))

/-- Total stack budget required by `hashbrown_cli::main` (`224`-byte frame + max callee stack). -/
@[expose] def rustMainStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : Nat :=
  224 + rustMainCallStackMax m ta rs

/-- Pure observable `stdout` produced by `hashbrown_cli::main` on `stdin`. -/
@[expose] def cliFinalOut (stdin : List (BitVec 8)) : List (BitVec 8) :=
  if (splitLines stdin).any (·.length > MaxLineLen) then []
  else (evalLines (splitLines stdin)).1

/-- Pure observable `stderr` produced by `hashbrown_cli::main` on `stdin`. -/
@[expose] def cliFinalErr (stdin : List (BitVec 8)) : List (BitVec 8) :=
  if (splitLines stdin).any (·.length > MaxLineLen) then
    bytesOfString "error: line too long\n"
  else (evalLines (splitLines stdin)).2

/-- Pure 8-bit `ExitCode` byte (`0` or `1`) returned by `hashbrown_cli::main` on `stdin`. -/
@[expose] def cliExitByte (stdin : List (BitVec 8)) : BitVec 8 :=
  if (splitLines stdin).any (·.length > MaxLineLen) then 1#8 else 0#8

/-- Deterministic `Stdout` cold-start flag (`true` iff `STDOUT` was never touched, i.e. `cliFinalOut stdin = []`). -/
@[expose] def cliFinalSc (stdin : List (BitVec 8)) : Bool :=
  (cliFinalOut stdin).isEmpty

/-- AAPCS64 contract for `_RNvCsgSBH4q8JdHO_13hashbrown_cli4main` (`rustMainAtom`, 896 B):
    transitions `ta.InitHeap 0 physInit slotsInit` and cold-start `Stdin`/`Stdout`/`Stderr` globals
    to `StdinInstanceReady`, `StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin)`,
    `stderrStream (errInit ++ cliFinalErr origStdin)`, `m.Heap (Pure.hashbrownNetBudget origStdin.length) 64`,
    and `rb'.x0 = (cliExitByte origStdin).zeroExtend 64`. -/
@[expose] def rustMainSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat) : AbiSpec where
  stackNeed := rustMainStackNeed m ta rs
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      StdoutCliInvs pl tp tid ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧
      hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit⌝ ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m true outInit ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    stdinStream origStdin ∗
    stderrStream errInit ∗
    ta.InitHeap 0 physInit slotsInit
  post := fun _ rb' =>
    ⌜rb'.x0 = (cliExitByte origStdin).zeroExtend 64⌝ ∗
    StdinInstanceReady pl m ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    stdinStream [] ∗
    stderrStream (errInit ++ cliFinalErr origStdin) ∗
    m.Heap (Pure.hashbrownNetBudget origStdin.length) 64

#derive_abi_frames rustMainSpec

/-! ## 2. Pure Equivalence Between `Pure.*` (`CliModel.lean`) and `Spec.Top` -/

theorem liveTableCost_eq_pure (entries : List Pure.BucketEntry) :
    liveTableCost entries = Pure.pureLiveTableCost entries := rfl

theorem pure_stripBytePrefix_eq :
    ∀ (pfx bs : List (BitVec 8)),
      Pure.stripBytePrefix pfx bs = CaseStudies.Hashbrown.stripBytePrefix pfx bs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, b :: bs => by
    simp only [Pure.stripBytePrefix, CaseStudies.Hashbrown.stripBytePrefix]
    split
    · exact pure_stripBytePrefix_eq ps bs
    · rfl

theorem pure_splitFirstByte_eq (sep : BitVec 8) :
    ∀ (bs : List (BitVec 8)),
      Pure.splitFirstByte sep bs = CaseStudies.Hashbrown.splitFirstByte sep bs
  | [] => rfl
  | b :: bs => by
    simp only [Pure.splitFirstByte, CaseStudies.Hashbrown.splitFirstByte]
    split
    · rfl
    · rw [pure_splitFirstByte_eq sep bs]

theorem pure_splitOnByte_eq (sep : BitVec 8) :
    ∀ (bs : List (BitVec 8)),
      Pure.splitOnByte sep bs = CaseStudies.Hashbrown.splitOnByte sep bs
  | [] => rfl
  | b :: bs => by
    unfold Pure.splitOnByte CaseStudies.Hashbrown.splitOnByte
    rw [pure_splitOnByte_eq sep bs]
    cases b == sep <;> cases CaseStudies.Hashbrown.splitOnByte sep bs <;> rfl

theorem pure_splitCliLines_eq (bs : List (BitVec 8)) :
    Pure.splitCliLines bs = CaseStudies.Hashbrown.splitLines bs := by
  unfold Pure.splitCliLines CaseStudies.Hashbrown.splitLines
  split
  · rfl
  · exact pure_splitOnByte_eq 0x0a#8 _

theorem pure_assocLookup_eq (k : BitVec 64) :
    ∀ (m : CliMap), Pure.assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (k', v') :: rest => by
    simp only [Pure.assocLookup, cliMapLookup]
    split
    · rfl
    · exact pure_assocLookup_eq k rest

theorem pure_assocErase_eq (k : BitVec 64) :
    ∀ (m : CliMap), Pure.assocErase k m = cliMapErase k m
  | [] => rfl
  | (k', v') :: rest => by
    simp only [Pure.assocErase, cliMapErase]
    split <;> simp [pure_assocErase_eq k rest]

theorem pure_assocInsert_eq (k v : BitVec 64) (m : CliMap) :
    Pure.assocInsert k v m = cliMapInsert k v m := by
  unfold Pure.assocInsert cliMapInsert
  rw [pure_assocErase_eq]

/-- Map a `Pure.PureCliCmd` to the trusted `Spec.Top.CliCmd`. -/
@[expose] def PureCliCmd.toSpec : Pure.PureCliCmd → CliCmd
  | .insert k v       => .insert k v
  | .get k            => .get k
  | .remove k         => .remove k
  | .contains k       => .contains k
  | .withCapacity cap => .withCapacity cap
  | .len              => .len
  | .isEmpty          => .isEmpty
  | .clear            => .clear

theorem pure_parseCliCommand_map_eq (line : List (BitVec 8)) :
    (Pure.parseCliCommand line).map PureCliCmd.toSpec = parseCommand line := by
  unfold Pure.parseCliCommand parseCommand
  simp only [pure_stripBytePrefix_eq, pure_splitFirstByte_eq,
    show Pure.PureMaxWithCapacity = MaxWithCapacity from rfl,
    Bind.bind, Option.bind, Pure.pure, guard, failure, Alternative.failure]
  cases stripBytePrefix (bytesOfString "insert ") line with
  | some rest =>
    simp only []
    cases splitFirstByte 0x20#8 rest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨ks, vs⟩
      simp only []
      cases parseDecimalU64 ks with
      | none => rfl
      | some k =>
        simp only []
        cases parseDecimalU64 vs <;> rfl
  | none =>
    simp only []
    cases stripBytePrefix (bytesOfString "remove ") line with
    | some rest => simp only []; cases parseDecimalU64 rest <;> rfl
    | none =>
      simp only []
      cases stripBytePrefix (bytesOfString "get ") line with
      | some rest => simp only []; cases parseDecimalU64 rest <;> rfl
      | none =>
        simp only []
        cases stripBytePrefix (bytesOfString "contains ") line with
        | some rest => simp only []; cases parseDecimalU64 rest <;> rfl
        | none =>
          simp only []
          cases stripBytePrefix (bytesOfString "with_capacity ") line with
          | some rest =>
            simp only []
            cases parseDecimalU64 rest with
            | none => rfl
            | some cap =>
              simp only []
              by_cases hc : cap.toNat ≤ MaxWithCapacity
              · simp [hc, PureCliCmd.toSpec]
              · simp [hc]
          | none =>
            simp only []
            by_cases hc1 : (line == bytesOfString "len") = true
            · simp [hc1, PureCliCmd.toSpec]
            · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              by_cases hc2 : (line == bytesOfString "is_empty") = true
              · simp [hc2, PureCliCmd.toSpec]
              · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                by_cases hc3 : (line == bytesOfString "clear") = true
                · simp [hc3, PureCliCmd.toSpec]
                · simp [hc3]

theorem pure_formatGetOut_eq (opt : Option (BitVec 64)) :
    Pure.formatGetOut opt = formatGetResult opt := by
  cases opt <;> rfl

theorem pure_formatBoolOut_eq (b : Bool) :
    Pure.formatBoolOut b = formatBoolResult b := rfl

theorem pure_evalCliStep_eq (m : CliMap) (o e : List (BitVec 8))
    (line : List (BitVec 8)) :
    Pure.evalCliStep (m, o, e) line =
      (match parseCommand line with
       | none                   => (m, o, e ++ bytesOfString "error: invalid command\n")
       | some (.insert k v)     => (cliMapInsert k v m, o, e)
       | some (.remove k)       => (cliMapErase k m, o, e)
       | some (.get k)          => (m, o ++ formatGetResult (cliMapLookup k m), e)
       | some (.contains k)     => (m, o ++ formatBoolResult (cliMapLookup k m).isSome, e)
       | some (.withCapacity _) => ([], o, e)
       | some .len              => (m, o ++ formatDecimalNat m.length ++ bytesOfString "\n", e)
       | some .isEmpty          => (m, o ++ formatBoolResult m.isEmpty, e)
       | some .clear            => ([], o, e)) := by
  rw [← pure_parseCliCommand_map_eq line]
  unfold Pure.evalCliStep
  cases Pure.parseCliCommand line with
  | none => rfl
  | some c =>
    cases c <;> simp [PureCliCmd.toSpec, pure_assocInsert_eq, pure_assocErase_eq,
      pure_assocLookup_eq, pure_formatGetOut_eq, pure_formatBoolOut_eq]

theorem foldl_evalCliStep_eq :
    ∀ (lines : List (List (BitVec 8))) (m : CliMap) (o e : List (BitVec 8)),
      lines.foldl Pure.evalCliStep (m, o, e) =
        lines.foldl
          (fun ((m, o, e) : CliMap × List (BitVec 8) × List (BitVec 8)) line =>
            match parseCommand line with
            | none                   => (m, o, e ++ bytesOfString "error: invalid command\n")
            | some (.insert k v)     => (cliMapInsert k v m, o, e)
            | some (.remove k)       => (cliMapErase k m, o, e)
            | some (.get k)          => (m, o ++ formatGetResult (cliMapLookup k m), e)
            | some (.contains k)     => (m, o ++ formatBoolResult (cliMapLookup k m).isSome, e)
            | some (.withCapacity _) => ([], o, e)
            | some .len              => (m, o ++ formatDecimalNat m.length ++ bytesOfString "\n", e)
            | some .isEmpty          => (m, o ++ formatBoolResult m.isEmpty, e)
            | some .clear            => ([], o, e))
          (m, o, e)
  | [], _, _, _ => rfl
  | line :: rest, m, o, e => by
    simp only [List.foldl_cons, pure_evalCliStep_eq m o e line]
    cases parseCommand line with
    | none => exact foldl_evalCliStep_eq rest _ _ _
    | some c => cases c <;> exact foldl_evalCliStep_eq rest _ _ _

theorem pure_evalCliLines_eq (lines : List (List (BitVec 8))) :
    Pure.evalCliLines lines = evalLines lines := by
  unfold Pure.evalCliLines evalLines
  have h := foldl_evalCliStep_eq lines [] [] []
  exact congrArg (fun st => (st.2.1, st.2.2)) h

/-! ## 3. Pure Byte-Scan, Trailing-Newline Strip, & Loop Accounting Invariants -/

theorem splitOnByte_append_left_no_sep {sep : BitVec 8} :
    ∀ (pfx rest : List (BitVec 8)),
      (∀ x ∈ pfx, x ≠ sep) →
      Pure.splitOnByte sep (pfx ++ rest) =
        match Pure.splitOnByte sep rest with
        | [] => [pfx]
        | l :: ls => (pfx ++ l) :: ls
  | [], rest, _ => by
    cases h : Pure.splitOnByte sep rest with
    | nil => exfalso; exact Pure.splitOnByte_ne_nil sep rest h
    | cons l ls => simp [h]
  | b :: ps, rest, hno => by
    have hb : (b == sep) = false := beq_eq_false_iff_ne.mpr (hno b List.mem_cons_self)
    have hps : ∀ x ∈ ps, x ≠ sep := fun x hx => hno x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, Pure.splitOnByte, hb, Bool.false_eq_true, ↓reduceIte]
    rw [splitOnByte_append_left_no_sep ps rest hps]
    cases Pure.splitOnByte sep rest <;> rfl

theorem splitOnByte_of_no_sep {sep : BitVec 8} {rem : List (BitVec 8)}
    (hno : ∀ i : Nat, (hi : i < rem.length) → rem[i] ≠ sep) :
    Pure.splitOnByte sep rem = [rem] := by
  have hmem : ∀ x ∈ rem, x ≠ sep := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hno i hi
  have h := splitOnByte_append_left_no_sep rem [] hmem
  simp only [List.append_nil, Pure.splitOnByte] at h
  exact h

theorem splitOnByte_of_first_sep {sep : BitVec 8} {rem : List (BitVec 8)} {idx : Nat}
    (hidx : idx < rem.length)
    (heq : rem[idx] = sep)
    (hno : ∀ i : Nat, (hi : i < idx) → rem[i]'(Nat.lt_trans hi hidx) ≠ sep) :
    Pure.splitOnByte sep rem =
      rem.take idx :: Pure.splitOnByte sep (rem.drop (idx + 1)) := by
  have hdecomp : rem = rem.take idx ++ (sep :: rem.drop (idx + 1)) := by
    calc rem = rem.take idx ++ rem.drop idx := (List.take_append_drop idx rem).symm
      _ = rem.take idx ++ (rem[idx] :: rem.drop (idx + 1)) := by rw [List.drop_eq_getElem_cons hidx]
      _ = rem.take idx ++ (sep :: rem.drop (idx + 1)) := by rw [heq]
  have hmem : ∀ x ∈ rem.take idx, x ≠ sep := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_idx : i < idx := by simp only [List.length_take] at hi; omega
    rw [List.getElem_take]
    exact hno i hi_idx
  conv => lhs; rw [hdecomp]
  rw [splitOnByte_append_left_no_sep (rem.take idx) (sep :: rem.drop (idx + 1)) hmem]
  simp [Pure.splitOnByte]

theorem splitCliLines_of_nonempty {bs : List (BitVec 8)} (hne : bs ≠ []) :
    let hlt : bs.length - 1 < bs.length := Nat.sub_lt (List.length_pos_iff.mpr hne) (by decide)
    let bodyLen := if bs[bs.length - 1]'hlt == 0x0a#8 then bs.length - 1 else bs.length
    Pure.splitCliLines bs = Pure.splitOnByte 0x0a#8 (bs.take bodyLen) := by
  intro hlt bodyLen
  have hemp : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  have hlast : bs.getLast? = some (bs[bs.length - 1]'hlt) := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem hlt
  have hdrop : bs.dropLast = bs.take (bs.length - 1) := List.dropLast_eq_take
  unfold Pure.splitCliLines
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, hlast, hdrop]
  by_cases hnl : bs[bs.length - 1]'hlt = 0x0a#8
  · simp [bodyLen, hnl]
  · have hbeq : (bs[bs.length - 1]'hlt == 0x0a#8) = false := beq_eq_false_iff_ne.mpr hnl
    simp [bodyLen, hbeq, List.take_length]

theorem isEmpty_append_nonempty {o s : List (BitVec 8)} (hs : s ≠ []) :
    (o ++ s).isEmpty = false := by
  apply List.isEmpty_eq_false_iff.mpr
  intro hnil
  exact hs (List.append_eq_nil_iff.mp hnil).2

theorem not_add_ofNat_eq_sub {idx n : Nat} (hidx : idx < n) (hn : n < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 idx) + BitVec.ofNat 64 n = BitVec.ofNat 64 (n - (idx + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - (idx + 1) < 2 ^ 64)]
  have hsum : 2 ^ 64 - 1 - idx + n = 2 ^ 64 + (n - (idx + 1)) := by omega
  rw [hsum, Nat.add_comm, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : n - (idx + 1) < 2 ^ 64)]

theorem zext32_eq_0a_iff (b : BitVec 8) :
    BitVec.zeroExtend 32 b = 0x0a#32 ↔ b = 0x0a#8 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by have := b.isLt; omega)] at ht
    exact BitVec.eq_of_toNat_eq ht
  · intro h; subst h; rfl

structure CliLoopPureInv (L consumed : Nat) (entries : List Pure.BucketEntry)
    (mapM : CliMap) (outAcc : List (BitVec 8)) (sc : Bool) : Prop where
  nodup  : (mapM.map Prod.fst).Nodup
  live   : liveTableCost entries ≤ Pure.hashbrownNetBudget L
  weight : Pure.assocMapWeight mapM + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ consumed
  sc_eq  : sc = outAcc.isEmpty

theorem CliLoopPureInv_init (L : Nat) : CliLoopPureInv L 0 [] [] [] true :=
  { nodup := List.nodup_nil, live := Nat.zero_le _, weight := by decide, sc_eq := rfl }

theorem liveTableCost_of_length_eq {e1 e2 : List Pure.BucketEntry} (h : e1.length = e2.length) :
    liveTableCost e1 = liveTableCost e2 := by
  rw [liveTableCost_eq_pure, liveTableCost_eq_pure]
  unfold Pure.pureLiveTableCost
  cases e1 <;> cases e2 <;> simp_all

theorem parseCliCommand_withCapacity_le {line : List (BitVec 8)} {cap : BitVec 64}
    (hp : Pure.parseCliCommand line = some (.withCapacity cap)) : cap.toNat ≤ MaxWithCapacity := by
  unfold Pure.parseCliCommand at hp
  cases h1 : Pure.stripBytePrefix (bytesOfString "insert ") line with
  | some r =>
    rw [h1] at hp
    cases hs : Pure.splitFirstByte 0x20#8 r with
    | none => simp [hs] at hp
    | some p =>
      rcases p with ⟨ks, vs⟩
      cases hk : Arm64.parseDecimalU64 ks <;> cases hv : Arm64.parseDecimalU64 vs <;>
        simp [hs, hk, hv] at hp
  | none =>
    rw [h1] at hp
    cases h2 : Pure.stripBytePrefix (bytesOfString "remove ") line with
    | some r => rw [h2] at hp; cases hk : Arm64.parseDecimalU64 r <;> simp [hk] at hp
    | none =>
      rw [h2] at hp
      cases h3 : Pure.stripBytePrefix (bytesOfString "get ") line with
      | some r => rw [h3] at hp; cases hk : Arm64.parseDecimalU64 r <;> simp [hk] at hp
      | none =>
        rw [h3] at hp
        cases h4 : Pure.stripBytePrefix (bytesOfString "contains ") line with
        | some r => rw [h4] at hp; cases hk : Arm64.parseDecimalU64 r <;> simp [hk] at hp
        | none =>
          rw [h4] at hp
          cases h5 : Pure.stripBytePrefix (bytesOfString "with_capacity ") line with
          | some r =>
            rw [h5] at hp
            simp only [] at hp
            cases hc : Arm64.parseDecimalU64 r with
            | none => simp [hc] at hp
            | some c =>
              rw [hc] at hp
              by_cases hle : c.toNat ≤ Pure.PureMaxWithCapacity
              · simp [hle, guard, _root_.Pure.pure, bind, Option.bind] at hp
                subst hp; exact hle
              · simp [hle, guard, failure, bind, Option.bind] at hp
          | none =>
            rw [h5] at hp
            simp only [] at hp
            cases hl : (line == bytesOfString "len") <;>
              cases he : (line == bytesOfString "is_empty") <;>
              cases hc : (line == bytesOfString "clear") <;>
              simp [hl, he, hc] at hp

theorem map_length_toNat_of_inv {L consumed : Nat} {entries : List Pure.BucketEntry}
    {mapM : CliMap} {outAcc : List (BitVec 8)} {sc : Bool}
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin) :
    (BitVec.ofNat 64 mapM.length).toNat = mapM.length := by
  have h11 := Pure.assocMapWeight_ge_eleven_mul mapM
  have hw := hinv.weight
  dsimp only [HashbrownCliMaxStdin] at hmax
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem insertBudgetOk_of_loopInv {L consumed : Nat} {entries : List Pure.BucketEntry}
    {mapM : CliMap} {outAcc : List (BitVec 8)} {sc : Bool}
    (k : BitVec 64) (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    {gl items : Nat} (hst : Pure.SwissTableInv entries gl items)
    (href : Pure.RefinesAssocMap entries mapM) :
    InsertBudgetOk entries k mapM (Pure.hashbrownNetBudget L) (liveTableCost entries) := by
  have hlive_p : Pure.pureLiveTableCost entries ≤ Pure.hashbrownNetBudget L := by
    rw [← liveTableCost_eq_pure]; exact hinv.live
  have hw_L : Pure.assocMapWeight mapM + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ L + 1 := by
    have := hinv.weight; omega
  unfold InsertBudgetOk
  rw [liveTableCost_eq_pure]
  exact Pure.insertBudgetOk_of_weightInv hst href hlive_p hw_L hmax

theorem formatBoolOut_ne_nil (b : Bool) : Pure.formatBoolOut b ≠ [] := by cases b <;> decide

theorem formatDecimal_nl_ne_nil (n : Nat) : formatDecimalNat n ++ bytesOfString "\n" ≠ [] := by
  intro h; have hnil := (List.append_eq_nil_iff.mp h).2; cases hnil

theorem none_lit_ne_nil : bytesOfString "none\n" ≠ [] := by decide

theorem phys_need_all {L init phys1 fin : Nat} (h : hashbrownMainPhysNeed L ≤ init) :
    Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP ≤ init ∧
    Pure.hashbrownStdinPhysBound L ≤ init - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP ∧
    (phys1 = init - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP →
      phys1 - Pure.hashbrownStdinPhysBound L ≤ fin →
      Pure.HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget L ≤ fin ∧
        Pure.hashbrownNetBudget L ≤ fin) := by
  unfold hashbrownMainPhysNeed at h
  generalize Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP = a,
    Pure.hashbrownStdinPhysBound L = b,
    Pure.HASHBROWN_POOL_OVERHEAD = c,
    Pure.hashbrownNetBudget L = d at h ⊢
  omega

theorem slots_need_all {init slots1 fin : Nat} (h : hashbrownMainSlotsNeed ≤ init) :
    Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP ≤ init ∧
    RustStd.Pure.stdinReadSlotsBudget ≤ init - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP ∧
    (slots1 = init - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP →
      slots1 - RustStd.Pure.stdinReadSlotsBudget ≤ fin → 2048 ≤ fin ∧ 64 ≤ fin) := by
  unfold hashbrownMainSlotsNeed at h
  generalize Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP = a,
    RustStd.Pure.stdinReadSlotsBudget = b at h ⊢
  omega

theorem hashbrownNetBudget_le {L : Nat} (h : L ≤ HashbrownCliMaxStdin) :
    Pure.hashbrownNetBudget L ≤ 80 * (2 ^ 30) := by
  dsimp only [Pure.hashbrownNetBudget, Pure.hashbrownStdinPhysBound, HashbrownCliMaxStdin] at h ⊢
  repeat (first | omega | split)

/-! ## 4. Spatial Helpers (`RawMapHdr`, `U64MapOwn`, `CliCmdSlotOwn`, Heap Lifecycle, & Stack Bounds) -/

@[expose] def rawMapHdrQ0 (h : RawMapHdr) : BitVec 128 := h.bucketMask ++ h.ctrl
@[expose] def rawMapHdrQ1 (h : RawMapHdr) : BitVec 128 := h.items ++ h.growthLeft

private theorem leBytes128_pair64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  unfold leBytes128
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    ext i hi64
    simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_append, hi64, ↓reduceIte]
    rfl
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    ext i hi64
    have hge : ¬ (64 + i < 64) := by omega
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hge, ↓reduceIte,
      Nat.add_sub_cancel_left]
    rfl
  rw [hlo, hhi]

theorem ptsTo_pair64_eq {p a b : BitVec 64} :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  unfold ptsToU64
  have h16 : (leBytes64 a).length + (leBytes64 b).length ≤ 2 ^ 64 := by
    change 8 + 8 ≤ 2 ^ 64; decide
  rw [ptsTo_append h16]
  rfl

theorem rawMapHdrOwn_eq_ptsTo32 {mapPtr : BitVec 64} {h : RawMapHdr} :
    rawMapHdrOwn mapPtr .full h =
      ptsTo mapPtr .full (leBytes128 (rawMapHdrQ0 h) ++ leBytes128 (rawMapHdrQ1 h)) := by
  have h32 : (leBytes128 (rawMapHdrQ0 h)).length + (leBytes128 (rawMapHdrQ1 h)).length ≤ 2 ^ 64 := by
    change 16 + 16 ≤ 2 ^ 64; decide
  rw [ptsTo_append h32]
  have hp16 : mapPtr + BitVec.ofNat 64 (leBytes128 (rawMapHdrQ0 h)).length = mapPtr + 16#64 := rfl
  rw [hp16]
  unfold rawMapHdrQ0 rawMapHdrQ1 rawMapHdrOwn
  rw [leBytes128_pair64, leBytes128_pair64, ptsTo_pair64_eq, ptsTo_pair64_eq]
  have hp24 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [hp24]
  simp only [sepConj_assoc]

theorem u64MapOwn_invs_entails {block : BitVec 64 → Nat → SepProp} {mapPtr : BitVec 64}
    {entries : List Pure.BucketEntry} {mapM : CliMap} :
    U64MapOwn block mapPtr entries mapM ⊢
      ⌜∃ gl items : Nat,
        Pure.SwissTableInv entries gl items ∧ Pure.RefinesAssocMap entries mapM⌝ := by
  dsimp only [U64MapOwn]
  exact sepExists_elim fun h =>
    Entails.trans (sepConj_elim_left _ _)
      (pure_elim fun ⟨_, _, _, hinv, href⟩ =>
        pure_intro ⟨h.growthLeft.toNat, h.items.toNat, hinv, href⟩)

theorem u64MapOwn_open_hdr32 {block : BitVec 64 → Nat → SepProp} {src : BitVec 64}
    {entries : List Pure.BucketEntry} {mapM : CliMap} :
    U64MapOwn block src entries mapM ⊢
      ∃ₛ h : RawMapHdr,
        ⌜Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
          Pure.RefinesAssocMap entries mapM⌝ ∗
        ptsTo src .full (leBytes128 (rawMapHdrQ0 h) ++ leBytes128 (rawMapHdrQ1 h)) ∗
        TableBackingOwn block h entries := by
  dsimp only [U64MapOwn]
  refine sepExists_mono fun h => ?_
  rw [← rawMapHdrOwn_eq_ptsTo32]
  exact pure_sepConj_elim_left fun ⟨_, _, _, hinv, href⟩ =>
    pure_sepConj_intro_left ⟨hinv, href⟩ Entails.rfl

theorem pack_u64MapOwn_ptsTo32 {block : BitVec 64 → Nat → SepProp} {dst : BitVec 64}
    {entries : List Pure.BucketEntry} {mapM : CliMap} (h : RawMapHdr)
    (hne : dst ≠ 0#64) (hal : dst.toNat % 8 = 0) (hbnd : dst.toNat + 32 ≤ 2 ^ 64)
    (hinv : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href : Pure.RefinesAssocMap entries mapM) :
    ptsTo dst .full (leBytes128 (rawMapHdrQ0 h) ++ leBytes128 (rawMapHdrQ1 h)) ∗
      TableBackingOwn block h entries ⊢
      U64MapOwn block dst entries mapM := by
  dsimp only [U64MapOwn]
  refine Entails.trans ?_ (sepExists_intro _ h)
  rw [← rawMapHdrOwn_eq_ptsTo32]
  exact pure_sepConj_intro_left ⟨hne, hal, hbnd, hinv, href⟩ Entails.rfl

theorem cliCmdSlot_to_uninit (outPtr : BitVec 64) (cmd : Option Pure.PureCliCmd) :
    CliCmdSlotOwn outPtr cmd ⊢ |==> ptsToUninit outPtr 24 := by
  have h8_16 : ptsToUninit outPtr 24 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16) :=
    ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)
  have h8_8 : ptsToUninit (outPtr + 8#64) 16 =
      (ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide),
      show (outPtr + 8#64) + 8#64 = outPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
  have hu : ∀ (p v : BitVec 64), ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := fun p v =>
    ptsTo_uninit_of_full p (leBytes64 v)
  have h1 : ∀ t, (ptsToU64 outPtr .full t ∗ ptsToUninit (outPtr + 8#64) 16) ⊢
      |==> ptsToUninit outPtr 24 := fun t => by
    rw [h8_16]
    exact Entails.trans (sepConj_mono_left _ (hu outPtr t)) (bupd_frame_r _ _)
  have h2 : ∀ t a, (ptsToU64 outPtr .full t ∗ ptsToU64 (outPtr + 8#64) .full a ∗
      ptsToUninit (outPtr + 16#64) 8) ⊢ |==> ptsToUninit outPtr 24 := fun t a => by
    rw [h8_16, h8_8]
    refine Entails.trans (sepConj_mono (hu outPtr t)
      (Entails.trans (sepConj_mono_left _ (hu (outPtr + 8#64) a)) (bupd_frame_r _ _))) ?_
    exact bupd_sepConj _ _
  have h3 : ∀ t a b, (ptsToU64 outPtr .full t ∗ ptsToU64 (outPtr + 8#64) .full a ∗
      ptsToU64 (outPtr + 16#64) .full b) ⊢ |==> ptsToUninit outPtr 24 := fun t a b => by
    rw [h8_16, h8_8]
    refine Entails.trans (sepConj_mono (hu outPtr t)
      (Entails.trans (sepConj_mono (hu (outPtr + 8#64) a) (hu (outPtr + 16#64) b))
        (bupd_sepConj _ _))) ?_
    exact bupd_sepConj _ _
  cases cmd with
  | none => exact h1 _
  | some c =>
    cases c with
    | insert k v => exact h3 _ k v
    | get k => exact h2 _ k
    | remove k => exact h2 _ k
    | contains k => exact h2 _ k
    | withCapacity cap => exact h2 _ cap
    | len => exact h1 _
    | isEmpty => exact h1 _
    | clear => exact h1 _

theorem ptsTo_focus_byte {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat}
    (hidx : idx < bs.length) (hbnd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take idx) ∗
       ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hidx] ∗
       ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))) := by
  have hdecomp : bs = bs.take idx ++ ([bs[idx]'hidx] ++ bs.drop (idx + 1)) := by
    calc bs = bs.take idx ++ bs.drop idx := (List.take_append_drop idx bs).symm
      _ = bs.take idx ++ ([bs[idx]'hidx] ++ bs.drop (idx + 1)) := by
        rw [List.drop_eq_getElem_cons hidx]; rfl
  have htake_len : (bs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hdrop_len : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := List.length_drop
  have hb1 : (bs.take idx).length + ([bs[idx]'hidx] ++ bs.drop (idx + 1)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, List.length_singleton, htake_len, hdrop_len]; omega
  have hb2 : ([bs[idx]'hidx]).length + (bs.drop (idx + 1)).length ≤ 2 ^ 64 := by
    simp only [List.length_singleton, hdrop_len]; omega
  conv => lhs; rw [hdecomp]
  rw [ptsTo_append hb1, ptsTo_append hb2, htake_len]
  have h1 : (base + BitVec.ofNat 64 idx) + BitVec.ofNat 64 ([bs[idx]'hidx]).length =
      base + BitVec.ofNat 64 (idx + 1) := by
    change (base + BitVec.ofNat 64 idx) + BitVec.ofNat 64 1 = base + BitVec.ofNat 64 (idx + 1)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1]

theorem initHeap_to_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    {k pa pa' sa sa' : Nat} (hpa : pa' ≤ pa) (hsa : sa' ≤ sa) :
    ta.InitHeap k pa sa ⊢ m.Heap pa' sa' := by
  rw [ta.initHeap_eq_errno_sep, m.heap_eq_errno_sep]
  exact sepConj_mono_right MuslRust.ErrnoOwn
    (Entails.trans (ta.InitHeapCore_mono hpa hsa) (ta.heapCore_of_initHeapCore k pa' sa'))

theorem initHeap2_to_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    {pa sa netB : Nat}
    (hnb : netB ≤ 80 * (2 ^ 30))
    (hpa : Pure.HASHBROWN_POOL_OVERHEAD + netB ≤ pa)
    (hsa : 2048 ≤ sa) :
    ta.InitHeap 2 pa sa ⊢ |==> ta.Pool netB 0 0 true := by
  rw [ta.initHeap_eq_errno_sep, ta.pool_eq_errno_sep]
  exact Entails.trans
    (sepConj_mono_right MuslRust.ErrnoOwn
      (Entails.trans (ta.InitHeapCore_mono hpa hsa) (ta.poolCore_of_initHeapCore netB hnb)))
    (bupd_frame_l MuslRust.ErrnoOwn _)

theorem pool_to_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (netB : Nat) (sc : Bool) :
    ta.Pool netB 0 0 sc ⊢ |==> m.Heap netB 64 := by
  rw [ta.pool_eq_errno_sep, m.heap_eq_errno_sep]
  exact Entails.trans
    (sepConj_mono_right MuslRust.ErrnoOwn (ta.heapCore_of_poolCore netB sc))
    (bupd_frame_l MuslRust.ErrnoOwn _)

theorem le_callMax_stdinRead {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) :
    336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed ≤
      rustMainCallStackMax m ta rs :=
  Nat.le_max_left _ _

theorem le_callMax_stdinFirst {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) :
    192 + ta.allocStackNeed ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem le_callMax_print {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) {s : Nat}
    (hs : s ≤ 48 + stdioPrintCliStackNeed rs) :
    s ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans hs (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

theorem le_callMax_ops {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) {s : Nat}
    (hs : s ≤ 256 + Nat.max m.mallocStackNeed m.freeStackNeed) :
    s ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans hs (Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

theorem le_callMax_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) :
    rs.deallocStackNeed ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

theorem le_callMax_256 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) {s : Nat} (hs : s ≤ 256) :
    s ≤ rustMainCallStackMax m ta rs :=
  Nat.le_trans hs (Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))

/-! ## 5. `.rodata`-Backed `stderr::write_all` Wrapper -/

/-- Wrapper around `stderrWriteAllSpec` sourcing the message buffer from a persistent `.rodata`
    atom in `ctx` so no `.discarded` `ptsTo` enters the caller's spatial precondition. -/
@[expose] def stderrWriteAllRoSpec (pl : LinkPlacement) (atom : ObjDataAtom)
    (stderrPtr tp tid : BitVec 64) (dqStd dqTp dqTid dqLse : Dfrac)
    (lseFlag : BitVec 8) (errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = stderrPtr ∧
      rb.x1 = pl.atomAddr atom.id ∧
      rb.x2 = BitVec.ofNat 64 atom.bytes.length ∧
      stderrPtr.toNat % 8 = 0 ∧
      StdoutCliInvs pl tp tid⌝ ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    stderrStream (errBytes ++ atom.bytes)

#derive_abi_frames stderrWriteAllRoSpec

theorem stderr_write_all_ro_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : ObjDataAtom) (stderrPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (errBytes : List (BitVec 8))
    (hpl_err : StderrPlacement pl)
    (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hasize : atom.bytes.length = atom.size := by decide)
    (hlen_lt : atom.bytes.length ≤ MAX_RW_COUNT := by decide) :
    AbiCallOk onExit (pl.symAddr stderrWriteAllSym) ctx
      (stderrWriteAllRoSpec pl atom stderrPtr tp tid dqStd dqTp dqTid dqLse lseFlag errBytes) := by
  intro rb cap hsp hcap
  dsimp only [stderrWriteAllRoSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = stderrPtr ∧ rb.x1 = pl.atomAddr atom.id ∧
      rb.x2 = BitVec.ofNat 64 atom.bytes.length ∧
      stderrPtr.toNat % 8 = 0 ∧ StdoutCliInvs pl tp tid)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hstd_al, hstdout_invs⟩
  apply reaches_with_roDataAtom atom pl hro hnorel hasize
  intro hbnd
  have hinvs : StderrWriteAllInvs pl stderrPtr (pl.atomAddr atom.id) tp tid atom.bytes.length :=
    ⟨hstd_al, hstdout_invs.tid_nonnull, hstdout_invs.tls_align, hbnd, hlen_lt⟩
  have hok := stderr_write_all_sym_ok (onExit := onExit) stderrPtr (pl.atomAddr atom.id) tp tid
    dqStd .discarded dqTp dqTid dqLse lseFlag atom.bytes errBytes hpl_err hctx_err rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hok)
  · dsimp only [stderrWriteAllSpec]
    have hp : rb.x0 = stderrPtr ∧ rb.x1 = pl.atomAddr atom.id ∧
        rb.x2 = BitVec.ofNat 64 atom.bytes.length ∧
        StderrWriteAllInvs pl stderrPtr (pl.atomAddr atom.id) tp tid atom.bytes.length :=
      ⟨hx0, hx1, hx2, hinvs⟩
    sep_cancel
  · intro pc'
    dsimp only [stderrWriteAllSpec]
    exact sepConj_mono_right _ (sepExists_mono fun rb' => by sep_cancel)

/-! ### Alloca Offset Arithmetic, 128-bit Header/Command-Slot Bridges, & Tag Classification -/

theorem ab0_120_neg56 (p : BitVec 64) : (p + 120#64) + 0xffffffffffffffc8#64 = p + 64#64 := by
  rw [BitVec.add_assoc]; rfl
theorem ab0_120_neg48 (p : BitVec 64) : (p + 120#64) + 0xffffffffffffffd0#64 = p + 72#64 := by
  rw [BitVec.add_assoc]; rfl
theorem ab0_120_neg40 (p : BitVec 64) : (p + 120#64) + 0xffffffffffffffd8#64 = p + 80#64 := by
  rw [BitVec.add_assoc]; rfl
theorem ab0_120_neg32 (p : BitVec 64) : (p + 120#64) + 0xffffffffffffffe0#64 = p + 88#64 := by
  rw [BitVec.add_assoc]; rfl
theorem ab0_64_8 (p : BitVec 64) : (p + 64#64) + 8#64 = p + 72#64 := by
  rw [BitVec.add_assoc]; rfl
theorem ab0_64_16 (p : BitVec 64) : (p + 64#64) + 16#64 = p + 80#64 := by
  rw [BitVec.add_assoc]; rfl
theorem ab0_72_8 (p : BitVec 64) : (p + 72#64) + 8#64 = p + 80#64 := by
  rw [BitVec.add_assoc]; rfl

theorem u64MapOwn_open_hdrQ {block : BitVec 64 → Nat → SepProp} {src : BitVec 64}
    {entries : List Pure.BucketEntry} {mapM : CliMap} :
    U64MapOwn block src entries mapM ⊢
      ∃ₛ h : RawMapHdr,
        ⌜Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
          Pure.RefinesAssocMap entries mapM⌝ ∗
        ptsTo src .full (leBytes128 (rawMapHdrQ0 h)) ∗
        ptsTo (src + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
        TableBackingOwn block h entries := by
  refine Entails.trans u64MapOwn_open_hdr32 (sepExists_mono fun h => ?_)
  have h32 : (leBytes128 (rawMapHdrQ0 h)).length + (leBytes128 (rawMapHdrQ1 h)).length ≤ 2 ^ 64 := by
    change 16 + 16 ≤ 2 ^ 64; decide
  rw [ptsTo_append h32]
  have hp16 : src + BitVec.ofNat 64 (leBytes128 (rawMapHdrQ0 h)).length = src + 16#64 := rfl
  rw [hp16, sepConj_assoc]
  exact Entails.rfl

theorem pack_u64MapOwn_hdrQ {block : BitVec 64 → Nat → SepProp} {dst : BitVec 64}
    {entries : List Pure.BucketEntry} {mapM : CliMap} (h : RawMapHdr)
    (hne : dst ≠ 0#64) (hal : dst.toNat % 8 = 0) (hbnd : dst.toNat + 32 ≤ 2 ^ 64)
    (hinv : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href : Pure.RefinesAssocMap entries mapM) :
    ptsTo dst .full (leBytes128 (rawMapHdrQ0 h)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
      TableBackingOwn block h entries ⊢
      U64MapOwn block dst entries mapM := by
  refine Entails.trans ?_ (pack_u64MapOwn_ptsTo32 h hne hal hbnd hinv href)
  have h32 : (leBytes128 (rawMapHdrQ0 h)).length + (leBytes128 (rawMapHdrQ1 h)).length ≤ 2 ^ 64 := by
    change 16 + 16 ≤ 2 ^ 64; decide
  rw [ptsTo_append h32]
  have hp16 : dst + BitVec.ofNat 64 (leBytes128 (rawMapHdrQ0 h)).length = dst + 16#64 := rfl
  rw [hp16, sepConj_assoc]
  exact Entails.rfl

theorem hdrQ_to_uninit (p : BitVec 64) (q0 q1 : BitVec 128) :
    (ptsTo p .full (leBytes128 q0) ∗ ptsTo (p + 16#64) .full (leBytes128 q1)) ⊢
      |==> ptsToUninit p 32 := by
  have hu0 : ptsTo p .full (leBytes128 q0) ⊢ |==> ptsToUninit p 16 :=
    ptsTo_uninit_of_full p (leBytes128 q0)
  have hu1 : ptsTo (p + 16#64) .full (leBytes128 q1) ⊢ |==> ptsToUninit (p + 16#64) 16 :=
    ptsTo_uninit_of_full (p + 16#64) (leBytes128 q1)
  refine Entails.trans (Entails.trans (sepConj_mono hu0 hu1) (bupd_sepConj _ _)) (bupd_mono ?_)
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)]
  exact Entails.rfl

theorem hdrQ_to_uninit_off (p : BitVec 64) (off : Nat) (q0 q1 : BitVec 128) :
    (ptsTo (p + BitVec.ofNat 64 off) .full (leBytes128 q0) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) .full (leBytes128 q1)) ⊢
      |==> ptsToUninit (p + BitVec.ofNat 64 off) 32 := by
  have h16 : (p + BitVec.ofNat 64 off) + 16#64 = p + BitVec.ofNat 64 (off + 16) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 16#64 = BitVec.ofNat 64 (off + 16) by
      rw [← BitVec.ofNat_add]]
  rw [← h16]
  exact hdrQ_to_uninit (p + BitVec.ofNat 64 off) q0 q1

theorem pack_u64MapOwn_hdrQ_off {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {off : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} (h : RawMapHdr)
    (hne : p + BitVec.ofNat 64 off ≠ 0#64)
    (hal : (p + BitVec.ofNat 64 off).toNat % 8 = 0)
    (hbnd : (p + BitVec.ofNat 64 off).toNat + 32 ≤ 2 ^ 64)
    (hinv : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href : Pure.RefinesAssocMap entries mapM) :
    ptsTo (p + BitVec.ofNat 64 off) .full (leBytes128 (rawMapHdrQ0 h)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (rawMapHdrQ1 h)) ∗
      TableBackingOwn block h entries ⊢
      U64MapOwn block (p + BitVec.ofNat 64 off) entries mapM := by
  have h16 : (p + BitVec.ofNat 64 off) + 16#64 = p + BitVec.ofNat 64 (off + 16) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 16#64 = BitVec.ofNat 64 (off + 16) by
      rw [← BitVec.ofNat_add]]
  rw [← h16]
  exact pack_u64MapOwn_hdrQ h hne hal hbnd hinv href

theorem vec_and_rest_to_uninit120 (p cap ptr len : BitVec 64) :
    (ptsToU64 p .full cap ∗ ptsToU64 (p + 8#64) .full ptr ∗ ptsToU64 (p + 16#64) .full len ∗
      ptsToUninit (p + 24#64) 96) ⊢ |==> ptsToUninit p 120 := by
  have hu0 : ptsToU64 p .full cap ⊢ |==> ptsToUninit p 8 := ptsTo_uninit_of_full p (leBytes64 cap)
  have hu1 : ptsToU64 (p + 8#64) .full ptr ⊢ |==> ptsToUninit (p + 8#64) 8 :=
    ptsTo_uninit_of_full (p + 8#64) (leBytes64 ptr)
  have hu2 : ptsToU64 (p + 16#64) .full len ⊢ |==> ptsToUninit (p + 16#64) 8 :=
    ptsTo_uninit_of_full (p + 16#64) (leBytes64 len)
  have h16 : (ptsToU64 p .full cap ∗ ptsToU64 (p + 8#64) .full ptr) ⊢ |==> ptsToUninit p 16 := by
    refine Entails.trans (Entails.trans (sepConj_mono hu0 hu1) (bupd_sepConj _ _)) (bupd_mono ?_)
    rw [ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]; exact Entails.rfl
  have h24 : ((ptsToU64 p .full cap ∗ ptsToU64 (p + 8#64) .full ptr) ∗ ptsToU64 (p + 16#64) .full len) ⊢
      |==> ptsToUninit p 24 := by
    refine Entails.trans (Entails.trans (sepConj_mono h16 hu2) (bupd_sepConj _ _)) (bupd_mono ?_)
    rw [ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)]; exact Entails.rfl
  refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ h24)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 96) (by decide)]; exact Entails.rfl

theorem split96_alloca0_loop (p : BitVec 64) :
    ptsToUninit (p + 24#64) 96 =
      (ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 8 ∗
        ptsToUninit (p + 64#64) 24 ∗ ptsToUninit (p + 88#64) 32) := by
  rw [ptsToUninit_add (addr := p + 24#64) (m := 32) (n := 64) (by decide),
    show (p + 24#64) + 32#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl,
    ptsToUninit_add (addr := p + 56#64) (m := 8) (n := 56) (by decide),
    show (p + 56#64) + 8#64 = p + 64#64 by rw [BitVec.add_assoc]; rfl,
    ptsToUninit_add (addr := p + 64#64) (m := 24) (n := 32) (by decide),
    show (p + 64#64) + 24#64 = p + 88#64 by rw [BitVec.add_assoc]; rfl]

theorem split96_alloca0_head8 (p : BitVec 64) :
    ptsToUninit (p + 24#64) 96 =
      (ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 88) := by
  rw [ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 88) (by decide),
    show (p + 24#64) + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl]

theorem split120_entry (p : BitVec 64) :
    ptsToUninit p 120 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 88) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 104) (by decide),
    ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 96) (by decide),
    show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    split96_alloca0_head8 p]

theorem split120_entry_entails (p : BitVec 64) :
    ptsToUninit p 120 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 88 := by
  rw [split120_entry p]; exact Entails.rfl

@[expose] def hbDropHdrQSpec (pool : Nat → Nat → Nat → Bool → SepProp) (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (off : Nat) (h : RawMapHdr) (entries : List Pure.BucketEntry)
    (netBudget liveUsed : Nat) (sc : Bool) (freeStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off ∧ liveTableCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
    ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (rawMapHdrQ0 h)) ∗
    ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (rawMapHdrQ1 h)) ∗
    TableBackingOwn block h entries ∗
    pool netBudget liveUsed (liveTableCount entries) sc
  post := fun _ _ =>
    ptsToUninit (base + BitVec.ofNat 64 off) 32 ∗
    pool netBudget (liveUsed - liveTableCost entries) 0 sc

theorem drop_ok_hdrQ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {base : BitVec 64} (off : Nat) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap) (netBudget liveUsed : Nat) (sc : Bool)
    (hne : base + BitVec.ofNat 64 off ≠ 0#64)
    (hal : (base + BitVec.ofNat 64 off).toNat % 8 = 0)
    (hbnd : (base + BitVec.ofNat 64 off).toNat + 32 ≤ 2 ^ 64)
    (hst : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href : Pure.RefinesAssocMap entries mapM) :
    AbiCallOk onExit (pl.symAddr "hashbrown_drop") ctx
      (hbDropHdrQSpec ta.Pool m.Block base off h entries netBudget liveUsed sc m.freeStackNeed) := by
  have hbase := ops.drop_ok (base + BitVec.ofNat 64 off) entries mapM netBudget liveUsed sc
  rw [AbiCallOk.def_iff] at hbase ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hbase rb cap hsp hcap)
  dsimp only [hbDropHdrQSpec, hbDropSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine Entails.trans (by sep_perm)
    (sepConj_mono_left (ta.Pool netBudget liveUsed (liveTableCount entries) sc)
      (pack_u64MapOwn_hdrQ_off (block := m.Block) h hne hal hbnd hst href))

theorem zext64_or0_trunc32 (x : BitVec 64) :
    BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 x) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 x) := by
  simp only [BitVec.zero_or]

@[expose] def cliCmdTag : Option Pure.PureCliCmd → BitVec 64
  | none => 0xffffffffffffffff#64
  | some (.insert _ _) => 0#64
  | some (.get _) => 1#64
  | some (.remove _) => 2#64
  | some (.contains _) => 3#64
  | some (.withCapacity _) => 4#64
  | some .len => 5#64
  | some .isEmpty => 6#64
  | some .clear => 7#64

@[expose] def cliCmdTail (p : BitVec 64) : Option Pure.PureCliCmd → SepProp
  | none => ptsToUninit (p + 8#64) 16
  | some (.insert k v) => ptsToU64 (p + 8#64) .full k ∗ ptsToU64 (p + 16#64) .full v
  | some (.get k) => ptsToU64 (p + 8#64) .full k ∗ ptsToUninit (p + 16#64) 8
  | some (.remove k) => ptsToU64 (p + 8#64) .full k ∗ ptsToUninit (p + 16#64) 8
  | some (.contains k) => ptsToU64 (p + 8#64) .full k ∗ ptsToUninit (p + 16#64) 8
  | some (.withCapacity cap) => ptsToU64 (p + 8#64) .full cap ∗ ptsToUninit (p + 16#64) 8
  | some .len => ptsToUninit (p + 8#64) 16
  | some .isEmpty => ptsToUninit (p + 8#64) 16
  | some .clear => ptsToUninit (p + 8#64) 16

theorem cliCmdSlotOwn_split (p : BitVec 64) (c : Option Pure.PureCliCmd) :
    CliCmdSlotOwn p c = (ptsToU64 p .full (cliCmdTag c) ∗ cliCmdTail p c) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

theorem uninit24_of_8_16 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) :=
  ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)

theorem uninit24_of_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide),
    ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide),
    show (p + 8#64) + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]

theorem cliCmd_of_remove {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = true)
    (h2 : BitVec.slt 0#64 (cliCmdTag c) = true)
    (h3 : cliCmdTag c ≠ 1#64) : ∃ k, c = some (.remove k) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle, BitVec.slt]

theorem cliCmd_of_get {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = true)
    (h2 : BitVec.slt 0#64 (cliCmdTag c) = true)
    (h3 : (cliCmdTag c != 1#64) = false) : ∃ k, c = some (.get k) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle, BitVec.slt]

theorem cliCmd_of_insert {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = true)
    (h2 : BitVec.slt 0#64 (cliCmdTag c) = false)
    (h3 : cliCmdTag c + 1#64 ≠ 0#64) : ∃ k v, c = some (.insert k v) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle, BitVec.slt]

theorem cliCmd_of_none {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = true)
    (h2 : BitVec.slt 0#64 (cliCmdTag c) = false)
    (h3 : (cliCmdTag c + 1#64 != 0#64) = false) : c = none := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle, BitVec.slt]

theorem cliCmd_of_withCap {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = false)
    (h2 : BitVec.sle (cliCmdTag c) 4#64 = true)
    (h3 : cliCmdTag c ≠ 3#64) : ∃ cap, c = some (.withCapacity cap) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle]

theorem cliCmd_of_contains {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = false)
    (h2 : BitVec.sle (cliCmdTag c) 4#64 = true)
    (h3 : (cliCmdTag c != 3#64) = false) : ∃ k, c = some (.contains k) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle]

theorem cliCmd_of_len {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = false)
    (h2 : BitVec.sle (cliCmdTag c) 4#64 = false)
    (h3 : cliCmdTag c = 5#64) : c = some .len := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle]

theorem cliCmd_of_clear {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = false)
    (h2 : BitVec.sle (cliCmdTag c) 4#64 = false)
    (h3 : (cliCmdTag c == 5#64) = false)
    (h4 : cliCmdTag c ≠ 6#64) : c = some .clear := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle]

theorem cliCmd_of_isEmpty {c}
    (h1 : BitVec.sle (cliCmdTag c) 2#64 = false)
    (h2 : BitVec.sle (cliCmdTag c) 4#64 = false)
    (h3 : (cliCmdTag c == 5#64) = false)
    (h4 : (cliCmdTag c != 6#64) = false) : c = some .isEmpty := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp_all [cliCmdTag, BitVec.sle]

end CaseStudies.Hashbrown.Proofs.V4

end
