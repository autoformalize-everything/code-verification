/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.Core.V4.L1.Sim

/-!
# ProofLib V4 Cert 1 Sharded Block-Simulation Composition (`ProofLib.Core.V4.L1.Cert1`)

- **Layer / Role**: ISA-agnostic Cert 1 sharding & whole-function soundness (`prooflib-core`,
  `Role::Proof`, zero target-ISA imports).
- **Design**:
  1. **Balanced sharded list relation (`ListForall2`, `ListForall2.append`,
     `ListForall2.append_zipIdx`)**: matches the balanced binary-tree proof composer emitted by
     `tools/vdec` so multi-hundred-block functions shard across parallel modules at `< 1.2 GiB` RSS
     with `O(log k)` tree depth.
  2. **Decidable Cert 1 block checker contract (`L1BlockChecker`)**: plain structure packaging an
     ISA's decidable `checkBlock` / `checkEntry` and its per-block `BlockSimOk` soundness theorem.
  3. **Single-file & sharded Cert 1 composition (`checkL0L1Slice`, `checkL0L1`, `L0L1BlocksOk`,
     `l0L1Slice_ok`, `l0ToL1_sound_of_blocks_fuel`, `l0ToL1_sound_of_blocks_acyclic`,
     `l0ToL1_sound_of_check_fuel`, `l0ToL1_sound_of_check_acyclic`)**: turns either a single
     `decide +kernel` certificate or balanced sharded `checkL0L1Slice` proofs directly into
     whole-function `L0 → L1` simulation across both `LeakModel.erased` and `LeakModel.traced`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L1

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Balanced Sharded `ListForall2` & `append_zipIdx` -/

/-- Two-list pointwise relation used to compose sharded Cert 1 block-simulation certificates
    in a balanced binary tree without `O(N)` linear unfolding. -/
inductive ListForall2 {α β : Type _} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListForall2 R [] []
  | cons {a : α} {b : β} {xs : List α} {ys : List β} :
      R a b → ListForall2 R xs ys → ListForall2 R (a :: xs) (b :: ys)

namespace ListForall2

theorem length_eq {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListForall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem append {α β : Type _} {R : α → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (h1 : ListForall2 R xs1 ys1) (h2 : ListForall2 R xs2 ys2) :
    ListForall2 R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

/-- Balanced binary-tree shard combiner matching `tools/vdec`'s `fold_forall2_zipidx_shards`:
    combines `xs1.zipIdx k` and `xs2.zipIdx k2` (with `k + xs1.length = k2`) into
    `(xs1 ++ xs2).zipIdx k`. -/
theorem append_zipIdx {α β : Type _} {R : α × Nat → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β} {k : Nat} (k2 : Nat)
    (h1 : ListForall2 R (xs1.zipIdx k) ys1)
    (h2 : ListForall2 R (xs2.zipIdx k2) ys2)
    (hk : k + xs1.length = k2 := by rfl) :
    ListForall2 R ((xs1 ++ xs2).zipIdx k) (ys1 ++ ys2) := by
  rw [List.zipIdx_append, hk]
  exact append h1 h2

/-- Extract `R (a, i + k) b` at index `i` from `ListForall2 R (xs.zipIdx k) ys`. -/
theorem getElem?_zipIdx {α β : Type _} {R : α × Nat → β → Prop}
    {xs : List α} {ys : List β} {k : Nat}
    (h : ListForall2 R (xs.zipIdx k) ys) :
    ∀ {i : Nat} {a : α} {b : β},
      xs[i]? = some a → ys[i]? = some b → R (a, i + k) b := by
  induction xs generalizing ys k with
  | nil =>
      intro i a b ha _
      cases ha
  | cons x rest ih =>
      cases ys with
      | nil =>
          cases h
      | cons y yrest =>
          cases h with
          | cons hr hrest =>
              intro i a b ha hb
              cases i with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
                  subst ha; subst hb
                  simpa using hr
              | succ j =>
                  simp only [List.getElem?_cons_succ] at ha hb
                  have hsub := ih hrest ha hb
                  have hIdx : j + (k + 1) = j + 1 + k := by omega
                  rwa [hIdx] at hsub

/-- Length equality directly from `ListForall2 R (xs.zipIdx k) ys`. -/
theorem length_eq_zipIdx {α β : Type _} {R : α × Nat → β → Prop}
    {xs : List α} {ys : List β} {k : Nat}
    (h : ListForall2 R (xs.zipIdx k) ys) :
    xs.length = ys.length := by
  have hlen := h.length_eq
  rwa [List.length_zipIdx] at hlen

/-- Build `ListForall2 R (xs.zipIdx k) ys` from a decidable boolean loop. -/
@[expose] def checkZipIdx {α β : Type _} (f : α → Nat → β → Bool)
    (k : Nat) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x k y && checkZipIdx f (k + 1) xs ys
  | _, _ => false

theorem of_checkZipIdx {α β : Type _} {f : α → Nat → β → Bool}
    {k : Nat} {xs : List α} {ys : List β}
    (h : checkZipIdx f k xs ys = true) :
    ListForall2 (fun p b => f p.1 p.2 b = true) (xs.zipIdx k) ys := by
  induction xs generalizing ys k with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons _ _ => simp [checkZipIdx] at h
  | cons x rest ih =>
      cases ys with
      | nil => simp [checkZipIdx] at h
      | cons y yrest =>
          simp only [checkZipIdx, Bool.and_eq_true] at h
          exact .cons h.1 (ih h.2)

end ListForall2

/-! ## 2. Cert 1 Decidable Block Checker & Sharded Composition -/

/-- Pure, proof-free computable Cert 1 checker data (`checkEntry`, `checkBlock`), decoupled from
    `Prop_` / `IpmLogic` / `ctx` so `checkL0L1` and `checkL0L1Slice` are closed terms runnable by
    `decide +kernel` inside sharded certificate modules with zero free variables. -/
structure L1CheckData (Insn : Type) where
  /-- Decidable entry-condition check. -/
  checkEntry : MachCFG Insn → V4Fn → Bool
  /-- Decidable per-block simulation check for block `blkId`. -/
  checkBlock : MachCFG Insn → V4Fn → BlockId → MachBlock Insn → V4Block → Bool

/-- Decidable check for a contiguous slice `[start, start + count)` of blocks in `(mcfg, fn)`,
    evaluated via `decide +kernel` inside each Cert 1 shard module. -/
@[expose] def checkL0L1Slice {Insn : Type} (D : L1CheckData Insn)
    (mcfg : MachCFG Insn) (fn : V4Fn) (start count : Nat) : Bool :=
  ListForall2.checkZipIdx (fun mb idx blk => D.checkBlock mcfg fn idx mb blk)
    start ((mcfg.blocks.drop start).take count) ((fn.blocks.drop start).take count)

/-- Single-file Cert 1 check verifying both entry conditions and all basic blocks. -/
@[expose] def checkL0L1 {Insn : Type} (D : L1CheckData Insn)
    (mcfg : MachCFG Insn) (fn : V4Fn) : Bool :=
  D.checkEntry mcfg fn &&
    ListForall2.checkZipIdx (fun mb idx blk => D.checkBlock mcfg fn idx mb blk)
      0 mcfg.blocks fn.blocks

/-- Sharded blockwise Cert 1 certificate predicate over `(mcfg.blocks.zipIdx 0)` and `fn.blocks`. -/
@[expose] def L0L1BlocksOk {Insn : Type} (D : L1CheckData Insn)
    (mcfg : MachCFG Insn) (fn : V4Fn) : Prop :=
  ListForall2 (fun p blk => D.checkBlock mcfg fn p.2 p.1 blk = true)
    (mcfg.blocks.zipIdx 0) fn.blocks

/-- Turn one shard's `checkL0L1Slice ... = true` proof into a slice `ListForall2` proof ready
    for balanced `ListForall2.append_zipIdx` composition. -/
theorem l0L1Slice_ok {Insn : Type} (D : L1CheckData Insn)
    (mcfg : MachCFG Insn) (fn : V4Fn) (start count : Nat)
    (h : checkL0L1Slice D mcfg fn start count = true) :
    ListForall2 (fun p blk => D.checkBlock mcfg fn p.2 p.1 blk = true)
      (((mcfg.blocks.drop start).take count).zipIdx start)
      ((fn.blocks.drop start).take count) :=
  ListForall2.of_checkZipIdx h

/-- Derive `L0L1BlocksOk` from a single-file `checkL0L1 = true` certificate. -/
theorem l0L1BlocksOk_of_check {Insn : Type} (D : L1CheckData Insn)
    (mcfg : MachCFG Insn) (fn : V4Fn)
    (h : checkL0L1 D mcfg fn = true) :
    L0L1BlocksOk D mcfg fn := by
  unfold checkL0L1 at h
  simp only [Bool.and_eq_true] at h
  exact ListForall2.of_checkZipIdx h.2

/-- Plain ISA-agnostic contract pairing computable `L1CheckData` with its `BlockSimOk` soundness
    theorems over `L0Machine`. -/
structure L1BlockChecker (Prop_ : Type) (A : V4Arch Prop_) (Insn : Type)
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_) where
  /-- Pure computable entry/block checker data. -/
  data : L1CheckData Insn
  /-- Calling convention table governing the function's ABI. -/
  ccTable : CallConvTable A.Loc
  /-- Static per-block entry location map for `(mcfg, fn)`. -/
  entryLocs : MachCFG Insn → V4Fn → BlockId → LocMap A.Loc
  /-- Static per-block entry stack-pointer offset for `(mcfg, fn)`. -/
  blkSpOff : MachCFG Insn → V4Fn → BlockId → Int
  /-- Static per-block callee-saved location state map (`inReg` vs. `spilled`). -/
  blkSaved : MachCFG Insn → V4Fn → BlockId → PreservedMap A.Loc
  /-- Static per-block return-address state (`inReg` vs. `spilled`). -/
  blkRetState : MachCFG Insn → V4Fn → BlockId → SavedLocState
  /-- Soundness of `data.checkEntry`. -/
  checkEntry_sound : ∀ mcfg fn,
    data.checkEntry mcfg fn = true →
    ∃ cc,
      ccTable.lookup fn.cc = some cc ∧
      mcfg.entry = fn.entry ∧
      entryLocs mcfg fn fn.entry = @LocMap.ofParams A.Loc M.locDecEq cc.argLocs ∧
      blkSpOff mcfg fn fn.entry = 0 ∧
      blkSaved mcfg fn fn.entry = @PreservedMap.allInReg A.Loc M.locDecEq M.spLoc cc ∧
      blkRetState mcfg fn fn.entry = .inReg ∧
      cc.argLocs.Nodup ∧
      mcfg.blocks.length = fn.blocks.length
  /-- Soundness of `data.checkBlock` against `BlockSimOk`. -/
  checkBlock_sound : ∀ mcfg fn cc blkId mb blk,
    ccTable.lookup fn.cc = some cc →
    data.checkBlock mcfg fn blkId mb blk = true →
    BlockSimOk M lm ctx cc mcfg (entryLocs mcfg fn) (blkSpOff mcfg fn)
      (blkSaved mcfg fn) (blkRetState mcfg fn) blkId mb blk

/-- Derive `AllBlocksSimOk` from `L0L1BlocksOk` for any `cc` registered at `fn.cc`. -/
theorem allBlocksSimOk_of_l0L1BlocksOk {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    {M : L0Machine Prop_ A Insn} {lm : LeakModel} {ctx : Prop_}
    (C : L1BlockChecker Prop_ A Insn M lm ctx)
    (mcfg : MachCFG Insn) (fn : V4Fn) (cc : CallConv A.Loc)
    (hcc : C.ccTable.lookup fn.cc = some cc)
    (hBlocks : L0L1BlocksOk C.data mcfg fn) :
    AllBlocksSimOk M lm ctx cc mcfg fn (C.entryLocs mcfg fn) (C.blkSpOff mcfg fn)
      (C.blkSaved mcfg fn) (C.blkRetState mcfg fn) := by
  refine ⟨hBlocks.length_eq_zipIdx, ?_⟩
  intro blkId mb blk hmb hblk
  have hChk : C.data.checkBlock mcfg fn (blkId + 0) mb blk = true :=
    ListForall2.getElem?_zipIdx hBlocks hmb hblk
  exact C.checkBlock_sound mcfg fn cc blkId mb blk hcc (by simpa using hChk)

/-- Cert 1 sharded whole-function soundness (fuel-indexed, arbitrary/cyclic CFGs):
    composes `L0L1BlocksOk` (built from balanced `ListForall2.append_zipIdx` shards) and
    `checkEntry` into whole-function `L0 → L1` simulation across `.erased` and `.traced`. -/
theorem l0ToL1_sound_of_blocks_fuel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    {M : L0Machine Prop_ A Insn} {lm : LeakModel} {ctx : Prop_}
    (C : L1BlockChecker Prop_ A Insn M lm ctx)
    (mcfg : MachCFG Insn) (fn : V4Fn)
    (hEntry : C.data.checkEntry mcfg fn = true)
    (hBlocks : L0L1BlocksOk C.data mcfg fn)
    (cc : CallConv A.Loc) (hcc : C.ccTable.lookup fn.cc = some cc)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb)
    (fuel : Nat) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFn A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr
        (L1FuelPost M lm cfg cc mcfg fs (C.entryLocs mcfg fn) (C.blkSpOff mcfg fn)
          (C.blkSaved mcfg fn) (C.blkRetState mcfg fn) post tailPost)) := by
  obtain ⟨cc', hcc', hEntEq, hEntLocs, hEntOff, hEntSaved, hEntRet, hNodup, _⟩ :=
    C.checkEntry_sound mcfg fn hEntry
  have hCcEq : cc' = cc := Option.some.inj (hcc'.symm.trans hcc)
  subst hCcEq
  have hAll := allBlocksSimOk_of_l0L1BlocksOk C mcfg fn cc' hcc' hBlocks
  exact l0ToL1_sound_fuel M lm ctx cc' mcfg fn (C.entryLocs mcfg fn) (C.blkSpOff mcfg fn)
    (C.blkSaved mcfg fn) (C.blkRetState mcfg fn)
    hEntEq hEntLocs hEntOff hEntSaved hEntRet hNodup hAll envCtx cfg fs post tailPost onExit
    entryArgs tr0 s0 entryMb hEntryMb fuel

/-- Cert 1 sharded whole-function soundness (total-correctness, forward-acyclic CFGs):
    composes `L0L1BlocksOk` and `checkEntry` into pure `L1ExitRel` `wpAtEff` simulation with
    zero fuel-exhausted disjunct. -/
theorem l0ToL1_sound_of_blocks_acyclic {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    {M : L0Machine Prop_ A Insn} {lm : LeakModel} {ctx : Prop_}
    (C : L1BlockChecker Prop_ A Insn M lm ctx)
    (mcfg : MachCFG Insn) (fn : V4Fn)
    (hAcyc : fnIsForwardAcyclic fn = true)
    (hEntry : C.data.checkEntry mcfg fn = true)
    (hBlocks : L0L1BlocksOk C.data mcfg fn)
    (cc : CallConv A.Loc) (hcc : C.ccTable.lookup fn.cc = some cc)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFn A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
  obtain ⟨cc', hcc', hEntEq, hEntLocs, hEntOff, hEntSaved, hEntRet, hNodup, _⟩ :=
    C.checkEntry_sound mcfg fn hEntry
  have hCcEq : cc' = cc := Option.some.inj (hcc'.symm.trans hcc)
  subst hCcEq
  have hAll := allBlocksSimOk_of_l0L1BlocksOk C mcfg fn cc' hcc' hBlocks
  exact l0ToL1_sound_acyclic M lm ctx cc' mcfg fn (C.entryLocs mcfg fn) (C.blkSpOff mcfg fn)
    (C.blkSaved mcfg fn) (C.blkRetState mcfg fn)
    hAcyc hEntEq hEntLocs hEntOff hEntSaved hEntRet hNodup hAll envCtx cfg fs post tailPost onExit
    entryArgs tr0 s0 entryMb hEntryMb

/-- Single-file Cert 1 soundness (fuel-indexed, arbitrary/cyclic CFGs) directly from
    `checkL0L1 C.data mcfg fn = true`. -/
theorem l0ToL1_sound_of_check_fuel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    {M : L0Machine Prop_ A Insn} {lm : LeakModel} {ctx : Prop_}
    (C : L1BlockChecker Prop_ A Insn M lm ctx)
    (mcfg : MachCFG Insn) (fn : V4Fn)
    (hChk : checkL0L1 C.data mcfg fn = true)
    (cc : CallConv A.Loc) (hcc : C.ccTable.lookup fn.cc = some cc)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb)
    (fuel : Nat) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFn A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr
        (L1FuelPost M lm cfg cc mcfg fs (C.entryLocs mcfg fn) (C.blkSpOff mcfg fn)
          (C.blkSaved mcfg fn) (C.blkRetState mcfg fn) post tailPost)) := by
  have hEntry : C.data.checkEntry mcfg fn = true := by
    unfold checkL0L1 at hChk
    exact (Bool.and_eq_true _ _ |>.mp hChk).1
  exact l0ToL1_sound_of_blocks_fuel C mcfg fn hEntry (l0L1BlocksOk_of_check C.data mcfg fn hChk)
    cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntryMb fuel

/-- Single-file Cert 1 soundness (total-correctness, forward-acyclic CFGs) directly from
    `checkL0L1 C.data mcfg fn = true`. -/
theorem l0ToL1_sound_of_check_acyclic {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    {M : L0Machine Prop_ A Insn} {lm : LeakModel} {ctx : Prop_}
    (C : L1BlockChecker Prop_ A Insn M lm ctx)
    (mcfg : MachCFG Insn) (fn : V4Fn)
    (hAcyc : fnIsForwardAcyclic fn = true)
    (hChk : checkL0L1 C.data mcfg fn = true)
    (cc : CallConv A.Loc) (hcc : C.ccTable.lookup fn.cc = some cc)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFn A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
  have hEntry : C.data.checkEntry mcfg fn = true := by
    unfold checkL0L1 at hChk
    exact (Bool.and_eq_true _ _ |>.mp hChk).1
  exact l0ToL1_sound_of_blocks_acyclic C mcfg fn hAcyc hEntry
    (l0L1BlocksOk_of_check C.data mcfg fn hChk)
    cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntryMb

/-- Cert 1 sharded whole-function soundness (total-correctness, arbitrary/cyclic CFGs):
    composes `L0L1BlocksOk` and `checkEntry` into pure `L1ExitRel` `wpAtEff` simulation from
    `wpFnTerm` with zero fuel-exhausted disjunct. -/
theorem l0ToL1_sound_of_blocks_term {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    {M : L0Machine Prop_ A Insn} {lm : LeakModel} {ctx : Prop_}
    (C : L1BlockChecker Prop_ A Insn M lm ctx)
    (mcfg : MachCFG Insn) (fn : V4Fn)
    (hEntry : C.data.checkEntry mcfg fn = true)
    (hBlocks : L0L1BlocksOk C.data mcfg fn)
    (cc : CallConv A.Loc) (hcc : C.ccTable.lookup fn.cc = some cc)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFnTerm A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
  obtain ⟨cc', hcc', hEntEq, hEntLocs, hEntOff, hEntSaved, hEntRet, hNodup, _⟩ :=
    C.checkEntry_sound mcfg fn hEntry
  have hCcEq : cc' = cc := Option.some.inj (hcc'.symm.trans hcc)
  subst hCcEq
  have hAll := allBlocksSimOk_of_l0L1BlocksOk C mcfg fn cc' hcc' hBlocks
  exact l0ToL1_sound_term M lm ctx cc' mcfg fn (C.entryLocs mcfg fn) (C.blkSpOff mcfg fn)
    (C.blkSaved mcfg fn) (C.blkRetState mcfg fn)
    hEntEq hEntLocs hEntOff hEntSaved hEntRet hNodup hAll envCtx cfg fs post tailPost onExit
    entryArgs tr0 s0 entryMb hEntryMb

/-- Single-file Cert 1 soundness (total-correctness, arbitrary/cyclic CFGs) directly from
    `checkL0L1 C.data mcfg fn = true` and `wpFnTerm`. -/
theorem l0ToL1_sound_of_check_term {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    {M : L0Machine Prop_ A Insn} {lm : LeakModel} {ctx : Prop_}
    (C : L1BlockChecker Prop_ A Insn M lm ctx)
    (mcfg : MachCFG Insn) (fn : V4Fn)
    (hChk : checkL0L1 C.data mcfg fn = true)
    (cc : CallConv A.Loc) (hcc : C.ccTable.lookup fn.cc = some cc)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFnTerm A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
  have hEntry : C.data.checkEntry mcfg fn = true := by
    unfold checkL0L1 at hChk
    exact (Bool.and_eq_true _ _ |>.mp hChk).1
  exact l0ToL1_sound_of_blocks_term C mcfg fn hEntry
    (l0L1BlocksOk_of_check C.data mcfg fn hChk)
    cc hcc envCtx cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntryMb

end ProofLib.V4.L1
