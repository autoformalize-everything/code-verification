/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.IPM.Core

/-!
# ProofLib V4 Multi-SP Prologue, Frame Carving, & Spill Demotion (`ProofLib.Core.V4.L1.Prologue`)

- **Layer / Role**: ISA-agnostic L0 → L1 stack-frame & prologue verification (`prooflib-core`,
  `Role::Proof`, zero target-ISA imports).
- **Design**:
  1. **Multi-SP-adjust prologues (`PrologueShape`)**: validates split frame-allocation sequences
     (e.g., multiple pre-indexed pushes followed by a bulk `sub sp`) and proves `applySpAdjusts`
     equals `sp0 + intToBv64 p.netDelta` (`applySpAdjusts_eq_netDelta`).
  2. **Contiguous stack-frame carving & reclamation**: splits `ptsToUninit` across arbitrary
     multi-step chunk lists and `AllocaSlot` lists (`ptsToUninit_eq_chunksUninit`,
     `carve_allocas_from_frame`, `reclaim_allocas_to_frame`) over any `IpmLogic Prop_`.
  3. **Spill demotion to `CorePureOp.allocaAddr`**: proves `[sp + imm]` accesses (whether during
     mid-prologue pushes or with settled SP) equal `ab slot + intToBv64 slotOff`
     (`spill_addr_demote`, `evalCorePureOp_allocaAddr_eq_sp_disp`).
  4. **Link-register vs. implicit-stack return slots**: `retSlotRes` handles both
     `callerReturnSlot = false` (`emp`) and `callerReturnSlot = true` (`ptsTo entrySp`).
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L1

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Multi-SP-Adjust Prologue Algebra -/

/-- Apply an ordered list of signed stack-pointer adjustment steps starting from `sp0`. -/
@[expose] def applySpAdjusts (sp0 : BitVec 64) (steps : List SpAdjustStep) : BitVec 64 :=
  steps.foldl (fun sp s => sp + intToBv64 s.delta) sp0

/-- Advance a `FrameState` through an ordered list of signed stack-pointer adjustment steps. -/
@[expose] def applySpAdjustsFrame {Loc : Type} (fs : FrameState Loc)
    (steps : List SpAdjustStep) : FrameState Loc :=
  steps.foldl (fun cur s => cur.adjustSp s.delta) fs

private theorem applySpAdjusts_aux (sp0 : BitVec 64) (acc : Int) (steps : List SpAdjustStep) :
    steps.foldl (fun sp s => sp + intToBv64 s.delta) (sp0 + intToBv64 acc) =
      sp0 + intToBv64 (steps.foldl (fun a s => a + s.delta) acc) := by
  induction steps generalizing acc with
  | nil => rfl
  | cons st rest ih =>
      simp only [List.foldl_cons]
      have hStep : sp0 + intToBv64 acc + intToBv64 st.delta =
          sp0 + intToBv64 (acc + st.delta) := by
        simp [intToBv64, BitVec.ofInt_add, BitVec.add_assoc]
      rw [hStep]
      exact ih (acc + st.delta)

/-- Folding all SP adjustments in `p.spAdjusts` equals a single adjustment by `p.netDelta`. -/
theorem applySpAdjusts_eq_netDelta (sp0 : BitVec 64) (p : PrologueShape) :
    applySpAdjusts sp0 p.spAdjusts = sp0 + intToBv64 p.netDelta := by
  unfold applySpAdjusts PrologueShape.netDelta
  have h := applySpAdjusts_aux sp0 0 p.spAdjusts
  have h0 : sp0 + intToBv64 0 = sp0 := by simp [intToBv64]
  rwa [h0] at h

private theorem applySpAdjustsFrame_offset {Loc : Type} (fs : FrameState Loc)
    (steps : List SpAdjustStep) :
    (applySpAdjustsFrame fs steps).spOffset =
      steps.foldl (fun a s => a + s.delta) fs.spOffset := by
  unfold applySpAdjustsFrame
  induction steps generalizing fs with
  | nil => rfl
  | cons st rest ih =>
      simp only [List.foldl_cons]
      exact ih (fs.adjustSp st.delta)

/-- Running `applySpAdjustsFrame` from `spOffset = 0` settles at `spOffset = p.netDelta`. -/
theorem applySpAdjustsFrame_netDelta {Loc : Type} (fs : FrameState Loc) (p : PrologueShape)
    (h0 : fs.spOffset = 0) :
    (applySpAdjustsFrame fs p.spAdjusts).spOffset = p.netDelta := by
  rw [applySpAdjustsFrame_offset, h0]
  rfl

/-- Check that instruction offsets in `steps` are strictly increasing. -/
@[expose] def spAdjustsIncreasing : List SpAdjustStep → Bool
  | [] => true
  | [_] => true
  | s1 :: s2 :: rest => decide (s1.insnOffset < s2.insnOffset) && spAdjustsIncreasing (s2 :: rest)

/-- Check that every step in `p` allocates downward (`delta ≤ 0`), instruction offsets strictly
    increase, and `p.netDelta = -(p.totalFrameBytes : Int)`. -/
@[expose] def prologueShapeWf (p : PrologueShape) : Bool :=
  decide (p.netDelta = -(p.totalFrameBytes : Int)) &&
    p.spAdjusts.all (fun s => decide (s.delta ≤ 0)) &&
    spAdjustsIncreasing p.spAdjusts

/-- When `prologueShapeWf p = true`, applying all prologue adjustments yields
    `sp0 - BitVec.ofNat 64 p.totalFrameBytes`. -/
theorem applySpAdjusts_of_wf (sp0 : BitVec 64) (p : PrologueShape)
    (hwf : prologueShapeWf p = true) :
    applySpAdjusts sp0 p.spAdjusts = sp0 - BitVec.ofNat 64 p.totalFrameBytes := by
  have hNet : p.netDelta = -(p.totalFrameBytes : Int) := by
    unfold prologueShapeWf at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1
  rw [applySpAdjusts_eq_netDelta, hNet]
  simp only [intToBv64, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  exact BitVec.sub_eq_add_neg sp0 (BitVec.ofNat 64 p.totalFrameBytes) |>.symm

/-- Reversing the prologue adjustments in the epilogue restores `sp0`. -/
theorem epilogue_restores_sp (sp0 : BitVec 64) (p : PrologueShape)
    (hwf : prologueShapeWf p = true) :
    applySpAdjusts sp0 p.spAdjusts + BitVec.ofNat 64 p.totalFrameBytes = sp0 := by
  rw [applySpAdjusts_of_wf sp0 p hwf]
  exact BitVec.sub_add_cancel sp0 (BitVec.ofNat 64 p.totalFrameBytes)

/-! ## 2. Contiguous Multi-Chunk & Alloca Stack-Frame Carving -/

/-- Sum of byte sizes in a list of stack chunks. -/
@[expose] def sumNats : List Nat → Nat
  | [] => 0
  | n :: rest => n + sumNats rest

/-- Iterated `ptsToUninit` over contiguous byte chunks starting at `base`. -/
@[expose] def chunksUninit {Prop_ : Type} (L : IpmLogic Prop_)
    (base : BitVec 64) : List Nat → Prop_
  | [] => L.emp
  | n :: rest =>
      L.sepConj (L.ptsToUninit base n)
        (chunksUninit L (base + BitVec.ofNat 64 n) rest)

/-- Split one contiguous `ptsToUninit base (sumNats chunks)` into per-chunk `chunksUninit`
    (equality in any `IpmLogic Prop_`, usable both for prologue carving and epilogue merging). -/
theorem ptsToUninit_eq_chunksUninit {Prop_ : Type} (L : IpmLogic Prop_)
    (base : BitVec 64) (chunks : List Nat) (hBound : sumNats chunks ≤ 2 ^ 64) :
    L.ptsToUninit base (sumNats chunks) = chunksUninit L base chunks := by
  induction chunks generalizing base with
  | nil =>
      exact L.ptsToUninit_zero base
  | cons n rest ih =>
      simp only [sumNats] at hBound ⊢
      rw [L.ptsToUninit_add hBound]
      have hRest : sumNats rest ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ n) hBound
      rw [ih (base + BitVec.ofNat 64 n) hRest]
      rfl

/-- Iterated `ptsToUninit` over a function's `AllocaSlot` descriptors using concrete base map `ab`. -/
@[expose] def allocasUninit {Prop_ : Type} (L : IpmLogic Prop_)
    (ab : AllocaId → BitVec 64) (allocas : List AllocaSlot) (idx : Nat := 0) : Prop_ :=
  match allocas with
  | [] => L.emp
  | slot :: rest =>
      L.sepConj (L.ptsToUninit (ab idx) slot.size)
        (allocasUninit L ab rest (idx + 1))

/-- Total bytes required by packed `allocas`. -/
@[expose] def allocasBytes (allocas : List AllocaSlot) : Nat :=
  sumNats (allocas.map AllocaSlot.size)

/-- Packed layout predicate: `ab (idx + k)` sits contiguously from `base` matching `allocas`. -/
@[expose] def PackedAllocaLayout (base : BitVec 64) (ab : AllocaId → BitVec 64)
    (allocas : List AllocaSlot) (idx : Nat := 0) : Prop :=
  match allocas with
  | [] => True
  | slot :: rest =>
      ab idx = base ∧
        PackedAllocaLayout (base + BitVec.ofNat 64 slot.size) ab rest (idx + 1)

/-- Canonical packed base-address assignment for `allocas` starting at `base`. -/
@[expose] def packedAllocaBase (base : BitVec 64) (allocas : List AllocaSlot)
    (slot : AllocaId) : BitVec 64 :=
  base + BitVec.ofNat 64 (sumNats ((allocas.take slot).map AllocaSlot.size))

private theorem packedAllocaBase_layout_aux (base : BitVec 64) (prefixBytes : Nat)
    (allocas : List AllocaSlot) (idx : Nat)
    (hab : ∀ k, k < allocas.length →
      base + BitVec.ofNat 64 (prefixBytes + sumNats ((allocas.take k).map AllocaSlot.size)) =
        base + BitVec.ofNat 64 prefixBytes +
          BitVec.ofNat 64 (sumNats ((allocas.take k).map AllocaSlot.size))) :
    PackedAllocaLayout (base + BitVec.ofNat 64 prefixBytes)
      (fun i =>
        if i < idx then base
        else base + BitVec.ofNat 64
          (prefixBytes + sumNats ((allocas.take (i - idx)).map AllocaSlot.size)))
      allocas idx := by
  induction allocas generalizing prefixBytes idx with
  | nil => trivial
  | cons slot rest ih =>
      constructor
      · simp [Nat.lt_irrefl, sumNats]
      · have hStep := ih (prefixBytes + slot.size) (idx + 1) (fun k _ => by
          rw [BitVec.ofNat_add, BitVec.add_assoc])
        have hEqAddr :
            base + BitVec.ofNat 64 prefixBytes + BitVec.ofNat 64 slot.size =
              base + BitVec.ofNat 64 (prefixBytes + slot.size) := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        rw [hEqAddr]
        -- Align the base function on indices `≥ idx + 1`.
        have hPackConseq : ∀ (b : BitVec 64) (f1 f2 : AllocaId → BitVec 64)
            (slots : List AllocaSlot) (j : Nat),
            (∀ i, j ≤ i → f1 i = f2 i) →
            PackedAllocaLayout b f1 slots j →
            PackedAllocaLayout b f2 slots j := by
          intro b f1 f2 slots j hfn hp
          induction slots generalizing b j with
          | nil => trivial
          | cons s rs ihrs =>
              exact ⟨(hfn j (Nat.le_refl j)).symm.trans hp.1,
                ihrs (b + BitVec.ofNat 64 s.size) (j + 1)
                  (fun i hi => hfn i (Nat.le_of_succ_le hi)) hp.2⟩
        refine hPackConseq _ _ _ rest (idx + 1) (fun i hi => ?_) hStep
        have hnot1 : ¬ i < idx + 1 := Nat.not_lt.mpr hi
        have hnot2 : ¬ i < idx := Nat.not_lt.mpr (Nat.le_of_succ_le hi)
        simp only [hnot1, hnot2, ↓reduceIte]
        have hTake : ((slot :: rest).take (i - idx)) = slot :: rest.take (i - (idx + 1)) := by
          have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
          rw [hsub]
          rfl
        rw [hTake]
        simp only [List.map_cons, sumNats, Nat.add_assoc]

/-- `packedAllocaBase base allocas` satisfies `PackedAllocaLayout base _ allocas 0`. -/
theorem packedAllocaBase_layout (base : BitVec 64) (allocas : List AllocaSlot) :
    PackedAllocaLayout base (packedAllocaBase base allocas) allocas 0 := by
  have h := packedAllocaBase_layout_aux base 0 allocas 0 (fun _ _ => by simp)
  change PackedAllocaLayout base
    (fun i => base + BitVec.ofNat 64 (sumNats ((allocas.take i).map AllocaSlot.size))) allocas 0
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add,
    Nat.sub_zero, Nat.not_lt_zero, ↓reduceIte] using h

/-- Carve contiguous `allocasUninit` slots out of a single `ptsToUninit base (allocasBytes allocas)`. -/
theorem ptsToUninit_eq_allocasUninit {Prop_ : Type} (L : IpmLogic Prop_)
    (base : BitVec 64) (ab : AllocaId → BitVec 64) (allocas : List AllocaSlot) (idx : Nat)
    (hLayout : PackedAllocaLayout base ab allocas idx)
    (hBound : allocasBytes allocas ≤ 2 ^ 64) :
    L.ptsToUninit base (allocasBytes allocas) = allocasUninit L ab allocas idx := by
  induction allocas generalizing base idx with
  | nil =>
      exact L.ptsToUninit_zero base
  | cons slot rest ih =>
      rcases hLayout with ⟨hBase, hRestLayout⟩
      have hStepBytes : allocasBytes (slot :: rest) = slot.size + allocasBytes rest := rfl
      rw [hStepBytes] at hBound ⊢
      rw [L.ptsToUninit_add hBound]
      have hRestBound : allocasBytes rest ≤ 2 ^ 64 :=
        Nat.le_trans (Nat.le_add_left _ slot.size) hBound
      rw [← hBase]
      rw [ih (ab idx + BitVec.ofNat 64 slot.size) (idx + 1) (hBase ▸ hRestLayout) hRestBound]
      rfl

/-- Prologue frame-carving rule: split total uninitialized frame headroom
    `ptsToUninit frameBase totalFrameBytes` into `allocasUninit` plus `slack` bytes
    (used for callee-saved spill slots / alignment padding). -/
theorem carve_allocas_from_frame {Prop_ : Type} (L : IpmLogic Prop_)
    (frameBase : BitVec 64) (ab : AllocaId → BitVec 64)
    (allocas : List AllocaSlot) (totalFrameBytes slack : Nat)
    (hTotal : totalFrameBytes = allocasBytes allocas + slack)
    (hBound : totalFrameBytes ≤ 2 ^ 64)
    (hLayout : PackedAllocaLayout frameBase ab allocas 0) :
    L.ptsToUninit frameBase totalFrameBytes =
      L.sepConj (allocasUninit L ab allocas 0)
        (L.ptsToUninit (frameBase + BitVec.ofNat 64 (allocasBytes allocas)) slack) := by
  rw [hTotal] at hBound ⊢
  rw [L.ptsToUninit_add hBound]
  have hAB : allocasBytes allocas ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_right _ slack) hBound
  rw [ptsToUninit_eq_allocasUninit L frameBase ab allocas 0 hLayout hAB]

/-- Epilogue reclamation rule: merge `allocasUninit` and `slack` back into full uninitialized
    frame headroom `ptsToUninit frameBase totalFrameBytes`. -/
theorem reclaim_allocas_to_frame {Prop_ : Type} (L : IpmLogic Prop_)
    (frameBase : BitVec 64) (ab : AllocaId → BitVec 64)
    (allocas : List AllocaSlot) (totalFrameBytes slack : Nat)
    (hTotal : totalFrameBytes = allocasBytes allocas + slack)
    (hBound : totalFrameBytes ≤ 2 ^ 64)
    (hLayout : PackedAllocaLayout frameBase ab allocas 0) :
    L.Entails
      (L.sepConj (allocasUninit L ab allocas 0)
        (L.ptsToUninit (frameBase + BitVec.ofNat 64 (allocasBytes allocas)) slack))
      (L.ptsToUninit frameBase totalFrameBytes) := by
  rw [← carve_allocas_from_frame L frameBase ab allocas totalFrameBytes slack hTotal hBound hLayout]
  exact L.entails_refl _

/-- Demote an initialized spill slot `ptsTo addr .full bs` back to `ptsToUninit addr bs.length`
    via basic update before epilogue frame reclamation. -/
theorem spill_slot_reclaim_bupd {Prop_ : Type} (L : IpmLogic Prop_)
    (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hlen : bs.length = n) :
    L.Entails (L.ptsTo addr .full bs) (L.bupd (L.ptsToUninit addr n)) := by
  subst hlen
  exact L.ptsTo_uninit_of_full addr bs

/-! ## 3. Spill Demotion Rules (`[sp + imm]` → `CorePureOp.allocaAddr slot off`) -/

/-- Symbolic descriptor tying an `AllocaId` to its signed offset from `entrySp`. -/
structure SpillSlotDesc where
  slot : AllocaId
  offsetFromEntrySp : Int
  size : Nat
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for SpillSlotDesc
end

/-- Check whether a stack access `[sp + imm]` at current frame offset `curSpOffset` lands at
    offset `slotOff` inside `desc` (with `w.bytes` remaining within `desc.size`). -/
@[expose] def checkSpillDemote (desc : SpillSlotDesc) (curSpOffset imm slotOff : Int)
    (w : MemW) : Bool :=
  decide (curSpOffset + imm = desc.offsetFromEntrySp + slotOff) &&
    decide (0 ≤ slotOff) &&
    decide (slotOff + (w.bytes : Int) ≤ (desc.size : Int))

/-- Address-demotion identity: whenever `curSpOffset + imm = slotFromEntry + slotOff`,
    an architectural `[sp + imm]` address equals `ab slot + intToBv64 slotOff` — valid both
    mid-prologue (arbitrary `fs.spOffset`) and after SP settles (`fs.spOffset = p.netDelta`). -/
theorem spill_addr_demote {Loc : Type} (fs : FrameState Loc)
    (slot : AllocaId) (slotFromEntry imm slotOff : Int)
    (hAb : fs.ab slot = fs.entrySp + intToBv64 slotFromEntry)
    (hOff : fs.spOffset + imm = slotFromEntry + slotOff) :
    fs.currentSp + intToBv64 imm = fs.ab slot + intToBv64 slotOff := by
  rw [FrameState.currentSp, hAb]
  simp only [intToBv64, BitVec.add_assoc, ← BitVec.ofInt_add]
  rw [hOff]

/-- `evalCorePureOp` on `CorePureOp.allocaAddr slot slotOff` computes the exact machine address
    `M.readSp s + intToBv64 imm` when `checkSpillDemote` succeeds. -/
theorem evalCorePureOp_allocaAddr_eq_sp_disp {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc) (s : M.State)
    (desc : SpillSlotDesc) (imm slotOff : Int) (w : MemW)
    (hSp : M.readSp s = fs.currentSp)
    (hAb : fs.ab desc.slot = fs.entrySp + intToBv64 desc.offsetFromEntrySp)
    (hChk : checkSpillDemote desc fs.spOffset imm slotOff w = true) :
    evalCorePureOp (A.symAddr envCtx) fs.ab (A.tlsBase cfg)
        (.allocaAddr desc.slot slotOff) [] =
      .int .w64 (M.readSp s + intToBv64 imm) := by
  have hOff : fs.spOffset + imm = desc.offsetFromEntrySp + slotOff := by
    unfold checkSpillDemote at hChk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
    exact hChk.1.1
  rw [hSp, spill_addr_demote fs desc.slot desc.offsetFromEntrySp imm slotOff hAb hOff]
  simp [evalCorePureOp, intToBv64]

/-! ## 4. Link-Register vs. Implicit-Stack Return-Slot Resource (`CallConv.callerReturnSlot`) -/

/-- Return-address slot ownership parameterized by `CallConv.callerReturnSlot`:
    - `false` (RISC link register): `emp`
    - `true` (CISC implicit stack slot `[entrySp]`): `ptsTo entrySp dq (encodeLE .w64 retAddr)`. -/
@[expose] def retSlotRes {Prop_ : Type} (L : IpmLogic Prop_) {Loc : Type}
    (cc : CallConv Loc) (entrySp retAddr : BitVec 64) (dq : AtomSep.Dfrac := .full) : Prop_ :=
  if cc.callerReturnSlot then
    L.ptsTo entrySp dq (Val.encodeLE .w64 (.int .w64 retAddr))
  else
    L.emp

theorem retSlotRes_linkReg {Prop_ : Type} (L : IpmLogic Prop_) {Loc : Type}
    (cc : CallConv Loc) (entrySp retAddr : BitVec 64) (dq : AtomSep.Dfrac)
    (h : cc.callerReturnSlot = false) :
    retSlotRes L cc entrySp retAddr dq = L.emp := by
  simp [retSlotRes, h]

theorem retSlotRes_implicitStack {Prop_ : Type} (L : IpmLogic Prop_) {Loc : Type}
    (cc : CallConv Loc) (entrySp retAddr : BitVec 64) (dq : AtomSep.Dfrac)
    (h : cc.callerReturnSlot = true) :
    retSlotRes L cc entrySp retAddr dq =
      L.ptsTo entrySp dq (Val.encodeLE .w64 (.int .w64 retAddr)) := by
  simp [retSlotRes, h]

end ProofLib.V4.L1
