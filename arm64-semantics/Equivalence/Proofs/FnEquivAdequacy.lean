/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Basic
public import Equivalence.Proofs.NoSvcTrace
public import ProofLib.Logic.DslBridge

/-!
# `Equivalence.Proofs.FnEquivAdequacy`: AtomSep Adequacy Bridge for `Equivalence.FnEquiv`

- **Layer / Role**: `Equivalence` untrusted proofs (`Role::Proof`); kernel-checked, zero TCB cost.
- **Purpose**: Reduces `Equivalence.FnEquiv elfA elfB sym io stackA stackB` to two independent
  per-binary `FnSide` proofs sharing common pure functional models `G` (output buffers) and `R`
  (observed result registers), and discharges each `FnSide` directly from a `AtomSep.AbiCallOk`
  contract and `elab_static_carve` frozen code/rodata extraction via `Reaches.ground_adequacy`.
- **Key exports**:
  - `Equivalence.inBufs`, `Equivalence.inBufs_eq_of_agreeIn`
  - `Equivalence.sepAll`, `Equivalence.bufSep`, `Equivalence.writableSep`, `Equivalence.entrySep`
  - `Equivalence.FnSide`, `Equivalence.fnEquiv_of_sides`
  - `Equivalence.calleeSaved_of_atomSep`, `Equivalence.readBytes_of_ptsTo_full`,
    `Equivalence.readBytes_of_ptsTo_full_sole`, `Equivalence.readBytes_of_ptsTo_discarded`,
    `Equivalence.readBytes_of_ptsTo_discarded_sole`
  - `Equivalence.fnSide_of_abiCallOk`, `Equivalence.fnSide_of_abiCallOk_fast`
-/

set_option autoImplicit false

namespace Equivalence

open Arm64 Arm64.Process AtomSep AtomSep.DslBridge

/-! ## Input Snapshot, `FnSide`, and Two-Side Combination -/

public section

/-- Fold a list of `AtomSep` separation-logic assertions with `∗`. -/
@[expose] def sepAll : List AtomSep.SepProp → AtomSep.SepProp
  | [] => AtomSep.emp
  | P :: Ps => P ∗ sepAll Ps

/-- `AtomSep` separation-logic ownership of every argument buffer in `io.args` with its current bytes. -/
@[expose] def bufSep (io : FnIO) (s : State) : AtomSep.SepProp :=
  sepAll (io.args.map fun a =>
    AtomSep.ptsTo (s.readReg64 a.1) .full (s.mem.readBytes (s.readReg64 a.1) (a.2.size s)))

/-- `AtomSep` separation-logic ownership of every writable (`Perm.rw`) `PT_LOAD` segment of `img`
    with its initial ELF bytes. -/
@[expose] def writableSep (img : ElfImage) : AtomSep.SepProp :=
  sepAll ((img.segments.filter fun reg => reg.perm == Perm.rw).map fun reg =>
    AtomSep.ptsTo reg.start .full reg.bytes)

/-- Full `AtomSep` separation-logic footprint owned at `FnEntry`: stack `[sp - stk, sp)`,
    all argument buffers with their entry bytes, and all writable `PT_LOAD` segments. -/
@[expose] def entrySep (img : ElfImage) (io : FnIO) (stk : Nat) (s : State) : AtomSep.SepProp :=
  AtomSep.StackBelow s.sp stk ∗ bufSep io s ∗ writableSep img

/-- The contents of the input buffers of `io` in state `s`, in `io.args` order. -/
@[expose] def inBufs (io : FnIO) (s : State) : List (List (BitVec 8)) :=
  io.args.filterMap fun a =>
    if a.2.isIn then some (s.mem.readBytes (s.readReg64 a.1) (a.2.size s)) else none

/-- Agreeing entry states produce identical `inBufs` snapshots. -/
theorem inBufs_eq_of_agreeIn {io : FnIO} {sA sB : State} (h : AgreeIn io sA sB) :
    inBufs io sA = inBufs io sB := by
  unfold inBufs
  suffices hs : ∀ l : List (Reg × ArgKind), (∀ a ∈ l, a ∈ io.args) →
      l.filterMap (fun a =>
        if a.2.isIn then some (sA.mem.readBytes (sA.readReg64 a.1) (a.2.size sA)) else none) =
      l.filterMap (fun a =>
        if a.2.isIn then some (sB.mem.readBytes (sB.readReg64 a.1) (a.2.size sB)) else none)
    from hs io.args fun _ ha => ha
  intro l hl
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨r, k⟩ := a
    by_cases hk : k.isIn
    · simp only [List.filterMap_cons, hk, ite_true, h.1 r k (hl _ List.mem_cons_self) hk, ih']
    · simp only [List.filterMap_cons, hk, ih', Bool.false_eq_true, ite_false]

/-- The values of the `inScalar` GPR arguments of `io` in state `s`, in `io.args` order. -/
@[expose] def inScalars (io : FnIO) (s : State) : List (Σ w : Nat, BitVec w) :=
  io.args.filterMap fun
    | (r, .inScalar w) => some ⟨w, (s.readReg64 r).setWidth w⟩
    | _ => none

/-- The values of the SIMD/FP input registers `io.fArgs` in state `s`, in `io.fArgs` order. -/
@[expose] def inFRegs (io : FnIO) (s : State) : List (Σ w : Nat, BitVec w) :=
  io.fArgs.map fun (v, w) => ⟨w, (s.vregs.read v).setWidth w⟩

/-- Full observational input snapshot of `io` in entry state `s`:
    input/in-out buffer bytes (`bufs`), `inScalar` GPR values (`scalars`), and `fArgs` SIMD/FP
    register values (`fregs`). -/
structure FnInputs where
  bufs    : List (List (BitVec 8))
  scalars : List (Σ w : Nat, BitVec w)
  fregs   : List (Σ w : Nat, BitVec w)

/-- Capture the full observational input snapshot of `io` in state `s`. -/
@[expose] def fnInputs (io : FnIO) (s : State) : FnInputs where
  bufs    := inBufs io s
  scalars := inScalars io s
  fregs   := inFRegs io s

/-- Agreeing entry states produce identical `inScalars` snapshots. -/
theorem inScalars_eq_of_agreeIn {io : FnIO} {sA sB : State} (h : AgreeIn io sA sB) :
    inScalars io sA = inScalars io sB := by
  unfold inScalars
  suffices hs : ∀ l : List (Reg × ArgKind), (∀ a ∈ l, a ∈ io.args) →
      l.filterMap (fun | (r, .inScalar w) => some (⟨w, (sA.readReg64 r).setWidth w⟩ : Σ w : Nat, BitVec w) | _ => none) =
      l.filterMap (fun | (r, .inScalar w) => some (⟨w, (sB.readReg64 r).setWidth w⟩ : Σ w : Nat, BitVec w) | _ => none)
    from hs io.args fun _ ha => ha
  intro l hl
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨r, k⟩ := a
    cases k with
    | inScalar w =>
      simp only [List.filterMap_cons, h.2.1 r w (hl _ List.mem_cons_self), ih']
    | inBuf _ | outBuf _ | inOutBuf _ | inBufLen _ =>
      simp only [List.filterMap_cons, ih']

/-- Agreeing entry states produce identical `inFRegs` snapshots. -/
theorem inFRegs_eq_of_agreeIn {io : FnIO} {sA sB : State} (h : AgreeIn io sA sB) :
    inFRegs io sA = inFRegs io sB := by
  unfold inFRegs
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨v, w⟩ := p
  simp only [h.2.2 v w hp]

/-- Agreeing entry states produce identical `fnInputs` snapshots. -/
theorem fnInputs_eq_of_agreeIn {io : FnIO} {sA sB : State} (h : AgreeIn io sA sB) :
    fnInputs io sA = fnInputs io sB := by
  unfold fnInputs
  rw [inBufs_eq_of_agreeIn h, inScalars_eq_of_agreeIn h, inFRegs_eq_of_agreeIn h]

/-- The byte length of an output or in-out buffer does not depend on the state. -/
theorem ArgKind.size_of_isOut {k : ArgKind} (hk : k.isOut = true) (s t : State) :
    k.size s = k.size t := by
  cases k <;> simp_all [ArgKind.isOut, ArgKind.size]

/-- The byte length of a non-input argument does not depend on the state. -/
theorem ArgKind.size_of_not_isIn {k : ArgKind} (hk : k.isIn = false) (s t : State) :
    k.size s = k.size t := by
  cases k <;> simp_all [ArgKind.isIn, ArgKind.size]

/-- General per-ELF observational contract for `sym` on interface `io` with stack budget `stk`:
    `elfBytes` parses and defines `sym`, and from every `FnEntry` state `s` execution under
    `Program.pureMem` reaches its first return `s'` with output/in-out buffers equal to
    `G (fnInputs io s)`, read-only input buffers unchanged, observed GPR results equal to
    `R (fnInputs io s)`, observed SIMD/FP results equal to `FR (fnInputs io s)`, trace unchanged,
    and `Unchanged` outside the footprint. -/
@[expose] def FnSideFull (elfBytes : List (BitVec 8)) (sym : String) (io : FnIO) (stk : Nat)
    (G : FnInputs → Reg → Nat → List (BitVec 8))
    (R : FnInputs → Reg → (w : Nat) → BitVec w := fun _ _ w => 0#w)
    (FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w := fun _ _ w => 0#w) : Prop :=
  ∃ img entry,
    ElfImage.parse elfBytes = .ok img ∧
    findSymbolAddr? img sym = some entry ∧
    ∀ s : State, FnEntry img entry io stk s →
      ∃ s',
        StepsUntil Program.pureMem (SubroutineStop s) s s' ∧ Returned s s' ∧
        (∀ r k, (r, k) ∈ io.args → k.isOut →
          s'.mem.readBytes (s.readReg64 r) (k.size s) = G (fnInputs io s) r (k.size s)) ∧
        (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
          s'.mem.readBytes (s.readReg64 r) (k.size s) =
            s.mem.readBytes (s.readReg64 r) (k.size s)) ∧
        (∀ r w, (r, w) ∈ io.ret → (s'.readReg64 r).setWidth w = R (fnInputs io s) r w) ∧
        (∀ v w, (v, w) ∈ io.fRet → (s'.vregs.read v).setWidth w = FR (fnInputs io s) v w) ∧
        s'.trace = s.trace ∧
        Unchanged s s' (io.regions img stk s)

/-- **`FnEquivSyms` from two `FnSideFull` proofs.** Combining two per-ELF `FnSideFull` contracts
    sharing the same output model `G`, GPR result model `R`, and SIMD/FP result model `FR`
    immediately yields `FnEquivSyms` (and hence `FnEquiv` when `symA = symB`). -/
theorem fnEquivSyms_of_sidesFull {elfA elfB : List (BitVec 8)} {symA symB : String} {io : FnIO}
    {stackA stackB : Nat}
    (G : FnInputs → Reg → Nat → List (BitVec 8))
    {R : FnInputs → Reg → (w : Nat) → BitVec w}
    {FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    (hA : FnSideFull elfA symA io stackA G R FR)
    (hB : FnSideFull elfB symB io stackB G R FR) :
    FnEquivSyms elfA elfB symA symB io stackA stackB := by
  obtain ⟨imgA, entryA, hpA, hsA, hrunA⟩ := hA
  obtain ⟨imgB, entryB, hpB, hsB, hrunB⟩ := hB
  refine ⟨imgA, entryA, imgB, entryB, hpA, hsA, hpB, hsB, fun sA sB heA heB hag => ?_⟩
  obtain ⟨sA', huA, hrA, hoA, hiA, hvA, hfvA, htA, hunA⟩ := hrunA sA heA
  obtain ⟨sB', huB, hrB, hoB, hiB, hvB, hfvB, htB, hunB⟩ := hrunB sB heB
  refine ⟨sA', sB', huA, hrA, huB, hrB, fun r k hm hk => ?_,
    fun r k hm hk => ⟨hiA r k hm hk, hiB r k hm hk⟩, fun r w hm => ?_, fun v w hm => ?_,
    ?_, hunA, hunB⟩
  · rw [hoA r k hm hk, hoB r k hm hk, fnInputs_eq_of_agreeIn hag,
      ArgKind.size_of_isOut hk sA sB]
  · rw [hvA r w hm, hvB r w hm, fnInputs_eq_of_agreeIn hag]
  · rw [hfvA v w hm, hfvB v w hm, fnInputs_eq_of_agreeIn hag]
  · rw [htA, htB, List.drop_length, List.drop_length]

/-- Buffer-indexed per-ELF observational contract (special case of `FnSideFull` whose models
    depend only on `inBufs io s`). -/
@[expose] def FnSide (elfBytes : List (BitVec 8)) (sym : String) (io : FnIO) (stk : Nat)
    (G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8))
    (R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w := fun _ _ w => 0#w)
    (FR : List (List (BitVec 8)) → BitVec 5 → (w : Nat) → BitVec w := fun _ _ w => 0#w) : Prop :=
  FnSideFull elfBytes sym io stk (fun inp => G inp.bufs) (fun inp => R inp.bufs)
    (fun inp => FR inp.bufs)

/-- **`FnEquivSyms` from two `FnSide` proofs.** -/
theorem fnEquivSyms_of_sides {elfA elfB : List (BitVec 8)} {symA symB : String} {io : FnIO}
    {stackA stackB : Nat}
    (G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8))
    {R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w}
    {FR : List (List (BitVec 8)) → BitVec 5 → (w : Nat) → BitVec w}
    (hA : FnSide elfA symA io stackA G R FR)
    (hB : FnSide elfB symB io stackB G R FR) :
    FnEquivSyms elfA elfB symA symB io stackA stackB :=
  fnEquivSyms_of_sidesFull (fun inp => G inp.bufs) hA hB

/-- **`FnEquiv` from two `FnSide` proofs.** Combining two per-ELF `FnSide` contracts sharing the
    same output model `G` and return-register model `R` immediately yields `FnEquiv`. -/
theorem fnEquiv_of_sides {elfA elfB : List (BitVec 8)} {sym : String} {io : FnIO}
    {stackA stackB : Nat}
    (G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8))
    {R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w}
    {FR : List (List (BitVec 8)) → BitVec 5 → (w : Nat) → BitVec w}
    (hA : FnSide elfA sym io stackA G R FR)
    (hB : FnSide elfB sym io stackB G R FR) :
    FnEquiv elfA elfB sym io stackA stackB :=
  fnEquivSyms_of_sides G hA hB

/-- Translate `AtomSep`'s `CalleeSavedPreserved` into `Equivalence.CalleeSavedPreserved`. -/
theorem calleeSaved_of_atomSep {s0 sf : State}
    (h : AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf)) :
    CalleeSavedPreserved s0 sf := by
  refine ⟨h.x19_eq, h.x20_eq, h.x21_eq, h.x22_eq, h.x23_eq, h.x24_eq, h.x25_eq,
    h.x26_eq, h.x27_eq, h.x28_eq, h.x29_eq, h.sp_eq, ?_⟩
  dsimp only [calleeSavedVRegs]
  refine Prod.ext h.d8_eq (Prod.ext h.d9_eq (Prod.ext h.d10_eq (Prod.ext h.d11_eq
    (Prod.ext h.d12_eq (Prod.ext h.d13_eq (Prod.ext h.d14_eq h.d15_eq))))))

end

/-! ## Postcondition Byte Extraction Helpers -/

private theorem readBytes_length_eq (m : Memory) (addr : BitVec 64) (n : Nat) :
    (m.readBytes addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp [Mem.readBytes, ih]

private theorem readBytes_getElem_eq (m : Memory) (addr : BitVec 64) :
    ∀ (n i : Nat) (hi : i < (m.readBytes addr n).length),
      (m.readBytes addr n)[i]'hi = m.read8 (addr + BitVec.ofNat 64 i)
  | 0, _, hi => by simp [Mem.readBytes] at hi
  | n + 1, 0, _ => by simp [Mem.readBytes]
  | n + 1, i + 1, hi => by
    simp only [Mem.readBytes, List.getElem_cons_succ]
    have hrec := readBytes_getElem_eq m (addr + 1#64) n i (by simp [Mem.readBytes] at hi; exact hi)
    rw [hrec]
    congr 1
    bv_omega

private theorem readBytes_eq_of_pointwise {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.readBytes addr bs.length = bs := by
  apply List.ext_getElem (readBytes_length_eq m addr bs.length)
  intro i hi1 hi2
  rw [readBytes_getElem_eq m addr bs.length i hi1]
  exact h i hi2

public section

/-- Extract `s.mem.readBytes addr bs.length = bs` from `GroundHoldsAt s h (ptsTo addr .full bs ∗ Q)`. -/
theorem readBytes_of_ptsTo_full {s : State} {h : GroundHeap} {addr : BitVec 64}
    {bs : List (BitVec 8)} {Q : AtomSep.SepProp}
    (hp : GroundHoldsAt s h (AtomSep.ptsTo addr .full bs ∗ Q)) :
    s.mem.readBytes addr bs.length = bs := by
  have hm_h := hp.matches_mem
  obtain ⟨hlen, h2, hd, hsub, _⟩ := GroundHoldsAt.peel_ptsTo_full hp
  have hm1 : GroundHeap.Matches
      { phys := fun a =>
          if h' : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h')) else none }
      s.mem :=
    GroundHeap.matches_union_left hd (GroundHeap.sub_matches hsub hm_h)
  refine readBytes_eq_of_pointwise fun i hi => ?_
  have hsub_eq : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm addr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hcell : (if h' : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs.length then
      some (GroundCell.rw (bs[((addr + BitVec.ofNat 64 i) - addr).toNat]'h')) else none) =
      some (.rw (bs[i]'hi)) := by
    have hlt : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs.length := by rw [hsub_eq]; exact hi
    simp only [hlt, ↓reduceDIte]
    congr 2
    simp [hsub_eq]
  exact (hm1.1 (addr + BitVec.ofNat 64 i) (.rw (bs[i]'hi)) hcell).1

/-- Extract `s.mem.readBytes addr bs.length = bs` from standalone `GroundHoldsAt s h (ptsTo addr .full bs)`. -/
theorem readBytes_of_ptsTo_full_sole {s : State} {h : GroundHeap} {addr : BitVec 64}
    {bs : List (BitVec 8)}
    (hp : GroundHoldsAt s h (AtomSep.ptsTo addr .full bs)) :
    s.mem.readBytes addr bs.length = bs :=
  readBytes_of_ptsTo_full (Q := AtomSep.emp) (hp.entails (by rw [sepConj_emp]; exact Entails.refl _))

/-- Extract `s.mem.readBytes addr bs.length = bs` from `GroundHoldsAt s h (ptsTo addr .discarded bs ∗ Q)`. -/
theorem readBytes_of_ptsTo_discarded {s : State} {h : GroundHeap} {addr : BitVec 64}
    {bs : List (BitVec 8)} {Q : AtomSep.SepProp}
    (hp : GroundHoldsAt s h (AtomSep.ptsTo addr .discarded bs ∗ Q)) :
    s.mem.readBytes addr bs.length = bs := by
  have hp1 := hp.entails (sepConj_elim_left _ _)
  obtain ⟨_, hpts⟩ := GroundHoldsAt.ptsTo_discarded_sound hp1
  exact readBytes_eq_of_pointwise fun i hi => (hpts i hi).2.2

/-- Extract `s.mem.readBytes addr bs.length = bs` from standalone `GroundHoldsAt s h (ptsTo addr .discarded bs)`. -/
theorem readBytes_of_ptsTo_discarded_sole {s : State} {h : GroundHeap} {addr : BitVec 64}
    {bs : List (BitVec 8)}
    (hp : GroundHoldsAt s h (AtomSep.ptsTo addr .discarded bs)) :
    s.mem.readBytes addr bs.length = bs :=
  readBytes_of_ptsTo_discarded (Q := AtomSep.emp) (hp.entails (by rw [sepConj_emp]; exact Entails.refl _))

end

/-! ## Entry Ground-Heap Construction & `fnSide_of_abiCallOk` -/

private theorem bv64_add_sub_cancel_left (addr a : BitVec 64) :
    addr + BitVec.ofNat 64 (a - addr).toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

private theorem stack_le_sp_of_noWrap {sp : BitVec 64} {stk : Nat}
    (h : (sp - BitVec.ofNat 64 stk).toNat + stk < 2 ^ 64) :
    stk ≤ sp.toNat := by
  have hstk_lt : stk < 2 ^ 64 := by omega
  have hsub : (sp - BitVec.ofNat 64 stk).toNat =
      if stk ≤ sp.toNat then sp.toNat - stk else 2 ^ 64 + sp.toNat - stk := by
    by_cases hle : stk ≤ sp.toNat
    · simp only [hle, ↓reduceIte]
      have hle_bv : BitVec.ofNat 64 stk ≤ sp := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstk_lt]; exact hle
      rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstk_lt]
    · simp only [hle, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstk_lt]
      have hsp := sp.isLt
      omega
  rw [hsub] at h
  split at h
  · assumption
  · omega

private theorem groundHeap_of_rw_bytes {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64)
    (hcells : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    ∃ h : GroundHeap,
      GroundHoldsExactBupd h (AtomSep.ptsTo addr .full bs) ∧
      h.Matches m ∧
      (∀ a, h.phys a ≠ none → InRegion addr bs.length a) ∧
      h.auth = (fun _ => none) ∧
      h.frag = (fun _ _ => none) := by
  let h : GroundHeap :=
    { phys := fun a =>
        if ha : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'ha)) else none }
  refine ⟨h, GroundHoldsExactBupd.ptsTo_full addr bs hlen, ?_, ?_, rfl, rfl⟩
  · refine ⟨fun a c hc => ?_, GroundHeap.empty_ghostValid⟩
    dsimp only [h] at hc
    split at hc
    · rename_i ha
      injection hc with hceq; subst hceq
      have hci := hcells (a - addr).toNat ha
      rw [bv64_add_sub_cancel_left] at hci
      exact ⟨hci.2.2, hci.1, hci.2.1⟩
    · cases hc
  · intro a hne
    dsimp only [h] at hne
    split at hne
    · assumption
    · exact absurd rfl hne

private theorem groundHeap_sepAll {α : Type} {m : Memory}
    (fP : α → AtomSep.SepProp) (fDom : α → BitVec 64 → Prop) :
    ∀ (xs : List α),
      (∀ x ∈ xs, ∃ h : GroundHeap,
        GroundHoldsExactBupd h (fP x) ∧
        h.Matches m ∧
        (∀ a, h.phys a ≠ none → fDom x a) ∧
        h.auth = (fun _ => none) ∧
        h.frag = (fun _ _ => none)) →
      xs.Pairwise (fun x y => ∀ a, fDom x a → fDom y a → False) →
      ∃ h : GroundHeap,
        GroundHoldsExactBupd h (sepAll (xs.map fP)) ∧
        h.Matches m ∧
        (∀ a, h.phys a ≠ none → ∃ x ∈ xs, fDom x a) ∧
        h.auth = (fun _ => none) ∧
        h.frag = (fun _ _ => none)
  | [], _, _ =>
    ⟨GroundHeap.empty, GroundHoldsExactBupd.emp,
      ⟨(fun _ _ h => nomatch h), GroundHeap.empty_ghostValid⟩,
      fun _ h => absurd rfl h, rfl, rfl⟩
  | x :: xs, hall, hpw => by
    obtain ⟨hpw_x, hpw_xs⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hx, hx_bupd, hx_m, hx_supp, hx_auth, hx_frag⟩ := hall x List.mem_cons_self
    obtain ⟨hxs, hxs_bupd, hxs_m, hxs_supp, hxs_auth, hxs_frag⟩ :=
      groundHeap_sepAll fP fDom xs (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hpw_xs
    have hd : hx.Disjoint hxs := by
      refine ⟨fun a => ?_, fun _ => by rw [hx_auth]; exact Or.inl rfl,
        fun _ _ => by rw [hx_frag]; exact Or.inl rfl, fun _ _ _ _ hc => ?_⟩
      · cases h1 : hx.phys a with
        | none => exact Or.inl rfl
        | some _ =>
          cases h2 : hxs.phys a with
          | none => exact Or.inr (Or.inl rfl)
          | some _ =>
            have hdx := hx_supp a (by rw [h1]; intro h; cases h)
            obtain ⟨y, hy, hdy⟩ := hxs_supp a (by rw [h2]; intro h; cases h)
            exact False.elim (hpw_x y hy a hdx hdy)
      · rcases hc with ⟨ha, _⟩ | ⟨ha, _⟩
        · rw [hx_auth] at ha; cases ha
        · rw [hxs_auth] at ha; cases ha
    refine ⟨hx.union hxs, GroundHoldsExactBupd.sep hd hx_bupd hxs_bupd,
      GroundHeap.union_matches hd hx_m hxs_m, fun a hne => ?_, ?_, ?_⟩
    · dsimp only [GroundHeap.union] at hne
      cases h1 : hx.phys a with
      | some _ => exact ⟨x, List.mem_cons_self, hx_supp a (by rw [h1]; intro h; cases h)⟩
      | none =>
        rw [h1] at hne
        obtain ⟨y, hy, hdy⟩ := hxs_supp a hne
        exact ⟨y, List.mem_cons_of_mem _ hy, hdy⟩
    · funext γ; dsimp only [GroundHeap.union]; rw [hx_auth, hxs_auth]
    · funext γ k; dsimp only [GroundHeap.union]; rw [hx_frag, hxs_frag]

private theorem entryHeap_build {img : ElfImage} {entry : BitVec 64} {io : FnIO} {stk : Nat}
    {s0 : State} (he : FnEntry img entry io stk s0) :
    ∃ h_pre : GroundHeap,
      GroundHoldsExactBupd h_pre (entrySep img io stk s0) ∧
      h_pre.Matches s0.mem ∧
      (∀ a, h_pre.phys a ≠ none → ∃ p ∈ io.regions img stk s0, InRegion p.1 p.2 a) ∧
      h_pre.auth = (fun _ => none) ∧
      h_pre.frag = (fun _ _ => none) := by
  have hnw := he.noWrap
  have hdj := he.disjoint
  unfold FnIO.regions at hnw hdj
  simp only [List.cons_append] at hnw hdj
  obtain ⟨hdj_stk, hdj_rest⟩ := List.pairwise_cons.mp hdj
  obtain ⟨hdj_args, hdj_rw, hdj_ar⟩ := List.pairwise_append.mp hdj_rest
  -- 1. Stack heap
  have hstk_nw : (s0.sp - BitVec.ofNat 64 stk).toNat + stk < 2 ^ 64 := hnw _ List.mem_cons_self
  have hstk_le : stk ≤ s0.sp.toNat := stack_le_sp_of_noWrap hstk_nw
  let h_stk : GroundHeap :=
    { phys := fun a =>
        if (a - (s0.sp - BitVec.ofNat 64 stk)).toNat < stk then
          some (.rw (s0.mem.read8 a))
        else none }
  have hstk_bupd : GroundHoldsExactBupd h_stk (AtomSep.StackBelow s0.sp stk) := by
    have hu := GroundHoldsExactBupd.ptsToUninit (s0.sp - BitVec.ofNat 64 stk) stk s0.mem
      (by omega)
    have hsep := GroundHoldsExactBupd.sep (gh_disjoint_empty_left _)
      (GroundHoldsExactBupd.pure hstk_le) hu
    simpa only [gh_union_empty_left, StackBelow] using hsep
  have hstk_m : h_stk.Matches s0.mem := by
    refine ⟨fun a c hc => ?_, GroundHeap.empty_ghostValid⟩
    dsimp only [h_stk] at hc
    split at hc
    · rename_i ha
      injection hc with hceq; subst hceq
      have hrw := he.rw a (Or.inl ha)
      exact ⟨rfl, hrw.1, hrw.2⟩
    · cases hc
  have hstk_supp : ∀ a, h_stk.phys a ≠ none → InRegion (s0.sp - BitVec.ofNat 64 stk) stk a := by
    intro a hne
    dsimp only [h_stk] at hne
    split at hne
    · assumption
    · exact absurd rfl hne
  -- 2. Argument buffers heap
  have hdj_args' : io.args.Pairwise (fun x y =>
      ∀ a, InRegion (s0.readReg64 x.1) (x.2.size s0) a →
        InRegion (s0.readReg64 y.1) (y.2.size s0) a → False) := by
    rw [List.pairwise_map] at hdj_args; exact hdj_args
  obtain ⟨h_args, hargs_bupd, hargs_m, hargs_supp, hargs_auth, hargs_frag⟩ :=
    groundHeap_sepAll
      (m := s0.mem)
      (fun a : Reg × ArgKind =>
        AtomSep.ptsTo (s0.readReg64 a.1) .full (s0.mem.readBytes (s0.readReg64 a.1) (a.2.size s0)))
      (fun a : Reg × ArgKind => InRegion (s0.readReg64 a.1) (a.2.size s0))
      io.args
      (fun x hx => by
        have hlen_nw : (s0.readReg64 x.1).toNat + x.2.size s0 < 2 ^ 64 :=
          hnw (s0.readReg64 x.1, x.2.size s0)
            (List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map_of_mem (f := fun p : Reg × ArgKind => (s0.readReg64 p.1, p.2.size s0)) hx)))
        have hlen_bs : (s0.mem.readBytes (s0.readReg64 x.1) (x.2.size s0)).length = x.2.size s0 :=
          readBytes_length_eq s0.mem (s0.readReg64 x.1) (x.2.size s0)
        obtain ⟨h, hb, hm, hsupp, ha, hf⟩ :=
          groundHeap_of_rw_bytes (m := s0.mem) (addr := s0.readReg64 x.1)
            (bs := s0.mem.readBytes (s0.readReg64 x.1) (x.2.size s0))
            (by omega)
            (fun i hi => by
              have hi' : i < x.2.size s0 := by omega
              have hin : InRegion (s0.readReg64 x.1) (x.2.size s0)
                  (s0.readReg64 x.1 + BitVec.ofNat 64 i) := by
                unfold InRegion
                rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)]
                exact hi'
              have hrw := he.rw _ (Or.inr ⟨x.1, x.2, hx, hin⟩)
              exact ⟨hrw.1, hrw.2, (readBytes_getElem_eq s0.mem (s0.readReg64 x.1) (x.2.size s0) i hi).symm⟩)
        exact ⟨h, hb, hm, fun a hne => hlen_bs ▸ hsupp a hne, ha, hf⟩)
      hdj_args'
  -- 3. Writable segments heap
  let rwSegs := img.segments.filter fun reg => reg.perm == Perm.rw
  have hdj_rw' : rwSegs.Pairwise (fun r1 r2 =>
      ∀ a, InRegion r1.start r1.bytes.length a → InRegion r2.start r2.bytes.length a → False) := by
    rw [List.pairwise_map] at hdj_rw; exact hdj_rw
  obtain ⟨h_rw, hrw_bupd, hrw_m, hrw_supp, hrw_auth, hrw_frag⟩ :=
    groundHeap_sepAll
      (m := s0.mem)
      (fun reg : Snapshot.Region => AtomSep.ptsTo reg.start .full reg.bytes)
      (fun reg : Snapshot.Region => InRegion reg.start reg.bytes.length)
      rwSegs
      (fun reg hreg => by
        have hmem_f := List.mem_filter.mp hreg
        have hreg_in : reg ∈ img.segments := hmem_f.1
        have hreg_perm : reg.perm = Perm.rw := beq_iff_eq.mp hmem_f.2
        have hlen_nw : reg.start.toNat + reg.bytes.length < 2 ^ 64 :=
          hnw (reg.start, reg.bytes.length)
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_map_of_mem (f := fun r : Snapshot.Region => (r.start, r.bytes.length)) hreg)))
        exact groundHeap_of_rw_bytes (m := s0.mem) (addr := reg.start) (bs := reg.bytes)
          (by omega) (fun i hi => he.writable reg hreg_in hreg_perm i hi))
      hdj_rw'
  -- 4. Combine h_args and h_rw, then h_stk
  have hd_ar : h_args.Disjoint h_rw := by
    refine ⟨fun a => ?_, fun _ => by rw [hargs_auth]; exact Or.inl rfl,
      fun _ _ => by rw [hargs_frag]; exact Or.inl rfl, fun _ _ _ _ hc => ?_⟩
    · cases h1 : h_args.phys a with
      | none => exact Or.inl rfl
      | some _ =>
        cases h2 : h_rw.phys a with
        | none => exact Or.inr (Or.inl rfl)
        | some _ =>
          obtain ⟨x, hx, hdx⟩ := hargs_supp a (by rw [h1]; intro h; cases h)
          obtain ⟨r, hr, hdr⟩ := hrw_supp a (by rw [h2]; intro h; cases h)
          exact False.elim (hdj_ar _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hr) a hdx hdr)
    · rcases hc with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [hargs_auth] at ha; cases ha
      · rw [hrw_auth] at ha; cases ha
  have h_ar_auth : (h_args.union h_rw).auth = fun _ => none := by
    funext γ; dsimp only [GroundHeap.union]; rw [hargs_auth, hrw_auth]
  have h_ar_frag : (h_args.union h_rw).frag = fun _ _ => none := by
    funext γ k; dsimp only [GroundHeap.union]; rw [hargs_frag, hrw_frag]
  have hd_s_ar : h_stk.Disjoint (h_args.union h_rw) := by
    refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ hc => ?_⟩
    · cases h1 : h_stk.phys a with
      | none => exact Or.inl rfl
      | some _ =>
        have hds := hstk_supp a (by rw [h1]; intro h; cases h)
        cases h2 : (h_args.union h_rw).phys a with
        | none => exact Or.inr (Or.inl rfl)
        | some _ =>
          dsimp only [GroundHeap.union] at h2
          cases ha : h_args.phys a with
          | some _ =>
            obtain ⟨x, hx, hdx⟩ := hargs_supp a (by rw [ha]; intro h; cases h)
            exact False.elim (hdj_stk _ (List.mem_append_left _ (List.mem_map_of_mem hx)) a hds hdx)
          | none =>
            rw [ha] at h2; dsimp only at h2
            obtain ⟨r, hr, hdr⟩ := hrw_supp a (by rw [h2]; intro h; cases h)
            exact False.elim (hdj_stk _ (List.mem_append_right _ (List.mem_map_of_mem hr)) a hds hdr)
    · rcases hc with ⟨ha, _⟩ | ⟨ha, _⟩
      · cases ha
      · rw [h_ar_auth] at ha; cases ha
  refine ⟨h_stk.union (h_args.union h_rw),
    GroundHoldsExactBupd.sep hd_s_ar hstk_bupd (GroundHoldsExactBupd.sep hd_ar hargs_bupd hrw_bupd),
    GroundHeap.union_matches hd_s_ar hstk_m (GroundHeap.union_matches hd_ar hargs_m hrw_m),
    fun a hne => ?_, ?_, ?_⟩
  · unfold FnIO.regions; simp only [List.cons_append]
    dsimp only [GroundHeap.union] at hne
    cases hs : h_stk.phys a with
    | some _ => exact ⟨_, List.mem_cons_self, hstk_supp a (by rw [hs]; intro h; cases h)⟩
    | none =>
      rw [hs] at hne
      cases ha : h_args.phys a with
      | some _ =>
        obtain ⟨x, hx, hdx⟩ := hargs_supp a (by rw [ha]; intro h; cases h)
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hx)), hdx⟩
      | none =>
        rw [ha] at hne
        obtain ⟨r, hr, hdr⟩ := hrw_supp a hne
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hr)), hdr⟩
  · funext γ; dsimp only [GroundHeap.union]; rw [hargs_auth, hrw_auth]
  · funext γ k; dsimp only [GroundHeap.union]; rw [hargs_frag, hrw_frag]

public section

/-- **`FnSideFull` from `AtomSep.AbiCallOk`.**
    Discharges `FnSideFull elfBytes sym io stack G R FR` using `Reaches.ground_adequacy`,
    `AtomSep.DslBridge.elfFrozenDom`, and `NoSvcTrace`:
    - `hparse`: `ElfImage.parse elfBytes = .ok img`
    - `hsym`: `findSymbolAddr? img sym = some entry`
    - `hnoSvc`, `hnoMsr`: absence of `SVC` and `MSR TPIDR_EL0` in `.rx` segments (obtainable via
      `rxNoSvcNoMsrTpidr_of_fastCheck`)
    - `hctx`: `∀ m, ElfCodeLoaded img m → memPool m (elfFrozenDom img) ⊢ |==> ctx` (obtainable via
      `memPool_elfFrozenDom_of_loadState_carve` + `elab_static_carve`)
    - `hspec`: per-entry `AbiSpec` with `stackNeed ≤ stack`, `AbiCallOk (fun _ => False) entry ctx abiSpec`,
      `SepNoStop` postcondition, precondition bridge from `bufSep io s0 ∗ writableSep img`, and
      postcondition bridge pinning output/in-out buffers to `G (fnInputs io s0)`, read-only input
      buffers unchanged, observed GPR results to `R (fnInputs io s0)`, and observed SIMD/FP results
      to `FR (fnInputs io s0)`. -/
theorem fnSideFull_of_abiCallOk
    {elfBytes : List (BitVec 8)} {img : ElfImage} {sym : String} {entry : BitVec 64}
    {io : FnIO} {stk : Nat}
    {G : FnInputs → Reg → Nat → List (BitVec 8)}
    {R : FnInputs → Reg → (w : Nat) → BitVec w}
    {FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    {ctx : AtomSep.SepProp}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsym : findSymbolAddr? img sym = some entry)
    (hnoSvc : RxNoSvc img)
    (hnoMsr : RxNoMsrTpidr img)
    (hctx : ∀ m, ElfCodeLoaded img m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom img) ⊢ |==> ctx)
    (hspec : ∀ s0 : State, FnEntry img entry io stk s0 →
      ∃ abiSpec : AtomSep.AbiSpec,
        abiSpec.stackNeed ≤ stk ∧
        AtomSep.AbiCallOk (fun _ => False) entry ctx abiSpec ∧
        (∀ rb', AtomSep.SepNoStop (abiSpec.post (AtomSep.MachineRegs.ofState s0) rb')) ∧
        (bufSep io s0 ∗ writableSep img ⊢ |==> abiSpec.pre (AtomSep.MachineRegs.ofState s0)) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (abiSpec.post (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf)) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (fnInputs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (fnInputs io s0) r w) ∧
          (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (fnInputs io s0) v w))) :
    FnSideFull elfBytes sym io stk G R FR := by
  have hwf := elfImage_parse_wellFormed hparse
  refine ⟨img, entry, hparse, hsym, fun s0 he => ?_⟩
  obtain ⟨abiSpec, hcap, habi, hns_post, hpre_ent, hpost_extract⟩ := hspec s0 he
  -- Build footprint ground heap `h_pre` and rest-of-world writable frame `h_frame`
  obtain ⟨h_pre, hpre_bupd, hm_pre, hpre_supp, hpre_auth, hpre_frag⟩ := entryHeap_build he
  classical
  let h_frame : GroundHeap :=
    { phys := fun a =>
        if (∃ p ∈ io.regions img stk s0, InRegion p.1 p.2 a) then none
        else if s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false then
          some (.rw (s0.mem.read8 a))
        else none }
  have hd_pf : h_pre.Disjoint h_frame := by
    refine ⟨fun a => ?_, fun _ => Or.inr rfl, fun _ _ => Or.inr rfl, fun _ _ _ _ hc => ?_⟩
    · by_cases hin : ∃ p ∈ io.regions img stk s0, InRegion p.1 p.2 a
      · exact Or.inr (Or.inl (by dsimp only [h_frame]; simp [hin]))
      · cases hp : h_pre.phys a with
        | none => exact Or.inl rfl
        | some _ => exact False.elim (hin (hpre_supp a (by rw [hp]; intro h; cases h)))
    · rcases hc with ⟨_, hf⟩ | ⟨ha, _⟩
      · cases hf
      · cases ha
  have hm_frame : h_frame.Matches s0.mem := by
    refine ⟨fun a c hc => ?_, GroundHeap.empty_ghostValid⟩
    dsimp only [h_frame] at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i _ hrw
        injection hc with hceq; subst hceq
        exact ⟨rfl, hrw.1, hrw.2⟩
      · cases hc
  have hm_union : (h_pre.union h_frame).Matches s0.mem :=
    GroundHeap.union_matches hd_pf hm_pre hm_frame
  -- Convert `GroundHoldsExactBupd` into `GroundHoldsAt` + `|==>` at `s0'` (`rlimits = {}`).
  -- Since `RxNoSvc img` forbids any syscall, execution is independent of `os.rlimits`.
  let s0' : State := stateSetRlimits s0 {}
  have hva : AtomSep.UserVaMappedMem s0'.mem := he.wellFormed.1
  have hsig : AtomSep.SigStateInvState s0' := ⟨he.wellFormed.2.1, he.wellFormed.2.2, rfl⟩
  obtain ⟨P_pre', hP'_bupd, hP'_at⟩ := GroundHoldsExactBupd.to_holdsAt_bupd hva hsig hm_pre hpre_bupd
  -- Assemble `Reaches` from `AbiCallOk`
  have hsp16 : (MachineRegs.ofState s0).sp.toNat % 16 = 0 := by
    have hsp := he.aapcs.2.2
    simp only [CpuState.spAligned, beq_iff_eq] at hsp
    have h4 : (s0.sp &&& 15#64).toNat = s0.sp.toNat % 16 := by
      rw [BitVec.toNat_and]
      change s0.sp.toNat &&& 15 = s0.sp.toNat % 16
      exact Nat.and_two_pow_sub_one_eq_mod s0.sp.toNat 4
    have h0 : (s0.sp &&& 15#64).toNat = 0 := by rw [hsp]; rfl
    change s0.sp.toNat % 16 = 0
    omega
  have hreaches_raw := habi (MachineRegs.ofState s0) stk hsp16 hcap
  have hpre_full :
      P_pre' ⊢ |==> (StackBelow s0.sp stk ∗ abiSpec.pre (MachineRegs.ofState s0)) := by
    have h1 : entrySep img io stk s0 ⊢
        |==> (StackBelow s0.sp stk ∗ abiSpec.pre (MachineRegs.ofState s0)) := by
      unfold entrySep
      exact Entails.trans (sepConj_mono (Entails.refl _) hpre_ent) (bupd_frame_l _ _)
    exact Entails.trans hP'_bupd
      (Entails.trans (AtomSep.bupd_mono h1) (Entails.of_eq (bupd_trans _)))
  have hreaches_bupd :
      Reaches (fun _ => False) entry
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre')
        (fun pc' => ∃ₛ rb',
          ⌜pc' = (MachineRegs.ofState s0).x30 ∧
            AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) rb'⌝ ∗
          regsOwn rb' ∗
          (StackBelow s0.sp stk ∗ abiSpec.post (MachineRegs.ofState s0) rb')) := by
    have hpre_step :
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre') ⊢
          |==> (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
            StackBelow (MachineRegs.ofState s0).sp stk ∗ abiSpec.pre (MachineRegs.ofState s0)) := by
      refine Entails.trans
        (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hpre_full)) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_l _ _)) ?_
      refine Entails.trans (bupd_frame_l _ _) ?_
      exact bupd_mono (Entails.refl _)
    refine Reaches.bupd_left hpre_step ?_
    refine Reaches.mono_post (fun pc' => ?_) hreaches_raw
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    rw [← sepConj_assoc ⌜pc' = (MachineRegs.ofState s0).x30⌝, pure_sepConj_pure]
    exact Entails.refl _
  haveI : ∀ (_pc' : BitVec 64) (rb' : MachineRegs),
      SepNoStop (StackBelow s0.sp stk ∗ abiSpec.post (MachineRegs.ofState s0) rb') :=
    fun _ rb' => @sepNoStop_sepConj _ _ (sepNoStop_stackBelow _ _) (hns_post rb')
  have hcode_dsl : Specs.Dsl.ElfCodeLoaded img s0.mem := he.code
  obtain ⟨sf', h_post, hsteps', hsf_run, ⟨hsf_pc, hcs⟩, hd_post, hm_post_union, hpost_at⟩ :=
    Reaches.ground_adequacy
      (s0 := s0')
      (hrun := he.aapcs.2.1) (hpc := he.aapcs.1)
      (hva := hva) (hsig := hsig)
      (hd := hd_pf) (hm := hm_union)
      (hfrozen := AtomSep.DslBridge.elfFrozenDom_spec hcode_dsl)
      (hctx := hctx s0.mem he.code)
      (hpre := hP'_at)
      hreaches_bupd
  -- Transport `Steps` back to `s0` (restoring `s0.os.rlimits`) via `RxNoSvc`
  let sf : State := stateSetRlimits sf' s0.os.rlimits
  have hsteps : Steps Program.pureMem s0 sf :=
    steps_setRlimits_of_rxNoSvc (s0 := s0') s0.os.rlimits hwf hnoSvc hnoMsr he.code he.execOnly hsteps'
  -- Extract return, preservation, and buffer/register results
  have hcs_eq : CalleeSavedPreserved s0 sf := calleeSaved_of_atomSep hcs
  have hret : Returned s0 sf := ⟨hsf_pc, hcs.sp_eq, hsf_run⟩
  have huntil : StepsUntil Program.pureMem (SubroutineStop s0) s0 sf :=
    steps_to_stepsUntil_subroutineStop hwf hnoSvc hnoMsr he.code he.execOnly he.lrNoExec hret hsteps
  obtain ⟨hperm, htrace, htpidr, hfrozen⟩ :=
    Steps.perm_trace_tpidr_frozen_of_rxNoSvc hwf hnoSvc hnoMsr he.code he.execOnly hsteps
  have hpost_only : GroundHoldsAt sf' h_post
      (abiSpec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf')) :=
    hpost_at.entails (sepConj_elim_right _ _)
  obtain ⟨ho, hi, hv, hfv⟩ := hpost_extract sf' h_post hsf_pc hsf_run hcs_eq hpost_only
  have hm_frame_sf : h_frame.Matches sf.mem :=
    GroundHeap.matches_union_right hd_post hm_post_union
  have hinch : Unchanged s0 sf (io.regions img stk s0) := by
    refine ⟨hcs_eq, htpidr, hperm, fun a hout hcase => ?_⟩
    rcases hcase with ⟨hrw_p, hrw_lf⟩ | hfr
    · have hnot_in : ¬ (∃ p ∈ io.regions img stk s0, InRegion p.1 p.2 a) :=
        fun ⟨p, hp, ha⟩ => hout p hp ha
      have hcell : h_frame.phys a = some (.rw (s0.mem.read8 a)) := by
        dsimp only [h_frame]
        simp only [hnot_in, ↓reduceIte, hrw_p, hrw_lf, and_self]
      exact (hm_frame_sf.1 a (.rw (s0.mem.read8 a)) hcell).1
    · exact hfrozen a hfr
  exact ⟨sf, huntil, hret, ho, hi, hv, hfv, htrace, hinch⟩

/-- Convenience wrapper around `fnSideFull_of_abiCallOk` discharging `RxNoSvc` and `RxNoMsrTpidr`
    directly via `fastCheckRxNoSvcNoMsrTpidr elfBytes = true`. -/
theorem fnSideFull_of_abiCallOk_fast
    {elfBytes : List (BitVec 8)} {img : ElfImage} {sym : String} {entry : BitVec 64}
    {io : FnIO} {stk : Nat}
    {G : FnInputs → Reg → Nat → List (BitVec 8)}
    {R : FnInputs → Reg → (w : Nat) → BitVec w}
    {FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    {ctx : AtomSep.SepProp}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsym : findSymbolAddr? img sym = some entry)
    (hfast : fastCheckRxNoSvcNoMsrTpidr elfBytes = true)
    (hctx : ∀ m, ElfCodeLoaded img m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom img) ⊢ |==> ctx)
    (hspec : ∀ s0 : State, FnEntry img entry io stk s0 →
      ∃ abiSpec : AtomSep.AbiSpec,
        abiSpec.stackNeed ≤ stk ∧
        AtomSep.AbiCallOk (fun _ => False) entry ctx abiSpec ∧
        (∀ rb', AtomSep.SepNoStop (abiSpec.post (AtomSep.MachineRegs.ofState s0) rb')) ∧
        (bufSep io s0 ∗ writableSep img ⊢ |==> abiSpec.pre (AtomSep.MachineRegs.ofState s0)) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (abiSpec.post (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf)) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (fnInputs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (fnInputs io s0) r w) ∧
          (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (fnInputs io s0) v w))) :
    FnSideFull elfBytes sym io stk G R FR :=
  let hrx := rxNoSvcNoMsrTpidr_of_fastCheck hparse hfast
  fnSideFull_of_abiCallOk hparse hsym hrx.1 hrx.2 hctx hspec

/-- Buffer-indexed `FnSide` from `AtomSep.AbiCallOk` (for interfaces with `io.fRet = []` whose
    models depend only on `inBufs io s`). -/
theorem fnSide_of_abiCallOk
    {elfBytes : List (BitVec 8)} {img : ElfImage} {sym : String} {entry : BitVec 64}
    {io : FnIO} {stk : Nat}
    {G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8)}
    {R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w}
    {ctx : AtomSep.SepProp}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsym : findSymbolAddr? img sym = some entry)
    (hnoSvc : RxNoSvc img)
    (hnoMsr : RxNoMsrTpidr img)
    (hctx : ∀ m, ElfCodeLoaded img m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom img) ⊢ |==> ctx)
    (hspec : ∀ s0 : State, FnEntry img entry io stk s0 →
      ∃ abiSpec : AtomSep.AbiSpec,
        abiSpec.stackNeed ≤ stk ∧
        AtomSep.AbiCallOk (fun _ => False) entry ctx abiSpec ∧
        (∀ rb', AtomSep.SepNoStop (abiSpec.post (AtomSep.MachineRegs.ofState s0) rb')) ∧
        (bufSep io s0 ∗ writableSep img ⊢ |==> abiSpec.pre (AtomSep.MachineRegs.ofState s0)) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (abiSpec.post (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf)) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (inBufs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (inBufs io s0) r w)))
    (hfRet : io.fRet = [] := by rfl) :
    FnSide elfBytes sym io stk G R := by
  refine fnSideFull_of_abiCallOk hparse hsym hnoSvc hnoMsr hctx fun s0 he => ?_
  obtain ⟨abiSpec, hcap, habi, hns, hpre, hpost⟩ := hspec s0 he
  refine ⟨abiSpec, hcap, habi, hns, hpre, fun sf hp hpc hrun hcs hhold => ?_⟩
  obtain ⟨ho, hi, hv⟩ := hpost sf hp hpc hrun hcs hhold
  exact ⟨ho, hi, hv, fun v w hm => by simp [hfRet] at hm⟩

/-- Convenience wrapper around `fnSide_of_abiCallOk` discharging `RxNoSvc` and `RxNoMsrTpidr`
    directly via `fastCheckRxNoSvcNoMsrTpidr elfBytes = true`. -/
theorem fnSide_of_abiCallOk_fast
    {elfBytes : List (BitVec 8)} {img : ElfImage} {sym : String} {entry : BitVec 64}
    {io : FnIO} {stk : Nat}
    {G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8)}
    {R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w}
    {ctx : AtomSep.SepProp}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsym : findSymbolAddr? img sym = some entry)
    (hfast : fastCheckRxNoSvcNoMsrTpidr elfBytes = true)
    (hctx : ∀ m, ElfCodeLoaded img m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom img) ⊢ |==> ctx)
    (hspec : ∀ s0 : State, FnEntry img entry io stk s0 →
      ∃ abiSpec : AtomSep.AbiSpec,
        abiSpec.stackNeed ≤ stk ∧
        AtomSep.AbiCallOk (fun _ => False) entry ctx abiSpec ∧
        (∀ rb', AtomSep.SepNoStop (abiSpec.post (AtomSep.MachineRegs.ofState s0) rb')) ∧
        (bufSep io s0 ∗ writableSep img ⊢ |==> abiSpec.pre (AtomSep.MachineRegs.ofState s0)) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (abiSpec.post (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf)) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (inBufs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (inBufs io s0) r w)))
    (hfRet : io.fRet = [] := by rfl) :
    FnSide elfBytes sym io stk G R :=
  let hrx := rxNoSvcNoMsrTpidr_of_fastCheck hparse hfast
  fnSide_of_abiCallOk hparse hsym hrx.1 hrx.2 hctx hspec hfRet

end

end Equivalence
