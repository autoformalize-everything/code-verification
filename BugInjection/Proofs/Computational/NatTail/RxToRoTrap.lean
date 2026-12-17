/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Process.StaticCarve
public import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid

/-!
# `Perm.rx → Perm.ro` Non-Execution Trap & `SampleNTT` Exclusion (`NatTail.RxToRoTrap`)

Thin compatibility wrapper over `Tier1b.StripExecAvoid` providing `MemRxToRo`, `StateRxToRo`,
`maskElfRo`, `processRunsTo_ro_transfer`, `steps_of_frozen_{mov,branch}`, and unmasked
segment-range `memPool` equalities.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.RxToRoTrap

open Arm64
open Arm64.Process (
  ElfImage ProcessInputs ProcessOutcome ProcessRunsTo
  regionAlignedValid regionsDisjointAndAligned
)
open AtomSep (addrRangeDom memPool)
open AtomSep.Process (staticRangeDom)
open BugInjection.Proofs.Computational.Tier1b.StripExecAvoid (
  RxWordAt except_ite_err_ok inRange loadCellAt_append regionAlignedValid_of_mem
  rxWordAt_of_steps step_of_b_word step_of_mov_word step_preserves_rx_cell steps_trans
  stripExecCell stripExecElfImage stripExecElfImage_loadState_of_wf
  stripExecElfImage_wellFormed stripExecMem stripExecPerm stripExecState
  stripExec_runsTo_inv
)

/-! ## 1. `MemRxToRo`, `StateRxToRo`, `Aligned4Pred`, and `rangeMask` -/

/-- Memory `m_ro` equals `m` everywhere outside `S`, and on every byte of `S` has
`Perm.ro` where `m` has `Perm.rx` (with identical VM metadata and byte value). -/
@[expose] def MemRxToRo (S : BitVec 64 → Bool) (m_ro m : Memory) : Prop :=
  ∀ a : BitVec 64,
    (S a = false → m_ro.cells a = m.cells a) ∧
    (S a = true → ∃ vm b,
      m_ro.cells a = some (some (Perm.ro, vm), b) ∧
      m.cells a = some (some (Perm.rx, vm), b))

/-- Two machine states are identical on every non-memory field and related by
`MemRxToRo S` on `.mem`. -/
@[expose] def StateRxToRo (S : BitVec 64 → Bool) (s_ro s : State) : Prop :=
  ∃ m, s = { s_ro with mem := m } ∧ MemRxToRo S s_ro.mem m

/-- A byte-address predicate `S` is constant across every 4-byte aligned instruction
word `[pc, pc + 4)`. -/
@[expose] def Aligned4Pred (S : BitVec 64 → Bool) : Prop :=
  ∀ pc : BitVec 64, pc.toNat % 4 = 0 → ∀ k < 4, S (pc + BitVec.ofNat 64 k) = S pc

/-- Half-open address mask `[lo, hi)` matching `staticRangeDom lo hi`. -/
@[expose] def rangeMask (lo hi : Nat) : BitVec 64 → Bool :=
  fun a => decide (lo ≤ a.toNat ∧ a.toNat < hi)

theorem aligned4Pred_rangeMask {lo hi : Nat} (hlo : lo % 4 = 0) (hhi : hi % 4 = 0) :
    Aligned4Pred (rangeMask lo hi) := by
  intro pc hpc k hk
  have hlt : pc.toNat + k < 2 ^ 64 := by have := pc.isLt; omega
  have hadd : (pc + BitVec.ofNat 64 k).toNat = pc.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hlt]
  unfold rangeMask; rw [hadd]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

/-! ## 2. `ProcessRunsTo` Transfer & Non-Execution Theorem -/

/-- Transfer `ProcessRunsTo Program.pureMem s0_ro onExit (fun _ => False)` from the
`.ro`-masked state `s0_ro` back to the unmasked state `s0`, simultaneously proving
that `s0` never reaches any running state with `S u.pc = true`. -/
theorem processRunsTo_ro_transfer {S : BitVec 64 → Bool} {onExit : ProcessOutcome → Prop}
    (_hS4 : Aligned4Pred S) {s0_ro s0 : State}
    (hrel : StateRxToRo S s0_ro s0)
    (hpr : ProcessRunsTo Program.pureMem s0_ro onExit (fun _ => False)) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => False) ∧
      (∀ u, Steps Program.pureMem s0 u → u.status = .Running → S u.pc = false) := by
  rcases hrel with ⟨m, rfl, hm⟩
  have hst : s0_ro = stripExecState S { s0_ro with mem := m } := by
    have hmem : s0_ro.mem = stripExecMem S m := by
      rcases hm0 : s0_ro.mem with ⟨c0⟩
      rcases m with ⟨cm⟩
      unfold stripExecMem stripExecCell; dsimp only; congr 1; funext a
      cases hs : S a
      · simpa [hm0] using (hm a).1 hs
      · obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
        rw [hm0] at h1; dsimp only at h1 h2; rw [h1, h2]; rfl
    unfold stripExecState; dsimp only; rw [← hmem]
  rw [hst] at hpr
  have hall0 : ∀ a, S a = true → m.perm a = some Perm.rx := fun a hs => by
    obtain ⟨_, _, _, h2⟩ := (hm a).2 hs; simp [Mem.perm, h2]
  obtain ⟨hruns, havoid⟩ := stripExec_runsTo_inv
    (Inv := fun mem => ∀ a, S a = true → mem.perm a = some Perm.rx)
    (fun _ h a hs _ => h a hs)
    (fun s s' hstep h a hs => by
      have hc := step_preserves_rx_cell hstep (h a hs)
      unfold Mem.perm; rw [hc]; exact h a hs)
    hall0 hpr
  exact ⟨hruns, fun u hu hru => by simpa using (havoid u hu hru).2 0 (by decide)⟩

/-! ## 3. Frozen Thunk Stepping (`mov` and `b`) -/

private theorem rxWordAt_of_leBytes32 {m : Memory} {pc : BitVec 64} {w : BitVec 32}
    (hal : pc.toNat % 4 = 0)
    (hbytes : ∀ k < 4,
      m.perm (pc + BitVec.ofNat 64 k) = some Perm.rx ∧
      m.read8 (pc + BitVec.ofNat 64 k) = (leBytes32 w)[k]!) :
    RxWordAt m pc w := by
  refine ⟨hal, fun k hk => (hbytes k hk).1, ?_⟩
  unfold Mem.read32
  rw [(hbytes 0 (by decide)).2, (hbytes 1 (by decide)).2,
      (hbytes 2 (by decide)).2, (hbytes 3 (by decide)).2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [leBytes32, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

/-- Step reachability across a frozen 64-bit register `mov rd, rm` (`orr rd, xzr, rm`)
word, advancing `pc` by `4` while keeping `.status = .Running`. -/
theorem steps_of_frozen_mov {s0 u : State} {pc : BitVec 64} {w : BitVec 32} {rd rm : Reg}
    (hsteps : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = pc)
    (hal : pc.toNat % 4 = 0)
    (hbytes : ∀ k < 4,
      s0.mem.perm (pc + BitVec.ofNat 64 k) = some Perm.rx ∧
      s0.mem.read8 (pc + BitVec.ofNat 64 k) = (leBytes32 w)[k]!)
    (hdec : decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    ∃ u', Steps Program.pureMem s0 u' ∧ u'.status = .Running ∧ u'.pc = pc + 4#64 := by
  have hrx := hpc ▸ rxWordAt_of_steps hsteps (rxWordAt_of_leBytes32 hal hbytes)
  obtain ⟨u', hst, hru', hpc', _⟩ := step_of_mov_word hrun hrx hdec
  exact ⟨u', steps_trans hsteps (Steps.step hst (Steps.refl _)), hru', hpc ▸ hpc'⟩

/-- Step reachability across a frozen unconditional branch `b off` word, jumping to
`pc + off` while keeping `.status = .Running`. -/
theorem steps_of_frozen_branch {s0 u : State} {pc off : BitVec 64} {w : BitVec 32}
    (hsteps : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = pc)
    (hal : pc.toNat % 4 = 0)
    (hbytes : ∀ k < 4,
      s0.mem.perm (pc + BitVec.ofNat 64 k) = some Perm.rx ∧
      s0.mem.read8 (pc + BitVec.ofNat 64 k) = (leBytes32 w)[k]!)
    (hdec : decode w = some (.b off)) :
    ∃ u', Steps Program.pureMem s0 u' ∧ u'.status = .Running ∧ u'.pc = pc + off := by
  have hrx := hpc ▸ rxWordAt_of_steps hsteps (rxWordAt_of_leBytes32 hal hbytes)
  obtain ⟨u', hst, hru', hpc'⟩ := step_of_b_word hrun hrx hdec
  exact ⟨u', steps_trans hsteps (Steps.step hst (Steps.refl _)), hru', hpc ▸ hpc'⟩

/-! ## 4. `ElfImage` Segment Masking `maskElfRo` & Segment-Range `memPool` Equality -/

/-- Replace the `.text` sub-range `[lo, hi)` of `img` with `Perm.ro` while keeping
every other field (`entry`, `phdrVaddr`, `phent`, `phnum`, `brkStart`, `symbols`)
identical. -/
@[expose] def maskElfRo (lo hi : Nat) (img : ElfImage) : ElfImage :=
  stripExecElfImage lo hi img

/-- `maskElfRo lo hi img` preserves `ElfImage.WellFormed` whenever `lo` and `hi` are
page-aligned and `[lo, hi)` does not intersect the 4-byte entry instruction `[entry, entry + 4)`. -/
theorem maskElfRo_wellFormed {lo hi : Nat} {img : ElfImage}
    (hwf : img.WellFormed = true)
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0)
    (hentry_out : img.entry.toNat + 4 ≤ lo ∨ hi ≤ img.entry.toNat) :
    (maskElfRo lo hi img).WellFormed = true :=
  stripExecElfImage_wellFormed hlo hhi hwf (by
    unfold inRange; simp only [decide_eq_false_iff_not]; omega)

private theorem loadCellAt_mem_rx {rs : List Snapshot.Region}
    (hdisj : regionsDisjointAndAligned rs = true)
    {r : Snapshot.Region} (hr : r ∈ rs) (hrx : r.perm = Perm.rx)
    {a : BitVec 64} (hlo : r.start.toNat ≤ a.toNat) (hhi : a.toNat < r.start.toNat + r.bytes.length) :
    ∃ vm b, Snapshot.loadCellAt rs a = some (some (Perm.rx, vm), b) := by
  induction rs with
  | nil => cases hr
  | cons x xs ih =>
    have hvx := regionAlignedValid_of_mem hdisj List.mem_cons_self
    have hvx' := hvx; unfold regionAlignedValid Arm64.Process.regionAlignedValidFor at hvx'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvx'
    have hlim : Arm64.Process.arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := rfl
    have hdiffX : (a - x.start).toNat < x.bytes.length ↔
        x.start.toNat ≤ a.toNat ∧ a.toNat < x.start.toNat + x.bytes.length := by
      rw [BitVec.toNat_sub]; omega
    rcases List.mem_cons.mp hr with rfl | hr'
    · unfold Snapshot.loadCellAt; simp only [List.findSome?_cons]
      have hlt := hdiffX.mpr ⟨hlo, hhi⟩
      simp only [hlt, ↓reduceDIte, hrx]; exact ⟨_, _, rfl⟩
    · cases xs with
      | nil => cases hr'
      | cons y ys =>
        simp only [regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor,
          Bool.and_eq_true, decide_eq_true_eq] at hdisj
        have hgap_all : ∀ q ∈ y :: ys, x.start.toNat + x.bytes.length ≤ q.start.toNat := by
          have hord : ∀ (l : List Snapshot.Region), regionsDisjointAndAligned l = true →
              ∀ m, (∀ h0, l.head? = some h0 → m ≤ h0.start.toNat) →
              ∀ q ∈ l, m ≤ q.start.toNat := fun l => by
            induction l with
            | nil => intro _ _ _ _ hq; cases hq
            | cons z zs ihz =>
              intro hz m hm q hq
              have hzm := hm z rfl
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hzm
              · cases zs with
                | nil => cases hq'
                | cons w ws =>
                  simp only [regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor,
                    Bool.and_eq_true, decide_eq_true_eq] at hz
                  exact ihz hz.2 (z.start.toNat + z.bytes.length)
                    (fun _ h0 => by cases h0; exact hz.1.2) q hq' |> Nat.le_trans (by omega)
          exact hord (y :: ys) hdisj.2 (x.start.toNat + x.bytes.length)
            (fun _ h0 => by cases h0; exact hdisj.1.2)
        have hxr := hgap_all r hr'
        have hnotX : ¬((a - x.start).toNat < x.bytes.length) := fun hc => by
          have := hdiffX.mp hc; omega
        unfold Snapshot.loadCellAt; simp only [List.findSome?_cons, hnotX, ↓reduceDIte]
        exact ih hdisj.2 hr'

/-- `maskElfRo lo hi img` loads to a state `s0_ro` related to `s0` by
`StateRxToRo (rangeMask lo hi) s0_ro s0`. -/
theorem maskElfRo_loadState {lo hi : Nat} {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State} (hload : img.loadState inputs = .ok s0)
    (hwf_ro : (maskElfRo lo hi img).WellFormed = true)
    (hcover : ∃ r ∈ img.segments, r.perm = Perm.rx ∧ r.start.toNat < lo ∧ lo < hi ∧
      hi < r.start.toNat + r.bytes.length) :
    ∃ s0_ro, (maskElfRo lo hi img).loadState inputs = .ok s0_ro ∧
      StateRxToRo (rangeMask lo hi) s0_ro s0 := by
  have hload_ro := stripExecElfImage_loadState_of_wf hload hwf_ro
  refine ⟨stripExecState (inRange lo hi) s0, hload_ro, s0.mem, by cases s0; rfl, ?_⟩
  have hload' := hload
  unfold ElfImage.loadState at hload'; dsimp only [bind, Except.bind, pure, Except.pure] at hload'
  obtain ⟨hwfN, hload'⟩ := except_ite_err_ok hload'
  have hwf : img.WellFormed = true := by simpa using hwfN
  have hdisj : regionsDisjointAndAligned img.segments = true := by
    unfold ElfImage.WellFormed ElfImage.WellFormedFor at hwf; simp only [Bool.and_eq_true] at hwf; exact hwf.1.1.1.2
  have hload' := (except_ite_err_ok (except_ite_err_ok hload').2).2
  cases hstack : Arm64.Process.buildInitialStack img inputs with
  | error _ => rw [hstack] at hload'; cases hload'
  | ok pr =>
    rcases pr with ⟨sp, stackReg⟩; rw [hstack] at hload'
    have hload' := (except_ite_err_ok (except_ite_err_ok hload').2).2
    cases hload'
    obtain ⟨r, hr_mem, hr_rx, hr_lo, _, hr_hi⟩ := hcover
    intro a
    have hmask_eq : inRange lo hi a = rangeMask lo hi a := rfl
    constructor
    · intro hs
      unfold stripExecState stripExecMem stripExecCell; dsimp only
      rw [hmask_eq, hs]; rfl
    · intro hs
      have ha : lo ≤ a.toNat ∧ a.toNat < hi := by
        unfold rangeMask at hs; exact of_decide_eq_true hs
      obtain ⟨vm, b, hcell_seg⟩ := loadCellAt_mem_rx hdisj hr_mem hr_rx (a := a) (by omega) (by omega)
      have hcell_base : Snapshot.loadCellAt (img.segments ++ [stackReg]) a = some (some (Perm.rx, vm), b) := by
        rw [loadCellAt_append, hcell_seg]
      have hmapZero : ∀ (base : BitVec 64) (len : Nat),
          ((⟨Snapshot.loadCellAt (img.segments ++ [stackReg])⟩ : Memory).mapZero base len).cells a =
            some (some (Perm.rx, vm), b) := fun base len => by
        unfold Mem.mapZero; dsimp only
        have hm : (Mem.perm ⟨Snapshot.loadCellAt (img.segments ++ [stackReg])⟩ a).mapped = true := by
          unfold Mem.perm; dsimp only; rw [hcell_base]; rfl
        simp only [hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcell_base]
      refine ⟨vm, b, ?_, hmapZero _ _⟩
      unfold stripExecState stripExecMem stripExecCell; dsimp only
      rw [hmask_eq, hs, hmapZero]; rfl

private theorem staticRangeDom_eq_addrRangeDom (addr : BitVec 64) (len : Nat)
    (hbnd : addr.toNat + len ≤ 2 ^ 64) :
    staticRangeDom addr.toNat (addr.toNat + len) = addrRangeDom addr len := by
  funext a; apply Bool.eq_iff_iff.mpr
  simp only [staticRangeDom, addrRangeDom, decide_eq_true_eq, BitVec.toNat_sub]
  have := a.isLt; have := addr.isLt; omega

private theorem memPool_staticRange_eq_aux {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (bs : List (BitVec 8))
    (_hbnd : addr.toNat + bs.length ≤ 2 ^ 64) (p : Perm)
    (hdisj : ∀ i < bs.length, S (addr + BitVec.ofNat 64 i) = false)
    (hp : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some p ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    ∀ i (hi : i < bs.length),
      m_ro.perm (addr + BitVec.ofNat 64 i) = some p ∧
      m_ro.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m_ro.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := fun i hi => by
  have hc := (hm (addr + BitVec.ofNat 64 i)).1 (hdisj i hi)
  obtain ⟨h1, h2, h3⟩ := hp i hi
  exact ⟨by simpa [Mem.perm, hc] using h1, by simpa [Mem.isLazyFree, hc] using h2,
    by simpa [Mem.read8, hc] using h3⟩

/-- If `MemRxToRo S m_ro m` and `[addr, addr + bs.length)` lies outside `S` and is
uniformly `Perm.rx` (non-lazy-free, reading `bs`) in `m`, then `memPool m_ro` and
`memPool m` are literally equal on `staticRangeDom addr.toNat (addr.toNat + bs.length)`. -/
theorem memPool_staticRange_eq_rx {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : addr.toNat + bs.length ≤ 2 ^ 64)
    (hdisj : ∀ i < bs.length, S (addr + BitVec.ofNat 64 i) = false)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m_ro (staticRangeDom addr.toNat (addr.toNat + bs.length)) =
      memPool m (staticRangeDom addr.toNat (addr.toNat + bs.length)) := by
  rw [staticRangeDom_eq_addrRangeDom addr bs.length hbnd]
  exact (AtomSep.memPool_range_rx m_ro addr bs (by omega)
    (memPool_staticRange_eq_aux hm addr bs hbnd Perm.rx hdisj hrx)).trans
    (AtomSep.memPool_range_rx m addr bs (by omega) hrx).symm

/-- `Perm.ro` analogue of `memPool_staticRange_eq_rx`. -/
theorem memPool_staticRange_eq_ro {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : addr.toNat + bs.length ≤ 2 ^ 64)
    (hdisj : ∀ i < bs.length, S (addr + BitVec.ofNat 64 i) = false)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m_ro (staticRangeDom addr.toNat (addr.toNat + bs.length)) =
      memPool m (staticRangeDom addr.toNat (addr.toNat + bs.length)) := by
  rw [staticRangeDom_eq_addrRangeDom addr bs.length hbnd]
  exact (AtomSep.memPool_range_ro m_ro addr bs (by omega)
    (memPool_staticRange_eq_aux hm addr bs hbnd Perm.ro hdisj hro)).trans
    (AtomSep.memPool_range_ro m addr bs (by omega) hro).symm

/-- `Perm.rw` analogue of `memPool_staticRange_eq_rx`. -/
theorem memPool_staticRange_eq_rw {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : addr.toNat + bs.length ≤ 2 ^ 64)
    (hdisj : ∀ i < bs.length, S (addr + BitVec.ofNat 64 i) = false)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m_ro (staticRangeDom addr.toNat (addr.toNat + bs.length)) =
      memPool m (staticRangeDom addr.toNat (addr.toNat + bs.length)) := by
  rw [staticRangeDom_eq_addrRangeDom addr bs.length hbnd]
  exact (AtomSep.memPool_range_rw m_ro addr bs (by omega)
    (memPool_staticRange_eq_aux hm addr bs hbnd Perm.rw hdisj hrw)).trans
    (AtomSep.memPool_range_rw m addr bs (by omega) hrw).symm

end BugInjection.Proofs.Computational.NatTail.RxToRoTrap
