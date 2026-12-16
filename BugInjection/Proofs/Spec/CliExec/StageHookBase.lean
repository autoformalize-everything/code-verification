/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.GroundDefs
public import ProofLib.Logic.Core
public import ProofLib.Logic.ABI
public import ProofLib.Arm64.FastExec.HoareHookBridge

/-!
# Shared `StepReaches` Hook Infrastructure (`StageHookBase`)

Common address-range predicates (`inRange`, `stackRange`, `WritableRange`, `ReadableBytes`),
the unified `Arm64.State`-level post-state invariant `StageHookPost`, list-based RW/RO
`GroundHeap` combinators (`rwListHeap`, `roListHeap`), and generic `StepReaches` bridges
(`reaches_slices_stepReaches`, `abiCallOk_slices_stepReaches`, `abiCallOk_sret_stepReaches`)
shared across `Stage1HookRules`, `Stage2aHookRules`, and `Stage2bHookRules`.
-/

public section

namespace Symbolic.BugInjection.Proofs.CliExec.StageHookBase

open Arm64
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Entails GroundCell GroundHeap GroundHoldsAt
  GroundHoldsExact MachineRegs Reaches SepNoStop SepProp SigStateInvState StackBelow
  UserVaMappedMem bupd_frame_r bupd_mono bupd_sepConj emp memPool ptsTo ptsToUninit
  ptsTo_uninit_of_full pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_elim_left
  sepConj_elim_right sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right tpidrOwn
)
open ProofLib.Arm64.FastExec (
  MaskedPostRel NoSvcInMem abiCallOk_stepReaches_nosvc_exact carveTree_masked_carve
  ghPtsToRo ghPtsToRo_matches ghPtsToRo_phys_dom ghPtsToRw ghPtsToRw_matches ghPtsToRw_phys_dom
  groundHeap_matches_maskMem_of_dom groundHoldsAt_ptsTo_discarded_read8
  groundHoldsAt_ptsTo_full_readBytes maskMem reaches_stepReaches_nosvc_exact stepReaches_mono
)

/-! ## 1. Address Ranges, Memory Predicates, & Unified `StageHookPost` -/

/-- Half-open virtual-address range `[base, base + len)` (modulo `2 ^ 64`). -/
@[expose] def inRange (base : BitVec 64) (len : Nat) (a : BitVec 64) : Bool :=
  decide ((a - base).toNat < len)

/-- Downward-growing AAPCS64 stack range `[sp - cap, sp)`. -/
@[expose] def stackRange (sp : BitVec 64) (cap : Nat) (a : BitVec 64) : Bool :=
  inRange (sp - BitVec.ofNat 64 cap) cap a

/-- `[base, base + len)` is mapped `Perm.rw` and non-`lazyFree`. -/
@[expose] def WritableRange (m : Memory) (base : BitVec 64) (len : Nat) : Prop :=
  ∀ i, i < len →
    m.perm (base + BitVec.ofNat 64 i) = some Perm.rw ∧
    m.isLazyFree (base + BitVec.ofNat 64 i) = false

/-- `[base, base + bs.length)` is readable (`r = true`, non-`lazyFree`), non-executable outside
    `frozenDom`, and holds bytes `bs`. Supports `Perm.rw`, `Perm.ro`, and frozen `Perm.rx` inputs. -/
@[expose] def ReadableBytes (m : Memory) (frozenDom : BitVec 64 → Bool)
    (base : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ i (hi : i < bs.length),
    (m.perm (base + BitVec.ofNat 64 i)).r = true ∧
    ((m.perm (base + BitVec.ofNat 64 i)).x = false ∨
      frozenDom (base + BitVec.ofNat 64 i) = true) ∧
    m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
    m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi

/-- Common `Arm64.State`-level post-state invariants guaranteed by verified Stage-1, Stage-2a,
    and Stage-2b hook transitions landing at `nextPc`. -/
structure StageHookPost (writableDom : BitVec 64 → Bool) (nextPc : BitVec 64)
    (s0 sf : State) : Prop where
  status_eq : sf.status = .Running
  pc_eq : sf.pc = nextPc
  os_eq : sf.os = s0.os
  tpidrEl0_eq : sf.tpidrEl0 = s0.tpidrEl0
  excl_suffix : sf.exclFails <:+ s0.exclFails
  calleeSaved : CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf)
  userVaMapped : UserVaMappedMem sf.mem
  sigStateInv : SigStateInvState sf
  mem_outside : ∀ a, writableDom a = false → sf.mem.cells a = s0.mem.cells a
  mem_perm : ∀ a, sf.mem.perm a = s0.mem.perm a
  mem_anon : ∀ a, sf.mem.isAnon a = s0.mem.isAnon a
  mem_lazyFree : ∀ a, sf.mem.isLazyFree a = s0.mem.isLazyFree a
  keepsFrozen : s0.mem.KeepsFrozen sf.mem

namespace StageHookPost

theorem mem_nlf {w npc s0 sf} (h : StageHookPost w npc s0 sf)
    (a : BitVec 64) (h0 : s0.mem.isLazyFree a = false) : sf.mem.isLazyFree a = false := by
  rw [h.mem_lazyFree a]; exact h0

theorem fs_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) : sf.fs = s0.fs :=
  congrArg (fun os => os.fs) h.os_eq

theorem trace_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) : sf.trace = s0.trace :=
  congrArg (fun os => os.trace) h.os_eq

theorem brk_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) : sf.brk = s0.brk :=
  congrArg (fun os => os.brk) h.os_eq

theorem brkStart_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) :
    sf.brkStart = s0.brkStart :=
  congrArg (fun os => os.brkStart) h.os_eq

theorem physMemAvail_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) :
    sf.physMemAvail = s0.physMemAvail :=
  congrArg (fun os => os.physMemAvail) h.os_eq

theorem sigActions_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) :
    sf.sigActions = s0.sigActions :=
  congrArg (fun os => os.sigActions) h.os_eq

theorem sigAltStack_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) :
    sf.sigAltStack = s0.sigAltStack :=
  congrArg (fun os => os.sigAltStack) h.os_eq

theorem sigMask_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) : sf.sigMask = s0.sigMask :=
  congrArg (fun os => os.sigMask) h.os_eq

theorem sigPending_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) :
    sf.sigPending = s0.sigPending :=
  congrArg (fun os => os.sigPending) h.os_eq

theorem sp_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) : sf.sp = s0.sp :=
  h.calleeSaved.sp_eq

theorem exclFails_eq_of_nil {w npc s0 sf} (h : StageHookPost w npc s0 sf)
    (hnil : s0.exclFails = []) : sf.exclFails = s0.exclFails := by
  obtain ⟨_, hpre⟩ := h.excl_suffix
  rw [hnil] at hpre ⊢
  exact (List.append_eq_nil_iff.mp hpre).2

theorem read8_outside {w npc s0 sf} (h : StageHookPost w npc s0 sf)
    {a : BitVec 64} (ha : w a = false) : sf.mem.read8 a = s0.mem.read8 a := by
  simp only [Mem.read8, h.mem_outside a ha]

theorem vmMeta_eq {w npc s0 sf} (h : StageHookPost w npc s0 sf) (a : BitVec 64) :
    sf.mem.vmMeta a = s0.mem.vmMeta a := by
  have hp := h.mem_perm a
  have h1 := h.mem_anon a
  have h2 := h.mem_lazyFree a
  unfold Mem.perm at hp; unfold Mem.isAnon at h1; unfold Mem.isLazyFree at h2; unfold Mem.vmMeta
  cases hsf : sf.mem.cells a with
  | none =>
    cases hs0 : s0.mem.cells a with
    | none => rfl
    | some v0 =>
      rcases v0 with ⟨p0, _⟩
      cases p0 with
      | none => rfl
      | some _ => simp [hsf, hs0] at hp
  | some vf =>
    rcases vf with ⟨pf, _⟩
    cases hs0 : s0.mem.cells a with
    | none =>
      cases pf with
      | none => rfl
      | some _ => simp [hsf, hs0] at hp
    | some v0 =>
      rcases v0 with ⟨p0, _⟩
      cases pf with
      | none =>
        cases p0 with
        | none => rfl
        | some _ => simp [hsf, hs0] at hp
      | some pmf =>
        cases p0 with
        | none => simp [hsf, hs0] at hp
        | some pm0 =>
          rcases pmf with ⟨_, ⟨_, _⟩⟩; rcases pm0 with ⟨_, ⟨_, _⟩⟩
          simp [hsf, hs0] at h1 h2 ⊢
          exact ⟨h2, h1⟩

theorem mono_writable {w1 w2 npc s0 sf} (hw : ∀ a, w1 a = true → w2 a = true)
    (h : StageHookPost w1 npc s0 sf) : StageHookPost w2 npc s0 sf where
  status_eq := h.status_eq
  pc_eq := h.pc_eq
  os_eq := h.os_eq
  tpidrEl0_eq := h.tpidrEl0_eq
  excl_suffix := h.excl_suffix
  calleeSaved := h.calleeSaved
  userVaMapped := h.userVaMapped
  sigStateInv := h.sigStateInv
  mem_outside := fun a hnw2 => h.mem_outside a (by
    cases hw1 : w1 a with
    | false => rfl
    | true => rw [hw a hw1] at hnw2; cases hnw2)
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_lazyFree := h.mem_lazyFree
  keepsFrozen := h.keepsFrozen

/-- Package `StageHookPost` as a `ProofLib.Arm64.FastExec.MaskedPostRel` for direct consumption
    by `ProofLib.Arm64.FastExec.State.applyHookReturn_agrees_of_maskedPostRel`. -/
theorem toMaskedPostRel {w npc s0 sf} (h : StageHookPost w npc s0 sf)
    (keepDom : BitVec 64 → Bool := fun _ => true) :
    MaskedPostRel keepDom w s0 sf { sf with mem := maskMem sf.mem keepDom } where
  sub_eq := rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keepsFrozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

end StageHookPost

/-! ## 2. Arithmetic, `readBytes`, & `ReadableBytes` Helpers -/

theorem bv64_add_sub_toNat (base a : BitVec 64) :
    base + BitVec.ofNat 64 (a - base).toNat = a := by
  have h : BitVec.ofNat 64 (a - base).toNat = a - base := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [h]; bv_omega

theorem bv64_add_ofNat_sub (base : BitVec 64) {i : Nat} (hi : i < 2 ^ 64) :
    ((base + BitVec.ofNat 64 i) - base).toNat = i := by
  have h : (base + BitVec.ofNat 64 i) - base = BitVec.ofNat 64 i := by bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem bv64_add_one_add_ofNat (base : BitVec 64) (k : Nat) :
    (base + 1#64) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem inRange_eq_true_iff (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    inRange base len a = true ↔ (a - base).toNat < len :=
  decide_eq_true_iff

theorem inRange_eq_false_iff (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    inRange base len a = false ↔ ¬ (a - base).toNat < len :=
  decide_eq_false_iff_not

theorem inRange_one_iff (base a : BitVec 64) : inRange base 1 a = true ↔ a = base := by
  rw [inRange_eq_true_iff]
  constructor
  · intro h
    have h0 : (a - base).toNat = 0 := by omega
    have hsub : a - base = 0#64 := BitVec.eq_of_toNat_eq h0
    bv_omega
  · intro h; subst h; simp

theorem inRange_iff_noWrap {base : BitVec 64} {len : Nat}
    (hnoWrap : base.toNat + len ≤ 2 ^ 64) (a : BitVec 64) :
    inRange base len a = true ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  rw [inRange_eq_true_iff]
  have ha := a.isLt
  have hb := base.isLt
  have hsub : (a - base).toNat = (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 :=
    BitVec.toNat_sub a base
  constructor
  · intro h
    rw [hsub] at h
    by_cases hle : base.toNat ≤ a.toNat
    · have hmod : (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 = a.toNat - base.toNat := by omega
      rw [hmod] at h; omega
    · have hmod : (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - base.toNat + a.toNat := by
        omega
      rw [hmod] at h; omega
  · intro ⟨hle, hlt⟩
    rw [hsub]
    have hmod : (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 = a.toNat - base.toNat := by omega
    rw [hmod]; omega

theorem stackRange_iff {sp : BitVec 64} {cap : Nat} (hcap : cap ≤ sp.toNat) (a : BitVec 64) :
    stackRange sp cap a = true ↔ sp.toNat - cap ≤ a.toNat ∧ a.toNat < sp.toNat := by
  unfold stackRange
  have hsp := sp.isLt
  have hcap_lt : cap < 2 ^ 64 := by omega
  have hbase : (sp - BitVec.ofNat 64 cap).toNat = sp.toNat - cap := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]; omega
  rw [inRange_iff_noWrap (by omega), hbase]
  omega

theorem readBytes_length (m : Memory) :
    ∀ (n : Nat) (base : BitVec 64), (m.readBytes base n).length = n
  | 0, _ => rfl
  | n + 1, base => by simp only [Mem.readBytes, List.length_cons, readBytes_length m n]

theorem readBytes_getElem (m : Memory) :
    ∀ (n : Nat) (base : BitVec 64) (i : Nat) (hi : i < n),
      (m.readBytes base n)[i]'(by rw [readBytes_length]; exact hi) =
        m.read8 (base + BitVec.ofNat 64 i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, base, 0, _ => by simp [Mem.readBytes]
  | n + 1, base, i + 1, hi => by
    simp only [Mem.readBytes, List.getElem_cons_succ]
    rw [readBytes_getElem m n (base + 1#64) i (Nat.lt_of_succ_lt_succ hi), bv64_add_one_add_ofNat]

theorem leBytes32_read32_eq_readBytes4 (m : Memory) (base : BitVec 64) :
    Arm64.leBytes32 (m.read32 base) = m.readBytes base 4 := by
  have hb0 : base + 0#64 = base := by bv_omega
  have hb1 : base + 1#64 + 1#64 = base + 2#64 := by bv_omega
  have hb2 : base + 2#64 + 1#64 = base + 3#64 := by bv_omega
  simp only [Arm64.leBytes32, Mem.read32, Mem.readBytes, hb0, hb1, hb2]
  generalize m.read8 base = b0
  generalize m.read8 (base + 1#64) = b1
  generalize m.read8 (base + 2#64) = b2
  generalize m.read8 (base + 3#64) = b3
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getElem_eq; intro i hi)
  · simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_append, hi, ↓reduceIte]
    rfl
  · have h1 : ¬ (8 + i < 8) := by omega
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, h1, Nat.add_sub_cancel_left,
      hi, ↓reduceIte]
    rfl
  · have h1 : ¬ (16 + i < 8) := by omega
    have h2 : ¬ (16 + i - 8 < 8) := by omega
    have h3 : 16 + i - 8 - 8 < 8 := by omega
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, h1, h2, h3, ↓reduceIte]
    rw [show 16 + i - 8 - 8 = i by omega]; rfl
  · have h1 : ¬ (24 + i < 8) := by omega
    have h2 : ¬ (24 + i - 8 < 8) := by omega
    have h3 : ¬ (24 + i - 8 - 8 < 8) := by omega
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, h1, h2, h3, ↓reduceIte]
    rw [show 24 + i - 8 - 8 - 8 = i by omega]; rfl

theorem ReadableBytes.of_nonExec {m : Memory} {frozenDom : BitVec 64 → Bool}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i (hi : i < bs.length),
      (m.perm (base + BitVec.ofNat 64 i)).r = true ∧
      (m.perm (base + BitVec.ofNat 64 i)).x = false ∧
      m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi) :
    ReadableBytes m frozenDom base bs :=
  fun i hi => let ⟨hr, hx, hnlf, hb⟩ := h i hi; ⟨hr, Or.inl hx, hnlf, hb⟩

theorem ReadableBytes.of_rw {m : Memory} {frozenDom : BitVec 64 → Bool}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (hw : WritableRange m base bs.length)
    (hbs : m.readBytes base bs.length = bs) :
    ReadableBytes m frozenDom base bs := by
  intro i hi
  obtain ⟨hp, hnlf⟩ := hw i hi
  have hrb := readBytes_getElem m bs.length base i hi
  have hb : m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi := by
    rw [← hrb]; congr 1
  exact ⟨by rw [hp]; rfl, Or.inl (by rw [hp]; rfl), hnlf, hb⟩

theorem ReadableBytes.of_ro {m : Memory} {frozenDom : BitVec 64 → Bool}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i (hi : i < bs.length),
      m.perm (base + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi) :
    ReadableBytes m frozenDom base bs :=
  fun i hi =>
    let ⟨hp, hnlf, hb⟩ := h i hi
    ⟨by rw [hp]; rfl, Or.inl (by rw [hp]; rfl), hnlf, hb⟩

theorem ReadableBytes.of_frozen {m : Memory} {frozenDom : BitVec 64 → Bool}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (hfrozen : ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hin : ∀ i, i < bs.length → frozenDom (base + BitVec.ofNat 64 i) = true)
    (hbs : ∀ i (hi : i < bs.length), m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi) :
    ReadableBytes m frozenDom base bs := by
  intro i hi
  have hf := hin i hi
  obtain ⟨hp, hnlf⟩ := hfrozen _ hf
  have hr : (m.perm (base + BitVec.ofNat 64 i)).r = true := by
    rcases hp with hrx | hro
    · rw [hrx]; rfl
    · rw [hro]; rfl
  exact ⟨hr, Or.inr hf, hnlf, hbs i hi⟩

/-! ## 3. List-Based RW/RO `GroundHeap` Builders & Generic `StepReaches` Bridges -/

/-- Union of half-open address ranges in a writable slice list. -/
@[expose] def rwListDom (rws : List (BitVec 64 × Nat)) (a : BitVec 64) : Bool :=
  rws.any (fun r => inRange r.1 r.2 a)

/-- Union of half-open address ranges in a read-only slice list. -/
@[expose] def roListDom (ros : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64) : Bool :=
  ros.any (fun r => inRange r.1 r.2.length a)

/-- Ground heap for a list of writable slices populated from `m`. -/
@[expose] def rwListHeap (m : Memory) : List (BitVec 64 × Nat) → GroundHeap
  | [] => GroundHeap.empty
  | (addr, len) :: rest => (ghPtsToRw addr (m.readBytes addr len)).union (rwListHeap m rest)

/-- Ground heap for a list of read-only slices. -/
@[expose] def roListHeap : List (BitVec 64 × List (BitVec 8)) → GroundHeap
  | [] => GroundHeap.empty
  | (addr, bs) :: rest => (ghPtsToRo addr bs).union (roListHeap rest)

/-- Separating conjunction of full `ptsTo` assertions for a list of writable slices. -/
@[expose] def rwListSep (m : Memory) : List (BitVec 64 × Nat) → SepProp
  | [] => emp
  | (addr, len) :: rest => ptsTo addr .full (m.readBytes addr len) ∗ rwListSep m rest

/-- Separating conjunction of `.discarded` `ptsTo` assertions for a list of read-only slices. -/
@[expose] def roListSep : List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (addr, bs) :: rest => ptsTo addr .discarded bs ∗ roListSep rest

theorem ptsTo_stack_bupd_stackBelow {sp : BitVec 64} {cap : Nat}
    {stackBs : List (BitVec 8)} (hsp_ge : cap ≤ sp.toNat) (hlen : stackBs.length = cap) :
    ptsTo (sp - BitVec.ofNat 64 cap) .full stackBs ⊢ |==> StackBelow sp cap := by
  unfold StackBelow
  refine Entails.trans (by simpa [hlen] using ptsTo_uninit_of_full (sp - BitVec.ofNat 64 cap) stackBs) ?_
  exact bupd_mono (pure_sepConj_intro_left hsp_ge Entails.rfl)

theorem ptsTo_uninit_of_readBytes (m : Memory) (addr : BitVec 64) (len : Nat) :
    ptsTo addr .full (m.readBytes addr len) ⊢ |==> ptsToUninit addr len := by
  simpa [readBytes_length] using ptsTo_uninit_of_full addr (m.readBytes addr len)

theorem bupd_sep_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)

private theorem ghPtsToRw_readBytes_matches {m : Memory} {addr : BitVec 64} {len : Nat}
    (hw : WritableRange m addr len) :
    (ghPtsToRw addr (m.readBytes addr len)).Matches m := by
  refine ghPtsToRw_matches fun i hi => ?_
  have hi' : i < len := by rwa [readBytes_length] at hi
  obtain ⟨hp, hnlf⟩ := hw i hi'
  exact ⟨(readBytes_getElem m len addr i hi').symm, hp, hnlf⟩

private theorem ghPtsToRo_readable_matches {m : Memory} {frozenDom : BitVec 64 → Bool}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hr : ReadableBytes m frozenDom addr bs) :
    (ghPtsToRo addr bs).Matches m := by
  refine ghPtsToRo_matches fun i hi => ?_
  obtain ⟨hperm, _, hnlf, hb⟩ := hr i hi
  exact ⟨hb, hperm, hnlf⟩

private theorem ghPtsToRw_phys_some_iff {addr : BitVec 64} {bs : List (BitVec 8)}
    {a : BitVec 64} {c : GroundCell}
    (hc : (ghPtsToRw addr bs).phys a = some c) :
    inRange addr bs.length a = true ∧ ∃ b, c = .rw b := by
  have hlt := ghPtsToRw_phys_dom hc
  refine ⟨(inRange_eq_true_iff addr bs.length a).mpr hlt, ?_⟩
  dsimp only [ghPtsToRw] at hc
  simp only [hlt, ↓reduceDIte, Option.some.injEq] at hc
  exact ⟨_, hc.symm⟩

private theorem ghPtsToRw_readBytes_phys_some_iff {m : Memory} {addr : BitVec 64} {len : Nat}
    {a : BitVec 64} {c : GroundCell}
    (hc : (ghPtsToRw addr (m.readBytes addr len)).phys a = some c) :
    inRange addr len a = true ∧ ∃ b, c = .rw b := by
  obtain ⟨hr, hb⟩ := ghPtsToRw_phys_some_iff hc
  rw [readBytes_length] at hr
  exact ⟨hr, hb⟩

private theorem ghPtsToRo_phys_some_iff {addr : BitVec 64} {bs : List (BitVec 8)}
    {a : BitVec 64} {c : GroundCell}
    (hc : (ghPtsToRo addr bs).phys a = some c) :
    inRange addr bs.length a = true ∧ ∃ b, c = .ro b := by
  have hlt := ghPtsToRo_phys_dom hc
  refine ⟨(inRange_eq_true_iff addr bs.length a).mpr hlt, ?_⟩
  dsimp only [ghPtsToRo] at hc
  simp only [hlt, ↓reduceDIte, Option.some.injEq] at hc
  exact ⟨_, hc.symm⟩

private theorem groundHeap_empty_matches (m : Memory) : GroundHeap.empty.Matches m :=
  ⟨(fun _ _ hc => nomatch hc), GroundHeap.empty_ghostValid⟩

private theorem groundHeap_union_phys_some {h1 h2 : GroundHeap} {a : BitVec 64} {c : GroundCell}
    (hc : (h1.union h2).phys a = some c) :
    h1.phys a = some c ∨ h2.phys a = some c := by
  dsimp only [GroundHeap.union] at hc
  cases h1a : h1.phys a with
  | none => simp only [h1a] at hc; exact Or.inr hc
  | some _ => simp only [h1a] at hc; exact Or.inl (by simp [hc])

private theorem groundHeap_union_auth_none {h1 h2 : GroundHeap}
    (h1a : ∀ γ, h1.auth γ = none) (h2a : ∀ γ, h2.auth γ = none) :
    ∀ γ, (h1.union h2).auth γ = none := fun γ => by
  simp [GroundHeap.union, h1a γ, h2a γ]

private theorem groundHeap_union_frag_none {h1 h2 : GroundHeap}
    (h1f : ∀ γ k, h1.frag γ k = none) (h2f : ∀ γ k, h2.frag γ k = none) :
    ∀ γ k, (h1.union h2).frag γ k = none := fun γ k => by
  simp [GroundHeap.union, h1f γ k, h2f γ k]

private theorem groundHeap_disjoint_of_matches_phys
    {h1 h2 : GroundHeap} {m : Memory}
    (hm1 : h1.Matches m) (hm2 : h2.Matches m)
    (ha1 : ∀ γ, h1.auth γ = none) (hf1 : ∀ γ k, h1.frag γ k = none)
    (ha2 : ∀ γ, h2.auth γ = none) (_hf2 : ∀ γ k, h2.frag γ k = none)
    (honly1 : ∀ a c, h1.phys a = some c → (∃ b, c = .rw b) ∨ (∃ b, c = .ro b))
    (honly2 : ∀ a c, h2.phys a = some c → (∃ b, c = .rw b) ∨ (∃ b, c = .ro b))
    (hrw1 : ∀ a b, h1.phys a = some (.rw b) → h2.phys a = none)
    (hrw2 : ∀ a b, h2.phys a = some (.rw b) → h1.phys a = none) :
    h1.Disjoint h2 := by
  refine ⟨fun a => ?_, fun γ => Or.inl (ha1 γ), fun γ k => Or.inl (hf1 γ k), ?_⟩
  · cases h1a : h1.phys a with
    | none => exact Or.inl rfl
    | some c1 =>
      cases h2a : h2.phys a with
      | none => exact Or.inr (Or.inl rfl)
      | some c2 =>
        rcases honly1 a c1 h1a with ⟨b1, rfl⟩ | ⟨b1, rfl⟩
        · have hn := hrw1 a b1 h1a; rw [h2a] at hn; cases hn
        · rcases honly2 a c2 h2a with ⟨b2, rfl⟩ | ⟨b2, rfl⟩
          · have hn := hrw2 a b2 h2a; rw [h1a] at hn; cases hn
          · have heq : b1 = b2 := (hm1.1 a (.ro b1) h1a).1.symm.trans (hm2.1 a (.ro b2) h2a).1
            subst heq
            exact Or.inr (Or.inr ⟨b1, rfl, rfl⟩)
  · intro γ _ k _ h
    rcases h with ⟨h1', _⟩ | ⟨h2', _⟩
    · rw [ha1] at h1'; cases h1'
    · rw [ha2] at h2'; cases h2'

private theorem rwListHeap_ghost_none (m : Memory) :
    ∀ rws, (∀ γ, (rwListHeap m rws).auth γ = none) ∧
      (∀ γ k, (rwListHeap m rws).frag γ k = none)
  | [] => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | _ :: rest =>
    let ⟨ha, hf⟩ := rwListHeap_ghost_none m rest
    ⟨groundHeap_union_auth_none (fun _ => rfl) ha,
     groundHeap_union_frag_none (fun _ _ => rfl) hf⟩

private theorem roListHeap_ghost_none :
    ∀ ros, (∀ γ, (roListHeap ros).auth γ = none) ∧
      (∀ γ k, (roListHeap ros).frag γ k = none)
  | [] => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | _ :: rest =>
    let ⟨ha, hf⟩ := roListHeap_ghost_none rest
    ⟨groundHeap_union_auth_none (fun _ => rfl) ha,
     groundHeap_union_frag_none (fun _ _ => rfl) hf⟩

private theorem rwListHeap_dom (m : Memory) :
    ∀ rws a c, (rwListHeap m rws).phys a = some c →
      rwListDom rws a = true ∧ ∃ b, c = .rw b
  | [], _, _, hc => nomatch hc
  | (addr, len) :: rest, a, c, hc => by
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := ghPtsToRw_readBytes_phys_some_iff h1
      exact ⟨by simp [rwListDom, hr], hb⟩
    · obtain ⟨hr, hb⟩ := rwListHeap_dom m rest a c h2
      exact ⟨by change (inRange addr len a || rwListDom rest a) = true; simp [hr], hb⟩

private theorem roListHeap_dom :
    ∀ ros a c, (roListHeap ros).phys a = some c →
      roListDom ros a = true ∧ ∃ b, c = .ro b
  | [], _, _, hc => nomatch hc
  | (addr, bs) :: rest, a, c, hc => by
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := ghPtsToRo_phys_some_iff h1
      exact ⟨by simp [roListDom, hr], hb⟩
    · obtain ⟨hr, hb⟩ := roListHeap_dom rest a c h2
      exact ⟨by change (inRange addr bs.length a || roListDom rest a) = true; simp [hr], hb⟩

private theorem rwListHeap_matches_exact (m : Memory) :
    ∀ (rws : List (BitVec 64 × Nat)),
      (∀ r ∈ rws, WritableRange m r.1 r.2 ∧ r.2 ≤ 2 ^ 64) →
      rws.Pairwise (fun r1 r2 => ∀ a, inRange r1.1 r1.2 a = true → inRange r2.1 r2.2 a = false) →
      (rwListHeap m rws).Matches m ∧ GroundHoldsExact (rwListHeap m rws) (rwListSep m rws)
  | [], _, _ => ⟨groundHeap_empty_matches m, GroundHoldsExact.emp⟩
  | (addr, len) :: rest, hrw, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hw_hd, hlen_hd⟩ := hrw (addr, len) (by simp)
    obtain ⟨hm_tl, hex_tl⟩ := rwListHeap_matches_exact m rest (fun r hr => hrw r (by simp [hr])) htail
    have hm_hd : (ghPtsToRw addr (m.readBytes addr len)).Matches m :=
      ghPtsToRw_readBytes_matches hw_hd
    obtain ⟨ha_tl, hf_tl⟩ := rwListHeap_ghost_none m rest
    have hd : (ghPtsToRw addr (m.readBytes addr len)).Disjoint (rwListHeap m rest) :=
      groundHeap_disjoint_of_matches_phys hm_hd hm_tl
        (fun _ => rfl) (fun _ _ => rfl) ha_tl hf_tl
        (fun _ _ hc => Or.inl (ghPtsToRw_readBytes_phys_some_iff hc).2)
        (fun a c hc => Or.inl (rwListHeap_dom m rest a c hc).2)
        (fun a _ hc => by
          have h1 := (ghPtsToRw_readBytes_phys_some_iff hc).1
          cases h2 : (rwListHeap m rest).phys a with
          | none => rfl
          | some c =>
            obtain ⟨r, hr, hrin⟩ := List.any_eq_true.mp (rwListHeap_dom m rest a c h2).1
            rw [hhead r hr a h1] at hrin; cases hrin)
        (fun a _ hc => by
          obtain ⟨r, hr, hrin⟩ := List.any_eq_true.mp (rwListHeap_dom m rest a _ hc).1
          cases h1 : (ghPtsToRw addr (m.readBytes addr len)).phys a with
          | none => rfl
          | some c =>
            have h1r := (ghPtsToRw_readBytes_phys_some_iff h1).1
            rw [hhead r hr a h1r] at hrin; cases hrin)
    refine ⟨GroundHeap.union_matches hd hm_hd hm_tl,
      GroundHoldsExact.sep hd (GroundHoldsExact.ptsTo_full addr _ (by rw [readBytes_length]; exact hlen_hd))
        hex_tl⟩

private theorem roListHeap_matches_exact (m : Memory) (frozenDom : BitVec 64 → Bool) :
    ∀ (ros : List (BitVec 64 × List (BitVec 8))),
      (∀ r ∈ ros, ReadableBytes m frozenDom r.1 r.2 ∧ r.2.length ≤ 2 ^ 64) →
      (roListHeap ros).Matches m ∧ GroundHoldsExact (roListHeap ros) (roListSep ros)
  | [], _ => ⟨groundHeap_empty_matches m, GroundHoldsExact.emp⟩
  | (addr, bs) :: rest, hro => by
    obtain ⟨hr_hd, hlen_hd⟩ := hro (addr, bs) (by simp)
    obtain ⟨hm_tl, hex_tl⟩ := roListHeap_matches_exact m frozenDom rest
      (fun r hr => hro r (by simp [hr]))
    have hm_hd : (ghPtsToRo addr bs).Matches m := ghPtsToRo_readable_matches hr_hd
    obtain ⟨ha_tl, hf_tl⟩ := roListHeap_ghost_none rest
    have hd : (ghPtsToRo addr bs).Disjoint (roListHeap rest) :=
      groundHeap_disjoint_of_matches_phys hm_hd hm_tl
        (fun _ => rfl) (fun _ _ => rfl) ha_tl hf_tl
        (fun _ _ hc => Or.inr (ghPtsToRo_phys_some_iff hc).2)
        (fun a c hc => Or.inr (roListHeap_dom rest a c hc).2)
        (fun _ _ hc => by rcases (ghPtsToRo_phys_some_iff hc).2 with ⟨_, h⟩; cases h)
        (fun a _ hc => by rcases (roListHeap_dom rest a _ hc).2 with ⟨_, h⟩; cases h)
    exact ⟨GroundHeap.union_matches hd hm_hd hm_tl,
      GroundHoldsExact.sep hd (GroundHoldsExact.ptsTo_discarded addr bs hlen_hd) hex_tl⟩

private theorem cells_eq_of_mapped_perm_meta_read8 {m1 m2 : Memory} {a : BitVec 64}
    (hmap : (m1.perm a).mapped = true)
    (hperm : m2.perm a = m1.perm a)
    (hmeta : m2.vmMeta a = m1.vmMeta a)
    (hread : m2.read8 a = m1.read8 a) :
    m2.cells a = m1.cells a := by
  unfold Mem.perm at hmap hperm; unfold Mem.vmMeta at hmeta; unfold Mem.read8 at hread
  cases h1 : m1.cells a with
  | none => rw [h1] at hmap; cases hmap
  | some c1 =>
    rcases c1 with ⟨p1, b1⟩
    cases p1 with
    | none => rw [h1] at hmap; cases hmap
    | some pm1 =>
      cases h2 : m2.cells a with
      | none => rw [h1, h2] at hperm; cases hperm
      | some c2 =>
        rcases c2 with ⟨p2, b2⟩
        cases p2 with
        | none => rw [h1, h2] at hperm; cases hperm
        | some pm2 =>
          rcases pm1 with ⟨pr1, vm1⟩; rcases pm2 with ⟨pr2, vm2⟩
          simp only [h1, h2, Option.some.injEq] at hperm hmeta hread
          subst hperm; subst hmeta; subst hread; rfl

theorem cells_eq_of_ptsTo_discarded
    {keepDom wDom : BitVec 64 → Bool} {frozenDom : BitVec 64 → Bool}
    {s0 sf sf_sub : State} {h_post : GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrel : MaskedPostRel keepDom wDom s0 sf sf_sub)
    (hread : ReadableBytes s0.mem frozenDom addr bs)
    (hp : GroundHoldsAt sf_sub h_post (ptsTo addr .discarded bs))
    {a : BitVec 64} (ha : inRange addr bs.length a = true) :
    sf.mem.cells a = s0.mem.cells a := by
  have hlt : (a - addr).toNat < bs.length := (inRange_eq_true_iff addr bs.length a).mp ha
  have h0 := hread (a - addr).toNat hlt
  have hsf := (groundHoldsAt_ptsTo_discarded_read8 hrel hp).2 (a - addr).toNat hlt
  have haddr : addr + BitVec.ofNat 64 (a - addr).toNat = a := bv64_add_sub_toNat addr a
  rw [haddr] at h0 hsf
  have hmap : (s0.mem.perm a).mapped = true := by
    cases hpa : s0.mem.perm a with
    | none => rw [hpa] at h0; cases h0.1
    | some _ => rfl
  exact cells_eq_of_mapped_perm_meta_read8 hmap (hrel.mem_perm a)
    (hrel.vmMeta_eq_of_not_lazyFree h0.2.2.1) (hsf.1.trans h0.2.2.2.symm)

private theorem mkStageHookPost
    {keepDom wBridge w : BitVec 64 → Bool} {nextPc : BitVec 64} {s0 sf sf_sub : State}
    (hrel : MaskedPostRel keepDom wBridge s0 sf sf_sub)
    (hsf_run : sf.status = .Running)
    (hsf_pc : sf.pc = nextPc)
    (hsf_tp : sf.tpidrEl0 = s0.tpidrEl0)
    (hcs : CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf))
    (hva_sf : UserVaMappedMem sf.mem)
    (hsig_sf : SigStateInvState sf)
    (hmem_out : ∀ a, w a = false → sf.mem.cells a = s0.mem.cells a)
    (hw_rw : ∀ a, w a = true → s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false) :
    StageHookPost w nextPc s0 sf where
  status_eq := hsf_run
  pc_eq := hsf_pc
  os_eq := hrel.os_eq
  tpidrEl0_eq := hsf_tp
  excl_suffix := hrel.excl_suffix
  calleeSaved := hcs
  userVaMapped := hva_sf
  sigStateInv := hsig_sf
  mem_outside := hmem_out
  mem_perm := hrel.mem_perm
  mem_anon := hrel.mem_anon
  mem_lazyFree := fun a => by
    cases hw : w a with
    | false => simp only [Mem.isLazyFree, hmem_out a hw]
    | true =>
      have h0 : s0.mem.isLazyFree a = false := (hw_rw a hw).2
      rw [hrel.mem_nlf a h0, h0]
  keepsFrozen := hrel.keeps_frozen

private theorem rw_ro_pre_setup
    {s0 : State} {frozenDom wDom : BitVec 64 → Bool}
    {rwSlices : List (BitVec 64 × Nat)} {roSlices : List (BitVec 64 × List (BitVec 8))}
    (hwDom : ∀ a, wDom a = rwListDom rwSlices a)
    (hrw : ∀ r ∈ rwSlices, WritableRange s0.mem r.1 r.2 ∧ r.2 ≤ 2 ^ 64)
    (hrw_disj : rwSlices.Pairwise (fun r1 r2 => ∀ a, inRange r1.1 r1.2 a = true → inRange r2.1 r2.2 a = false))
    (hro : ∀ r ∈ roSlices, ReadableBytes s0.mem frozenDom r.1 r.2 ∧ r.2.length ≤ 2 ^ 64)
    (hdisj_wr : ∀ r ∈ roSlices, ∀ a, wDom a = true → inRange r.1 r.2.length a = false) :
    let rawPreDom : BitVec 64 → Bool := fun a => wDom a || roListDom roSlices a
    let preDom : BitVec 64 → Bool := fun a => rawPreDom a && !frozenDom a
    let hPre : GroundHeap := (rwListHeap s0.mem rwSlices).union (roListHeap roSlices)
    hPre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)) ∧
    GroundHoldsExact hPre (rwListSep s0.mem rwSlices ∗ roListSep roSlices) ∧
    (∀ a, preDom a = true → (s0.mem.perm a).x = false) ∧
    (∀ a, wDom a = true → s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false) := by
  intro rawPreDom preDom hPre
  obtain ⟨hmW, hexW⟩ := rwListHeap_matches_exact s0.mem rwSlices hrw hrw_disj
  obtain ⟨hmR, hexR⟩ := roListHeap_matches_exact s0.mem frozenDom roSlices hro
  obtain ⟨haW, hfW⟩ := rwListHeap_ghost_none s0.mem rwSlices
  obtain ⟨haR, hfR⟩ := roListHeap_ghost_none roSlices
  have hd_wr : (rwListHeap s0.mem rwSlices).Disjoint (roListHeap roSlices) :=
    groundHeap_disjoint_of_matches_phys hmW hmR haW hfW haR hfR
      (fun a c hc => Or.inl (rwListHeap_dom s0.mem rwSlices a c hc).2)
      (fun a c hc => Or.inr (roListHeap_dom roSlices a c hc).2)
      (fun a _ hc => by
        have hw : wDom a = true := (hwDom a).trans (rwListHeap_dom s0.mem rwSlices a _ hc).1
        cases hRa : (roListHeap roSlices).phys a with
        | none => rfl
        | some c =>
          obtain ⟨r, hr, hrin⟩ := List.any_eq_true.mp (roListHeap_dom roSlices a c hRa).1
          rw [hdisj_wr r hr a hw] at hrin; cases hrin)
      (fun a _ hc => by rcases (roListHeap_dom roSlices a _ hc).2 with ⟨_, h⟩; cases h)
  have hmPre0 : hPre.Matches s0.mem := GroundHeap.union_matches hd_wr hmW hmR
  have hmPre : hPre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)) :=
    groundHeap_matches_maskMem_of_dom hmPre0 fun a c hc => by
      have hraw : rawPreDom a = true := by
        rcases groundHeap_union_phys_some hc with hw | hr
        · simp [rawPreDom, hwDom a, (rwListHeap_dom s0.mem rwSlices a c hw).1]
        · simp [rawPreDom, (roListHeap_dom roSlices a c hr).1]
      cases hf : frozenDom a <;> simp [preDom, hraw, hf]
  have hw_rw : ∀ a, wDom a = true → s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false := by
    intro a hw
    rw [hwDom a] at hw
    obtain ⟨r, hr, hrin⟩ := List.any_eq_true.mp hw
    have h := (hrw r hr).1 (a - r.1).toNat ((inRange_eq_true_iff _ _ _).mp hrin)
    rwa [bv64_add_sub_toNat] at h
  have hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false := by
    intro a hp
    simp only [preDom, rawPreDom, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hp
    rcases hp.1 with hw | hro_a
    · rw [(hw_rw a hw).1]; rfl
    · obtain ⟨r, hr, hrin⟩ := List.any_eq_true.mp hro_a
      have h1 := (hro r hr).1 (a - r.1).toNat ((inRange_eq_true_iff _ _ _).mp hrin)
      have hx := h1.2.1; rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hp.2] at hf; cases hf)
  exact ⟨hmPre, GroundHoldsExact.sep hd_wr hexW hexR, hpre_nx, hw_rw⟩

/-- Generic `StepReaches` bridge for arbitrary `Reaches` transitions over a list of pairwise-disjoint
    writable slices and an arbitrary (possibly overlapping) list of read-only slices. -/
theorem reaches_slices_stepReaches
    {s0 : State} {entryPc nextPc : BitVec 64}
    {frozenDom wDom : BitVec 64 → Bool}
    {rwSlices : List (BitVec 64 × Nat)} {roSlices : List (BitVec 64 × List (BitVec 8))}
    {ctx P_pre : SepProp} {R_post : MachineRegs → SepProp}
    [∀ rb', SepNoStop (R_post rb')]
    (hwDom : ∀ a, wDom a = rwListDom rwSlices a)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hrw : ∀ r ∈ rwSlices, WritableRange s0.mem r.1 r.2 ∧ r.2 ≤ 2 ^ 64)
    (hrw_disj : rwSlices.Pairwise (fun r1 r2 => ∀ a, inRange r1.1 r1.2 a = true → inRange r2.1 r2.2 a = false))
    (hro : ∀ r ∈ roSlices, ReadableBytes s0.mem frozenDom r.1 r.2 ∧ r.2.length ≤ 2 ^ 64)
    (hdisj_wr : ∀ r ∈ roSlices, ∀ a, wDom a = true → inRange r.1 r.2.length a = false)
    (hctx : ∀ m : Memory, (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> ctx)
    (hbupd : ((rwListSep s0.mem rwSlices ∗ roListSep roSlices) ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
      |==> P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb',
          ⌜pc' = nextPc ∧ CalleeSavedPreserved (MachineRegs.ofState s0) rb'⌝ ∗
          regsOwn rb' ∗ R_post rb'))
    (hpost_ro : ∀ rb', ∀ r ∈ roSlices, R_post rb' ⊢ ptsTo r.1 .discarded r.2) :
    StepReaches Program.pureMem (fun sf =>
      StageHookPost wDom nextPc s0 sf ∧
      ∃ keepDom wBridge h_post,
        MaskedPostRel keepDom wBridge s0 sf { sf with mem := maskMem sf.mem keepDom } ∧
        GroundHoldsAt { sf with mem := maskMem sf.mem keepDom } h_post
          (R_post (MachineRegs.ofState sf))) s0 := by
  obtain ⟨hmPre, hpre_exact, hpre_nx, hw_rw⟩ :=
    rw_ro_pre_setup hwDom hrw hrw_disj hro hdisj_wr
  let rawPreDom : BitVec 64 → Bool := fun a => wDom a || roListDom roSlices a
  let preDom : BitVec 64 → Bool := fun a => rawPreDom a && !frozenDom a
  have hreach :=
    reaches_stepReaches_nosvc_exact
      (s0 := s0) (entryPc := entryPc) (nextPc := nextPc)
      (frozenDom := frozenDom) (preDom := preDom) (writableDom := preDom)
      (ctx := ctx) (P_exact := rwListSep s0.mem rwSlices ∗ roListSep roSlices)
      (P_pre := P_pre) (P_reg := CalleeSavedPreserved (MachineRegs.ofState s0))
      (R_post := R_post) (h_pre := (rwListHeap s0.mem rwSlices).union (roListHeap roSlices))
      hrun hpc hva hsig hfrozen hpre_nx (fun _ hp _ => hp)
      hns_svc (carveTree_masked_carve hctx (fun _ hf => by simp [hf]))
      hmPre hpre_exact hbupd hreaches
  refine stepReaches_mono ?_ hreach
  intro sf ⟨h_post, hrel, hsf_run, hsf_pc, hsf_tp, hcs, hva_sf, hsig_sf, _, hpost_at⟩
  have hmem_out : ∀ a, wDom a = false → sf.mem.cells a = s0.mem.cells a := by
    intro a hnw
    cases hp : preDom a with
    | false => exact hrel.mem_outside a hp
    | true =>
      simp only [preDom, rawPreDom, Bool.and_eq_true, Bool.or_eq_true] at hp
      rcases hp.1 with hw | hro_a
      · rw [hnw] at hw; cases hw
      · obtain ⟨r, hr, hrin⟩ := List.any_eq_true.mp hro_a
        exact cells_eq_of_ptsTo_discarded hrel (hro r hr).1
          (hpost_at.entails (hpost_ro _ r hr)) hrin
  exact ⟨mkStageHookPost hrel hsf_run hsf_pc hsf_tp hcs hva_sf hsig_sf hmem_out hw_rw,
    _, _, h_post, hrel, hpost_at⟩

/-- Generic `StepReaches` bridge for `AbiCallOk .sysv` transitions over arbitrary RW/RO slice lists. -/
theorem abiCallOk_slices_stepReaches
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom wDom : BitVec 64 → Bool}
    {rwSlices : List (BitVec 64 × Nat)} {roSlices : List (BitVec 64 × List (BitVec 8))}
    {ctx : SepProp} {spec : AbiSpec}
    [∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hwDom : ∀ a, wDom a = rwListDom rwSlices a)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hrw : ∀ r ∈ rwSlices, WritableRange s0.mem r.1 r.2 ∧ r.2 ≤ 2 ^ 64)
    (hrw_disj : rwSlices.Pairwise (fun r1 r2 => ∀ a, inRange r1.1 r1.2 a = true → inRange r2.1 r2.2 a = false))
    (hro : ∀ r ∈ roSlices, ReadableBytes s0.mem frozenDom r.1 r.2 ∧ r.2.length ≤ 2 ^ 64)
    (hdisj_wr : ∀ r ∈ roSlices, ∀ a, wDom a = true → inRange r.1 r.2.length a = false)
    (hctx : ∀ m : Memory, (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> ctx)
    (hbupd : ((rwListSep s0.mem rwSlices ∗ roListSep roSlices) ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
      |==> (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv)
    (hpost_ro : ∀ rb', ∀ r ∈ roSlices,
      spec.post (MachineRegs.ofState s0) rb' ⊢ ptsTo r.1 .discarded r.2) :
    StepReaches Program.pureMem (fun sf =>
      StageHookPost wDom (s0.readReg64 Reg.x30) s0 sf ∧
      ∃ keepDom wBridge h_post,
        MaskedPostRel keepDom wBridge s0 sf { sf with mem := maskMem sf.mem keepDom } ∧
        GroundHoldsAt { sf with mem := maskMem sf.mem keepDom } h_post
          (spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf))) s0 := by
  obtain ⟨hmPre, hpre_exact, hpre_nx, hw_rw⟩ :=
    rw_ro_pre_setup hwDom hrw hrw_disj hro hdisj_wr
  let rawPreDom : BitVec 64 → Bool := fun a => wDom a || roListDom roSlices a
  let preDom : BitVec 64 → Bool := fun a => rawPreDom a && !frozenDom a
  have hreach :=
    abiCallOk_stepReaches_nosvc_exact
      (s0 := s0) (entryPc := entryPc) (cap := cap)
      (frozenDom := frozenDom) (preDom := preDom) (writableDom := preDom)
      (ctx := ctx) (P_exact := rwListSep s0.mem rwSlices ∗ roListSep roSlices)
      (spec := spec) (h_pre := (rwListHeap s0.mem rwSlices).union (roListHeap roSlices))
      hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx (fun _ hp _ => hp)
      hns_svc (carveTree_masked_carve hctx (fun _ hf => by simp [hf]))
      hmPre hpre_exact hbupd hcall
  refine stepReaches_mono ?_ hreach
  intro sf ⟨h_post, hrel, hsf_run, hsf_pc, hsf_tp, hcs, hva_sf, hsig_sf, _, hpost_at⟩
  have hpost_spec := hpost_at.entails (sepConj_elim_right _ _)
  have hmem_out : ∀ a, wDom a = false → sf.mem.cells a = s0.mem.cells a := by
    intro a hnw
    cases hp : preDom a with
    | false => exact hrel.mem_outside a hp
    | true =>
      simp only [preDom, rawPreDom, Bool.and_eq_true, Bool.or_eq_true] at hp
      rcases hp.1 with hw | hro_a
      · rw [hnw] at hw; cases hw
      · obtain ⟨r, hr, hrin⟩ := List.any_eq_true.mp hro_a
        exact cells_eq_of_ptsTo_discarded hrel (hro r hr).1
          (hpost_spec.entails (hpost_ro _ r hr)) hrin
  exact ⟨mkStageHookPost hrel hsf_run hsf_pc hsf_tp hcs hva_sf hsig_sf hmem_out hw_rw,
    _, _, h_post, hrel, hpost_spec⟩

/-- Turnkey `StepReaches` bridge for single-`sret` AAPCS64 hooks whose writable footprint is
    `stack [sp - cap, sp) ∪ [sretPtr, sretPtr + outLen)`. -/
theorem abiCallOk_sret_stepReaches
    {s0 : State} {entryPc sretPtr : BitVec 64} {cap outLen : Nat}
    {frozenDom wDom : BitVec 64 → Bool}
    {roSlices : List (BitVec 64 × List (BitVec 8))} {outBs : List (BitVec 8)}
    {ctx : SepProp} {spec : AbiSpec}
    [∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hwDom : ∀ a, wDom a = (stackRange s0.sp cap a || inRange sretPtr outLen a))
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : cap ≤ s0.sp.toNat)
    (hcap : spec.stackNeed ≤ cap)
    (hcap_le : cap ≤ 2 ^ 64)
    (hout_le : outLen ≤ 2 ^ 64)
    (hout_len : outBs.length = outLen)
    (hstack_rw : WritableRange s0.mem (s0.sp - BitVec.ofNat 64 cap) cap)
    (hsret_rw : WritableRange s0.mem sretPtr outLen)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp cap a = true → inRange sretPtr outLen a = false)
    (hro : ∀ r ∈ roSlices, ReadableBytes s0.mem frozenDom r.1 r.2 ∧ r.2.length ≤ 2 ^ 64)
    (hdisj_wr : ∀ r ∈ roSlices, ∀ a, wDom a = true → inRange r.1 r.2.length a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : ∀ m : Memory, (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> ctx)
    (hbupd_spec : (ptsToUninit sretPtr outLen ∗ roListSep roSlices) ⊢
      spec.pre (MachineRegs.ofState s0))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv)
    (hpost_out : ∀ rb', spec.post (MachineRegs.ofState s0) rb' ⊢ ptsTo sretPtr .full outBs)
    (hpost_ro : ∀ rb', ∀ r ∈ roSlices,
      spec.post (MachineRegs.ofState s0) rb' ⊢ ptsTo r.1 .discarded r.2) :
    StepReaches Program.pureMem (fun sf =>
      StageHookPost wDom (s0.readReg64 Reg.x30) s0 sf ∧
      sf.mem.readBytes sretPtr outLen = outBs) s0 := by
  let rwSlices : List (BitVec 64 × Nat) := [(s0.sp - BitVec.ofNat 64 cap, cap), (sretPtr, outLen)]
  have hwDom' : ∀ a, wDom a = rwListDom rwSlices a := fun a => by
    simp [hwDom, rwSlices, rwListDom, stackRange]
  have hrw : ∀ r ∈ rwSlices, WritableRange s0.mem r.1 r.2 ∧ r.2 ≤ 2 ^ 64 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr2
    · exact ⟨hstack_rw, hcap_le⟩
    · rcases List.mem_singleton.mp hr2 with rfl
      exact ⟨hsret_rw, hout_le⟩
  have hrw_disj : rwSlices.Pairwise
      (fun r1 r2 => ∀ a, inRange r1.1 r1.2 a = true → inRange r2.1 r2.2 a = false) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact hdisj_stack_sret
  have hbupd :
      ((rwListSep s0.mem rwSlices ∗ roListSep roSlices) ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
        |==> (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)) := by
    dsimp only [rwSlices, rwListSep]
    simp only [sepConj_emp]
    have hstep1 :
        (ptsTo (s0.sp - BitVec.ofNat 64 cap) .full (s0.mem.readBytes (s0.sp - BitVec.ofNat 64 cap) cap) ∗
          ptsTo sretPtr .full (s0.mem.readBytes sretPtr outLen)) ⊢
          |==> (StackBelow s0.sp cap ∗ ptsToUninit sretPtr outLen) :=
      bupd_sep_pair (ptsTo_stack_bupd_stackBelow hsp_ge (readBytes_length _ _ _))
        (ptsTo_uninit_of_readBytes s0.mem sretPtr outLen)
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono_left _ hstep1) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    rw [sepConj_assoc]
    exact sepConj_mono_right _ hbupd_spec
  have hreach := abiCallOk_slices_stepReaches hwDom' hrun hpc hsp16 hcap hva hsig hfrozen hns_svc
    hrw hrw_disj hro hdisj_wr hctx hbupd hcall hpost_ro
  refine stepReaches_mono ?_ hreach
  intro sf ⟨hpost, _, _, _, hrel, hspec_post⟩
  exact ⟨hpost, by simpa only [hout_len] using
    groundHoldsAt_ptsTo_full_readBytes hrel (hspec_post.entails (hpost_out _))⟩

end Symbolic.BugInjection.Proofs.CliExec.StageHookBase

end
