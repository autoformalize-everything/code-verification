/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import AsmCore.Syscalls.Common
public import ProofLib.Core.LinuxWorld
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallDefsCore
public import ProofLib.Core.SyscallFsDefsCore

/-!
# Architecture-Neutral `Memory` & `LinuxMemRel` Helpers (`ProofLib.Core.LinuxMemHelpers`)

- **Layer / Role**: Internal engine syscall helper library (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**: Provides pure `AsmCore.Memory` / `TraceEvent` lemmas (`AtomSep.LinuxMem.*`),
  `LinuxMemRel` resource extraction lemmas, and frame-preserving `LinuxMemRel` update lemmas shared
  by all unified `Model*Core` Linux syscall proofs.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## 1. Pure `Memory`, Range, Cell, & Trace Stream Helpers (`AtomSep.LinuxMem`) -/

namespace LinuxMem

theorem add_one_add_ofNat64 (addr : BitVec 64) (i : Nat) :
    addr + 1#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 1 + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1)
  rw [← BitVec.ofNat_add, Nat.add_comm]
theorem sub_add_ofNat64_toNat {addr : BitVec 64} {i : Nat} (hi : i < 2 ^ 64) :
    ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
  rw [show (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i by rw [BitVec.add_comm addr, BitVec.add_sub_cancel],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
theorem not_sub_lt_of_outside {a base : BitVec 64} {size : Nat}
    (hnowrap : base.toNat + size ≤ 2 ^ 64)
    (hout : a.toNat < base.toNat ∨ base.toNat + size ≤ a.toNat) : ¬ (a - base).toNat < size := by
  have ha_lt := a.isLt; have hb_lt := base.isLt; rw [BitVec.toNat_sub]
  rcases hout with hlt | hge
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have heq : 2 ^ 64 - base.toNat + a.toNat = (a.toNat - base.toNat) + 1 * 2 ^ 64 := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
theorem exclOptRel_op_some_frame_none {α : Type} {P : α → Prop} {v : α}
    {fo : Option (Iris.Excl (DiscreteVal α))}
    (h : ExclOptRel P (Iris.ORA.op (some (Iris.Excl.excl (DiscreteVal.mk v))) fo)) : fo = none ∧ P v := by
  cases fo with | none => exact ⟨rfl, h⟩ | some z => cases z <;> exact False.elim h
theorem dfracAgreeOptRel_op_own_one_frame_none {α : Type} {target v : α}
    {fo : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreeOptRel target (Iris.ORA.op (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v))) fo)) :
    fo = none ∧ target = v := by
  cases fo with
  | none => cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) h.2); exact ⟨rfl, rfl⟩
  | some p => exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l p.1 h.1.validN)
theorem dataCellRel_mapped {m : Memory} {a : BitVec 64} {c : DataCellUR}
    (h : DataCellRel m a c) : (m.perm a).mapped = true := by
  rcases c with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq, _⟩ | _
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h]; rfl
  · exact False.elim h
  · obtain ⟨_, _, _, _, _, hp⟩ := h
    cases dq with
    | discard => cases hm : m.perm a with | none => rw [hm] at hp; cases hp | some _ => rfl
    | own _ | ownDiscard _ => change m.perm a = some Perm.rw at hp; rw [hp]; rfl
  · exact False.elim h
theorem dataCellRel_congr_cells {m m' : Memory} {a : BitVec 64} {c : DataCellUR}
    (hcells : m'.cells a = m.cells a) (h : DataCellRel m a c) : DataCellRel m' a c := by
  have hp : m'.perm a = m.perm a := by simp [Mem.perm, hcells]
  have hnlf : m'.isLazyFree a = m.isLazyFree a := by simp [Mem.isLazyFree, hcells]
  have hr8 : m'.read8 a = m.read8 a := by simp [Mem.read8, hcells]
  rcases c with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq, _⟩ | _
  · exact ⟨hp.trans h.1, hnlf.trans h.2⟩
  · exact ⟨hp.trans h.1, hnlf.trans h.2⟩
  · exact hp.trans h
  · exact False.elim h
  · obtain ⟨hdq, b, hag, h1, h2, h3⟩ := h
    refine ⟨hdq, b, hag, hnlf.trans h1, hr8.trans h2, ?_⟩
    cases dq <;> (dsimp only at h3 ⊢; rw [hp]; exact h3)
  · exact False.elim h
theorem codeMem_rel_of_keepsFrozen {m m' : Memory} {codeMem : BitVec 64 → Option CodeCellUR}
    (hfr : KeepsFrozen m m')
    (hcode : ∀ a ag, codeMem a = some ag →
      ∃ b : BitVec 8, ag = Iris.toAgree ⟨b⟩ ∧ m.perm a = some Perm.rx ∧ m.isLazyFree a = false ∧ m.read8 a = b) :
    ∀ a ag, codeMem a = some ag →
      ∃ b : BitVec 8, ag = Iris.toAgree ⟨b⟩ ∧ m'.perm a = some Perm.rx ∧ m'.isLazyFree a = false ∧ m'.read8 a = b := by
  intro a ag hca; obtain ⟨b, hag, hperm, hnlf, hr8⟩ := hcode a ag hca
  have hc := hfr a (by rw [hperm]; rfl)
  exact ⟨b, hag, (by simp [Mem.perm, hc] : m'.perm a = m.perm a).trans hperm,
    (by simp [Mem.isLazyFree, hc] : m'.isLazyFree a = m.isLazyFree a).trans hnlf,
    (by simp [Mem.read8, hc] : m'.read8 a = m.read8 a).trans hr8⟩
theorem vaPoolRelAtCore_congr_perm {cfg : VaSlotConfig} {g : VaGranularity} {m m' : Memory}
    {p : VaPool} (hperm : ∀ a, m'.perm a = m.perm a) (h : VaPoolRelAtCore cfg g m p) : VaPoolRelAtCore cfg g m' p := by
  rcases h with hemp | ⟨es, obs, slo, ssz, hst, hcnt, hbnd, hunmap, hobs, hbud⟩
  · exact Or.inl hemp
  · exact Or.inr ⟨es, obs, slo, ssz, hst, hcnt, hbnd, fun a hlo hhi hs he ho => (hperm a).trans (hunmap a hlo hhi hs he ho), hobs, hbud⟩
theorem vaSlotsRelCore_congr_perm {cfg : VaSlotConfig} {m m' : Memory} {va : VaAccount}
    (hperm : ∀ a, m'.perm a = m.perm a) (h : VaSlotsRelCore cfg m va) : VaSlotsRelCore cfg m' va := by
  unfold VaSlotsRelCore at h ⊢
  cases hbw : va.brkWin with
  | none => rw [hbw] at h; obtain ⟨g, hemp, hrg⟩ := h; exact ⟨g, hemp, vaPoolRelAtCore_congr_perm hperm hrg⟩
  | some z =>
    rw [hbw] at h; cases z with
    | invalid => exact False.elim h
    | excl p => rcases p with ⟨⟨lo, hi⟩⟩; obtain ⟨hemp, hlo, hhi, hunmap⟩ := h
                exact ⟨hemp, hlo, hhi, fun a ha1 ha2 => (hperm a).trans (hunmap a ha1 ha2)⟩

/-! ### `write8`, `writeBytes`, & `readBytes` Lemmas -/

theorem write8_perm (m : Memory) (addr : BitVec 64) (b : BitVec 8) (a : BitVec 64) :
    (m.write8 addr b).perm a = m.perm a := by
  unfold Mem.write8 Mem.perm; by_cases ha : a = addr
  · subst ha; simp only [↓reduceIte]; cases m.cells a with | none => rfl | some c => rcases c with ⟨⟨⟩ | ⟨_, _⟩, _⟩ <;> rfl
  · simp only [ha, ↓reduceIte]
theorem write8_anon (m : Memory) (addr : BitVec 64) (b : BitVec 8) (a : BitVec 64) :
    (m.write8 addr b).isAnon a = m.isAnon a := by
  unfold Mem.write8 Mem.isAnon; by_cases ha : a = addr
  · subst ha; simp only [↓reduceIte]; cases m.cells a with | none => rfl | some c => rcases c with ⟨⟨⟩ | ⟨_, _⟩, _⟩ <;> rfl
  · simp only [ha, ↓reduceIte]
theorem write8_isLazyFree (m : Memory) (addr : BitVec 64) (b : BitVec 8) (a : BitVec 64) :
    (m.write8 addr b).isLazyFree a = if a = addr then false else m.isLazyFree a := by
  unfold Mem.write8 Mem.isLazyFree; by_cases ha : a = addr
  · subst ha; simp only [↓reduceIte]; cases m.cells a with | none => rfl | some c => rcases c with ⟨⟨⟩ | ⟨_, _⟩, _⟩ <;> rfl
  · simp only [ha, ↓reduceIte]
theorem write8_read8_self (m : Memory) (addr : BitVec 64) (b : BitVec 8) :
    (m.write8 addr b).isLazyFree addr = false ∧ (m.write8 addr b).read8 addr = b :=
  ⟨by rw [write8_isLazyFree]; simp, by unfold Mem.write8 Mem.read8; simp⟩
theorem write8_cells_ne (m : Memory) {addr a : BitVec 64} (b : BitVec 8) (hne : a ≠ addr) :
    (m.write8 addr b).cells a = m.cells a := by unfold Mem.write8; simp only [hne, ↓reduceIte]
theorem write8_keepsFrozen {m : Memory} {addr : BitVec 64} (b : BitVec 8)
    (hnf : (m.perm addr).frozen = false) : KeepsFrozen m (m.write8 addr b) := fun a hf => by
  by_cases ha : a = addr
  · subst ha; rw [hnf] at hf; cases hf
  · exact write8_cells_ne m b ha
theorem write8_userVaMapped {vaLimit : Nat} {m : Memory} (hva : UserVaMappedCore vaLimit m)
    (addr : BitVec 64) (b : BitVec 8) : UserVaMappedCore vaLimit (m.write8 addr b) :=
  fun a hm => hva a (write8_perm m addr b a ▸ hm)

theorem writeBytes_perm (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a := by
  induction bs generalizing m base with | nil => rfl | cons b _ ih => exact (ih _ _).trans (write8_perm m base b a)
theorem writeBytes_anon (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).isAnon a = m.isAnon a := by
  induction bs generalizing m base with | nil => rfl | cons b _ ih => exact (ih _ _).trans (write8_anon m base b a)
theorem writeBytes_isLazyFree {m : Memory} {base a : BitVec 64} {bs : List (BitVec 8)}
    (h : m.isLazyFree a = false) : (m.writeBytes base bs).isLazyFree a = false := by
  induction bs generalizing m base with
  | nil => exact h
  | cons _ _ ih => apply ih; rw [write8_isLazyFree]; by_cases ha : a = base <;> simp [ha, h]

theorem writeBytes_cells_out (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    {a : BitVec 64} (hlen : bs.length ≤ 2 ^ 64) (hout : ¬ (a - base).toNat < bs.length) :
    (m.writeBytes base bs).cells a = m.cells a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons] at hlen hout
    have hne : a ≠ base := fun heq => by subst heq; simp only [BitVec.sub_self, BitVec.toNat_ofNat] at hout; omega
    have hout' : ¬ (a - (base + 1#64)).toNat < rest.length := by
      have hpos : 0 < (a - base).toNat := by
        have hnz : a - base ≠ 0#64 := fun h => hne (by bv_omega)
        have : (a - base).toNat ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa using h0))
        omega
      have hsub : (a - (base + 1#64)).toNat = (a - base).toNat - 1 := by
        rw [show a - (base + 1#64) = (a - base) - 1#64 by bv_omega, BitVec.toNat_sub]
        change ((2 ^ 64 - 1 + (a - base).toNat) % 2 ^ 64) = _; omega
      omega
    exact (ih (m.write8 base b) (base + 1#64) (by omega) hout').trans (write8_cells_ne m b hne)
theorem writeBytes_in (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    ∀ (i : Nat) (hi : i < bs.length),
      (m.writeBytes base bs).isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 i) = bs[i]'hi := by
  induction bs generalizing m base with
  | nil => intro _ hi; cases hi
  | cons b rest ih =>
    simp only [List.length_cons] at hlen; intro i hi; cases i with
    | zero =>
      simp only [BitVec.add_zero, List.getElem_cons_zero]
      have hout : ¬ (base - (base + 1#64)).toNat < rest.length := by
        rw [show base - (base + 1#64) = BitVec.ofNat 64 (2 ^ 64 - 1) by bv_omega, BitVec.toNat_ofNat]; omega
      have hcells := writeBytes_cells_out (m.write8 base b) (base + 1#64) rest (by omega) hout
      have h0 := write8_read8_self m base b
      exact ⟨by simp only [Mem.writeBytes, Mem.isLazyFree, hcells]; exact h0.1,
             by simp only [Mem.writeBytes, Mem.read8, hcells]; exact h0.2⟩
    | succ i' => rw [← add_one_add_ofNat64]; exact ih (m.write8 base b) (base + 1#64) (by omega) i' (by simpa using hi)
theorem writeBytes_keepsFrozen_of_nonFrozen {m : Memory} {base : BitVec 64} {bs : List (BitVec 8)}
    (hnf : ∀ i < bs.length, (m.perm (base + BitVec.ofNat 64 i)).frozen = false) :
    KeepsFrozen m (m.writeBytes base bs) := by
  induction bs generalizing m base with
  | nil => exact keepsFrozen_refl m
  | cons b _ ih =>
    exact keepsFrozen_trans (write8_keepsFrozen b (by simpa using hnf 0 (Nat.zero_lt_succ _)))
      (ih fun i hi => by rw [write8_perm, add_one_add_ofNat64]; exact hnf (i + 1) (Nat.succ_lt_succ hi))
theorem writeBytes_keepsFrozen {m : Memory} {base : BitVec 64} {bs : List (BitVec 8)}
    (hcw : m.canWrite base bs.length = true) : KeepsFrozen m (m.writeBytes base bs) := by
  refine writeBytes_keepsFrozen_of_nonFrozen fun i hi => ?_
  have hw := allPerm_at_offset_core hcw hi
  cases hp : m.perm (base + BitVec.ofNat 64 i) with
  | none => rfl | some p => rw [hp] at hw; cases p with | mk r w x => cases r <;> cases w <;> cases x <;> simp_all [Perm.frozen]
theorem writeBytes_userVaMapped {vaLimit : Nat} {m : Memory} (hva : UserVaMappedCore vaLimit m)
    (base : BitVec 64) (bs : List (BitVec 8)) : UserVaMappedCore vaLimit (m.writeBytes base bs) :=
  fun a hm => hva a (writeBytes_perm m base bs a ▸ hm)
theorem readBytes_eq_of_bytes {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.readBytes addr bs.length = bs := by
  induction bs generalizing addr with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.length_cons, Mem.readBytes]; congr 1
    · simpa using h 0 (Nat.zero_lt_succ _)
    · exact ih fun i hi => by rw [add_one_add_ofNat64]; exact h (i + 1) (Nat.succ_lt_succ hi)

/-! ### Range Permission, VM Memory, & Trace Stream Helpers -/

theorem allPerm_of_pointwise {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (h : ∀ i < n, p (m.perm (addr + BitVec.ofNat 64 i)) = true) : m.allPerm p addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allPerm, Bool.and_eq_true]
    exact ⟨by simpa using h 0 (Nat.zero_lt_succ n), ih fun j hj => by rw [add_one_add_ofNat64]; exact h (j + 1) (Nat.succ_lt_succ hj)⟩
theorem allMetaReadable_of_pointwise {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i < n, m.isLazyFree (addr + BitVec.ofNat 64 i) = false) : m.allMetaReadable addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allMetaReadable, Bool.and_eq_true]
    refine ⟨?_, ih fun j hj => by rw [add_one_add_ofNat64]; exact h (j + 1) (Nat.succ_lt_succ hj)⟩
    have h0 : m.isLazyFree addr = false := by simpa using h 0 (Nat.zero_lt_succ n)
    unfold Mem.metaReadable; unfold Mem.isLazyFree at h0
    cases hc : m.cells addr with
    | none => rfl
    | some c =>
      rcases c with ⟨⟨⟩ | ⟨_, v⟩, _⟩
      · rfl
      · simp only [hc] at h0; simp [VmMeta.readable, h0]
theorem mapZero_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    KeepsFrozen m (m.mapZero base len) := fun a hf => by
  have hmp : (m.perm a).mapped = true := by cases hp : m.perm a with | none => rw [hp] at hf; cases hf | some _ => rfl
  simp only [Mem.mapZero, hmp, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
theorem unmapNonFrozen_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    KeepsFrozen m (m.unmapNonFrozen base len) := fun _ hf => by
  simp only [Mem.unmapNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
theorem setPermNonFrozen_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm) :
    KeepsFrozen m (m.setPermNonFrozen base len p) := fun _ hf => by
  simp only [Mem.setPermNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
theorem mapZero_userVaMapped {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 64) {m : Memory}
    (hva : UserVaMappedCore vaLimit m) {base : BitVec 64} {len : Nat}
    (hbound : base.toNat + len ≤ vaLimit) : UserVaMappedCore vaLimit (m.mapZero base len) := fun a hm => by
  by_cases hlt : a.toNat < vaLimit
  · exact hlt
  · have hnidx := not_sub_lt_of_outside (a := a) (base := base) (size := len) (by omega) (Or.inr (by omega))
    have hc : (m.mapZero base len).cells a = m.cells a := by simp only [Mem.mapZero, hnidx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hva a (by simpa [Mem.perm, hc] using hm)
theorem unmapNonFrozen_userVaMapped {vaLimit : Nat} {m : Memory}
    (hva : UserVaMappedCore vaLimit m) (base : BitVec 64) (len : Nat) :
    UserVaMappedCore vaLimit (m.unmapNonFrozen base len) := fun a hm => by
  cases hcond : ((a - base).toNat < len && !(m.perm a).frozen) with
  | true => have hc : (m.unmapNonFrozen base len).cells a = none := by unfold Mem.unmapNonFrozen; simp only [hcond, ↓reduceIte]
            simp [Mem.perm, hc] at hm
  | false => have hc : (m.unmapNonFrozen base len).cells a = m.cells a := by unfold Mem.unmapNonFrozen; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
             exact hva a (by simpa [Mem.perm, hc] using hm)
theorem setPermNonFrozen_userVaMapped {vaLimit : Nat} {m : Memory}
    (hva : UserVaMappedCore vaLimit m) (base : BitVec 64) (len : Nat) (p : Perm) :
    UserVaMappedCore vaLimit (m.setPermNonFrozen base len p) := fun a hm => by
  cases hcond : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) with
  | true => exact hva a (by cases hm0 : (m.perm a).mapped <;> simp [hm0] at hcond; rfl)
  | false => have hc : (m.setPermNonFrozen base len p).cells a = m.cells a := by unfold Mem.setPermNonFrozen; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
             exact hva a (by simpa [Mem.perm, hc] using hm)
theorem traceStreamBytes_append (stream : OutputStream) (tr1 tr2 : List TraceEvent) :
    ProcessOutcome.traceStreamBytes stream (tr1 ++ tr2) =
      ProcessOutcome.traceStreamBytes stream tr1 ++ ProcessOutcome.traceStreamBytes stream tr2 := List.filterMap_append
theorem traceStreamBytes_append_same (stream : OutputStream) (tr : List TraceEvent) (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes stream (tr ++ TraceEvent.ofBytes stream bs) =
      ProcessOutcome.traceStreamBytes stream tr ++ bs := by
  rw [traceStreamBytes_append]; congr 1
  have hself : (stream == stream) = true := by cases stream with | stdout | stderr => rfl | fd n => exact beq_self_eq_true n
  unfold ProcessOutcome.traceStreamBytes TraceEvent.ofBytes
  induction bs with | nil => rfl | cons b _ ih => simp only [List.map_cons, List.filterMap_cons, hself, ↓reduceIte]; exact congrArg (b :: ·) ih
theorem traceStreamBytes_append_ne {s1 s2 : OutputStream} (hne : s1 ≠ s2)
    (tr : List TraceEvent) (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes s1 (tr ++ TraceEvent.ofBytes s2 bs) = ProcessOutcome.traceStreamBytes s1 tr := by
  rw [traceStreamBytes_append]
  have hbeq : (s2 == s1) = false := by
    cases s1 <;> cases s2 <;> first | exact absurd rfl hne | rfl | skip
    rename_i n1 n2; change (n2 == n1) = false
    exact beq_eq_false_iff_ne.mpr (fun h => hne (congrArg OutputStream.fd h.symm))
  have hnil : ProcessOutcome.traceStreamBytes s1 (TraceEvent.ofBytes s2 bs) = [] := by
    unfold ProcessOutcome.traceStreamBytes TraceEvent.ofBytes
    induction bs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.filterMap_cons, hbeq, Bool.false_eq_true, ↓reduceIte]; exact ih
  rw [hnil, List.append_nil]

end LinuxMem

/-! ## 2. `LinuxMemRel` Extraction Lemmas -/

section LinuxMemRelHelpers

variable {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}

theorem linuxMemRel_mono_right {f1 f2 : LinuxMemFrag}
    (h : LinuxMemRel cfg m os (f1 • f2)) : LinuxMemRel cfg m os f2 :=
  linuxMemRel_mono_left (Iris.ORA.comm (x := f1) (y := f2) ▸ h)
theorem linuxMemRel_ptsTo_len_le {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr dq bs)) : bs.length ≤ 2 ^ 64 :=
  Classical.byContradiction fun hgt => by
    obtain ⟨_, _, hag, _⟩ := hrel.1 0#64 (.inr (.discard, badAgreeByte)) (by simp only [LinuxMemFrag.fragPtsTo, hgt, ↓reduceIte, beq_self_eq_true])
    exact badAgreeByte_not_valid (hag ▸ Iris.Agree.toAgree_valid)
theorem linuxMemRel_ptsTo_bytes {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr dq bs)) :
    ∀ (i : Nat) (hi : i < bs.length),
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧ m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi ∧
      (m.perm (addr + BitVec.ofNat 64 i)).r = true := by
  have hlen := linuxMemRel_ptsTo_len_le hrel; intro i hi
  have hdiff := LinuxMem.sub_add_ofNat64_toNat (addr := addr) (i := i) (by omega)
  have hcell : (LinuxMemFrag.fragPtsTo addr dq bs).dataMem (addr + BitVec.ofNat 64 i) = some (.inr (dq, Iris.toAgree ⟨bs[i]'hi⟩)) := by
    simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hdiff, hi, ↓reduceDIte]
  obtain ⟨_, b, hag, hnlf, hr8, hperm⟩ := hrel.1 _ _ hcell
  cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag); refine ⟨hnlf, hr8, ?_⟩
  cases dq with | discard => exact hperm | own _ | ownDiscard _ => change m.perm _ = some Perm.rw at hperm; rw [hperm]; rfl
theorem linuxMemRel_ptsTo_canRead {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr dq bs)) : m.canRead addr bs.length = true := by
  have hbytes := linuxMemRel_ptsTo_bytes hrel; unfold Mem.canRead; rw [Bool.and_eq_true]
  exact ⟨LinuxMem.allPerm_of_pointwise fun i hi => (hbytes i hi).2.2, LinuxMem.allMetaReadable_of_pointwise fun i hi => (hbytes i hi).1⟩
theorem linuxMemRel_ptsTo_canWrite_full {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr (.own 1) bs)) :
    (∀ a, (a - addr).toNat < bs.length → m.perm a = some Perm.rw) ∧ m.canWrite addr bs.length = true := by
  have hlen := linuxMemRel_ptsTo_len_le hrel
  have hperm : ∀ a, (a - addr).toNat < bs.length → m.perm a = some Perm.rw := fun a hIdx => by
    obtain ⟨_, _, _, _, _, hp⟩ := hrel.1 a (.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩))
      (by simp only [LinuxMemFrag.fragPtsTo, hlen, ↓reduceIte, hIdx, ↓reduceDIte])
    exact hp
  refine ⟨hperm, LinuxMem.allPerm_of_pointwise fun i hi => ?_⟩
  have hdiff := LinuxMem.sub_add_ofNat64_toNat (addr := addr) (i := i) (by omega); rw [hperm _ (by omega)]; rfl
theorem linuxMemRel_ptsTo_readBytes {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr dq bs)) : m.readBytes addr bs.length = bs :=
  LinuxMem.readBytes_eq_of_bytes fun i hi => (linuxMemRel_ptsTo_bytes hrel i hi).2.1
theorem linuxMemRel_ptsToUninit_len_le {addr : BitVec 64} {len : Nat}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr len)) : len ≤ 2 ^ 64 :=
  Classical.byContradiction fun hgt =>
    hrel.1 0#64 .invalid (by simp only [LinuxMemFrag.fragPtsToUninit, hgt, ↓reduceIte, beq_self_eq_true])
theorem linuxMemRel_ptsToUninit_canWrite {addr : BitVec 64} {len : Nat}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr len)) :
    (∀ a, (a - addr).toNat < len → m.perm a = some Perm.rw ∧ m.isLazyFree a = false) ∧ m.canWrite addr len = true := by
  have hlen := linuxMemRel_ptsToUninit_len_le hrel
  have hperm : ∀ a, (a - addr).toNat < len → m.perm a = some Perm.rw ∧ m.isLazyFree a = false := fun a hIdx =>
    hrel.1 a (.inl (.excl ⟨.uninit⟩)) (by simp only [LinuxMemFrag.fragPtsToUninit, hlen, ↓reduceIte, hIdx])
  refine ⟨hperm, LinuxMem.allPerm_of_pointwise fun i hi => ?_⟩
  have hdiff := LinuxMem.sub_add_ofNat64_toNat (addr := addr) (i := i) (by omega); rw [(hperm _ (by omega)).1]; rfl
theorem linuxMemRel_protNone_perm {addr : BitVec 64} {len : Nat}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragProtNone addr len)) :
    len ≤ 2 ^ 64 ∧ ∀ a, (a - addr).toNat < len → m.perm a = some Perm.protNone ∧ m.isLazyFree a = false := by
  have hlen : len ≤ 2 ^ 64 := Classical.byContradiction fun hgt =>
    hrel.1 0#64 .invalid (by simp only [LinuxMemFrag.fragProtNone, hgt, ↓reduceIte, beq_self_eq_true])
  exact ⟨hlen, fun a hIdx => hrel.1 a (.inl (.excl ⟨.protNone⟩)) (by simp only [LinuxMemFrag.fragProtNone, hlen, ↓reduceIte, hIdx])⟩
theorem linuxMemRel_lazyFree_perm {addr : BitVec 64} {len : Nat}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragLazyFree addr len)) :
    len ≤ 2 ^ 64 ∧ ∀ a, (a - addr).toNat < len → m.perm a = some Perm.rw := by
  have hlen : len ≤ 2 ^ 64 := Classical.byContradiction fun hgt =>
    hrel.1 0#64 .invalid (by simp only [LinuxMemFrag.fragLazyFree, hgt, ↓reduceIte, beq_self_eq_true])
  exact ⟨hlen, fun a hIdx => hrel.1 a (.inl (.excl ⟨.lazyFree⟩)) (by simp only [LinuxMemFrag.fragLazyFree, hlen, ↓reduceIte, hIdx])⟩

theorem linuxMemRel_brk_eq {brkStart brk : BitVec 64}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragBrk brkStart brk)) : os.brkStart = brkStart ∧ os.brk = brk := hrel.2.2.2.1
theorem linuxMemRel_physBudget_le {n : Nat}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPhysMem n)) : n ≤ os.physMemAvail := hrel.2.2.2.2.1
theorem linuxMemRel_fdCredit_le {k : Nat}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdCredit k)) : k ≤ freeDynamicFds os.fs := hrel.2.2.2.2.2.2.1
theorem linuxMemRel_stdin_stdioClosed {rem : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdin rem)) :
    os.fs.stdioClosed = 0#3 := hrel.2.2.2.2.2.2.2.1.2.1
theorem linuxMemRel_stdin_noClosedStdio {rem : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdin rem)) :
    os.fs.hasClosedFreeStdioSlot = false := by
  have hcl := linuxMemRel_stdin_stdioClosed hrel
  simp [FsState.hasClosedFreeStdioSlot, FsState.isStdioClosed, hcl]
theorem linuxMemRel_stdin_full {rem : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdin rem)) :
    ∃ pos : Nat, os.fs.fds 0#64 = some (stdioStdinFd pos) ∧ os.fs.stdinPos = pos ∧
      os.fs.stdinQueue = [] ∧ os.fs.stdin.drop pos = rem := hrel.2.2.2.2.2.2.2.1.2.2
theorem linuxMemRel_stdin_eq {rem : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdin rem)) :
    ∃ pos : Nat, os.fs.fds 0#64 = some (stdioStdinFd pos) ∧ os.fs.stdin.drop pos = rem :=
  let ⟨pos, hfd, _, _, hdrop⟩ := linuxMemRel_stdin_full hrel; ⟨pos, hfd, hdrop⟩
theorem linuxMemRel_stdinInteractive_full {pos : Nat} {avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {allBytes : Option (List (BitVec 8))}
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :
    os.fs.stdinKind = kIn ∧ os.fs.stdoutKind = kOut ∧ os.fs.stderrKind = kErr ∧
    os.fs.stdioClosed = closed ∧
    (os.fs.isStdioClosed 0#64 = false →
      ∃ off0 : Nat, off0 ≤ allBytes.elim pos List.length ∧ os.fs.fds 0#64 = some (stdioStdinFd off0)) ∧
    (os.fs.isStdioClosed 0#64 = true → os.fs.fds 0#64 = none) ∧
    os.fs.stdinPos = pos ∧ pos ≤ os.fs.stdin.length ∧
    os.fs.stdin.drop pos = avail ∧ os.fs.stdinQueue = queue :=
  let ⟨h1, h2, h3, h4, h5, h6, _, _, _, _, h7, h8, h9, h10, _⟩ := hrel.2.2.2.2.2.2.2.1
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
theorem linuxMemRel_stdinInteractive_allBytes {pos : Nat} {avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {allBytes : Option (List (BitVec 8))}
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :
    ∀ bs, allBytes = some bs → os.fs.allStdin = bs :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hall⟩ := hrel.2.2.2.2.2.2.2.1
  hall
theorem linuxMemRel_stdinInteractive_noClosedStdio {pos : Nat} {avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {kIn kOut kErr : StdioKind}
    {allBytes : Option (List (BitVec 8))}
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes)) :
    os.fs.hasClosedFreeStdioSlot = false := by
  have hcl := (linuxMemRel_stdinInteractive_full hrel).2.2.2.1
  simp [FsState.hasClosedFreeStdioSlot, FsState.isStdioClosed, hcl]
theorem linuxMemRel_stdinInteractive_stdio12 {pos : Nat} {avail : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {allBytes : Option (List (BitVec 8))}
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :
    (os.fs.isStdioClosed 1#64 = false →
      ∃ d : FdEntry, os.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) ∧
    (os.fs.isStdioClosed 1#64 = true → os.fs.fds 1#64 = none) ∧
    (os.fs.isStdioClosed 2#64 = false →
      ∃ d : FdEntry, os.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) ∧
    (os.fs.isStdioClosed 2#64 = true → os.fs.fds 2#64 = none) :=
  let ⟨_, _, _, _, _, _, h1o, h1c, h2o, h2c, _⟩ := hrel.2.2.2.2.2.2.2.1
  ⟨h1o, h1c, h2o, h2c⟩
theorem linuxMemRel_stdout_open {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdout bs)) : os.fs.isStdioClosed 1#64 = false := hrel.2.2.2.2.2.2.2.2.1.1
theorem linuxMemRel_stdout_fd1 {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdout bs)) :
    ∃ d : FdEntry, os.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := hrel.2.2.2.2.2.2.2.2.1.2.1
theorem linuxMemRel_stdout_eq {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdout bs)) : ProcessOutcome.traceStreamBytes .stdout os.trace = bs := hrel.2.2.2.2.2.2.2.2.1.2.2
theorem linuxMemRel_stderr_open {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStderr bs)) : os.fs.isStdioClosed 2#64 = false := hrel.2.2.2.2.2.2.2.2.2.1.1
theorem linuxMemRel_stderr_fd2 {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStderr bs)) :
    ∃ d : FdEntry, os.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := hrel.2.2.2.2.2.2.2.2.2.1.2.1
theorem linuxMemRel_stderr_eq {bs : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStderr bs)) : ProcessOutcome.traceStreamBytes .stderr os.trace = bs := hrel.2.2.2.2.2.2.2.2.2.1.2.2
theorem linuxMemRel_channelTrace_eq {evs : List StdioChannelEvent}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragChannelTrace evs)) :
    stdioChannelTrace os.trace = evs := hrel.2.2.2.2.2.2.2.2.1.2
theorem linuxMemRel_sigActions_eq {acts : BitVec 32 → SigAction}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragSigActions acts)) : os.sigActions = acts := hrel.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem linuxMemRel_sigAltStack_eq {sas : SigAltStack}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragSigAltStack sas)) : os.sigAltStack = sas := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem linuxMemRel_sigMask_eq {mask : BitVec 64}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragSigMask mask)) : os.sigMask = mask := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem linuxMemRel_sigPending_eq {pend : BitVec 64}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragSigPending pend)) : os.sigPending = pend := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem linuxMemRel_vaSlots {f : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os f) : VaSlotsRelCore cfg m f.os.vaSlots := hrel.2.2.2.2.2.2.2.2.2.2.2.1

theorem linuxMemRel_fd_eq {fd : BitVec 64} {dq : Iris.DFrac} {entry : FdEntry}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdOwn fd dq entry)) : fd ≠ 0#64 ∧ ✓ dq ∧ os.fs.fds fd = some entry := by
  have hne0 : fd ≠ 0#64 := fun h0 => by
    subst h0; exact (hrel.2.2.2.2.2.1 0#64 (.discard, badAgreeFd) (by simp [LinuxMemFrag.fragFdOwn])).1 rfl
  have hf : (LinuxMemFrag.fragFdOwn fd dq entry).os.fds fd = some (dq, Iris.toAgree ⟨entry⟩) := by
    simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0]
  obtain ⟨_, hdq, e0, hag, hs0⟩ := hrel.2.2.2.2.2.1 fd _ hf
  cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag); exact ⟨hne0, hdq, hs0⟩

theorem linuxMemRel_fsEntries_eq {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFsEntries dq entries)) : ✓ dq ∧ os.fs.entries = entries := by
  obtain ⟨hdq, hag⟩ := hrel.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hdq, (congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag))).symm⟩

theorem linuxMemRel_allocFd_of_fdCredit (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdCredit 1)) :
    ∃ fd : Nat, (3 ≤ fd ∧ fd < FsState.maxOpenFds) ∧
      os.fs.allocFd = some (BitVec.ofNat 64 fd) ∧ os.fs.fds (BitVec.ofNat 64 fd) = none := by
  have hfc : 1 ≤ freeDynamicFds os.fs := linuxMemRel_fdCredit_le hrel
  unfold freeDynamicFds at hfc; let p := fun i : Nat => os.fs.fds (BitVec.ofNat 64 (i + 3)) == none
  cases hfind : (List.range (FsState.maxOpenFds - 3)).find? p with
  | none =>
    have := List.countP_eq_zero.mpr (List.find?_eq_none.mp hfind)
    change 1 ≤ (List.range (FsState.maxOpenFds - 3)).countP p at hfc; omega
  | some idx =>
    have hlt := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hp : p idx = true := List.find?_some hfind
    have hnone : os.fs.fds (BitVec.ofNat 64 (idx + 3)) = none := by
      cases hfd : os.fs.fds (BitVec.ofNat 64 (idx + 3)) <;> simp [p, hfd] at hp ⊢
    have hmax : FsState.maxOpenFds = 1024 := rfl
    refine ⟨idx + 3, ⟨by omega, by omega⟩, ?_, hnone⟩
    unfold FsState.allocFd
    change ((List.range (FsState.maxOpenFds - 3)).find? p).map (fun i => BitVec.ofNat 64 (i + 3)) = _
    rw [hfind]; rfl

/-! ## 3. Generic Preservation & Frame-Preserving `LinuxMemRel` Update Lemmas -/

theorem linuxMemRel_of_os_same {os' : LinuxOsState} {f : LinuxMemFrag}
    (hbrkS : os'.brkStart = os.brkStart) (hbrk : os'.brk = os.brk) (hphys : os'.physMemAvail = os.physMemAvail)
    (hfs : os'.fs = os.fs) (hout : ProcessOutcome.traceStreamBytes .stdout os'.trace = ProcessOutcome.traceStreamBytes .stdout os.trace)
    (herr : ProcessOutcome.traceStreamBytes .stderr os'.trace = ProcessOutcome.traceStreamBytes .stderr os.trace)
    (hch : stdioChannelTrace os'.trace = stdioChannelTrace os.trace)
    (hsa : os'.sigActions = os.sigActions) (hsas : os'.sigAltStack = os.sigAltStack)
    (hsm : os'.sigMask = os.sigMask) (hsp : os'.sigPending = os.sigPending)
    (hrel : LinuxMemRel cfg m os f) : LinuxMemRel cfg m os' f := by
  rcases hrel with ⟨hd, hc, ha, hbrkR, hphysR, hfdsR, hfdcR, hsiR, hsoR, hseR, hfsR, hvaR, hsaR, hsasR, hsmR, hspR⟩
  refine ⟨hd, hc, ha, by show ExclOptRel (fun p => os'.brkStart = p.1 ∧ os'.brk = p.2) f.os.brk; rw [hbrkS, hbrk]; exact hbrkR,
    hphys ▸ hphysR, hfs ▸ hfdsR, hfs ▸ hfdcR, ?_, ?_, ?_,
    hfs ▸ hfsR, hvaR, hsa ▸ hsaR, hsas ▸ hsasR, hsm ▸ hsmR, hsp ▸ hspR⟩
  · cases h : f.os.stdin with
    | none => trivial
    | some e =>
      rw [h] at hsiR
      cases e with
      | invalid => exact False.elim hsiR
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdinViewRel, hfs] using hsiR
  · cases h : f.os.stdout with
    | none => trivial
    | some e =>
      rw [h] at hsoR
      cases e with
      | invalid => exact False.elim hsoR
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs => simpa [ExclOptRel, StdoutViewRel, hfs, hout] using hsoR
        | channel evs => simpa [ExclOptRel, StdoutViewRel, hch] using hsoR
  · cases h : f.os.stderr with
    | none => trivial
    | some e =>
      rw [h] at hseR
      cases e with
      | invalid => exact False.elim hseR
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs => simpa [ExclOptRel, StderrViewRel, hfs, herr] using hseR
        | inChannel => trivial
theorem linuxMemRel_of_mem_same_perm {m' : Memory} {f f' : LinuxMemFrag}
    (hperm : ∀ a, m'.perm a = m.perm a) (hanon : ∀ a, m'.isAnon a = m.isAnon a)
    (hfr : KeepsFrozen m m') (hcode : f'.codeMem = f.codeMem) (hos : f'.os = f.os)
    (hdata : ∀ a c, f'.dataMem a = some c → DataCellRel m' a c) (hrel : LinuxMemRel cfg m os f) : LinuxMemRel cfg m' os f' := by
  rcases hrel with ⟨_, hc, ha, hbrkR, hphysR, hfdsR, hfdcR, hsiR, hsoR, hseR, hfsR, hvaR, hsaR, hsasR, hsmR, hspR⟩
  exact ⟨hdata, hcode ▸ LinuxMem.codeMem_rel_of_keepsFrozen hfr hc,
    hos ▸ fun a ag hag => let ⟨heq, han⟩ := ha a ag hag; ⟨heq, fun hmp => by rw [hanon]; exact han (by rwa [← hperm])⟩,
    hos ▸ hbrkR, hos ▸ hphysR, hos ▸ hfdsR, hos ▸ hfdcR, hos ▸ hsiR, hos ▸ hsoR, hos ▸ hseR, hos ▸ hfsR,
    hos ▸ LinuxMem.vaSlotsRelCore_congr_perm hperm hvaR, hos ▸ hsaR, hos ▸ hsasR, hos ▸ hsmR, hos ▸ hspR⟩

private theorem linuxMemRel_upd_writeBytes_aux {addr : BitVec 64} {newBs : List (BitVec 8)} {fOld frame : LinuxMemFrag}
    (hcode : fOld.codeMem = fun _ => none) (hos : fOld.os = {}) (hlen64 : newBs.length ≤ 2 ^ 64)
    (hpermRw : ∀ a, (a - addr).toNat < newBs.length → m.perm a = some Perm.rw) (hcw : m.canWrite addr newBs.length = true)
    (hfrNone : ∀ a, (a - addr).toNat < newBs.length → frame.dataMem a = none)
    (hout : ∀ a, ¬ (a - addr).toNat < newBs.length → fOld.dataMem a = none)
    (hrel : LinuxMemRel cfg m os (fOld • frame)) :
    LinuxMemRel cfg (m.writeBytes addr newBs) os (LinuxMemFrag.fragPtsTo addr (.own 1) newBs • frame) := by
  refine linuxMemRel_of_mem_same_perm (LinuxMem.writeBytes_perm m addr newBs) (LinuxMem.writeBytes_anon m addr newBs)
    (LinuxMem.writeBytes_keepsFrozen hcw) (by simp [LinuxMemFrag.fragPtsTo, hcode]) (by simp [LinuxMemFrag.fragPtsTo, hos]) ?_ hrel
  intro a c hc; by_cases hIdx : (a - addr).toNat < newBs.length
  · have hnew : (LinuxMemFrag.fragPtsTo addr (.own 1) newBs).dataMem a = some (.inr (.own 1, Iris.toAgree ⟨newBs[(a - addr).toNat]'hIdx⟩)) := by
      simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]
    change (LinuxMemFrag.fragPtsTo addr (.own 1) newBs).dataMem a • frame.dataMem a = some c at hc
    rw [hnew, hfrNone a hIdx] at hc; injection hc with hcEq; subst hcEq
    have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
      rw [(BitVec.ofNat_toNat 64 (a - addr)).trans (BitVec.setWidth_eq _), BitVec.add_comm addr, BitVec.sub_add_cancel]
    have hin := LinuxMem.writeBytes_in m addr newBs hlen64 (a - addr).toNat hIdx; rw [ha_eq] at hin
    exact ⟨Iris.DFrac.valid_own_one, newBs[(a - addr).toNat]'hIdx, rfl, hin.1, hin.2,
      by show (m.writeBytes addr newBs).perm a = some Perm.rw; rw [LinuxMem.writeBytes_perm]; exact hpermRw a hIdx⟩
  · have hnewNone : (LinuxMemFrag.fragPtsTo addr (.own 1) newBs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]
    change (LinuxMemFrag.fragPtsTo addr (.own 1) newBs).dataMem a • frame.dataMem a = some c at hc; rw [hnewNone] at hc
    exact LinuxMem.dataCellRel_congr_cells (LinuxMem.writeBytes_cells_out m addr newBs hlen64 hIdx)
      (hrel.1 a c (by change fOld.dataMem a • frame.dataMem a = some c; rw [hout a hIdx]; exact hc))
theorem linuxMemRel_upd_ptsTo_writeBytes {addr : BitVec 64} {oldBs newBs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hlen : oldBs.length = newBs.length)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs • frame)) :
    LinuxMemRel cfg (m.writeBytes addr newBs) os (LinuxMemFrag.fragPtsTo addr (.own 1) newBs • frame) := by
  have hpre := linuxMemRel_mono_left hrel; have hlen64 : newBs.length ≤ 2 ^ 64 := hlen ▸ linuxMemRel_ptsTo_len_le hpre
  obtain ⟨hpermRw, hcw⟩ := linuxMemRel_ptsTo_canWrite_full hpre
  refine linuxMemRel_upd_writeBytes_aux rfl rfl hlen64 (fun a h => hpermRw a (hlen ▸ h)) (hlen ▸ hcw)
    (fun a hIdx => by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hIdxOld : (a - addr).toNat < oldBs.length := hlen ▸ hIdx
        have hbad := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = _
          rw [hfa]; simp only [LinuxMemFrag.fragPtsTo, hlen.symm ▸ hlen64, hIdxOld, ↓reduceIte, ↓reduceDIte]; rfl)
        rcases cf with _ | ⟨dq2, _⟩ | _ <;> first | exact False.elim hbad | exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hbad.1.validN))
    (fun a hIdx => by have hIdxOld : ¬ (a - addr).toNat < oldBs.length := hlen ▸ hIdx
                      simp only [LinuxMemFrag.fragPtsTo, hlen.symm ▸ hlen64, hIdxOld, ↓reduceIte, ↓reduceDIte]) hrel
theorem linuxMemRel_upd_uninit_writeBytes {addr : BitVec 64} {newBs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr newBs.length • frame)) :
    LinuxMemRel cfg (m.writeBytes addr newBs) os (LinuxMemFrag.fragPtsTo addr (.own 1) newBs • frame) := by
  have hpre := linuxMemRel_mono_left hrel; have hlen64 : newBs.length ≤ 2 ^ 64 := linuxMemRel_ptsToUninit_len_le hpre
  obtain ⟨hpermRw, hcw⟩ := linuxMemRel_ptsToUninit_canWrite hpre
  refine linuxMemRel_upd_writeBytes_aux rfl rfl hlen64 (fun a h => (hpermRw a h).1) hcw
    (fun a hIdx => by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hbad := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsToUninit addr newBs.length).dataMem a • frame.dataMem a = _
          rw [hfa]; simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]; rfl)
        rcases cf with (_ | _) | _ | _ <;> exact False.elim hbad)
    (fun a hIdx => by simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]) hrel

theorem linuxMemRel_upd_brk {brkStart brk brk' : BitVec 64} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragBrk brkStart brk • frame)) :
    LinuxMemRel cfg m (os.setBrk brk') (LinuxMemFrag.fragBrk brkStart brk' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, hbs, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hbrk
  exact ⟨hd, hc, ha, by show ExclOptRel _ ((LinuxMemFrag.fragBrk brkStart brk').os.brk • frame.os.brk); rw [hfrNone]; exact ⟨hbs, rfl⟩,
    hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
theorem linuxMemRel_upd_physBudget {n n' newAvail : Nat} {frame : LinuxMemFrag}
    (hle : n' + os.physMemAvail ≤ newAvail + n) (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPhysMem n • frame)) :
    LinuxMemRel cfg m (os.setPhysMemAvail newAvail) (LinuxMemFrag.fragPhysMem n' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  change n + frame.os.physBudget.val ≤ os.physMemAvail at hphys
  exact ⟨hd, hc, ha, hbrk, by show n' + frame.os.physBudget.val ≤ newAvail; omega, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
theorem linuxMemRel_sub_physBudget {n : Nat} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPhysMem n • frame)) :
    n ≤ os.physMemAvail ∧ LinuxMemRel cfg m (os.setPhysMemAvail (os.physMemAvail - n)) frame :=
  ⟨linuxMemRel_physBudget_le (linuxMemRel_mono_left hrel), by
    have := linuxMemRel_physBudget_le (linuxMemRel_mono_left hrel)
    simpa [LinuxMemFrag.fragPhysMem] using linuxMemRel_upd_physBudget (n' := 0) (newAvail := os.physMemAvail - n) (by omega) hrel⟩
theorem linuxMemRel_add_physBudget {n : Nat} {frame : LinuxMemFrag} (hrel : LinuxMemRel cfg m os frame) :
    LinuxMemRel cfg m (os.setPhysMemAvail (os.physMemAvail + n)) (LinuxMemFrag.fragPhysMem n • frame) :=
  linuxMemRel_upd_physBudget (n := 0) (n' := n) (newAvail := os.physMemAvail + n) (by omega) (by simpa [LinuxMemFrag.fragPhysMem] using hrel)
theorem stdioChannelTrace_append (tr₁ tr₂ : List TraceEvent) :
    stdioChannelTrace (tr₁ ++ tr₂) = stdioChannelTrace tr₁ ++ stdioChannelTrace tr₂ := by
  unfold stdioChannelTrace; exact List.filterMap_append
theorem stdioChannelTrace_ofStdinBytes (bs : List (BitVec 8)) :
    stdioChannelTrace (TraceEvent.ofStdinBytes bs) = bs.map .stdinByte := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => unfold stdioChannelTrace TraceEvent.ofStdinBytes at ih ⊢; simp [ih]
theorem stdioChannelTrace_ofBytes_stdout (bs : List (BitVec 8)) :
    stdioChannelTrace (TraceEvent.ofBytes .stdout bs) = bs.map .stdoutByte := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => unfold stdioChannelTrace TraceEvent.ofBytes at ih ⊢; simp [ih]
theorem stdioChannelTrace_ofBytes_stderr (bs : List (BitVec 8)) :
    stdioChannelTrace (TraceEvent.ofBytes .stderr bs) = bs.map .stderrByte := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => unfold stdioChannelTrace TraceEvent.ofBytes at ih ⊢; simp [ih]
theorem stdioChannelTrace_ofBytes_fd (fd : BitVec 64) (bs : List (BitVec 8)) :
    stdioChannelTrace (TraceEvent.ofBytes (.fd fd) bs) = [] := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => unfold stdioChannelTrace TraceEvent.ofBytes at ih ⊢; simp [ih]
theorem linuxMemRel_upd_stdin {rem rem' : List (BitVec 8)} {pos' : Nat} {frame : LinuxMemFrag}
    (hpos_eq : os.fs.stdinPos = pos')
    (hdrop : os.fs.stdin.drop pos' = rem') (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdin rem • frame)) :
    LinuxMemRel cfg m (os.setFs (os.fs.setFd 0#64 (some (stdioStdinFd pos')))) (LinuxMemFrag.fragStdin rem' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, hnoCh, hcl, _, _, _, hq, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsi
  have hfreeEq : freeDynamicFds (os.fs.setFd 0#64 (some (stdioStdinFd pos'))) = freeDynamicFds os.fs := by
    unfold freeDynamicFds; refine List.countP_congr fun i hi => ?_
    have hlt := List.mem_range.mp hi; have hmax : FsState.maxOpenFds = 1024 := rfl
    have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := fun heq => by
      have hv := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; simp at hv
    simp only [FsState.setFd, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hd, hc, ha, hbrk, hphys,
    fun fd x hx => let ⟨hne0, hdq, e, hag, hget⟩ := hfds fd x hx;
      ⟨hne0, hdq, e, hag, by simp only [LinuxOsState.setFs, FsState.setFd, beq_eq_false_iff_ne.mpr hne0, Bool.false_eq_true, ↓reduceIte, hget]⟩,
    by show (LinuxMemFrag.fragStdin rem' • frame).os.fdCredit.val ≤ freeDynamicFds (os.fs.setFd 0#64 (some (stdioStdinFd pos'))); rw [hfreeEq]; exact hfdc,
    by show ExclOptRel _ ((LinuxMemFrag.fragStdin rem').os.stdin • frame.os.stdin); rw [hfrNone]; exact ⟨hnoCh, hcl, pos', by simp [LinuxOsState.setFs, FsState.setFd], hpos_eq, hq, hdrop⟩,
    ?_, ?_, hfs, hva, hsa, hsas, hsm, hsp⟩
  · show ExclOptRel _ frame.os.stdout
    change ExclOptRel _ frame.os.stdout at hso
    cases hfrOut : frame.os.stdout with
    | none => trivial
    | some e =>
      rw [hfrOut] at hso
      cases e with
      | invalid => exact False.elim hso
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs =>
          obtain ⟨ho, ⟨d, hd1, hk, hw⟩, htr⟩ := hso
          exact ⟨ho, ⟨d, by simp only [LinuxOsState.setFs, FsState.setFd, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, hd1], hk, hw⟩, htr⟩
        | channel evs => exact hso
  · show ExclOptRel _ frame.os.stderr
    change ExclOptRel _ frame.os.stderr at hse
    cases hfrErr : frame.os.stderr with
    | none => trivial
    | some e =>
      rw [hfrErr] at hse
      cases e with
      | invalid => exact False.elim hse
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs =>
          obtain ⟨ho, ⟨d, hd2, hk, hw⟩, htr⟩ := hse
          exact ⟨ho, ⟨d, by simp only [LinuxOsState.setFs, FsState.setFd, show (2#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, hd2], hk, hw⟩, htr⟩
        | inChannel => trivial
theorem traceStreamBytes_append_ofStdinBytes (s : OutputStream) (tr : List TraceEvent) (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes s (tr ++ TraceEvent.ofStdinBytes bs) = ProcessOutcome.traceStreamBytes s tr := by
  have hnil : ProcessOutcome.traceStreamBytes s (TraceEvent.ofStdinBytes bs) = [] := by
    induction bs with
    | nil => rfl
    | cons _ _ ih => exact ih
  unfold ProcessOutcome.traceStreamBytes at hnil ⊢
  rw [List.filterMap_append, hnil, List.append_nil]
theorem linuxMemRel_upd_stdin_pos {rem rem' chunk : List (BitVec 8)} {pos' : Nat} {frame : LinuxMemFrag}
    (hdrop : os.fs.stdin.drop pos' = rem') (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdin rem • frame)) :
    LinuxMemRel cfg m ((os.setFs ({ os.fs with stdinPos := pos' }.setFd 0#64 (some (stdioStdinFd pos')))).appendTrace (TraceEvent.ofStdinBytes chunk))
      (LinuxMemFrag.fragStdin rem' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, hnoCh, hcl, _, _, _, hq, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsi
  have hfreeEq : freeDynamicFds ({ os.fs with stdinPos := pos' }.setFd 0#64 (some (stdioStdinFd pos'))) = freeDynamicFds os.fs := by
    unfold freeDynamicFds; refine List.countP_congr fun i hi => ?_
    have hlt := List.mem_range.mp hi; have hmax : FsState.maxOpenFds = 1024 := rfl
    have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := fun heq => by
      have hv := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; simp at hv
    simp only [FsState.setFd, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hd, hc, ha, hbrk, hphys,
    fun fd x hx => let ⟨hne0, hdq, e, hag, hget⟩ := hfds fd x hx;
      ⟨hne0, hdq, e, hag, by simp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, beq_eq_false_iff_ne.mpr hne0, Bool.false_eq_true, ↓reduceIte, hget]⟩,
    hfreeEq.symm ▸ hfdc,
    by show ExclOptRel _ ((LinuxMemFrag.fragStdin rem').os.stdin • frame.os.stdin); rw [hfrNone]; exact ⟨hnoCh, hcl, pos', by simp [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd], rfl, hq, hdrop⟩,
    ?_, ?_, hfs, hva, hsa, hsas, hsm, hsp⟩
  · show ExclOptRel _ frame.os.stdout
    change ExclOptRel _ frame.os.stdout at hso
    cases hfrOut : frame.os.stdout with
    | none => trivial
    | some e =>
      rw [hfrOut] at hso
      cases e with
      | invalid => exact False.elim hso
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs =>
          obtain ⟨ho, ⟨d, hd1, hk, hw⟩, htr⟩ := hso
          refine ⟨ho, ⟨d, by simp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, hd1], hk, hw⟩, ?_⟩
          show ProcessOutcome.traceStreamBytes .stdout (os.trace ++ TraceEvent.ofStdinBytes chunk) = bs
          rw [traceStreamBytes_append_ofStdinBytes]; exact htr
        | channel evs =>
          exact False.elim (hnoCh evs (by change frame.os.stdout = _; exact hfrOut))
  · show ExclOptRel _ frame.os.stderr
    change ExclOptRel _ frame.os.stderr at hse
    cases hfrErr : frame.os.stderr with
    | none => trivial
    | some e =>
      rw [hfrErr] at hse
      cases e with
      | invalid => exact False.elim hse
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs =>
          obtain ⟨ho, ⟨d, hd2, hk, hw⟩, htr⟩ := hse
          refine ⟨ho, ⟨d, by simp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, show (2#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, hd2], hk, hw⟩, ?_⟩
          show ProcessOutcome.traceStreamBytes .stderr (os.trace ++ TraceEvent.ofStdinBytes chunk) = bs
          rw [traceStreamBytes_append_ofStdinBytes]; exact htr
        | inChannel => trivial
theorem linuxMemRel_upd_stdout_append {outBs bs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStdout outBs • frame)) :
    LinuxMemRel cfg m (os.appendTrace (TraceEvent.ofBytes .stdout bs)) (LinuxMemFrag.fragStdout (outBs ++ bs) • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, hopen, hfd1, hEq⟩ := LinuxMem.exclOptRel_op_some_frame_none hso
  refine ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, ?_,
    by show ExclOptRel _ ((LinuxMemFrag.fragStdout (outBs ++ bs)).os.stdout • frame.os.stdout); rw [hfrNone]
       exact ⟨hopen, hfd1, by show ProcessOutcome.traceStreamBytes .stdout (os.trace ++ TraceEvent.ofBytes .stdout bs) = outBs ++ bs; rw [LinuxMem.traceStreamBytes_append_same, hEq]⟩,
    ?_, hfs, hva, hsa, hsas, hsm, hsp⟩
  · show ExclOptRel _ frame.os.stdin
    change ExclOptRel _ frame.os.stdin at hsi
    cases hfrIn : frame.os.stdin with
    | none => trivial
    | some e =>
      rw [hfrIn] at hsi
      cases e with
      | invalid => exact False.elim hsi
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | interactive _ _ _ _ _ _ => exact hsi
        | batch rem =>
          refine ⟨fun evs hch => ?_, hsi.2⟩
          change (LinuxMemFrag.fragStdout (outBs ++ bs)).os.stdout • frame.os.stdout = _ at hch
          rw [hfrNone] at hch; cases hch
  · show ExclOptRel _ frame.os.stderr
    change ExclOptRel _ frame.os.stderr at hse
    cases hfrErr : frame.os.stderr with
    | none => trivial
    | some e =>
      rw [hfrErr] at hse
      cases e with
      | invalid => exact False.elim hse
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch errBs =>
          refine ⟨hse.1, hse.2.1, ?_⟩
          show ProcessOutcome.traceStreamBytes .stderr (os.trace ++ TraceEvent.ofBytes .stdout bs) = errBs
          rw [LinuxMem.traceStreamBytes_append_ne (by decide)]; exact hse.2.2
        | inChannel => trivial
theorem linuxMemRel_upd_stderr_append {errBs bs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragStderr errBs • frame)) :
    LinuxMemRel cfg m (os.appendTrace (TraceEvent.ofBytes .stderr bs)) (LinuxMemFrag.fragStderr (errBs ++ bs) • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, hopen, hfd2, hEq⟩ := LinuxMem.exclOptRel_op_some_frame_none hse
  refine ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, ?_,
    by show ExclOptRel _ ((LinuxMemFrag.fragStderr (errBs ++ bs)).os.stderr • frame.os.stderr); rw [hfrNone]
       exact ⟨hopen, hfd2, by show ProcessOutcome.traceStreamBytes .stderr (os.trace ++ TraceEvent.ofBytes .stderr bs) = errBs ++ bs; rw [LinuxMem.traceStreamBytes_append_same, hEq]⟩,
    hfs, hva, hsa, hsas, hsm, hsp⟩
  show ExclOptRel _ frame.os.stdout
  change ExclOptRel _ frame.os.stdout at hso
  cases hfrOut : frame.os.stdout with
  | none => trivial
  | some e =>
    rw [hfrOut] at hso
    cases e with
    | invalid => exact False.elim hso
    | excl v =>
      rcases v with ⟨v⟩
      cases v with
      | batch outBs =>
        refine ⟨hso.1, hso.2.1, ?_⟩
        show ProcessOutcome.traceStreamBytes .stdout (os.trace ++ TraceEvent.ofBytes .stderr bs) = outBs
        rw [LinuxMem.traceStreamBytes_append_ne (by decide)]; exact hso.2.2
      | channel evs =>
        exact False.elim (hso.1 errBs (by change (LinuxMemFrag.fragStderr errBs).os.stderr • frame.os.stderr = _; rw [hfrNone]; rfl))
theorem linuxMemRel_upd_nonStdio_trace {evs : List TraceEvent} {frame : LinuxMemFrag}
    (hout : ProcessOutcome.traceStreamBytes .stdout evs = []) (herr : ProcessOutcome.traceStreamBytes .stderr evs = [])
    (hch : stdioChannelTrace evs = [])
    (hrel : LinuxMemRel cfg m os frame) : LinuxMemRel cfg m (os.appendTrace evs) frame :=
  linuxMemRel_of_os_same (os := os) (os' := os.appendTrace evs) rfl rfl rfl rfl
    (by simp [LinuxOsState.appendTrace, LinuxMem.traceStreamBytes_append, hout])
    (by simp [LinuxOsState.appendTrace, LinuxMem.traceStreamBytes_append, herr])
    (by simp [LinuxOsState.appendTrace, stdioChannelTrace_append, hch]) rfl rfl rfl rfl hrel

theorem linuxMemRel_upd_channel_stdout {evs : List StdioChannelEvent} {bs : List (BitVec 8)}
    {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragChannelTrace evs • frame)) :
    LinuxMemRel cfg m (os.appendTrace (TraceEvent.ofBytes .stdout bs))
      (LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stdoutByte) • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrOut, hnoErr, hChEq⟩ := LinuxMem.exclOptRel_op_some_frame_none hso
  obtain ⟨hfrErr, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hse
  refine ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, ?_,
    by show ExclOptRel _ ((LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stdoutByte)).os.stdout • frame.os.stdout)
       rw [hfrOut]
       refine ⟨(fun b hb => by
         change (LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stdoutByte)).os.stderr • frame.os.stderr = _ at hb
         rw [hfrErr] at hb; cases hb), ?_⟩
       show stdioChannelTrace (os.trace ++ TraceEvent.ofBytes .stdout bs) = evs ++ bs.map .stdoutByte
       rw [stdioChannelTrace_append, hChEq, stdioChannelTrace_ofBytes_stdout],
    by show ExclOptRel _ ((LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stdoutByte)).os.stderr • frame.os.stderr)
       rw [hfrErr]; trivial,
    hfs, hva, hsa, hsas, hsm, hsp⟩
  show ExclOptRel _ frame.os.stdin
  change ExclOptRel _ frame.os.stdin at hsi
  cases hfrIn : frame.os.stdin with
  | none => trivial
  | some e =>
    rw [hfrIn] at hsi
    cases e with
    | invalid => exact False.elim hsi
    | excl v =>
      rcases v with ⟨v⟩
      cases v with
      | interactive _ _ _ _ _ _ => exact hsi
      | batch _ =>
        exact False.elim (hsi.1 evs (by
          change (LinuxMemFrag.fragChannelTrace evs).os.stdout • frame.os.stdout = _
          rw [hfrOut]; rfl))

theorem linuxMemRel_upd_channel_stderr {evs : List StdioChannelEvent} {bs : List (BitVec 8)}
    {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragChannelTrace evs • frame)) :
    LinuxMemRel cfg m (os.appendTrace (TraceEvent.ofBytes .stderr bs))
      (LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stderrByte) • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrOut, hnoErr, hChEq⟩ := LinuxMem.exclOptRel_op_some_frame_none hso
  obtain ⟨hfrErr, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hse
  refine ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, ?_,
    by show ExclOptRel _ ((LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stderrByte)).os.stdout • frame.os.stdout)
       rw [hfrOut]
       refine ⟨(fun b hb => by
         change (LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stderrByte)).os.stderr • frame.os.stderr = _ at hb
         rw [hfrErr] at hb; cases hb), ?_⟩
       show stdioChannelTrace (os.trace ++ TraceEvent.ofBytes .stderr bs) = evs ++ bs.map .stderrByte
       rw [stdioChannelTrace_append, hChEq, stdioChannelTrace_ofBytes_stderr],
    by show ExclOptRel _ ((LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stderrByte)).os.stderr • frame.os.stderr)
       rw [hfrErr]; trivial,
    hfs, hva, hsa, hsas, hsm, hsp⟩
  show ExclOptRel _ frame.os.stdin
  change ExclOptRel _ frame.os.stdin at hsi
  cases hfrIn : frame.os.stdin with
  | none => trivial
  | some e =>
    rw [hfrIn] at hsi
    cases e with
    | invalid => exact False.elim hsi
    | excl v =>
      rcases v with ⟨v⟩
      cases v with
      | interactive _ _ _ _ _ _ => exact hsi
      | batch _ =>
        exact False.elim (hsi.1 evs (by
          change (LinuxMemFrag.fragChannelTrace evs).os.stdout • frame.os.stdout = _
          rw [hfrOut]; rfl))

theorem linuxMemRel_upd_stdinInteractive_read
    {pos pos' : Nat} {avail avail' chunk stdin' : List (BitVec 8)} {queue queue' : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    {frame : LinuxMemFrag}
    (hopen0 : os.fs.isStdioClosed 0#64 = false)
    (hplen' : pos' ≤ stdin'.length)
    (hdrop' : stdin'.drop pos' = avail')
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
        (LinuxMemFrag.fragChannelTrace evs • frame)))
    (hall' : stdin' ++ queue'.flatten = os.fs.allStdin := by rfl) :
    LinuxMemRel cfg m
      ((os.setFs ({ os.fs with stdin := stdin', stdinQueue := queue', stdinPos := pos' }.setFd 0#64
        (some (stdioStdinFd pos')))).appendTrace (TraceEvent.ofStdinBytes chunk))
      (LinuxMemFrag.fragStdinInteractive pos' avail' queue' kIn kOut kErr closed allBytes •
        (LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte) • frame)) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrIn, hk1, hk2, hk3, hcl, _, _, h1o, h1c, h2o, h2c, _, _, _, _, hall⟩ :=
    LinuxMem.exclOptRel_op_some_frame_none hsi
  have hfrIn0 : frame.os.stdin = none := by
    change none • frame.os.stdin = none at hfrIn; exact hfrIn
  have hso' : ExclOptRel (StdoutViewRel os ((LinuxMemFrag.fragChannelTrace evs).os.stderr • frame.os.stderr))
      ((LinuxMemFrag.fragChannelTrace evs).os.stdout • frame.os.stdout) := hso
  obtain ⟨hfrOut, _, hChEq⟩ := LinuxMem.exclOptRel_op_some_frame_none hso'
  have hse' : ExclOptRel (StderrViewRel os) ((LinuxMemFrag.fragChannelTrace evs).os.stderr • frame.os.stderr) := hse
  obtain ⟨hfrErr, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hse'
  have hfreeEq : freeDynamicFds ({ os.fs with stdin := stdin', stdinQueue := queue', stdinPos := pos' }.setFd 0#64
      (some (stdioStdinFd pos'))) = freeDynamicFds os.fs := by
    unfold freeDynamicFds; refine List.countP_congr fun i hi => ?_
    have hlt := List.mem_range.mp hi; have hmax : FsState.maxOpenFds = 1024 := rfl
    have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := fun heq => by
      have hv := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; simp at hv
    simp only [FsState.setFd, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hd, hc, ha, hbrk, hphys,
    fun fd x hx => let ⟨hne0, hdq, e, hag, hget⟩ := hfds fd x hx;
      ⟨hne0, hdq, e, hag, by simp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, beq_eq_false_iff_ne.mpr hne0, Bool.false_eq_true, ↓reduceIte, hget]⟩,
    hfreeEq.symm ▸ hfdc, ?_, ?_, ?_, hfs, hva, hsa, hsas, hsm, hsp⟩
  · show ExclOptRel _ ((LinuxMemFrag.fragStdinInteractive pos' avail' queue' kIn kOut kErr closed allBytes).os.stdin • (none • frame.os.stdin))
    rw [hfrIn0]
    exact ⟨hk1, hk2, hk3, hcl,
      (fun _ => ⟨pos', by
        cases allBytes with
        | none => exact Nat.le_refl _
        | some bs =>
          have hbs : os.fs.allStdin = bs := hall bs rfl
          have hlen : bs.length = stdin'.length + queue'.flatten.length := by
            rw [← hbs, ← hall', List.length_append]
          change pos' ≤ bs.length; omega,
        by simp [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd]⟩),
      (fun hcl0 => by
        change os.fs.isStdioClosed 0#64 = true at hcl0
        rw [hopen0] at hcl0; cases hcl0),
      (fun h => let ⟨d, hd1, hk, hw⟩ := h1o h; ⟨d, by simp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, hd1], hk, hw⟩),
      (fun h => by simp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact h1c h),
      (fun h => let ⟨d, hd2, hk, hw⟩ := h2o h; ⟨d, by simp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, show (2#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, hd2], hk, hw⟩),
      (fun h => by simp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, show (2#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact h2c h),
      rfl, hplen', hdrop', rfl,
      (fun bs hbs => by
        change stdin' ++ queue'.flatten = bs
        rw [hall']; exact hall bs hbs)⟩
  · show ExclOptRel _ ((LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.stdout • frame.os.stdout)
    rw [hfrOut]
    refine ⟨(fun b hb => by
      change (LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.stderr • frame.os.stderr = _ at hb
      rw [hfrErr] at hb; cases hb), ?_⟩
    show stdioChannelTrace (os.trace ++ TraceEvent.ofStdinBytes chunk) = evs ++ chunk.map .stdinByte
    rw [stdioChannelTrace_append, hChEq, stdioChannelTrace_ofStdinBytes]
  · show ExclOptRel _ ((LinuxMemFrag.fragChannelTrace (evs ++ chunk.map .stdinByte)).os.stderr • frame.os.stderr)
    rw [hfrErr]; trivial

theorem linuxMemRel_upd_sigActions {acts acts' : BitVec 32 → SigAction} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragSigActions acts • frame)) :
    LinuxMemRel cfg m { os with sigActions := acts' } (LinuxMemFrag.fragSigActions acts' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsa
  exact ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva,
    by show ExclOptRel _ ((LinuxMemFrag.fragSigActions acts').os.sigActions • frame.os.sigActions); rw [hfrNone]; rfl, hsas, hsm, hsp⟩
theorem linuxMemRel_upd_sigAltStack {sas sas' : SigAltStack} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragSigAltStack sas • frame)) :
    LinuxMemRel cfg m (os.setSigAltStack sas') (LinuxMemFrag.fragSigAltStack sas' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsas
  exact ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa,
    by show ExclOptRel _ ((LinuxMemFrag.fragSigAltStack sas').os.sigAltStack • frame.os.sigAltStack); rw [hfrNone]; rfl, hsm, hsp⟩
theorem linuxMemRel_upd_sigMask {mask mask' : BitVec 64} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragSigMask mask • frame)) :
    LinuxMemRel cfg m (os.setSigMask mask') (LinuxMemFrag.fragSigMask mask' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsm
  exact ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas,
    by show ExclOptRel _ ((LinuxMemFrag.fragSigMask mask').os.sigMask • frame.os.sigMask); rw [hfrNone]; rfl, hsp⟩
theorem linuxMemRel_upd_sigPending {pend pend' : BitVec 64} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragSigPending pend • frame)) :
    LinuxMemRel cfg m (os.setSigPending pend') (LinuxMemFrag.fragSigPending pend' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp, hoom⟩
  obtain ⟨hfrNone, _⟩ := LinuxMem.exclOptRel_op_some_frame_none hsp
  exact ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm,
    by show ExclOptRel _ ((LinuxMemFrag.fragSigPending pend').os.sigPending • frame.os.sigPending); rw [hfrNone]; rfl, hoom⟩

private theorem countP_set_false_of_mem {l : List Nat} (hnd : l.Nodup) {p q : Nat → Bool}
    {i0 : Nat} (hmem : i0 ∈ l) (hp0 : p i0 = true) (hq0 : q i0 = false)
    (heq : ∀ i ∈ l, i ≠ i0 → q i = p i) : l.countP p = l.countP q + 1 := by
  induction l with
  | nil => nomatch hmem
  | cons a rest ih =>
    obtain ⟨ha_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd; by_cases hai : a = i0
    · subst hai
      have hr : rest.countP p = rest.countP q :=
        List.countP_congr fun i hi => by rw [heq i (List.mem_cons_of_mem _ hi) (fun h => ha_not_mem (h ▸ hi))]
      simp [hp0, hq0, hr]
    · have hih := ih hnd_rest ((List.mem_cons.mp hmem).resolve_left (Ne.symm hai)) (fun i hi => heq i (List.mem_cons_of_mem _ hi))
      simp only [List.countP_cons, heq a (List.mem_cons_self ..) hai, hih]; omega
private theorem freeDynamicFds_flip {fs1 fs2 : FsState} {fd : BitVec 64}
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (h1 : fs1.fds fd = none) (h2 : fs2.fds fd ≠ none) (heq : ∀ k, k ≠ fd → fs2.fds k = fs1.fds k) :
    freeDynamicFds fs1 = freeDynamicFds fs2 + 1 := by
  have hmax : FsState.maxOpenFds = 1024 := rfl
  have hi0 : BitVec.ofNat 64 (fd.toNat - 3 + 3) = fd := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  unfold freeDynamicFds
  refine countP_set_false_of_mem List.nodup_range (i0 := fd.toNat - 3) (List.mem_range.mpr (by omega))
    (by rw [hi0, h1]; rfl) (by rw [hi0]; cases h : fs2.fds fd with | none => exact absurd h h2 | some _ => rfl) fun i hi _ => ?_
  have := List.mem_range.mp hi
  exact congrArg (· == none) (heq _ fun h => by have hv := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hv; omega)
private theorem stdio_fd_rel_setFd {k fd : BitVec 64} {val : Option FdEntry}
    (hk : fd = k → ∀ d, os.fs.fds k = some d → ∃ d', val = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode)
    (hkn : fd = k → os.fs.fds k = none → val = none) :
    ((∃ d, os.fs.fds k = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) →
      ∃ d', (os.fs.setFd fd val).fds k = some d' ∧ d'.kind = .stdio ∧ d'.accMode.canWrite = true) ∧
    (os.fs.fds k = none → (os.fs.setFd fd val).fds k = none) := by
  constructor
  · rintro ⟨d, hfd, hkd, hwr⟩
    by_cases heq : k = fd
    · subst heq
      obtain ⟨d', rfl, hkd', hacc'⟩ := hk rfl d hfd
      exact ⟨d', by simp [FsState.setFd], hkd'.trans hkd, by rw [hacc', hwr]⟩
    · exact ⟨d, by simp only [FsState.setFd, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte, hfd], hkd, hwr⟩
  · intro hnone
    by_cases heq : k = fd
    · subst heq; simp [FsState.setFd, hkn rfl hnone]
    · simp only [FsState.setFd, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte, hnone]

private theorem stdin_rel_setFd_preserve {fd : BitVec 64} {val : Option FdEntry}
    {stdoutSlot : Option (Iris.Excl (DiscreteVal StdoutView))}
    {o : Option (Iris.Excl (DiscreteVal StdinView))} (hne0 : fd ≠ 0#64)
    (h1 : fd = 1#64 → ∀ d, os.fs.fds 1#64 = some d → ∃ d', val = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode)
    (h1n : fd = 1#64 → os.fs.fds 1#64 = none → val = none)
    (h2 : fd = 2#64 → ∀ d, os.fs.fds 2#64 = some d → ∃ d', val = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode)
    (h2n : fd = 2#64 → os.fs.fds 2#64 = none → val = none)
    (hsi : ExclOptRel (StdinViewRel os stdoutSlot) o) :
    ExclOptRel (StdinViewRel (os.setFs (os.fs.setFd fd val)) stdoutSlot) o := by
  have hp1 := stdio_fd_rel_setFd h1 h1n
  have hp2 := stdio_fd_rel_setFd h2 h2n
  cases o with
  | none => trivial
  | some v =>
    cases v with
    | invalid => exact False.elim hsi
    | excl w =>
      rcases w with ⟨w⟩
      cases w with
      | batch rem =>
        obtain ⟨hnoCh, hcl, pos0, hfd0, hpos0, hq0, hdrop0⟩ := hsi
        exact ⟨hnoCh, hcl, pos0, by simp only [LinuxOsState.setFs, FsState.setFd, beq_eq_false_iff_ne.mpr hne0.symm, Bool.false_eq_true, ↓reduceIte, hfd0], hpos0, hq0, hdrop0⟩
      | interactive pos0 avail queue kIn kOut kErr closed allBytes =>
        obtain ⟨hk1, hk2, hk3, hcl, hfd0, hfd0_cl, h1o, h1c, h2o, h2c, hpos0, hplen0, hdrop0, hq0, hall0⟩ := hsi
        exact ⟨hk1, hk2, hk3, hcl,
          (fun ho => by
            obtain ⟨off0, hoff0, hget0⟩ := hfd0 ho
            exact ⟨off0, hoff0, by
              simp only [LinuxOsState.setFs, FsState.setFd, beq_eq_false_iff_ne.mpr hne0.symm, Bool.false_eq_true, ↓reduceIte]
              exact hget0⟩),
          (fun hcl0 => by
            simp only [LinuxOsState.setFs, FsState.setFd, beq_eq_false_iff_ne.mpr hne0.symm, Bool.false_eq_true, ↓reduceIte]
            exact hfd0_cl hcl0),
          (fun ho => hp1.1 (h1o ho)), (fun hc => hp1.2 (h1c hc)),
          (fun ho => hp2.1 (h2o ho)), (fun hc => hp2.2 (h2c hc)),
          hpos0, hplen0, hdrop0, hq0, hall0⟩

private theorem stdout_rel_setFd_preserve {fd : BitVec 64} {val : Option FdEntry}
    {stderrSlot : Option (Iris.Excl (DiscreteVal StderrView))}
    {o : Option (Iris.Excl (DiscreteVal StdoutView))}
    (h1 : fd = 1#64 → ∀ d, os.fs.fds 1#64 = some d → ∃ d', val = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode)
    (h1n : fd = 1#64 → os.fs.fds 1#64 = none → val = none)
    (hso : ExclOptRel (StdoutViewRel os stderrSlot) o) :
    ExclOptRel (StdoutViewRel (os.setFs (os.fs.setFd fd val)) stderrSlot) o := by
  have hp1 := stdio_fd_rel_setFd h1 h1n
  cases o with
  | none => trivial
  | some v =>
    cases v with
    | invalid => exact False.elim hso
    | excl w =>
      rcases w with ⟨w⟩
      cases w with
      | batch bs => exact ⟨hso.1, hp1.1 hso.2.1, hso.2.2⟩
      | channel evs => exact hso

private theorem stderr_rel_setFd_preserve {fd : BitVec 64} {val : Option FdEntry}
    {o : Option (Iris.Excl (DiscreteVal StderrView))}
    (h2 : fd = 2#64 → ∀ d, os.fs.fds 2#64 = some d → ∃ d', val = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode)
    (h2n : fd = 2#64 → os.fs.fds 2#64 = none → val = none)
    (hse : ExclOptRel (StderrViewRel os) o) :
    ExclOptRel (StderrViewRel (os.setFs (os.fs.setFd fd val))) o := by
  have hp2 := stdio_fd_rel_setFd h2 h2n
  cases o with
  | none => trivial
  | some v =>
    cases v with
    | invalid => exact False.elim hse
    | excl w =>
      rcases w with ⟨w⟩
      cases w with
      | batch bs => exact ⟨hse.1, hp2.1 hse.2.1, hse.2.2⟩
      | inChannel => trivial

private theorem frame_fds_none_of_own {fd : BitVec 64} {desc : FdEntry} {frame : LinuxMemFrag}
    (hne0 : fd ≠ 0#64) (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame)) :
    frame.os.fds fd = none := by
  cases hff : frame.os.fds fd with
  | none => rfl
  | some p2 =>
    have hfrag : (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds fd = some (.own 1, Iris.toAgree ⟨desc⟩) := by
      simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0]
    obtain ⟨_, hdq_op, _⟩ := hrel.2.2.2.2.2.1 fd _ (by
      change (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds fd • frame.os.fds fd = _; rw [hfrag, hff]; rfl)
    exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l p2.1 hdq_op.validN)

theorem linuxMemRel_upd_fd {fd : BitVec 64} {desc desc' : FdEntry} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame))
    (hkind : desc'.kind = desc.kind := by rfl)
    (hacc : desc'.accMode = desc.accMode := by rfl) :
    LinuxMemRel cfg m (os.setFs (os.fs.setFd fd (some desc'))) (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame) := by
  obtain ⟨hne0, _, hsfd⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  have hfrNone := frame_fds_none_of_own hne0 hrel
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  have hcnt : freeDynamicFds (os.fs.setFd fd (some desc')) = freeDynamicFds os.fs := by
    unfold freeDynamicFds; refine List.countP_congr fun i _ => ?_
    by_cases hi : BitVec.ofNat 64 (i + 3) = fd <;> simp [FsState.setFd, hi, hsfd]
  have h1 : fd = 1#64 → ∀ d, os.fs.fds 1#64 = some d → ∃ d', some desc' = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode := by
    rintro rfl d hd1; rw [hsfd] at hd1; cases hd1; exact ⟨desc', rfl, hkind, hacc⟩
  have h1n : fd = 1#64 → os.fs.fds 1#64 = none → some desc' = none := by
    rintro rfl hn; rw [hsfd] at hn; cases hn
  have h2 : fd = 2#64 → ∀ d, os.fs.fds 2#64 = some d → ∃ d', some desc' = some d' ∧ d'.kind = d.kind ∧ d'.accMode = d.accMode := by
    rintro rfl d hd2; rw [hsfd] at hd2; cases hd2; exact ⟨desc', rfl, hkind, hacc⟩
  have h2n : fd = 2#64 → os.fs.fds 2#64 = none → some desc' = none := by
    rintro rfl hn; rw [hsfd] at hn; cases hn
  refine ⟨hd, hc, ha, hbrk, hphys, ?_,
    by show (LinuxMemFrag.fragFdOwn fd (.own 1) desc' • frame).os.fdCredit.val ≤ freeDynamicFds (os.fs.setFd fd (some desc')); rw [hcnt]; exact hfdc,
    stdin_rel_setFd_preserve hne0 h1 h1n h2 h2n hsi,
    stdout_rel_setFd_preserve h1 h1n hso,
    stderr_rel_setFd_preserve h2 h2n hse,
    hfs, hva, hsa, hsas, hsm, hsp⟩
  intro k x hk_x; by_cases hk : k = fd
  · subst hk; change (LinuxMemFrag.fragFdOwn k (.own 1) desc').os.fds k • frame.os.fds k = some x at hk_x
    rw [show (LinuxMemFrag.fragFdOwn k (.own 1) desc').os.fds k = some (.own 1, Iris.toAgree ⟨desc'⟩) by simp [LinuxMemFrag.fragFdOwn, beq_eq_false_iff_ne.mpr hne0], hfrNone] at hk_x
    injection hk_x with hx; subst hx; exact ⟨hne0, Iris.DFrac.valid_own_one, desc', rfl, by simp [LinuxOsState.setFs, FsState.setFd]⟩
  · obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hfds k x (by
      change (LinuxMemFrag.fragFdOwn fd (.own 1) desc').os.fds k • frame.os.fds k = some x at hk_x
      change (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds k • frame.os.fds k = some x
      simp [LinuxMemFrag.fragFdOwn, hne0, hk] at hk_x ⊢; exact hk_x)
    exact ⟨hne0_k, hdq_x, e0, hag_x, by simp only [LinuxOsState.setFs, FsState.setFd, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte, hs0]⟩
theorem linuxMemRel_alloc_fd {fdNat : Nat} {desc : FdEntry} {frame : LinuxMemFrag}
    (hrange : 3 ≤ fdNat ∧ fdNat < FsState.maxOpenFds) (hnone : os.fs.fds (BitVec.ofNat 64 fdNat) = none)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdCredit 1 • frame)) :
    LinuxMemRel cfg m (os.setFs (os.fs.setFd (BitVec.ofNat 64 fdNat) (some desc)))
      (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fdNat) (.own 1) desc • frame) := by
  let fdBv := BitVec.ofNat 64 fdNat; have hmax : FsState.maxOpenFds = 1024 := rfl
  have htoNat : fdBv.toNat = fdNat := by simp [fdBv, BitVec.toNat_ofNat]; omega
  have hne0 : fdBv ≠ 0#64 := fun heq => by have := congrArg BitVec.toNat heq; simp [htoNat] at this; omega
  have hne1 : fdBv ≠ 1#64 := fun heq => by have := congrArg BitVec.toNat heq; simp [htoNat] at this; omega
  have hne2 : fdBv ≠ 2#64 := fun heq => by have := congrArg BitVec.toNat heq; simp [htoNat] at this; omega
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  have hfrNone : frame.os.fds fdBv = none := by
    cases hff : frame.os.fds fdBv with | none => rfl | some x =>
      obtain ⟨_, _, _, _, hs0⟩ := hfds fdBv x (by change (LinuxMemFrag.fragFdCredit 1).os.fds fdBv • frame.os.fds fdBv = some x; simp [LinuxMemFrag.fragFdCredit, hff]; rfl)
      rw [hnone] at hs0; cases hs0
  refine ⟨hd, hc, ha, hbrk, hphys, ?_, ?_,
    stdin_rel_setFd_preserve hne0 (fun h => absurd h hne1) (fun h => absurd h hne1) (fun h => absurd h hne2) (fun h => absurd h hne2) hsi,
    stdout_rel_setFd_preserve (fun h => absurd h hne1) (fun h => absurd h hne1) hso,
    stderr_rel_setFd_preserve (fun h => absurd h hne2) (fun h => absurd h hne2) hse,
    hfs, hva, hsa, hsas, hsm, hsp⟩
  · intro k x hk_x; by_cases hk : k = fdBv
    · subst hk; change (LinuxMemFrag.fragFdOwn fdBv (.own 1) desc).os.fds fdBv • frame.os.fds fdBv = some x at hk_x
      rw [show (LinuxMemFrag.fragFdOwn fdBv (.own 1) desc).os.fds fdBv = some (.own 1, Iris.toAgree ⟨desc⟩) by simp [LinuxMemFrag.fragFdOwn, hne0], hfrNone] at hk_x
      injection hk_x with hx; subst hx; exact ⟨hne0, Iris.DFrac.valid_own_one, desc, rfl, by simp [LinuxOsState.setFs, FsState.setFd, fdBv]⟩
    · obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hfds k x (by
        change (LinuxMemFrag.fragFdOwn fdBv (.own 1) desc).os.fds k • frame.os.fds k = some x at hk_x
        change (LinuxMemFrag.fragFdCredit 1).os.fds k • frame.os.fds k = some x
        simp [LinuxMemFrag.fragFdOwn, LinuxMemFrag.fragFdCredit, hne0, hk] at hk_x ⊢; exact hk_x)
      exact ⟨hne0_k, hdq_x, e0, hag_x, by show (if k == fdBv then some desc else os.fs.fds k) = some e0; rw [beq_eq_false_iff_ne.mpr hk]; exact hs0⟩
  · change 1 + frame.os.fdCredit.val ≤ freeDynamicFds os.fs at hfdc
    change 0 + frame.os.fdCredit.val ≤ freeDynamicFds (os.fs.setFd fdBv (some desc))
    have hdec := freeDynamicFds_flip (fs1 := os.fs) (fs2 := os.fs.setFd fdBv (some desc)) (fd := fdBv)
      (by omega) hnone (by simp [FsState.setFd]) (fun k hk => by simp [FsState.setFd, hk]); omega
theorem linuxMemRel_close_fd {fd : BitVec 64} {desc : FdEntry} {frame : LinuxMemFrag}
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFdOwn fd (.own 1) desc • frame)) :
    LinuxMemRel cfg m (os.setFs (os.fs.setFd fd none)) (LinuxMemFrag.fragFdCredit 1 • frame) := by
  obtain ⟨hne0, _, hsfd⟩ := linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)
  have hne1 : fd ≠ 1#64 := fun heq => by subst heq; simp at hrange
  have hne2 : fd ≠ 2#64 := fun heq => by subst heq; simp at hrange
  have hfrNone := frame_fds_none_of_own hne0 hrel
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  refine ⟨hd, hc, ha, hbrk, hphys, ?_, ?_,
    stdin_rel_setFd_preserve hne0 (fun h => absurd h hne1) (fun h => absurd h hne1) (fun h => absurd h hne2) (fun h => absurd h hne2) hsi,
    stdout_rel_setFd_preserve (fun h => absurd h hne1) (fun h => absurd h hne1) hso,
    stderr_rel_setFd_preserve (fun h => absurd h hne2) (fun h => absurd h hne2) hse,
    hfs, hva, hsa, hsas, hsm, hsp⟩
  · intro k x hk_x; change frame.os.fds k = some x at hk_x
    have hne_k : k ≠ fd := fun h => by subst h; rw [hfrNone] at hk_x; cases hk_x
    obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hfds k x (by
      change (LinuxMemFrag.fragFdOwn fd (.own 1) desc).os.fds k • frame.os.fds k = some x; simp [LinuxMemFrag.fragFdOwn, hne0, hne_k, hk_x]; rfl)
    exact ⟨hne0_k, hdq_x, e0, hag_x, by simp only [LinuxOsState.setFs, FsState.setFd, beq_eq_false_iff_ne.mpr hne_k, Bool.false_eq_true, ↓reduceIte, hs0]⟩
  · change 0 + frame.os.fdCredit.val ≤ freeDynamicFds os.fs at hfdc
    change 1 + frame.os.fdCredit.val ≤ freeDynamicFds (os.fs.setFd fd none)
    have hinc := freeDynamicFds_flip (fs1 := os.fs.setFd fd none) (fs2 := os.fs) (fd := fd)
      hrange (by simp [FsState.setFd]) (by rw [hsfd]; simp) (fun k hk => by simp [FsState.setFd, hk]); omega
theorem linuxMemRel_upd_fsEntries {entries entries' : FsPath → Option FsEntry} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFsEntries (.own 1) entries • frame)) :
    LinuxMemRel cfg m (os.setFs { os.fs with entries := entries' }) (LinuxMemFrag.fragFsEntries (.own 1) entries' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp⟩
  obtain ⟨hfrNone, _⟩ := LinuxMem.dfracAgreeOptRel_op_own_one_frame_none hfs
  exact ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse,
    by show DfracAgreeOptRel entries' ((LinuxMemFrag.fragFsEntries (.own 1) entries').os.fsEntries • frame.os.fsEntries)
       rw [hfrNone]; exact ⟨Iris.DFrac.valid_own_one, rfl⟩, hva, hsa, hsas, hsm, hsp⟩

end LinuxMemRelHelpers

end AtomSep
