/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.Select
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallDefsCore
import ProofLib.Core.LinuxMemHelpers

/-!
# Architecture-Neutral `ppoll` / `poll` Syscall Model (`ProofLib.Core.ModelSyscallsPpollCore`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**:
  1. Pure `evalPpollEntries` and `LinuxMemRel` frame-update lemmas (`allPpollReventsWritable_of_canWrite`,
     `evalPpollEntries_stdio_core`, `ppoll_stdio_mem_ok`, `linuxMemRel_ppoll_stdio_upd`) shared by
     both `AsmCore.execPpoll` and ISA-specific legacy `poll` wrappers.
  2. `LinuxSyscallStep` soundness theorems for `AsmCore.execPpoll` (`linuxStep_ppoll_zero`,
     `linuxStep_ppoll_stdio`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## 1. Pure `Memory` & `evalPpollEntries` Helpers -/

private theorem bv_add_ofNat_add (addr : BitVec 64) (m n : Nat) :
    addr + BitVec.ofNat 64 m + BitVec.ofNat 64 n = addr + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem writeBytes_append (m : Memory) (base : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    (m.writeBytes base bs1).writeBytes (base + BitVec.ofNat 64 bs1.length) bs2 =
      m.writeBytes base (bs1 ++ bs2) := by
  induction bs1 generalizing m base with
  | nil => simp [Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.length_cons, List.cons_append, Mem.writeBytes]
    rw [← LinuxMem.add_one_add_ofNat64 base rest.length]
    exact ih (m.write8 base b) (base + 1#64)

private theorem write8_read8_self_noop {m : Memory} {addr : BitVec 64}
    (hperm : m.perm addr = some Perm.rw) (hnlf : m.isLazyFree addr = false) :
    m.write8 addr (m.read8 addr) = m := by
  apply Mem.ext; funext a
  simp only [Mem.write8]
  split
  · next heq =>
    subst heq
    simp only [Mem.perm, Mem.isLazyFree, Mem.read8] at hperm hnlf ⊢
    cases hc : m.cells a with
    | none => simp [hc] at hperm
    | some cb =>
      rcases cb with ⟨mp, b⟩
      cases mp with
      | none => simp [hc] at hperm
      | some pv =>
        rcases pv with ⟨p, v⟩
        simp only [hc] at hnlf ⊢
        cases v; simp only at hnlf; subst hnlf; rfl
  · rfl

private theorem writeBytes_noop_of_read8 {m : Memory} {base : BitVec 64} {pre : List (BitVec 8)}
    (h : ∀ (k : Nat) (hk : k < pre.length),
      m.perm (base + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (base + BitVec.ofNat 64 k) = false ∧
      m.read8 (base + BitVec.ofNat 64 k) = pre[k]'hk) :
    m.writeBytes base pre = m := by
  induction pre generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    obtain ⟨hp0, hnlf0, hr0⟩ := h 0 (Nat.zero_lt_succ _)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at hp0 hnlf0 hr0
    rw [← hr0, write8_read8_self_noop hp0 hnlf0]
    apply ih
    intro k hk
    rw [LinuxMem.add_one_add_ofNat64]
    obtain ⟨hpk, hnlfk, hrk⟩ := h (k + 1) (Nat.succ_lt_succ hk)
    exact ⟨hpk, hnlfk, by simpa using hrk⟩

private theorem write16_ppoll_entry_eq {m : Memory} {entry : BitVec 64}
    {b0 b1 b2 b3 b4 b5 : BitVec 8}
    (h : ∀ (k : Nat) (hk : k < 6),
      m.perm (entry + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.isLazyFree (entry + BitVec.ofNat 64 k) = false ∧
      m.read8 (entry + BitVec.ofNat 64 k) = [b0, b1, b2, b3, b4, b5][k]'hk) :
    m.write16 (entry + 6#64) 0#16 = m.writeBytes entry [b0, b1, b2, b3, b4, b5, 0#8, 0#8] := by
  have hpre : m.writeBytes entry [b0, b1, b2, b3, b4, b5] = m := writeBytes_noop_of_read8 h
  have happ := writeBytes_append m entry [b0, b1, b2, b3, b4, b5] [0#8, 0#8]
  simp only [List.length_cons, List.length_nil] at happ
  change (m.writeBytes entry [b0, b1, b2, b3, b4, b5]).writeBytes (entry + 6#64) [0#8, 0#8] =
    m.writeBytes entry [b0, b1, b2, b3, b4, b5, 0#8, 0#8] at happ
  rw [hpre] at happ
  have hw16 : m.write16 (entry + 6#64) 0#16 = m.writeBytes (entry + 6#64) [0#8, 0#8] := by
    unfold Mem.write16
    simp [Mem.writeBytes]
  rw [hw16, happ]

private theorem append8_eq_append4 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) :
    a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0 =
      (a7 ++ a6 ++ a5 ++ a4) ++ (a3 ++ a2 ++ a1 ++ a0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  repeat (first | rfl | omega | (congr 1; omega) | split)

private theorem mem_read64_at {m : Memory} {base : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ (k : Nat) (hk : k < bs.length), m.read8 (base + BitVec.ofNat 64 k) = bs[k]'hk)
    {off : Nat} (hoff : off + 8 ≤ bs.length) :
    m.read64 (base + BitVec.ofNat 64 off) = word64OfBytesLE bs off := by
  unfold Mem.read64 word64OfBytesLE word32OfBytesLE
  have hget : ∀ j < 8,
      m.read8 (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = bs.getD (off + j) 0#8 := by
    intro j hj
    rw [bv_add_ofNat_add, h (off + j) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  have h4 := hget 4 (by decide)
  have h5 := hget 5 (by decide)
  have h6 := hget 6 (by decide)
  have h7 := hget 7 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [Nat.add_assoc]
  exact append8_eq_append4 _ _ _ _ _ _ _ _

private theorem evalPpollEntries_stdio_loop {fs : FsState} {m : Memory} {ufds : BitVec 64}
    (hfd0 : ∃ d0, fs.fds 0#64 = some d0 ∧ (d0.kind == .stdio || d0.kind == .localFile) = true)
    (hfd1 : ∃ d1, fs.fds 1#64 = some d1 ∧ (d1.kind == .stdio || d1.kind == .localFile) = true)
    (hfd2 : ∃ d2, fs.fds 2#64 = some d2 ∧ (d2.kind == .stdio || d2.kind == .localFile) = true)
    {rem idx count : Nat} {bs : List (BitVec 8)}
    (hnowrap : ufds.toNat + (idx + rem) * 8 ≤ 2 ^ 64)
    (hlen : bs.length = rem * 8)
    (hcells : ∀ (k : Nat) (hk : k < bs.length),
      m.perm (ufds + BitVec.ofNat 64 (idx * 8 + k)) = some Perm.rw ∧
      m.isLazyFree (ufds + BitVec.ofNat 64 (idx * 8 + k)) = false ∧
      m.read8 (ufds + BitVec.ofNat 64 (idx * 8 + k)) = bs[k]'hk)
    (hentries : ∀ j < rem,
      (word32OfBytesLE bs (j * 8) = 0#32 ∨
       word32OfBytesLE bs (j * 8) = 1#32 ∨
       word32OfBytesLE bs (j * 8) = 2#32) ∧
      word16OfBytesLE bs (j * 8 + 4) = 0#16) :
    evalPpollEntries fs m ufds rem idx count =
      some (m.writeBytes (ufds + BitVec.ofNat 64 (idx * 8)) (ppollClearRevents bs), count) := by
  induction rem generalizing m idx bs with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [evalPpollEntries, ppollClearRevents, Mem.writeBytes]
  | succ rem ih =>
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    have hlen_rest : rest.length = rem * 8 := by simp only [List.length_cons] at hlen; omega
    let entry := ufds + BitVec.ofNat 64 (idx * 8)
    have hcell_entry : ∀ (k : Nat) (hk : k < 8),
        m.perm (entry + BitVec.ofNat 64 k) = some Perm.rw ∧
        m.isLazyFree (entry + BitVec.ofNat 64 k) = false ∧
        m.read8 (entry + BitVec.ofNat 64 k) =
          (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)[k]'(by simp; omega) := by
      intro k hk
      rw [bv_add_ofNat_add]
      exact hcells k (by simp; omega)
    have hr32 : m.read32 entry =
        word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 := by
      unfold Mem.read32 word32OfBytesLE
      have h0 := (hcell_entry 0 (by decide)).2.2
      have h1 := (hcell_entry 1 (by decide)).2.2
      have h2 := (hcell_entry 2 (by decide)).2.2
      have h3 := (hcell_entry 3 (by decide)).2.2
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, BitVec.add_zero] at h0 h1 h2 h3
      simp only [BitVec.add_zero, h0, h1, h2, h3, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have hr16 : m.read16 (entry + 4#64) =
        word16OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 4 := by
      unfold Mem.read16 word16OfBytesLE
      have h4 := (hcell_entry 4 (by decide)).2.2
      have h5 := (hcell_entry 5 (by decide)).2.2
      have h41 : (entry + 4#64) + 1#64 = entry + 5#64 := bv_add_ofNat_add entry 4 1
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h4 h5
      simp only [BitVec.add_zero, h41, h4, h5, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    obtain ⟨hfd_v, hev_v⟩ := hentries 0 (Nat.zero_lt_succ _)
    simp only [Nat.zero_mul, Nat.zero_add] at hfd_v hev_v
    have hw16 : m.write16 (entry + 6#64) 0#16 =
        m.writeBytes entry [b0, b1, b2, b3, b4, b5, 0#8, 0#8] := by
      apply write16_ppoll_entry_eq
      intro k hk
      match k, hk with
      | 0, _ => exact hcell_entry 0 (by decide)
      | 1, _ => exact hcell_entry 1 (by decide)
      | 2, _ => exact hcell_entry 2 (by decide)
      | 3, _ => exact hcell_entry 3 (by decide)
      | 4, _ => exact hcell_entry 4 (by decide)
      | 5, _ => exact hcell_entry 5 (by decide)
    have hstep1 : evalPpollEntries fs m ufds (rem + 1) idx count =
        evalPpollEntries fs (m.writeBytes entry [b0, b1, b2, b3, b4, b5, 0#8, 0#8])
          ufds rem (idx + 1) count := by
      simp only [evalPpollEntries]
      change (let fd := m.read32 entry
        let events := m.read16 (entry + 4#64)
        if (fd != 0#32 && fd != 1#32 && fd != 2#32) || events != 0#16 then none
        else match fs.fds (fd.zeroExtend 64) with
          | none => _
          | some desc =>
            if desc.kind == .stdio || desc.kind == .localFile then
              evalPpollEntries fs (m.write16 (entry + 6#64) 0#16) ufds rem (idx + 1) count
            else none) = _
      rw [hr32, hr16, hev_v, hw16]
      rcases hfd_v with h0 | h1 | h2
      · obtain ⟨d0, hd0, hk0⟩ := hfd0
        rw [h0]; simp [hd0, hk0]
      · obtain ⟨d1, hd1, hk1⟩ := hfd1
        rw [h1]; simp [hd1, hk1]
      · obtain ⟨d2, hd2, hk2⟩ := hfd2
        rw [h2]; simp [hd2, hk2]
    rw [hstep1]
    let m1 := m.writeBytes entry [b0, b1, b2, b3, b4, b5, 0#8, 0#8]
    have hih := ih (m := m1) (idx := idx + 1) (bs := rest) (by omega) hlen_rest ?_ ?_
    · rw [hih]
      have hwb : m1.writeBytes (ufds + BitVec.ofNat 64 ((idx + 1) * 8)) (ppollClearRevents rest) =
          m.writeBytes (ufds + BitVec.ofNat 64 (idx * 8))
            (ppollClearRevents (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)) := by
        have hidx_step : ufds + BitVec.ofNat 64 ((idx + 1) * 8) =
            entry + BitVec.ofNat 64 ([b0, b1, b2, b3, b4, b5, 0#8, 0#8] : List (BitVec 8)).length := by
          dsimp only [entry]
          rw [bv_add_ofNat_add]
          congr 2; simp; omega
        rw [hidx_step]
        exact writeBytes_append m entry [b0, b1, b2, b3, b4, b5, 0#8, 0#8] (ppollClearRevents rest)
      rw [hwb]
    · intro k hk
      let a := ufds + BitVec.ofNat 64 ((idx + 1) * 8 + k)
      have ha_sub : (a - entry).toNat = 8 + k := by
        have hdiff : a - entry = BitVec.ofNat 64 (8 + k) := by
          dsimp only [a, entry]
          have hsum : (idx + 1) * 8 + k = idx * 8 + (8 + k) := by omega
          rw [hsum, ← bv_add_ofNat_add, BitVec.add_comm entry, BitVec.add_sub_cancel]
        rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnlt : ¬ (a - entry).toNat < ([b0, b1, b2, b3, b4, b5, 0#8, 0#8] : List (BitVec 8)).length := by
        rw [ha_sub]; simp
      have hcells_eq : m1.cells a = m.cells a :=
        LinuxMem.writeBytes_cells_out m entry [b0, b1, b2, b3, b4, b5, 0#8, 0#8] (by simp) hnlt
      have hp_eq : m1.perm a = m.perm a := by simp [Mem.perm, hcells_eq]
      have hnlf_eq : m1.isLazyFree a = m.isLazyFree a := by simp [Mem.isLazyFree, hcells_eq]
      have hr8_eq : m1.read8 a = m.read8 a := by simp [Mem.read8, hcells_eq]
      have hidx_eq : (idx + 1) * 8 + k = idx * 8 + (k + 8) := by omega
      obtain ⟨hp, hnlf, hr⟩ := hcells (k + 8) (by simp only [List.length_cons] at hlen ⊢; omega)
      rw [← hidx_eq] at hp hnlf hr
      exact ⟨hp_eq.trans hp, hnlf_eq.trans hnlf, hr8_eq.trans hr⟩
    · intro j hj
      obtain ⟨hfd_j, hev_j⟩ := hentries (j + 1) (Nat.succ_lt_succ hj)
      have hw32 : word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) ((j + 1) * 8) =
          word32OfBytesLE rest (j * 8) := by
        have h1 : (j + 1) * 8 = j * 8 + 8 := by omega
        simp only [word32OfBytesLE, h1]; rfl
      have hw16' : word16OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) ((j + 1) * 8 + 4) =
          word16OfBytesLE rest (j * 8 + 4) := by
        have h1 : (j + 1) * 8 + 4 = (j * 8 + 4) + 8 := by omega
        simp only [word16OfBytesLE, h1]; rfl
      rw [hw32] at hfd_j; rw [hw16'] at hev_j
      exact ⟨hfd_j, hev_j⟩

private theorem ptsTo_nowrap_of_userVaMappedCore {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hpos : 0 < bs.length)
    (hva : UserVaMappedCore cfg.vaLimit m)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr dq bs)) :
    addr.toNat + bs.length ≤ 2 ^ 64 := by
  have hlen64 := linuxMemRel_ptsTo_len_le hrel
  have hbytes := linuxMemRel_ptsTo_bytes hrel
  have hmapped : ∀ i < bs.length, (m.perm (addr + BitVec.ofNat 64 i)).mapped = true := by
    intro i hi
    have hr := (hbytes i hi).2.2
    cases hp : m.perm (addr + BitVec.ofNat 64 i) <;> simp [hp] at hr ⊢
  have hva_le := va_bound_of_userVaMappedCore cfg.vaLimit_le hva hpos hlen64 hmapped
  have hlim := cfg.vaLimit_le
  omega

/-- Every `revents` slot in `[ufds, ufds + nfds * 8)` is writable whenever the whole buffer is
    writable. -/
theorem allPpollReventsWritable_of_canWrite {m : Memory} {ufds : BitVec 64} {nfds : Nat}
    (hcw : m.canWrite ufds (nfds * 8) = true) :
    allPpollReventsWritable m ufds nfds = true := by
  unfold allPpollReventsWritable
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have h6 : ((m.perm (ufds + BitVec.ofNat 64 (i * 8 + 6))).w &&
      !(m.perm (ufds + BitVec.ofNat 64 (i * 8 + 6))).x) = true :=
    allPerm_at_offset_core hcw (by omega)
  have h7 : ((m.perm (ufds + BitVec.ofNat 64 (i * 8 + 7))).w &&
      !(m.perm (ufds + BitVec.ofNat 64 (i * 8 + 7))).x) = true :=
    allPerm_at_offset_core hcw (by omega)
  have hstep : ufds + BitVec.ofNat 64 (i * 8 + 6) + 1#64 = ufds + BitVec.ofNat 64 (i * 8 + 7) :=
    bv_add_ofNat_add ufds (i * 8 + 6) 1
  simp [Mem.canWrite, Mem.allPerm, hstep, h6, h7]

/-- Evaluating `evalPpollEntries` on a valid `nfds`-entry standard-descriptor `struct pollfd` buffer
    (`fd ∈ {0, 1, 2}`, `events = 0`) with open `.stdio`/`.localFile` descriptors `{0, 1, 2}` clears
    every entry's `revents` to `0#16` (`ppollClearRevents ufdsBs`) and returns ready count `0`. -/
theorem evalPpollEntries_stdio_core {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {ufds : BitVec 64} {nfds : Nat} {ufdsBs rem : List (BitVec 8)}
    {dq1 dq2 : Iris.DFrac} {e1 e2 : FdEntry}
    (hufds_nowrap : ufds.toNat + nfds * 8 ≤ 2 ^ 64)
    (hufds_valid : ValidPpollStdioBuf nfds ufdsBs)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile)
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsTo ufds (.own 1) ufdsBs •
        (LinuxMemFrag.fragStdin rem •
          (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2)))) :
    evalPpollEntries os.fs m ufds nfds 0 0 =
      some (m.writeBytes ufds (ppollClearRevents ufdsBs), 0) := by
  have hbufRel := linuxMemRel_mono_left hrel
  have hrestRel := linuxMemRel_mono_right hrel
  have hstdinRel := linuxMemRel_mono_left hrestRel
  have hfd12Rel := linuxMemRel_mono_right hrestRel
  have hfd1Rel := linuxMemRel_mono_left hfd12Rel
  have hfd2Rel := linuxMemRel_mono_right hfd12Rel
  have hfd0 : ∃ d0, os.fs.fds 0#64 = some d0 ∧ (d0.kind == .stdio || d0.kind == .localFile) = true := by
    obtain ⟨pos, h0, _⟩ := linuxMemRel_stdin_eq hstdinRel
    exact ⟨stdioStdinFd pos, h0, rfl⟩
  have hfd1 : ∃ d1, os.fs.fds 1#64 = some d1 ∧ (d1.kind == .stdio || d1.kind == .localFile) = true := by
    obtain ⟨_, _, hs1⟩ := linuxMemRel_fd_eq hfd1Rel
    exact ⟨e1, hs1, by rcases he1 with hk | hk <;> (rw [hk]; decide)⟩
  have hfd2 : ∃ d2, os.fs.fds 2#64 = some d2 ∧ (d2.kind == .stdio || d2.kind == .localFile) = true := by
    obtain ⟨_, _, hs2⟩ := linuxMemRel_fd_eq hfd2Rel
    exact ⟨e2, hs2, by rcases he2 with hk | hk <;> (rw [hk]; decide)⟩
  obtain ⟨hufds_len, hufds_entries⟩ := hufds_valid
  have hlen64 := linuxMemRel_ptsTo_len_le hbufRel
  have hbytes := linuxMemRel_ptsTo_bytes hbufRel
  obtain ⟨hpermRw, _⟩ := linuxMemRel_ptsTo_canWrite_full hbufRel
  have hcells : ∀ (k : Nat) (hk : k < ufdsBs.length),
      m.perm (ufds + BitVec.ofNat 64 (0 * 8 + k)) = some Perm.rw ∧
      m.isLazyFree (ufds + BitVec.ofNat 64 (0 * 8 + k)) = false ∧
      m.read8 (ufds + BitVec.ofNat 64 (0 * 8 + k)) = ufdsBs[k]'hk := by
    intro k hk
    simp only [Nat.zero_mul, Nat.zero_add]
    have hdiff := LinuxMem.sub_add_ofNat64_toNat (addr := ufds) (i := k) (by omega)
    exact ⟨hpermRw _ (by omega), (hbytes k hk).1, (hbytes k hk).2.1⟩
  have hloop := evalPpollEntries_stdio_loop hfd0 hfd1 hfd2 (rem := nfds) (idx := 0) (count := 0)
    (bs := ufdsBs) (by simpa using hufds_nowrap) hufds_len hcells hufds_entries
  simpa using hloop

/-- Buffer permission, writability, frozen-cell preservation, and user-VA preservation facts for
    updating an owned `ufds` buffer with `ppollClearRevents`. -/
theorem ppoll_stdio_mem_ok {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {ufds : BitVec 64} {nfds : Nat} {ufdsBs : List (BitVec 8)} {rest : LinuxMemFrag}
    (hlen : ufdsBs.length = nfds * 8)
    (hva : UserVaMappedCore cfg.vaLimit m)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo ufds (.own 1) ufdsBs • rest)) :
    m.allPerm (·.r) ufds (nfds * 8) = true ∧
    m.canRead ufds (nfds * 8) = true ∧
    m.canWrite ufds (nfds * 8) = true ∧
    allPpollReventsWritable m ufds nfds = true ∧
    KeepsFrozen m (m.writeBytes ufds (ppollClearRevents ufdsBs)) ∧
    UserVaMappedCore cfg.vaLimit (m.writeBytes ufds (ppollClearRevents ufdsBs)) := by
  have hbufRel := linuxMemRel_mono_left hrel
  have hcr : m.canRead ufds (nfds * 8) = true := hlen ▸ linuxMemRel_ptsTo_canRead hbufRel
  have hallR : m.allPerm (·.r) ufds (nfds * 8) = true := (Bool.and_eq_true _ _).mp hcr |>.1
  have hcw : m.canWrite ufds (nfds * 8) = true := hlen ▸ (linuxMemRel_ptsTo_canWrite_full hbufRel).2
  have hrevW : allPpollReventsWritable m ufds nfds = true := allPpollReventsWritable_of_canWrite hcw
  have hcwNew : m.canWrite ufds (ppollClearRevents ufdsBs).length = true := by
    rw [length_ppollClearRevents, hlen]; exact hcw
  exact ⟨hallR, hcr, hcw, hrevW,
    LinuxMem.writeBytes_keepsFrozen hcwNew,
    LinuxMem.writeBytes_userVaMapped hva ufds (ppollClearRevents ufdsBs)⟩

/-- Frame-preserving `LinuxMemRel` update for clearing `revents` (`ppollClearRevents`) across an
    owned `ufds` buffer, shared by `execPpoll` and ISA-specific `poll` handlers. -/
theorem linuxMemRel_ppoll_stdio_upd {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {ufds : BitVec 64} {ufdsBs : List (BitVec 8)} {rest frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os
      ((LinuxMemFrag.fragPtsTo ufds (.own 1) ufdsBs • rest) • frame)) :
    LinuxMemRel cfg (m.writeBytes ufds (ppollClearRevents ufdsBs)) os
      ((LinuxMemFrag.fragPtsTo ufds (.own 1) (ppollClearRevents ufdsBs) • rest) • frame) := by
  rw [← Iris.ORA.assoc] at hrel ⊢
  exact linuxMemRel_upd_ptsTo_writeBytes (length_ppollClearRevents ufdsBs).symm hrel

/-! ## 2. `LinuxSyscallStep` Soundness for `AsmCore.execPpoll` -/

/-- `AsmCore.execPpoll` with `nfds = 0`, zero 16-byte `timespec` at `tsp ≠ 0`, `sigmask = 0`,
    and `ufds ≤ env.cfg.vaLimit`: returns `0#64` without modifying memory or OS state. -/
theorem linuxStep_ppoll_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqTsp : Iris.DFrac} {tspBs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnfds0 : (args.a1.truncate 32).toNat = 0)
    (htsp_ne : args.a2 ≠ 0#64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : args.a3 = 0#64)
    (hufds_va : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execPpoll) args
      (LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs)
      onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have htsp_nowrap : args.a2.toNat + 16 ≤ 2 ^ 64 := by
    have := ptsTo_nowrap_of_userVaMappedCore (by omega) hva hrel
    rwa [htsp_len] at this
  have hcr16 : m.canRead args.a2 16 = true := htsp_len ▸ linuxMemRel_ptsTo_canRead hrel
  have hallRTsp : m.allPerm (·.r) args.a2 16 = true := (Bool.and_eq_true _ _).mp hcr16 |>.1
  have hr8Tsp := fun k hk => (linuxMemRel_ptsTo_bytes hrel k hk).2.1
  have hrSec : m.read64 args.a2 = 0#64 := by
    have h := mem_read64_at hr8Tsp (off := 0) (by omega)
    simpa [htsp_sec] using h
  have hrNsec : m.read64 (args.a2 + 8#64) = 0#64 := by
    have h := mem_read64_at hr8Tsp (off := 8) (by omega)
    simpa [htsp_nsec] using h
  have hres : execPpoll env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold execPpoll
    dsimp only
    rw [hnfds0, hsigmask, env.vaLimit_eq, hrSec, hrNsec]
    have htsp_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr htsp_ne
    have hnmax : ¬ (0 > FsState.maxOpenFds) := by decide
    have htv0 : ((0#64 : BitVec 64).slt 0#64 || (0#64 : BitVec 64).slt 0#64 ||
        !decide ((0#64 : BitVec 64).toNat < 1000000000)) = false := by decide
    rw [htv0]
    simp only [htsp_beq, Bool.false_eq_true, ↓reduceIte, htsp_nowrap, decide_true, Bool.not_true,
      hallRTsp, Bool.or_false, hcr16, bne_self_eq_false, Bool.false_and, hnmax, beq_self_eq_true,
      hufds_va]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs, fun _ h => h, rfl, rfl⟩

/-- `AsmCore.execPpoll` probing `nfds` (`1 ≤ nfds ≤ 1024`) open standard descriptors `{0, 1, 2}`
    with `events = 0`, zero 16-byte `timespec` at `tsp ≠ 0`, and `sigmask = 0`: clears every entry's
    `revents` to `0#16` (`ppollClearRevents ufdsBs`) and returns `0#64`. -/
theorem linuxStep_ppoll_stdio {env : LinuxSyscallEnv} {args : SyscallArgs}
    {ufdsBs tspBs rem : List (BitVec 8)}
    {dqTsp dq1 dq2 : Iris.DFrac} {e1 e2 : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnfds_pos : 0 < (args.a1.truncate 32).toNat)
    (hnfds_max : (args.a1.truncate 32).toNat ≤ FsState.maxOpenFds)
    (hufds_valid : ValidPpollStdioBuf (args.a1.truncate 32).toNat ufdsBs)
    (htsp_ne : args.a2 ≠ 0#64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : args.a3 = 0#64)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn execPpoll) args
      (LinuxMemFrag.fragPtsTo args.a0 (.own 1) ufdsBs •
        (LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs •
          (LinuxMemFrag.fragStdin rem •
            (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))))
      onExit onOom
      (fun ret fPost => ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (ppollClearRevents ufdsBs) •
          (LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs •
            (LinuxMemFrag.fragStdin rem •
              (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2)))) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  let nfds := (args.a1.truncate 32).toNat
  have hbufRel := linuxMemRel_mono_left hrel
  have hrest1 := linuxMemRel_mono_right hrel
  have htspRel := linuxMemRel_mono_left hrest1
  have hufds_nowrap : args.a0.toNat + nfds * 8 ≤ 2 ^ 64 := by
    have h := ptsTo_nowrap_of_userVaMappedCore (by have := hufds_valid.1; omega)
      hva hbufRel
    rwa [hufds_valid.1] at h
  have htsp_nowrap : args.a2.toNat + 16 ≤ 2 ^ 64 := by
    have h := ptsTo_nowrap_of_userVaMappedCore (by omega) hva htspRel
    rwa [htsp_len] at h
  have hcr16 : m.canRead args.a2 16 = true := htsp_len ▸ linuxMemRel_ptsTo_canRead htspRel
  have hallRTsp : m.allPerm (·.r) args.a2 16 = true := (Bool.and_eq_true _ _).mp hcr16 |>.1
  have hr8Tsp := fun k hk => (linuxMemRel_ptsTo_bytes htspRel k hk).2.1
  have hrSec : m.read64 args.a2 = 0#64 := by
    have h := mem_read64_at hr8Tsp (off := 0) (by omega)
    simpa [htsp_sec] using h
  have hrNsec : m.read64 (args.a2 + 8#64) = 0#64 := by
    have h := mem_read64_at hr8Tsp (off := 8) (by omega)
    simpa [htsp_nsec] using h
  obtain ⟨hallRUfds, hcrUfds, _, hrevW, hfr, hva'⟩ := ppoll_stdio_mem_ok hufds_valid.1 hva hrel
  have hrelStdio : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsTo args.a0 (.own 1) ufdsBs •
        (LinuxMemFrag.fragStdin rem •
          (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))) := by
    have hreassoc :
        LinuxMemFrag.fragPtsTo args.a0 (.own 1) ufdsBs •
          (LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs •
            (LinuxMemFrag.fragStdin rem •
              (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))) =
        (LinuxMemFrag.fragPtsTo args.a0 (.own 1) ufdsBs •
          (LinuxMemFrag.fragStdin rem •
            (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))) •
          LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs := by
      rw [Iris.ORA.comm (x := LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs), Iris.ORA.assoc]
    rw [hreassoc] at hrel
    exact linuxMemRel_mono_left hrel
  have heval := evalPpollEntries_stdio_core hufds_nowrap hufds_valid he1 he2 hrelStdio
  have hres : execPpoll env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a0 (ppollClearRevents ufdsBs)) os 0#64 := by
    unfold execPpoll
    dsimp only
    rw [hsigmask, hrSec, hrNsec, heval]
    have htsp_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr htsp_ne
    have hnmax : ¬ (nfds > FsState.maxOpenFds) := by dsimp only [nfds]; omega
    have hnfds_beq : (nfds == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := eq_of_beq h; dsimp only [nfds] at this; omega
    dsimp only [nfds] at hufds_nowrap hnmax hnfds_beq hallRUfds hcrUfds hrevW
    have htv0 : ((0#64 : BitVec 64).slt 0#64 || (0#64 : BitVec 64).slt 0#64 ||
        !decide ((0#64 : BitVec 64).toNat < 1000000000)) = false := by decide
    rw [htv0]
    simp only [htsp_beq, Bool.false_eq_true, ↓reduceIte, htsp_nowrap, decide_true, Bool.not_true,
      hallRTsp, Bool.or_false, hcr16, bne_self_eq_false, Bool.false_and, hnmax, hnfds_beq,
      hufds_nowrap, hallRUfds, hcrUfds, hrevW]
  rw [hres]
  exact ⟨hfr, rfl, rfl, rfl, hva', hsig, _, fun _ hframe => linuxMemRel_ppoll_stdio_upd hframe,
    rfl, rfl⟩

private theorem evalPpollEntries_fds_eq {fs1 fs2 : FsState} {ufds : BitVec 64}
    (hfds : fs1.fds = fs2.fds) :
    ∀ rem m idx count,
      evalPpollEntries fs1 m ufds rem idx count = evalPpollEntries fs2 m ufds rem idx count
  | 0, _, _, _ => rfl
  | rem + 1, m, idx, count => by
    unfold evalPpollEntries
    simp only [hfds]
    split
    · rfl
    · split
      · exact evalPpollEntries_fds_eq hfds rem _ (idx + 1) (count + 1)
      · split
        · exact evalPpollEntries_fds_eq hfds rem _ (idx + 1) count
        · rfl

private theorem linuxMemRel_stdinInteractive_to_stdin {cfg : VaSlotConfig} {m : Memory}
    {os : LinuxOsState} {ufds : BitVec 64} {ufdsBs : List (BitVec 8)}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    {dq1 dq2 : Iris.DFrac} {e1 e2 : FdEntry}
    (hopen0 : (closed &&& 1#3) = 0#3)
    (hrel : LinuxMemRel cfg m os
      (LinuxMemFrag.fragPtsTo ufds (.own 1) ufdsBs •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2)))) :
    ∃ (off0 : Nat),
      let os' : LinuxOsState := { os with fs := { os.fs with stdinPos := off0, stdinQueue := [], stdioClosed := 0#3 } }
      os'.fs.fds = os.fs.fds ∧
      LinuxMemRel cfg m os'
        (LinuxMemFrag.fragPtsTo ufds (.own 1) ufdsBs •
          (LinuxMemFrag.fragStdin (os.fs.stdin.drop off0) •
            (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))) := by
  have hsiRel := linuxMemRel_mono_left (linuxMemRel_mono_right hrel)
  obtain ⟨_, _, _, hcl, hfd0_imp, _, _, _, _, _⟩ := linuxMemRel_stdinInteractive_full hsiRel
  have hisOpen : os.fs.isStdioClosed 0#64 = false := by
    unfold FsState.isStdioClosed
    rw [hcl]
    have h0 : (closed &&& 1#3).toNat = 0 := congrArg BitVec.toNat hopen0
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h0
    simp [BitVec.toNat_ofNat, h0]
  obtain ⟨off0, _, hfd0⟩ := hfd0_imp hisOpen
  refine ⟨off0, rfl, ?_⟩
  rcases hrel with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11, h12, h13, h14, h15, h16⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11, h12, h13, h14, h15, h16⟩
  show StdinViewRel
    { os with fs := { os.fs with stdinPos := off0, stdinQueue := [], stdioClosed := 0#3 } }
    none (.batch (os.fs.stdin.drop off0))
  exact ⟨(fun _ h => by cases h), rfl, off0, hfd0, rfl, rfl, rfl⟩

/-- `AsmCore.execPpoll` probing `nfds` (`1 ≤ nfds ≤ 1024`) open standard descriptors `{0, 1, 2}`
    in interactive mode (`fragStdinInteractive` with `(closed &&& 1#3) = 0#3`), with `events = 0`,
    zero 16-byte `timespec` at `tsp ≠ 0`, and `sigmask = 0`: clears every entry's `revents` to
    `0#16` (`ppollClearRevents ufdsBs`), returns `0#64`, and preserves `fragStdinInteractive`. -/
theorem linuxStep_ppoll_stdio_interactive {env : LinuxSyscallEnv} {args : SyscallArgs}
    {ufdsBs tspBs : List (BitVec 8)}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    {dqTsp dq1 dq2 : Iris.DFrac} {e1 e2 : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnfds_pos : 0 < (args.a1.truncate 32).toNat)
    (hnfds_max : (args.a1.truncate 32).toNat ≤ FsState.maxOpenFds)
    (hufds_valid : ValidPpollStdioBuf (args.a1.truncate 32).toNat ufdsBs)
    (htsp_ne : args.a2 ≠ 0#64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : args.a3 = 0#64)
    (hopen0 : (closed &&& 1#3) = 0#3)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execPpoll) args
      (LinuxMemFrag.fragPtsTo args.a0 (.own 1) ufdsBs •
        (LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))))
      onExit onOom
      (fun ret fPost => ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (ppollClearRevents ufdsBs) •
          (LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2)))) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  let nfds := (args.a1.truncate 32).toNat
  have hbufRel := linuxMemRel_mono_left hrel
  have hrest1 := linuxMemRel_mono_right hrel
  have htspRel := linuxMemRel_mono_left hrest1
  have hufds_nowrap : args.a0.toNat + nfds * 8 ≤ 2 ^ 64 := by
    have h := ptsTo_nowrap_of_userVaMappedCore (by have := hufds_valid.1; omega)
      hva hbufRel
    rwa [hufds_valid.1] at h
  have htsp_nowrap : args.a2.toNat + 16 ≤ 2 ^ 64 := by
    have h := ptsTo_nowrap_of_userVaMappedCore (by omega) hva htspRel
    rwa [htsp_len] at h
  have hcr16 : m.canRead args.a2 16 = true := htsp_len ▸ linuxMemRel_ptsTo_canRead htspRel
  have hallRTsp : m.allPerm (·.r) args.a2 16 = true := (Bool.and_eq_true _ _).mp hcr16 |>.1
  have hr8Tsp := fun k hk => (linuxMemRel_ptsTo_bytes htspRel k hk).2.1
  have hrSec : m.read64 args.a2 = 0#64 := by
    have h := mem_read64_at hr8Tsp (off := 0) (by omega)
    simpa [htsp_sec] using h
  have hrNsec : m.read64 (args.a2 + 8#64) = 0#64 := by
    have h := mem_read64_at hr8Tsp (off := 8) (by omega)
    simpa [htsp_nsec] using h
  obtain ⟨hallRUfds, hcrUfds, _, hrevW, hfr, hva'⟩ := ppoll_stdio_mem_ok hufds_valid.1 hva hrel
  have hrelStdioInt : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragPtsTo args.a0 (.own 1) ufdsBs •
        (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
          (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))) := by
    have hreassoc :
        LinuxMemFrag.fragPtsTo args.a0 (.own 1) ufdsBs •
          (LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
              (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))) =
        (LinuxMemFrag.fragPtsTo args.a0 (.own 1) ufdsBs •
          (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            (LinuxMemFrag.fragFdOwn 1#64 dq1 e1 • LinuxMemFrag.fragFdOwn 2#64 dq2 e2))) •
          LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs := by
      rw [Iris.ORA.comm (x := LinuxMemFrag.fragPtsTo args.a2 dqTsp tspBs), Iris.ORA.assoc]
    rw [hreassoc] at hrel
    exact linuxMemRel_mono_left hrel
  obtain ⟨off0, hfds_eq, hrelStdio⟩ := linuxMemRel_stdinInteractive_to_stdin hopen0 hrelStdioInt
  have heval' := evalPpollEntries_stdio_core hufds_nowrap hufds_valid he1 he2 hrelStdio
  have heval : evalPpollEntries os.fs m args.a0 nfds 0 0 =
      some (m.writeBytes args.a0 (ppollClearRevents ufdsBs), 0) := by
    rw [← evalPpollEntries_fds_eq hfds_eq]
    exact heval'
  have hres : execPpoll env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a0 (ppollClearRevents ufdsBs)) os 0#64 := by
    unfold execPpoll
    dsimp only
    rw [hsigmask, hrSec, hrNsec, heval]
    have htsp_beq : (args.a2 == 0#64) = false := beq_eq_false_iff_ne.mpr htsp_ne
    have hnmax : ¬ (nfds > FsState.maxOpenFds) := by dsimp only [nfds]; omega
    have hnfds_beq : (nfds == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := eq_of_beq h; dsimp only [nfds] at this; omega
    dsimp only [nfds] at hufds_nowrap hnmax hnfds_beq hallRUfds hcrUfds hrevW
    have htv0 : ((0#64 : BitVec 64).slt 0#64 || (0#64 : BitVec 64).slt 0#64 ||
        !decide ((0#64 : BitVec 64).toNat < 1000000000)) = false := by decide
    rw [htv0]
    simp only [htsp_beq, Bool.false_eq_true, ↓reduceIte, htsp_nowrap, decide_true, Bool.not_true,
      hallRTsp, Bool.or_false, hcr16, bne_self_eq_false, Bool.false_and, hnmax, hnfds_beq,
      hufds_nowrap, hallRUfds, hcrUfds, hrevW]
  rw [hres]
  exact ⟨hfr, rfl, rfl, rfl, hva', hsig, _, fun _ hframe => linuxMemRel_ppoll_stdio_upd hframe,
    rfl, rfl⟩

end AtomSep
