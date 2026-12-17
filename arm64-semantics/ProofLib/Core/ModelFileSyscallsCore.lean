/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.Open
public import AsmCore.Syscalls.Fs.ReadWrite
public import AsmCore.Syscalls.Fs.ReadWritev
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallFsDefsCore
import ProofLib.Core.LinuxMemHelpers

/-!
# Architecture-Neutral Linux VFS File & Vectored I/O Syscall Soundness (`ProofLib.Core.ModelFileSyscallsCore`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Proves `LinuxSyscallStep` soundness over `AsmCore.Syscalls.Fs.{Open,ReadWrite,ReadWritev}`
  and `LinuxMemFrag` / `LinuxMemRel` for:
  1. `openat` (`AsmCore.execOpenat`: read-only open, missing-path `-ENOENT`, `O_WRONLY|O_CREAT|O_TRUNC`),
  2. `.localFile` `read` (`AsmCore.execRead`: uninitialized and initialized buffers),
  3. `.localFile` `write` (`AsmCore.execWrite`),
  4. `writev` (`AsmCore.execWritev`: `stdout`, `stderr`, and `.localFile`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. `struct iovec` Fragment Ownership (`LinuxIovecReadable`) -/

/-- Every `(base, bs)` segment in `segs` lies within `vaLimit` and is backed by a readable
    `LinuxMemFrag.fragPtsTo base dq bs` sub-fragment of `fBufs`. -/
@[expose] def LinuxIovecReadable (vaLimit : Nat) (fBufs : LinuxMemFrag)
    (segs : List (BitVec 64 × List (BitVec 8))) : Prop :=
  ∀ seg ∈ segs, seg.1.toNat + seg.2.length ≤ vaLimit ∧
    ∃ dq : Iris.DFrac, ∃ rest : LinuxMemFrag,
      fBufs = LinuxMemFrag.fragPtsTo seg.1 dq seg.2 • rest

theorem LinuxIovecReadable.nil (vaLimit : Nat) (fBufs : LinuxMemFrag) :
    LinuxIovecReadable vaLimit fBufs [] :=
  fun _ h => nomatch h

theorem LinuxIovecReadable.frame_right {vaLimit : Nat} {fBufs : LinuxMemFrag}
    {segs : List (BitVec 64 × List (BitVec 8))}
    (g : LinuxMemFrag) (h : LinuxIovecReadable vaLimit fBufs segs) :
    LinuxIovecReadable vaLimit (fBufs • g) segs := fun seg hmem => by
  obtain ⟨hva, dq, rest, hf⟩ := h seg hmem
  exact ⟨hva, dq, rest • g, by rw [hf]; ac_rfl⟩

theorem LinuxIovecReadable.frame_left {vaLimit : Nat} {fBufs : LinuxMemFrag}
    {segs : List (BitVec 64 × List (BitVec 8))}
    (g : LinuxMemFrag) (h : LinuxIovecReadable vaLimit fBufs segs) :
    LinuxIovecReadable vaLimit (g • fBufs) segs := by
  rw [show g • fBufs = fBufs • g by ac_rfl]
  exact h.frame_right g

theorem LinuxIovecReadable.cons {vaLimit : Nat} {fRest : LinuxMemFrag}
    {base : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    {rest : List (BitVec 64 × List (BitVec 8))}
    (hva : base.toNat + bs.length ≤ vaLimit) (hrest : LinuxIovecReadable vaLimit fRest rest) :
    LinuxIovecReadable vaLimit (LinuxMemFrag.fragPtsTo base dq bs • fRest) ((base, bs) :: rest) :=
  fun seg hmem => by
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact ⟨hva, dq, fRest, rfl⟩
    · exact (hrest.frame_left (LinuxMemFrag.fragPtsTo base dq bs)) seg hm

theorem LinuxIovecReadable.append {vaLimit : Nat} {f1 f2 : LinuxMemFrag}
    {s1 s2 : List (BitVec 64 × List (BitVec 8))}
    (h1 : LinuxIovecReadable vaLimit f1 s1) (h2 : LinuxIovecReadable vaLimit f2 s2) :
    LinuxIovecReadable vaLimit (f1 • f2) (s1 ++ s2) := fun seg hmem => by
  rcases List.mem_append.mp hmem with hm1 | hm2
  · exact (h1.frame_right f2) seg hm1
  · exact (h2.frame_left f1) seg hm2

/-- Separated `LinuxMemFrag` bundle of `(base, dq, bytes)` segment buffers for `writev`. -/
@[expose] def LinuxMemFrag.fragIovecBufs :
    List (BitVec 64 × Iris.DFrac × List (BitVec 8)) → LinuxMemFrag
  | [] => {}
  | (base, dq, bs) :: rest => LinuxMemFrag.fragPtsTo base dq bs • LinuxMemFrag.fragIovecBufs rest

theorem linuxIovecReadable_fragIovecBufs {vaLimit : Nat}
    {iovs : List (BitVec 64 × Iris.DFrac × List (BitVec 8))}
    (hva : ∀ e ∈ iovs, e.1.toNat + e.2.2.length ≤ vaLimit) :
    LinuxIovecReadable vaLimit (LinuxMemFrag.fragIovecBufs iovs) (iovs.map fun e => (e.1, e.2.2)) := by
  induction iovs with
  | nil => exact LinuxIovecReadable.nil _ _
  | cons e rest ih =>
    exact LinuxIovecReadable.cons (hva _ List.mem_cons_self)
      (ih fun x hx => hva x (List.mem_cons_of_mem _ hx))

/-! ## 2. Fragment Splitting, Pathname, Bitmask, & `LinuxMemRel` Helpers -/

private theorem rel_perm {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {f1 f2 : LinuxMemFrag} (heq : f1 = f2) (h : LinuxMemRel cfg m os f1) :
    LinuxMemRel cfg m os f2 := heq ▸ h

private theorem sub_add_ofNat64_shift {a addr : BitVec 64} {n1 n2 : Nat}
    (hlen : n1 + n2 ≤ 2 ^ 64) :
    ((a - addr).toNat < n1 → ¬ (a - (addr + BitVec.ofNat 64 n1)).toNat < n2) ∧
    (n1 ≤ (a - addr).toNat → (a - (addr + BitVec.ofNat 64 n1)).toNat = (a - addr).toNat - n1) := by
  have hdiff : a - (addr + BitVec.ofNat 64 n1) = (a - addr) - BitVec.ofNat 64 n1 := by bv_omega
  have hlt := (a - addr).isLt
  constructor
  · intro hk
    by_cases hn2 : n2 = 0
    · subst hn2; omega
    · have hn1_lt : n1 < 2 ^ 64 := by omega
      rw [hdiff, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt]
      have hsum : 2 ^ 64 - n1 + (a - addr).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hsum]; omega
  · intro hge
    have hn1_lt : n1 < 2 ^ 64 := by omega
    rw [hdiff, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt]
    have hrew : 2 ^ 64 - n1 + (a - addr).toNat = ((a - addr).toNat - n1) + 1 * 2 ^ 64 := by omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem linuxFragPtsTo_append {addr : BitVec 64} {dq : Iris.DFrac}
    {bs1 bs2 : List (BitVec 8)} (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    LinuxMemFrag.fragPtsTo addr dq (bs1 ++ bs2) =
      LinuxMemFrag.fragPtsTo addr dq bs1 •
      LinuxMemFrag.fragPtsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2 := by
  have hlen1 : bs1.length ≤ 2 ^ 64 := by omega
  have hlen2 : bs2.length ≤ 2 ^ 64 := by omega
  have hlen12 : (bs1 ++ bs2).length ≤ 2 ^ 64 := by simp [List.length_append]; omega
  apply LinuxMemFrag.ext
  · funext a
    change (LinuxMemFrag.fragPtsTo addr dq (bs1 ++ bs2)).dataMem a =
      (LinuxMemFrag.fragPtsTo addr dq bs1).dataMem a •
      (LinuxMemFrag.fragPtsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2).dataMem a
    obtain ⟨hshift_lt, hshift_ge⟩ := sub_add_ofNat64_shift (a := a) (addr := addr) hlen
    simp only [LinuxMemFrag.fragPtsTo, hlen12, hlen1, hlen2, ↓reduceIte]
    by_cases h1 : (a - addr).toNat < bs1.length
    · have h12 : (a - addr).toNat < (bs1 ++ bs2).length := by rw [List.length_append]; omega
      have h2 : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := hshift_lt h1
      simp only [h12, h1, h2, ↓reduceDIte]
      have hget : (bs1 ++ bs2)[(a - addr).toNat]'h12 = bs1[(a - addr).toNat]'h1 :=
        List.getElem_append_left h1
      rw [hget]; rfl
    · have hge : bs1.length ≤ (a - addr).toNat := Nat.le_of_not_lt h1
      have hsh := hshift_ge hge
      by_cases h12 : (a - addr).toNat < (bs1 ++ bs2).length
      · have h2 : (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
          simp only [List.length_append] at h12; omega
        simp only [h12, h1, h2, ↓reduceDIte]
        have hget : (bs1 ++ bs2)[(a - addr).toNat]'h12 =
            bs2[(a - (addr + BitVec.ofNat 64 bs1.length)).toNat]'h2 := by
          rw [List.getElem_append_right hge]; congr 1; exact hsh.symm
        rw [hget]; rfl
      · have h2 : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
          simp only [List.length_append] at h12; omega
        simp only [h12, h1, h2, ↓reduceDIte]; rfl
  · funext _; rfl
  · apply LinuxUR.ext <;> first | (funext _; rfl) | rfl

theorem linuxFragPtsToUninit_add {addr : BitVec 64} {n1 n2 : Nat} (hlen : n1 + n2 ≤ 2 ^ 64) :
    LinuxMemFrag.fragPtsToUninit addr (n1 + n2) =
      LinuxMemFrag.fragPtsToUninit addr n1 •
      LinuxMemFrag.fragPtsToUninit (addr + BitVec.ofNat 64 n1) n2 := by
  have hlen1 : n1 ≤ 2 ^ 64 := by omega
  have hlen2 : n2 ≤ 2 ^ 64 := by omega
  apply LinuxMemFrag.ext
  · funext a
    change (LinuxMemFrag.fragPtsToUninit addr (n1 + n2)).dataMem a =
      (LinuxMemFrag.fragPtsToUninit addr n1).dataMem a •
      (LinuxMemFrag.fragPtsToUninit (addr + BitVec.ofNat 64 n1) n2).dataMem a
    obtain ⟨hshift_lt, hshift_ge⟩ := sub_add_ofNat64_shift (a := a) (addr := addr) hlen
    simp only [LinuxMemFrag.fragPtsToUninit, hlen, hlen1, hlen2, ↓reduceIte]
    by_cases h1 : (a - addr).toNat < n1
    · have h12 : (a - addr).toNat < n1 + n2 := by omega
      have h2 : ¬ (a - (addr + BitVec.ofNat 64 n1)).toNat < n2 := hshift_lt h1
      simp only [h12, h1, h2, ↓reduceIte]; rfl
    · have hge : n1 ≤ (a - addr).toNat := Nat.le_of_not_lt h1
      have hsh := hshift_ge hge
      by_cases h12 : (a - addr).toNat < n1 + n2
      · have h2 : (a - (addr + BitVec.ofNat 64 n1)).toNat < n2 := by omega
        simp only [h12, h1, h2, ↓reduceIte]; rfl
      · have h2 : ¬ (a - (addr + BitVec.ofNat 64 n1)).toNat < n2 := by omega
        simp only [h12, h1, h2, ↓reduceIte]; rfl
  · funext _; rfl
  · apply LinuxUR.ext <;> first | (funext _; rfl) | rfl

private theorem linuxMemRel_ptsTo_to_uninit {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {oldBs : List (BitVec 8)} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs • frame)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragPtsToUninit addr oldBs.length • frame) := by
  have hpre := linuxMemRel_mono_left hrel
  have hlen64 : oldBs.length ≤ 2 ^ 64 := linuxMemRel_ptsTo_len_le hpre
  refine linuxMemRel_of_mem_same_perm (fun _ => rfl) (fun _ => rfl) (keepsFrozen_refl m)
    (by simp [LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit])
    (by simp [LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit]) ?_ hrel
  intro a c hc
  by_cases hIdx : (a - addr).toNat < oldBs.length
  · have hfrNone : frame.dataMem a = none := by
      cases hfa : frame.dataMem a with
      | none => rfl
      | some cf =>
        have hbad := hrel.1 a _ (by
          change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = _
          rw [hfa]; simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]; rfl)
        rcases cf with _ | ⟨dq2, _⟩ | _ <;>
          first | exact False.elim hbad | exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hbad.1.validN)
    change (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a • frame.dataMem a = some c at hc
    rw [show (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a = some (.inl (.excl ⟨.uninit⟩)) by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte], hfrNone] at hc
    injection hc with hcEq; subst hcEq
    obtain ⟨_, _, _, hnlf, _, hp⟩ := hpre.1 a (.inr (.own 1, Iris.toAgree ⟨oldBs[(a - addr).toNat]'hIdx⟩))
      (by simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte])
    exact ⟨hp, hnlf⟩
  · change (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a • frame.dataMem a = some c at hc
    rw [show (LinuxMemFrag.fragPtsToUninit addr oldBs.length).dataMem a = none by
      simp only [LinuxMemFrag.fragPtsToUninit, hlen64, hIdx, ↓reduceIte]] at hc
    exact hrel.1 a c (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a • frame.dataMem a = some c
      rw [show (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs).dataMem a = none by
        simp only [LinuxMemFrag.fragPtsTo, hlen64, hIdx, ↓reduceIte, ↓reduceDIte]]
      exact hc)

private theorem linuxSyscallStep_weaken_pre {env : LinuxSyscallEnv} {h : SyscallHandlerRel}
    {args : SyscallArgs} {fPre fPre' : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hweaken : ∀ m os frame,
      LinuxMemRel env.cfg m os (fPre' • frame) → LinuxMemRel env.cfg m os (fPre • frame))
    (hs : LinuxSyscallStep env h args fPre onExit onOom post) :
    LinuxSyscallStep env h args fPre' onExit onOom post := by
  intro m os hva hsig hrel'
  have hrel : LinuxMemRel env.cfg m os fPre := by
    have := hweaken m os {} (by simpa using hrel')
    simpa using this
  obtain ⟨htot, hstep⟩ := hs m os hva hsig hrel
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with h1 | h2 | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost,
      fun frame hfr => hupd frame (hweaken m os frame hfr), hp⟩)

private theorem bv32_and_of_mask_eq {x m base c : BitVec 32}
    (hm : x &&& ~~~m = base) (hdisj : m &&& c = 0#32) : x &&& c = base &&& c := by
  ext i hi
  have h0 := congrArg (fun v : BitVec 32 => v[i]) hm
  have h1 := congrArg (fun v : BitVec 32 => v[i]) hdisj
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at h0 h1 ⊢
  revert h0 h1; cases x[i] <;> cases m[i] <;> cases base[i] <;> cases c[i] <;> decide

private theorem bv32_and_eq_zero_of_or {a b c : BitVec 32} (h : a &&& (b ||| c) = 0#32) :
    a &&& b = 0#32 ∧ a &&& c = 0#32 := by
  constructor <;> (
    ext i hi
    have h0 := congrArg (fun v : BitVec 32 => v[i]) h
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h0 ⊢
    revert h0; cases a[i] <;> cases b[i] <;> cases c[i] <;> decide)

private theorem openAuxMaskAbi_and_not_known (abi : SyscallAbi) :
    openAuxMaskAbi abi &&& ~~~(openatKnownMask abi) = 0#32 := by
  ext i hi
  simp only [openAuxMaskAbi, openatKnownMask, BitVec.getElem_and, BitVec.getElem_or,
    BitVec.getElem_not, BitVec.getElem_zero]
  cases O_CLOEXEC_W32[i] <;> cases (abi.oLargefile.truncate 32)[i] <;>
    cases O_NOCTTY_W32[i] <;> cases O_NONBLOCK_W32[i] <;>
    cases (abi.oNofollow.truncate 32)[i] <;> simp

private theorem wronly_creat_trunc_and_not_known (abi : SyscallAbi) :
    OPEN_WRONLY_CREAT_TRUNC_BASE &&& ~~~(openatKnownMask abi) = 0#32 := by
  ext i hi
  simp only [OPEN_WRONLY_CREAT_TRUNC_BASE, openatKnownMask, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero]
  have h13 : (1#32 : BitVec 32)[i] = true → (0x3#32 : BitVec 32)[i] = true := by
    revert i hi; decide
  cases h1 : (1#32 : BitVec 32)[i]
  · cases O_CREAT_W32[i] <;> cases O_TRUNC_W32[i] <;> simp
  · rw [h13 h1]; simp

private theorem validRelFilePath_not_trailingNormSlash {p : String} (h : ValidRelFilePath p) :
    trailingNormSlash p = false := by
  have htrail := h.2.2.2.1
  simp only [trailingDir, Bool.or_eq_false_iff] at htrail
  simp [trailingNormSlash, htrail.1.1.2]

private theorem ancestorWalkErrno_walk_congr {fs1 fs2 : FsState} (h : fs1.entries = fs2.entries) :
    ∀ cur segs, AsmCore.ancestorWalkErrno?.walk fs1 cur segs =
      AsmCore.ancestorWalkErrno?.walk fs2 cur segs := by
  intro cur segs
  induction segs generalizing cur with
  | nil => rfl
  | cons seg rest ih =>
    simp only [AsmCore.ancestorWalkErrno?.walk, FsState.getEntry, h]
    split
    · rfl
    · by_cases hdot : (seg == ".") = true
      · simp only [hdot, ↓reduceIte, ih]
      · by_cases hdd : (seg == "..") = true
        · simp only [hdot, hdd, Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [hdot, hdd, Bool.false_eq_true, ↓reduceIte]
          cases (if (cur ++ [seg]).isEmpty = true then some FsEntry.dir else fs2.entries (cur ++ [seg])) with
          | none => rfl
          | some e => cases e <;> simp [ih]

theorem ancestorWalkErrno_congr_core {fs1 fs2 : FsState} (h : fs1.entries = fs2.entries)
    (rawPath : String) :
    ancestorWalkErrno? fs1 rawPath = ancestorWalkErrno? fs2 rawPath := by
  simp only [ancestorWalkErrno?, ancestorWalkErrno_walk_congr h]

private theorem of_ancestorWalkErrno_eq_none {fs : FsState} {rawPath : String}
    (h : ancestorWalkErrno? fs rawPath = none) :
    strictAncestorWalkErrno? fs rawPath = none ∧
    ((splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX) = false := by
  unfold ancestorWalkErrno? at h
  change (match strictAncestorWalkErrno? fs rawPath with
    | some err => some err
    | none => if ((splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX)
        then some ENAMETOOLONG else none) = none at h
  cases hst : strictAncestorWalkErrno? fs rawPath with
  | some err => rw [hst] at h; cases h
  | none =>
    rw [hst] at h; dsimp only at h
    cases hlast : ((splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX) with
    | true => rw [hlast] at h; cases h
    | false => exact ⟨rfl, rfl⟩

private theorem canRead_succ {m : Memory} {ptr : BitVec 64} {n : Nat}
    (h : m.canRead ptr (n + 1) = true) :
    (m.perm ptr).r = true ∧ m.canRead ptr 1 = true ∧ m.canRead (ptr + 1#64) n = true := by
  unfold Mem.canRead at h ⊢
  rw [Mem.allPerm, Mem.allMetaReadable] at h
  simp only [Bool.and_eq_true] at h ⊢
  simp [Mem.allPerm, Mem.allMetaReadable, h.1.1, h.1.2, h.2.1, h.2.2]

private theorem readCStringAux_of_canRead (m : Memory) (ptr : BitVec 64)
    (rem : List (BitVec 8)) (fuel : Nat) (acc : List Char)
    (hnul : 0#8 ∉ rem) (hfuel : rem.length < fuel) (hcr : m.canRead ptr (rem.length + 1) = true)
    (hr8 : ∀ (j : Nat) (hj : j < (rem ++ [0#8]).length),
      m.read8 (ptr + BitVec.ofNat 64 j) = (rem ++ [0#8])[j]'hj) :
    readCStringAux m ptr fuel acc =
      .ok (String.ofList (acc.reverse ++ rem.map fun b => Char.ofNat b.toNat)) := by
  induction rem generalizing ptr fuel acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ =>
      obtain ⟨hp0, hcr1, _⟩ := canRead_succ hcr
      simp [readCStringAux, hp0, hcr1,
        show m.read8 ptr = 0#8 by simpa [BitVec.add_zero ptr] using hr8 0 (by simp)]
  | cons b bs ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨hp0, hcr1, hcr'⟩ := canRead_succ hcr
      simp only [readCStringAux, hp0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcr1,
        show m.read8 ptr = b by simpa [BitVec.add_zero ptr] using hr8 0 (by simp),
        beq_false_of_ne (fun he : b = 0#8 => hnul (he ▸ List.mem_cons_self))]
      rw [ih (ptr + 1#64) fuel' (Char.ofNat b.toNat :: acc)
        (fun hm => hnul (List.mem_cons_of_mem _ hm)) (by simp at hfuel; omega) hcr'
        (fun j hj => by
          rw [LinuxMem.add_one_add_ofNat64, hr8 (j + 1) (by simp at *; omega)]
          simp)]
      simp [List.reverse_cons, List.append_assoc]

theorem readCString_of_linuxMemRel {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {ptr : BitVec 64} {dq : Iris.DFrac} {pathBytes : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo ptr dq (pathBytes ++ [0#8])))
    (hnul : 0#8 ∉ pathBytes) (hplen : pathBytes.length < PATH_MAX) :
    readCString m ptr = .ok (cStringOfBytes pathBytes) := by
  have hcr := linuxMemRel_ptsTo_canRead hrel
  have hbytes := linuxMemRel_ptsTo_bytes hrel
  rw [show (pathBytes ++ [0#8]).length = pathBytes.length + 1 by simp] at hcr
  unfold readCString cStringOfBytes
  simpa using readCStringAux_of_canRead m ptr pathBytes PATH_MAX [] hnul hplen hcr
    (fun j hj => (hbytes j hj).2.1)

private theorem slt_zero32_false_of_zeroExtend64 {w : BitVec 32} {fd : BitVec 64}
    (hfd : w.zeroExtend 64 = fd) (hlt : fd.toNat < 2 ^ 31) : w.slt 0#32 = false := by
  have heq := congrArg BitVec.toNat hfd
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64)] at heq
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond]
  simp [show 2 * w.toNat < 2 ^ 32 by omega, show (0#32 : BitVec 32).toInt = 0 from rfl]

private theorem slt_zero64_false_of_lt {x : BitVec 64} (hlt : x.toNat < 2 ^ 63) :
    x.slt 0#64 = false := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond]
  simp [show 2 * x.toNat < 2 ^ 64 by omega, show (0#64 : BitVec 64).toInt = 0 from rfl]

private theorem dynFd_ne_stdio {fd : BitVec 64} (h3 : 3 ≤ fd.toNat) :
    fd ≠ 0#64 ∧ (fd == 1#64) = false ∧ (fd == 2#64) = false := by
  refine ⟨?_, beq_false_of_ne ?_, beq_false_of_ne ?_⟩ <;> (intro h; subst h; simp at h3)

private theorem fsState_setEntry_eq_self {fs : FsState} {p : FsPath} {v : Option FsEntry}
    (h : fs.entries p = v) : fs.setEntry p v = fs := by
  cases fs; unfold FsState.setEntry; congr 1; exact updateFsEntries_eq_self h

private theorem resolveCwdPath_of_validRelFilePath {p : String} (h : ValidRelFilePath p) :
    resolveCwdPath AT_FDCWD_W32 p = .ok (normalizePath p) := by
  obtain ⟨h1, h2, h3, _, _⟩ := h; simp [resolveCwdPath, resolvePathSegments?, h1, h2, h3]

private theorem getEntry_of_validRelFilePath {fs : FsState} {p : String} (h : ValidRelFilePath p) :
    fs.getEntry (normalizePath p) = fs.entries (normalizePath p) := by
  unfold FsState.getEntry; rw [h.2.2.2.2]; rfl

private theorem fsState_files_of_entries {fs : FsState} {entries : FsPath → Option FsEntry}
    {path : String} {e : Option FsEntry}
    (hent : fs.entries = entries) (hne : (normalizePath path).isEmpty = false)
    (hf : entries (normalizePath path) = e) : fs.files path = e := by
  simp [FsState.files, FsState.getEntry, hne, hent, hf]

private theorem traceStreamBytes_ofBytes_ne_core {s1 s2 : OutputStream} (hne : s1 ≠ s2)
    (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes s1 (TraceEvent.ofBytes s2 bs) = [] := by
  have h := LinuxMem.traceStreamBytes_append_ne hne [] bs
  simp only [List.nil_append] at h
  exact h

/-! ## 3. `openat` (`AsmCore.execOpenat`, `AT_FDCWD`) -/

private theorem linuxStep_openat_alloc_aux {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {entries entries' : FsPath → Option FsEntry}
    {pathBytes rem : List (BitVec 8)} {desc : FdEntry} {evs : List TraceEvent}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hchk : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hnul : 0#8 ∉ pathBytes) (hplen : pathBytes.length < PATH_MAX)
    (hso : ProcessOutcome.traceStreamBytes .stdout evs = [])
    (hse : ProcessOutcome.traceStreamBytes .stderr evs = [])
    (hUpdFs : ∀ {m : Memory} {os : LinuxOsState} {frame : LinuxMemFrag},
      os.fs.entries = entries →
      LinuxMemRel env.cfg m os (LinuxMemFrag.fragFsEntries dqFs entries • frame) →
      LinuxMemRel env.cfg m (os.setFs { os.fs with entries := entries' })
        (LinuxMemFrag.fragFsEntries dqFs entries' • frame))
    (hOpen : ∀ (m : Memory) (os : LinuxOsState) (fdBv : BitVec 64),
      os.fs.entries = entries → os.fs.allocFd = some fdBv →
      os.fs.hasClosedFreeStdioSlot = false →
      applyOpenVerdict m os
        (openatPure env.abi os.fs AT_FDCWD_W32 (cStringOfBytes pathBytes)
          (args.a2.truncate 32) (args.a3.truncate 32)) =
        SyscallResult.retVal m
          ((os.setFs (({ os.fs with entries := entries' }).setFd fdBv (some desc))).appendTrace evs)
          fdBv)
    (hch : stdioChannelTrace evs = [] := by rfl) :
    let pathFrag := LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdin rem •
        (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsEntries dqFs entries • pathFrag)))
      onExit onOom
      (fun ret fPost =>
        ∃ fd : Nat, 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧
          ret = BitVec.ofNat 64 fd ∧
          fPost =
            LinuxMemFrag.fragStdin rem •
            (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc •
             (LinuxMemFrag.fragFsEntries dqFs entries' • pathFrag))) := by
  let pathFrag := LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hnoClosed : os.fs.hasClosedFreeStdioSlot = false :=
    linuxMemRel_stdin_noClosedStdio (linuxMemRel_mono_left hrel)
  have hrelR := linuxMemRel_mono_right hrel
  have hentries : os.fs.entries = entries :=
    (linuxMemRel_fsEntries_eq (linuxMemRel_mono_left (linuxMemRel_mono_right hrelR))).2
  have hrcs := readCString_of_linuxMemRel
    (linuxMemRel_mono_right (linuxMemRel_mono_right hrelR)) hnul hplen
  obtain ⟨fdNat, hrange, halloc, hfd_none⟩ :=
    linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrelR)
  let fdBv := BitVec.ofNat 64 fdNat
  have heval : AsmCore.execOpenat env.abi args m os =
      SyscallResult.retVal m
        ((os.setFs (({ os.fs with entries := entries' }).setFd fdBv (some desc))).appendTrace evs)
        fdBv := by
    unfold AsmCore.execOpenat
    dsimp only
    rw [hdfd, hchk, hnoClosed]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrcs]
    exact hOpen m os fdBv hentries halloc hnoClosed
  rw [heval]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragStdin rem •
      (LinuxMemFrag.fragFdOwn fdBv (.own 1) desc • (LinuxMemFrag.fragFsEntries dqFs entries' • pathFrag)),
    fun frame hfr => ?_, ⟨fdNat, hrange.1, hrange.2, rfl, rfl⟩⟩
  have h1 := hUpdFs (frame := LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdCredit 1 • (pathFrag • frame))) hentries
    (rel_perm (by dsimp only [pathFrag]; ac_rfl) hfr)
  have h2 := linuxMemRel_alloc_fd
    (os := os.setFs { os.fs with entries := entries' }) (desc := desc)
    (frame := LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFsEntries dqFs entries' • (pathFrag • frame)))
    hrange hfd_none (rel_perm (by ac_rfl) h1)
  have hsetFs (a b : FsState) : (os.setFs a).setFs b = os.setFs b := by cases os; rfl
  rw [show (os.setFs { os.fs with entries := entries' }).fs = { os.fs with entries := entries' } from rfl,
    hsetFs] at h2
  exact rel_perm (by dsimp only [pathFrag]; ac_rfl) (linuxMemRel_upd_nonStdio_trace hso hse hch h2)

/-- `openat` (`AT_FDCWD`) read-only open of an existing regular file (`O_RDONLY` plus
    `openAuxMaskAbi env.abi` flags). -/
theorem linuxStep_openat_rdonly {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes rem content : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags : args.a2.truncate 32 &&& ~~~(openAuxMaskAbi env.abi) = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hfile : entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content))
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl)
    (haux_disj : openAuxMaskAbi env.abi &&&
      (3#32 ||| O_CREAT_W32 ||| O_EXCL_W32 ||| O_TRUNC_W32 ||| O_APPEND_W32 |||
        env.abi.oDirectory.truncate 32) = 0#32 := by rfl) :
    let rawPath := cStringOfBytes pathBytes
    let cloexec := (args.a2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    let pathFrag := LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdin rem •
        (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsEntries dqFs entries • pathFrag)))
      onExit onOom
      (fun ret fPost =>
        ∃ fd : Nat, 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧
          ret = BitVec.ofNat 64 fd ∧
          fPost =
            LinuxMemFrag.fragStdin rem •
            (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1)
              { path := rawPath, accMode := .rdonly, append := false, cloexec := cloexec, offset := 0 } •
             (LinuxMemFrag.fragFsEntries dqFs entries • pathFrag))) := by
  obtain ⟨h12345, hd_dir⟩ := bv32_and_eq_zero_of_or haux_disj
  obtain ⟨h1234, hd_app⟩ := bv32_and_eq_zero_of_or h12345
  obtain ⟨h123, hd_trc⟩ := bv32_and_eq_zero_of_or h1234
  obtain ⟨h12, hd_excl⟩ := bv32_and_eq_zero_of_or h123
  obtain ⟨hd_acc, hd_crt⟩ := bv32_and_eq_zero_of_or h12
  have hf {c} (hd : openAuxMaskAbi env.abi &&& c = 0#32) :
      args.a2.truncate 32 &&& c = 0#32 := by
    rw [bv32_and_of_mask_eq hflags hd, BitVec.zero_and]
  have hchk : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none := by
    unfold AsmCore.checkOpenFlags; dsimp only
    simp [hf (openAuxMaskAbi_and_not_known env.abi), hf hd_acc, hf hd_crt]
  refine linuxStep_openat_alloc_aux (rem := rem) (evs := []) hdfd hchk hnul hplen rfl rfl
    (fun {m os _} hent hm => by
      have hfs : { os.fs with entries := entries } = os.fs := by
        cases h : os.fs; simp only [h] at hent; subst hent; rfl
      rw [hfs, show os.setFs os.fs = os by cases os; rfl]; exact hm)
    fun m os fdBv hentries halloc hnoClosed => ?_
  obtain ⟨hstrict, hlast⟩ := of_ancestorWalkErrno_eq_none
    ((ancestorWalkErrno_congr_core (fs2 := { entries := entries }) hentries _).trans hanc)
  unfold AsmCore.openatPure; dsimp only
  rw [hchk, resolveCwdPath_of_validRelFilePath hpath]; dsimp only
  rw [hnoClosed]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [halloc]; dsimp only; rw [hstrict]; dsimp only
  rw [hlast, getEntry_of_validRelFilePath hpath, hentries, hfile]
  have hfs_id : { os.fs with entries := entries } = os.fs := by
    cases h : os.fs; simp only [h] at hentries; subst hentries; rfl
  simp [hf hd_acc, hf hd_crt, hf hd_trc, hf hd_app, hf hd_dir,
    validRelFilePath_not_trailingNormSlash hpath, hpath.2.2.1, hpath.2.2.2.1,
    fsState_setEntry_eq_self (hentries ▸ hfile), hfs_id,
    AsmCore.applyOpenVerdict, LinuxOsState.appendTrace, LinuxOsState.setFs]

/-- `openat` (`AT_FDCWD`) on a missing pathname without `O_CREAT` returns `-ENOENT`. -/
theorem linuxStep_openat_enoent {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes rem : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hmiss : entries (normalizePath (cStringOfBytes pathBytes)) = none)
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl) :
    let pathFrag := LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    let fPre := LinuxMemFrag.fragStdin rem •
      (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsEntries dqFs entries • pathFrag))
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execOpenat) args fPre
      onExit onOom
      (fun ret fPost => ret = -ENOENT ∧ fPost = fPre) := by
  let pathFrag := LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
  let fPre := LinuxMemFrag.fragStdin rem •
    (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsEntries dqFs entries • pathFrag))
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hnoClosed : os.fs.hasClosedFreeStdioSlot = false :=
    linuxMemRel_stdin_noClosedStdio (linuxMemRel_mono_left hrel)
  have hrelR := linuxMemRel_mono_right hrel
  have hentries : os.fs.entries = entries :=
    (linuxMemRel_fsEntries_eq (linuxMemRel_mono_left (linuxMemRel_mono_right hrelR))).2
  have hrcs := readCString_of_linuxMemRel
    (linuxMemRel_mono_right (linuxMemRel_mono_right hrelR)) hnul hplen
  obtain ⟨_, _, halloc, _⟩ := linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrelR)
  obtain ⟨hstrict, hlast⟩ := of_ancestorWalkErrno_eq_none
    ((ancestorWalkErrno_congr_core (fs2 := { entries := entries }) hentries _).trans hanc)
  have heval : AsmCore.execOpenat env.abi args m os = SyscallResult.retVal m os (-ENOENT) := by
    unfold AsmCore.execOpenat; dsimp only
    rw [hdfd, hflags_ok, hnoClosed]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrcs]
    unfold AsmCore.openatPure; dsimp only
    rw [hflags_ok, resolveCwdPath_of_validRelFilePath hpath]; dsimp only
    rw [hnoClosed]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [halloc]; dsimp only; rw [hstrict]; dsimp only
    rw [hlast, getEntry_of_validRelFilePath hpath, hentries, hmiss]
    simp [hnocreat, AsmCore.applyOpenVerdict]
  rw [heval]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, fPre, fun _ h => h, rfl, rfl⟩

/-- `openat` (`AT_FDCWD`) with `O_WRONLY | O_CREAT | O_TRUNC` (plus `openAuxMaskAbi env.abi`
    flags). -/
theorem linuxStep_openat_wronly_creat_trunc {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes rem : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags : args.a2.truncate 32 &&& ~~~(openAuxMaskAbi env.abi) = OPEN_WRONLY_CREAT_TRUNC_BASE)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hnotdir : entries (normalizePath (cStringOfBytes pathBytes)) ≠ some .dir)
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl)
    (hmode : args.a3.truncate 32 &&& O_CREAT_OWNER_RW_MASK = O_CREAT_OWNER_RW_MASK := by decide)
    (haux_disj : openAuxMaskAbi env.abi &&&
      (3#32 ||| O_CREAT_W32 ||| O_EXCL_W32 ||| O_TRUNC_W32 ||| O_APPEND_W32 |||
        env.abi.oDirectory.truncate 32) = 0#32 := by rfl)
    (hdir_disj : OPEN_WRONLY_CREAT_TRUNC_BASE &&& env.abi.oDirectory.truncate 32 = 0#32 := by rfl) :
    let rawPath := cStringOfBytes pathBytes
    let normPath := normalizePath rawPath
    let cloexec := (args.a2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    let pathFrag := LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdin rem •
        (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsEntries (.own 1) entries • pathFrag)))
      onExit onOom
      (fun ret fPost =>
        ∃ fd : Nat, 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧
          ret = BitVec.ofNat 64 fd ∧
          fPost =
            LinuxMemFrag.fragStdin rem •
            (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1)
              { path := rawPath, accMode := .wronly, append := false, cloexec := cloexec, offset := 0 } •
             (LinuxMemFrag.fragFsEntries (.own 1) (updateFsEntries entries normPath (some (.file []))) •
              pathFrag))) := by
  let rawPath := cStringOfBytes pathBytes
  let normPath := normalizePath rawPath
  obtain ⟨h12345, hd_dir⟩ := bv32_and_eq_zero_of_or haux_disj
  obtain ⟨h1234, hd_app⟩ := bv32_and_eq_zero_of_or h12345
  obtain ⟨h123, hd_trc⟩ := bv32_and_eq_zero_of_or h1234
  obtain ⟨h12, hd_excl⟩ := bv32_and_eq_zero_of_or h123
  obtain ⟨hd_acc, hd_crt⟩ := bv32_and_eq_zero_of_or h12
  have hf {c v} (hd : openAuxMaskAbi env.abi &&& c = 0#32)
      (hv : OPEN_WRONLY_CREAT_TRUNC_BASE &&& c = v) : args.a2.truncate 32 &&& c = v :=
    hv ▸ bv32_and_of_mask_eq hflags hd
  have hf_acc : args.a2.truncate 32 &&& 3#32 = 1#32 := hf hd_acc rfl
  have hf_crt_eq : args.a2.truncate 32 &&& O_CREAT_W32 = O_CREAT_W32 := hf hd_crt rfl
  have hf_crt : (args.a2.truncate 32 &&& O_CREAT_W32 != 0#32) = true := by rw [hf_crt_eq]; rfl
  have hf_trc_eq : args.a2.truncate 32 &&& O_TRUNC_W32 = O_TRUNC_W32 := hf hd_trc rfl
  have hf_trc : (args.a2.truncate 32 &&& O_TRUNC_W32 != 0#32) = true := by rw [hf_trc_eq]; rfl
  have hf_excl : args.a2.truncate 32 &&& O_EXCL_W32 = 0#32 := hf hd_excl rfl
  have hf_app : args.a2.truncate 32 &&& O_APPEND_W32 = 0#32 := hf hd_app rfl
  have hf_dir : args.a2.truncate 32 &&& env.abi.oDirectory.truncate 32 = 0#32 := hf hd_dir hdir_disj
  have hf_unk : args.a2.truncate 32 &&& ~~~(openatKnownMask env.abi) = 0#32 :=
    hf (openAuxMaskAbi_and_not_known env.abi) (wronly_creat_trunc_and_not_known env.abi)
  have hchk : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none := by
    unfold AsmCore.checkOpenFlags; dsimp only
    simp [hf_unk, hf_acc, hf_dir]
  refine linuxStep_openat_alloc_aux (rem := rem) (evs := [.fileChanged normPath.toPathString]) hdfd hchk hnul hplen
    rfl rfl (fun _ hm => linuxMemRel_upd_fsEntries hm) fun m os fdBv hentries halloc hnoClosed => ?_
  have hset_fs : os.fs.setEntry normPath (some (.file [])) =
      { os.fs with entries := updateFsEntries entries normPath (some (.file [])) } := by
    cases hfs : os.fs; simp only [hfs] at hentries; subst hentries; rfl
  obtain ⟨hstrict, hlast⟩ := of_ancestorWalkErrno_eq_none
    ((ancestorWalkErrno_congr_core (fs2 := { entries := entries }) hentries _).trans hanc)
  unfold AsmCore.openatPure; dsimp only
  rw [hchk, resolveCwdPath_of_validRelFilePath hpath]; dsimp only
  rw [hnoClosed]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [halloc]; dsimp only; rw [hstrict]; dsimp only
  rw [hlast, getEntry_of_validRelFilePath hpath, hentries]
  cases hget_e : entries (normalizePath (cStringOfBytes pathBytes)) with
  | none =>
    simp [hf_acc, hf_crt, hf_app, validRelFilePath_not_trailingNormSlash hpath, hpath.2.2.1,
      hmode, hset_fs, AsmCore.applyOpenVerdict, rawPath, normPath]
  | some e =>
    cases e with
    | dir => exact absurd hget_e hnotdir
    | file _ =>
      simp [hf_acc, hf_crt, hf_excl, hf_trc, hf_app, hf_dir,
        validRelFilePath_not_trailingNormSlash hpath, hpath.2.2.1, hpath.2.2.2.1,
        hset_fs, AsmCore.applyOpenVerdict, rawPath, normPath]

/-! ## 4. `read` & `write` on `.localFile` -/

/-- `read` (`AsmCore.execRead`) on an open readable `.localFile` descriptor into
    `LinuxMemFrag.fragPtsToUninit args.a1 args.a2.toNat`. -/
theorem linuxStep_read_file_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlfs : desc.offset + args.a2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : args.a2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : args.a2 = 0#64 → args.a1.toNat ≤ env.cfg.vaLimit := by omega) :
    let chunk := (content.drop desc.offset).take args.a2.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       (LinuxMemFrag.fragFsEntries dqFs entries •
        LinuxMemFrag.fragPtsToUninit args.a1 args.a2.toNat))
      onExit onOom
      (fun ret fPost =>
        ret = BitVec.ofNat 64 chunk.length ∧
        fPost =
          LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := desc.offset + chunk.length } •
          (LinuxMemFrag.fragFsEntries dqFs entries •
           (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
            LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
              (args.a2.toNat - chunk.length)))) := by
  dsimp only
  let chunk := (content.drop desc.offset).take args.a2.toNat
  let remUninit :=
    LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length) (args.a2.toNat - chunk.length)
  have hch_le : chunk.length ≤ args.a2.toNat := List.length_take_le _ _
  have ha2_lt : args.a2.toNat < 2 ^ 64 := args.a2.isLt
  have hsplit : LinuxMemFrag.fragPtsToUninit args.a1 args.a2.toNat =
      LinuxMemFrag.fragPtsToUninit args.a1 chunk.length • remUninit := by
    dsimp only [remUninit]
    rw [← linuxFragPtsToUninit_add (by omega), Nat.add_sub_of_le hch_le]
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd (by have : FsState.maxOpenFds = 1024 := rfl; omega)
  have hsfd : os.fs.fds fd = some desc := (linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)).2.2
  have hentries : os.fs.entries = entries :=
    (linuxMemRel_fsEntries_eq (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))).2
  have hrel_uninit := linuxMemRel_mono_right (linuxMemRel_mono_right hrel)
  obtain ⟨_, hcw_full⟩ := linuxMemRel_ptsToUninit_canWrite hrel_uninit
  obtain ⟨_, hcw_ch⟩ := linuxMemRel_ptsToUninit_canWrite
    (linuxMemRel_mono_left (by rw [hsplit] at hrel_uninit; exact hrel_uninit))
  have hva_buf : args.a1.toNat + args.a2.toNat ≤ env.cfg.vaLimit := by
    by_cases hz : args.a2 = 0#64
    · simpa [hz] using hzero hz
    · have hpos : 0 < args.a2.toNat :=
        Nat.pos_of_ne_zero fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
      exact va_bound_of_canWriteCore env.cfg.vaLimit_le hva hpos (Nat.le_of_lt ha2_lt) hcw_full
  let desc' := { desc with offset := desc.offset + chunk.length }
  have heval : AsmCore.execRead env.abi args m os =
      SyscallResult.retVal (m.writeBytes args.a1 chunk) (os.setFs (os.fs.setFd fd (some desc')))
        (BitVec.ofNat 64 chunk.length) := by
    unfold AsmCore.execRead AsmCore.execReadCommon; dsimp only
    have hva_f : decide (args.a1.toNat + args.a2.toNat > env.abi.userVaLimit.toNat) = false := by
      rw [env.vaLimit_eq]; exact decide_eq_false (Nat.not_lt.mpr hva_buf)
    have hlfs_f : decide (desc.offset + args.a2.toNat > MAX_LFS_FILESIZE) = false :=
      decide_eq_false (Nat.not_lt.mpr hlfs)
    have hfdBytes : os.fs.fdBytes desc = content := by
      simp [FsState.fdBytes, hkind, fsState_files_of_entries hentries hpath hfile]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hslt, hfd, hsfd, hkind,
      show (FdKind.localFile == .localDir) = false from rfl,
      show (FdKind.localFile == .localFile) = true from rfl,
      show (FdKind.localFile == .stdio) = false from rfl,
      Bool.true_or, Bool.not_true, hreadable, hva_f, hlfs_f, Bool.and_false,
      Nat.min_eq_left hmax, hfdBytes]
    rw [show List.take args.a2.toNat (List.drop desc.offset content) = chunk from rfl, hcw_ch]
    simp [desc', hkind]
  rw [heval]
  refine ⟨LinuxMem.writeBytes_keepsFrozen hcw_ch, rfl, rfl, rfl,
    LinuxMem.writeBytes_userVaMapped hva _ _, hsig,
    LinuxMemFrag.fragFdOwn fd (.own 1) desc' •
      (LinuxMemFrag.fragFsEntries dqFs entries •
       (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk • remUninit)),
    fun frame hfr => ?_, rfl, rfl⟩
  rw [hsplit] at hfr
  have hm1 := linuxMemRel_upd_uninit_writeBytes (addr := args.a1) (newBs := chunk)
    (frame := LinuxMemFrag.fragFdOwn fd (.own 1) desc •
      (LinuxMemFrag.fragFsEntries dqFs entries • (remUninit • frame)))
    (rel_perm (by ac_rfl) hfr)
  have hm2 := linuxMemRel_upd_fd (m := m.writeBytes args.a1 chunk) (desc' := desc')
    (frame := LinuxMemFrag.fragFsEntries dqFs entries •
      (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk • (remUninit • frame)))
    (rel_perm (by ac_rfl) hm1)
  exact rel_perm (by ac_rfl) hm2

/-- `read` (`AsmCore.execRead`) on `.localFile` overwriting initialized
    `LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBuf`. -/
theorem linuxStep_read_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content oldBuf : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlen : oldBuf.length = args.a2.toNat)
    (hlfs : desc.offset + args.a2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : args.a2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : args.a2 = 0#64 → args.a1.toNat ≤ env.cfg.vaLimit := by omega) :
    let chunk := (content.drop desc.offset).take args.a2.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       (LinuxMemFrag.fragFsEntries dqFs entries •
        LinuxMemFrag.fragPtsTo args.a1 (.own 1) oldBuf))
      onExit onOom
      (fun ret fPost =>
        ret = BitVec.ofNat 64 chunk.length ∧
        fPost =
          LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := desc.offset + chunk.length } •
          (LinuxMemFrag.fragFsEntries dqFs entries •
           (LinuxMemFrag.fragPtsTo args.a1 (.own 1) chunk •
            LinuxMemFrag.fragPtsToUninit (args.a1 + BitVec.ofNat 64 chunk.length)
              (args.a2.toNat - chunk.length)))) := by
  refine linuxSyscallStep_weaken_pre (fun m os frame hfr => ?_)
    (linuxStep_read_file_uninit hfd hfd_3 hfd_lt hkind hreadable hpath hfile hlfs hmax hzero)
  have h1 := linuxMemRel_ptsTo_to_uninit (addr := args.a1) (oldBs := oldBuf)
    (frame := LinuxMemFrag.fragFdOwn fd (.own 1) desc •
      (LinuxMemFrag.fragFsEntries dqFs entries • frame))
    (rel_perm (by ac_rfl) hfr)
  rw [hlen] at h1
  exact rel_perm (by ac_rfl) h1

private def fileLoopBaseOs (os : LinuxOsState) (entries : FsPath → Option FsEntry)
    (fd : BitVec 64) (desc : FdEntry) (newC : List (BitVec 8)) (newOff : Nat)
    (evs : List TraceEvent) : LinuxOsState :=
  (os.setFs (({ os.fs with entries := updateFsEntries entries (normalizePath desc.path) (some (.file newC)) }).setFd fd
    (some { desc with offset := newOff }))).appendTrace evs

private theorem fileLoopBaseOs_init {os : LinuxOsState} {entries : FsPath → Option FsEntry}
    {fd : BitVec 64} {desc : FdEntry} {content : List (BitVec 8)}
    (hsfd : os.fs.fds fd = some desc) (hentries : os.fs.entries = entries)
    (hfile : entries (normalizePath desc.path) = some (.file content)) :
    fileLoopBaseOs os entries fd desc content desc.offset [] = os := by
  unfold fileLoopBaseOs
  rw [updateFsEntries_eq_self hfile, show { desc with offset := desc.offset } = desc by cases desc; rfl]
  have hfs : ({ os.fs with entries := entries }).setFd fd (some desc) = os.fs := by
    cases hfs_c : os.fs with
    | mk e0 si0 f0 =>
      simp only [hfs_c] at hentries hsfd; subst hentries
      unfold FsState.setFd; congr 1; funext k; by_cases hk : k = fd <;> simp [hk, hsfd]
  rw [hfs]; cases os; simp [LinuxOsState.setFs, LinuxOsState.appendTrace]

private theorem eval_execWrite_file_sr {abi : SyscallAbi} {args : SyscallArgs} {mem : Memory}
    {os : LinuxOsState} {fd buf count : BitVec 64} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content writeBytes : List (BitVec 8)}
    (hslt : (args.a0.truncate 32).slt 0#32 = false) (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hx1 : args.a1 = buf) (hx2 : args.a2 = count)
    (hsfd : os.fs.fds fd = some desc) (hentries : os.fs.entries = entries)
    (hkind : desc.kind = .localFile) (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false) (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlen : writeBytes.length = count.toNat) (hlfs : desc.offset + writeBytes.length ≤ MAX_LFS_FILESIZE)
    (hsafe : writeBytes ≠ [] → desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE)
    (hmax : writeBytes.length ≤ MAX_RW_COUNT) (hva_buf : buf.toNat + writeBytes.length ≤ abi.userVaLimit.toNat)
    (hfsize : os.rlimits.rlimFsize = none)
    (hmem : writeBytes ≠ [] → mem.canRead buf count.toNat = true ∧ mem.readBytes buf count.toNat = writeBytes) :
    AsmCore.execWrite abi args mem os =
      AsmCore.SyscallResult.retVal mem
        (fileLoopBaseOs os entries fd desc (spliceFileWrite content desc.offset writeBytes)
          (desc.offset + writeBytes.length) (TraceEvent.ofBytes (.fd fd) writeBytes))
        count := by
  unfold AsmCore.execWrite; dsimp only; rw [hx1, hx2]
  obtain ⟨_, hfd1, hfd2⟩ := dynFd_ne_stdio hfd_3
  have hva_f : decide (buf.toNat + count.toNat > abi.userVaLimit.toNat) = false := by
    rw [← hlen]; exact decide_eq_false (Nat.not_lt.mpr hva_buf)
  have hlfs_f : ¬ (desc.offset + count.toNat > MAX_LFS_FILESIZE) := by omega
  simp only [hslt, Bool.false_eq_true, ↓reduceIte, hfd, hfd1, hfd2, Bool.false_or, Bool.false_and,
    hsfd, hkind, show (FdKind.localFile == .localDir) = false from rfl,
    show (FdKind.localFile != .localFile) = false from rfl,
    hwritable, Bool.not_true, hva_f, hlfs_f]
  by_cases hzero : count = 0#64
  · have hw_nil : writeBytes = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hzero])
    subst hzero; subst hw_nil
    simp only [beq_self_eq_true, ↓reduceIte, spliceFileWrite_nil, List.length_nil, Nat.add_zero,
      TraceEvent.ofBytes, List.map_nil, fileLoopBaseOs_init hsfd hentries hfile]
  · have hw_ne : writeBytes ≠ [] := fun h => hzero (BitVec.eq_of_toNat_eq (by simp [← hlen, h]))
    obtain ⟨hcr, hrd⟩ := hmem hw_ne
    have hmin : min count.toNat MAX_RW_COUNT = count.toNat := by rw [← hlen]; exact Nat.min_eq_left hmax
    have hsafe_f : decide (desc.offset + count.toNat > FS_SAFE_MAX_FILESIZE) = false := by
      rw [← hlen]; exact decide_eq_false (Nat.not_lt.mpr (hsafe hw_ne))
    have hfb : os.fs.fileBytes desc.path = content := by
      simp [FsState.fileBytes, fsState_files_of_entries hentries hpath hfile]
    have hset_f : os.fs.setFile desc.path (some (.file (writeFileBytes content desc.offset writeBytes))) =
        { os.fs with entries := (updateFsEntries entries (normalizePath desc.path) (some (.file (spliceFileWrite content desc.offset writeBytes)))) } := by
      rw [spliceFileWrite_of_ne_nil content desc.offset hw_ne]
      cases hfs : os.fs; simp only [hfs] at hentries; subst hentries; rfl
    simp only [beq_false_of_ne hzero, Bool.false_eq_true, ↓reduceIte, hmin, hfsize,
      show os.fs.writePos desc = desc.offset by simp [FsState.writePos, happend],
      hlfs_f, hsafe_f, hcr, hfb, hrd, hset_f,
      show BitVec.ofNat 64 count.toNat = count by simp, hkind, fileLoopBaseOs]
    rw [← hlen]

private theorem linuxStep_file_splice {env : LinuxSyscallEnv} {h : SyscallHandler}
    {args : SyscallArgs} {fd retVal : BitVec 64} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content written : List (BitVec 8)}
    {fMem : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hEval : ∀ m os, UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      os.fs.fds fd = some desc → os.fs.entries = entries →
      LinuxMemRel env.cfg m os fMem →
      h env.abi args m os =
        SyscallResult.retVal m
          (fileLoopBaseOs os entries fd desc (spliceFileWrite content desc.offset written)
            (desc.offset + written.length) (TraceEvent.ofBytes (.fd fd) written))
          retVal) :
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset written
    LinuxSyscallStep env (SyscallHandlerRel.ofFn h) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       (LinuxMemFrag.fragFsEntries (.own 1) entries • fMem))
      onExit onOom
      (fun ret fPost =>
        ret = retVal ∧
        fPost =
          LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := desc.offset + written.length } •
          (LinuxMemFrag.fragFsEntries (.own 1) (updateFsEntries entries normPath (some (.file newContent))) •
           fMem)) := by
  let entries' := updateFsEntries entries (normalizePath desc.path)
    (some (.file (spliceFileWrite content desc.offset written)))
  let desc' := { desc with offset := desc.offset + written.length }
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsfd : os.fs.fds fd = some desc := (linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)).2.2
  have hentries : os.fs.entries = entries :=
    (linuxMemRel_fsEntries_eq (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))).2
  have hrel_m : LinuxMemRel env.cfg m os fMem :=
    linuxMemRel_mono_right (linuxMemRel_mono_right hrel)
  rw [hEval m os hva hsig hsfd hentries hrel_m]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragFdOwn fd (.own 1) desc' •
      (LinuxMemFrag.fragFsEntries (.own 1) entries' • fMem),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 := linuxMemRel_upd_fsEntries (entries' := entries')
    (frame := LinuxMemFrag.fragFdOwn fd (.own 1) desc • (fMem • frame)) (rel_perm (by ac_rfl) hfr)
  have h2 := linuxMemRel_upd_fd (os := os.setFs { os.fs with entries := entries' }) (desc' := desc')
    (frame := LinuxMemFrag.fragFsEntries (.own 1) entries' • (fMem • frame)) (rel_perm (by ac_rfl) h1)
  have hsetFs (a b : FsState) : (os.setFs a).setFs b = os.setFs b := by cases os; rfl
  rw [show (os.setFs { os.fs with entries := entries' }).fs = { os.fs with entries := entries' } from rfl,
    hsetFs] at h2
  have h3 := linuxMemRel_upd_nonStdio_trace (evs := TraceEvent.ofBytes (.fd fd) written)
    (traceStreamBytes_ofBytes_ne_core (fun h => OutputStream.noConfusion h) written)
    (traceStreamBytes_ofBytes_ne_core (fun h => OutputStream.noConfusion h) written)
    (stdioChannelTrace_ofBytes_fd fd written) h2
  exact rel_perm (by ac_rfl) h3

/-- `write` (`AsmCore.execWrite`) on an open writable non-append `.localFile` descriptor. -/
theorem linuxStep_write_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqBuf : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content writeBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlen : writeBytes.length = args.a2.toNat)
    (hsafe : desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE := by omega)
    (hmax : writeBytes.length ≤ MAX_RW_COUNT := by omega)
    (hzero : writeBytes = [] → args.a1.toNat ≤ env.cfg.vaLimit := by omega) :
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset writeBytes
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWrite) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       (LinuxMemFrag.fragFsEntries (.own 1) entries •
        LinuxMemFrag.fragPtsTo args.a1 dqBuf writeBytes))
      onExit onOom
      (fun ret fPost =>
        ret = args.a2 ∧
        fPost =
          LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := desc.offset + writeBytes.length } •
          (LinuxMemFrag.fragFsEntries (.own 1) (updateFsEntries entries normPath (some (.file newContent))) •
           LinuxMemFrag.fragPtsTo args.a1 dqBuf writeBytes)) := by
  refine linuxStep_file_splice fun m os hva hsig hsfd hentries hrel_m => ?_
  have hcr := linuxMemRel_ptsTo_canRead hrel_m
  have hrd := linuxMemRel_ptsTo_readBytes hrel_m
  have hslt := slt_zero32_false_of_zeroExtend64 hfd (by have : FsState.maxOpenFds = 1024 := rfl; omega)
  have hlfs : desc.offset + writeBytes.length ≤ MAX_LFS_FILESIZE := Nat.le_trans hsafe (by decide)
  have hva_buf : args.a1.toNat + writeBytes.length ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]
    by_cases hw : writeBytes = []
    · simpa [hw] using hzero hw
    · have hpos : 0 < writeBytes.length :=
        Nat.pos_of_ne_zero fun h => hw (List.eq_nil_of_length_eq_zero h)
      have hnw : writeBytes.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt args.a2.isLt
      exact va_bound_of_canReadCore env.cfg.vaLimit_le hva hpos hnw hcr
  have hfsize : os.rlimits.rlimFsize = none := by rw [hsig.2.2]
  exact eval_execWrite_file_sr hslt hfd hfd_3 rfl rfl hsfd hentries hkind hwritable happend hpath
    hfile hlen hlfs (fun _ => hsafe) hmax hva_buf hfsize fun _ => ⟨hlen ▸ hcr, hlen ▸ hrd⟩

/-! ## 5. `writev` (`AsmCore.execWritev`) on `stdout`, `stderr`, & `.localFile` -/

private theorem seg_length_le_concatIovecBytes {segs : List (BitVec 64 × List (BitVec 8))}
    {p : BitVec 64 × List (BitVec 8)} (hp : p ∈ segs) :
    p.2.length ≤ (concatIovecBytes segs).length := by
  induction segs with
  | nil => nomatch hp
  | cons q rest ih =>
    rcases q with ⟨_, _⟩
    rcases List.mem_cons.mp hp with rfl | hm <;>
      (try have := ih hm) <;> simp only [concatIovecBytes_cons, List.length_append] <;> omega

private theorem sum_rawIovec_lengths {segs : List (BitVec 64 × List (BitVec 8))}
    (hle : ∀ p ∈ segs, p.2.length ≤ MAX_RW_COUNT) :
    ((segs.map fun p => (p.1, BitVec.ofNat 64 p.2.length)).map fun q => q.2.toNat).sum =
      (concatIovecBytes segs).length := by
  induction segs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨base, bs⟩
    have hp : bs.length ≤ MAX_RW_COUNT := hle (base, bs) List.mem_cons_self
    have hto : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      have : MAX_RW_COUNT = 0x7ffff000 := rfl; simp only [BitVec.toNat_ofNat]; omega
    simp only [List.map_cons, List.sum_cons, concatIovecBytes_cons, List.length_append, hto,
      ih fun q hq => hle q (List.mem_cons_of_mem _ hq)]

private theorem mem_read64_eq_of_leBytes64 {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr w : BitVec 64} {dq : Iris.DFrac}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo addr dq (leBytes64 w))) :
    m.read64 addr = w := by
  have hb := linuxMemRel_ptsTo_bytes hrel
  have hr (i : Nat) (hi : i < 8) :
      m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 w)[i]'(by rw [AtomSep.Pure.leBytes64_length]; exact hi) :=
    (hb i (by rw [AtomSep.Pure.leBytes64_length]; exact hi)).2.1
  unfold Mem.read64
  rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
    hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]
  unfold leBytes64
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  rw [← BitVec.getLsbD_eq_getElem]
  repeat (first | (congr 1; omega) | split)

theorem readIovecs_of_linuxMemRel {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {vec : BitVec 64} {dq : Iris.DFrac} {segs : List (BitVec 64 × List (BitVec 8))}
    (hmax : segs.length ≤ UIO_MAXIOV) (hlen_le : ∀ p ∈ segs, p.2.length ≤ MAX_RW_COUNT)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo vec dq (encodeIovecs segs))) :
    readIovecs m os vec segs.length = .ok (segs.map fun p => (p.1, BitVec.ofNat 64 p.2.length)) := by
  induction segs generalizing vec with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨base, bs⟩
    let lenBv := BitVec.ofNat 64 bs.length
    have h16_len : (leBytes64 base ++ leBytes64 lenBv).length = 16 := by
      simp [AtomSep.Pure.leBytes64_length]
    have h8_len : (leBytes64 base).length = 8 := AtomSep.Pure.leBytes64_length base
    have hsp16 : LinuxMemFrag.fragPtsTo vec dq (encodeIovecs ((base, bs) :: rest)) =
        LinuxMemFrag.fragPtsTo vec dq (leBytes64 base ++ leBytes64 lenBv) •
        LinuxMemFrag.fragPtsTo (vec + 16#64) dq (encodeIovecs rest) := by
      rw [encodeIovecs_cons]
      have : UIO_MAXIOV = 1024 := rfl
      have h := linuxFragPtsTo_append (addr := vec) (dq := dq)
        (bs1 := leBytes64 base ++ leBytes64 lenBv) (bs2 := encodeIovecs rest)
        (by simp only [h16_len, length_encodeIovecs]; simp only [List.length_cons] at hmax; omega)
      rw [h16_len] at h; exact h
    have hsp8 : LinuxMemFrag.fragPtsTo vec dq (leBytes64 base ++ leBytes64 lenBv) =
        LinuxMemFrag.fragPtsTo vec dq (leBytes64 base) •
        LinuxMemFrag.fragPtsTo (vec + 8#64) dq (leBytes64 lenBv) := by
      have h := linuxFragPtsTo_append (addr := vec) (dq := dq)
        (bs1 := leBytes64 base) (bs2 := leBytes64 lenBv) (by simp [AtomSep.Pure.leBytes64_length])
      rw [h8_len] at h; exact h
    rw [hsp16] at hrel
    have hrel16 := linuxMemRel_mono_left hrel
    have hcr16 := linuxMemRel_ptsTo_canRead hrel16
    rw [h16_len] at hcr16
    have hallR16 : m.allPerm (·.r) vec 16 = true := ((Bool.and_eq_true _ _).mp hcr16).1
    have hih := ih (vec := vec + 16#64) (by simp only [List.length_cons] at hmax; omega)
      (fun q hq => hlen_le q (List.mem_cons_of_mem _ hq)) (linuxMemRel_mono_right hrel)
    rw [hsp8] at hrel16
    have hrd_b := mem_read64_eq_of_leBytes64 (linuxMemRel_mono_left hrel16)
    have hrd_l := mem_read64_eq_of_leBytes64 (linuxMemRel_mono_right hrel16)
    have hslt : lenBv.slt 0#64 = false := slt_zero64_false_of_lt (by
      have hp : bs.length ≤ MAX_RW_COUNT := hlen_le (base, bs) List.mem_cons_self
      have : MAX_RW_COUNT = 0x7ffff000 := rfl; simp only [lenBv, BitVec.toNat_ofNat]; omega)
    simp [readIovecs, hallR16, hcr16, hrd_b, hrd_l, hslt, hih, Except.map, lenBv]

private theorem execWritev_of_mkOs {env : LinuxSyscallEnv} {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {dqIov : Iris.DFrac}
    {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : LinuxMemFrag}
    (hrel : LinuxMemRel env.cfg m os (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs))
    (hiovcnt : (args.a2.truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → args.a1.toNat + 16 * segs.length ≤ env.cfg.vaLimit)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : LinuxIovecReadable env.cfg.vaLimit fBufs segs)
    (hpos_ok : (match os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
      | some d => d.kind == .localFile && decide (d.offset + (concatIovecBytes segs).length > MAX_LFS_FILESIZE)
      | none => false) = false)
    (hfsize : os.rlimits.rlimFsize = none)
    (mkOs : List (BitVec 8) → LinuxOsState) (h0 : mkOs [] = os)
    (hprobe : (AsmCore.execWrite env.abi { args with a1 := 0#64, a2 := 0#64 } m os).status = .Running ∧
      (AsmCore.execWrite env.abi { args with a1 := 0#64, a2 := 0#64 } m os).ret = 0#64)
    (hstep : ∀ d base bs, (base, bs) ∈ segs →
      d.length + bs.length ≤ (concatIovecBytes segs).length →
      m.canRead base bs.length = true → m.readBytes base bs.length = bs →
      (BitVec.ofNat 64 bs.length).toNat = bs.length →
      AsmCore.execWrite env.abi { args with a1 := base, a2 := BitVec.ofNat 64 bs.length } m (mkOs d) =
        AsmCore.SyscallResult.retVal m (mkOs (d ++ bs)) (BitVec.ofNat 64 bs.length)) :
    AsmCore.execWritev env.abi args m os =
      SyscallResult.retVal m (mkOs (concatIovecBytes segs))
        (BitVec.ofNat 64 (concatIovecBytes segs).length) := by
  unfold AsmCore.execWritev AsmCore.execRwvCommon; dsimp only
  rw [hprobe.1]; dsimp only; rw [hprobe.2, hiovcnt]
  simp only [show (0#64 : BitVec 64).slt 0#64 = false from rfl, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Nat.not_lt.mpr hmax_iov]
  by_cases hsegs : segs = []
  · subst hsegs; simp only [List.length_nil, ↓reduceIte]; rw [concatIovecBytes_nil, h0]; rfl
  · have hne0 : segs.length ≠ 0 := fun h => hsegs (List.eq_nil_of_length_eq_zero h)
    have hlen_le : ∀ p ∈ segs, p.2.length ≤ MAX_RW_COUNT :=
      fun p hp => Nat.le_trans (seg_length_le_concatIovecBytes hp) htotal
    have hriov := readIovecs_of_linuxMemRel hmax_iov hlen_le (linuxMemRel_mono_left hrel)
    have hvec_va' : ¬ (args.a1.toNat + 16 * segs.length > env.abi.userVaLimit.toNat) := by
      rw [env.vaLimit_eq]; exact Nat.not_lt.mpr (hvec_va hsegs)
    simp only [hne0, ↓reduceIte, hvec_va', hriov, sum_rawIovec_lengths hlen_le]
    have hany : (segs.map fun p => (p.1, BitVec.ofNat 64 p.2.length)).any
        (fun p => decide (p.1.toNat + p.2.toNat > env.abi.userVaLimit.toNat)) = false :=
      List.any_eq_false.mpr fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have hto : (BitVec.ofNat 64 p.2.length).toNat = p.2.length := by
          have := hlen_le p hp; have : MAX_RW_COUNT = 0x7ffff000 := rfl
          simp only [BitVec.toNat_ofNat]; omega
        dsimp only; rw [hto, env.vaLimit_eq]; exact mt of_decide_eq_true (Nat.not_lt.mpr (hbufs p hp).1)
    simp only [Nat.not_lt.mpr htotal, ↓reduceIte, hany, Bool.false_eq_true]
    by_cases hz : (concatIovecBytes segs).length = 0
    · simp only [hz, ↓reduceIte]; rw [List.eq_nil_of_length_eq_zero hz, h0]
    · simp only [hz, ↓reduceIte]
      have hloop : ∀ (rem : List (BitVec 64 × List (BitVec 8))) (done : List (BitVec 8)),
          (∀ q ∈ rem, q ∈ segs) →
          done.length + (concatIovecBytes rem).length ≤ (concatIovecBytes segs).length →
          execIovLoop AsmCore.execWrite env.abi args m (mkOs done) done.length
            (rem.map fun p => (p.1, BitVec.ofNat 64 p.2.length)) =
            SyscallResult.retVal m (mkOs (done ++ concatIovecBytes rem))
              (BitVec.ofNat 64 (done ++ concatIovecBytes rem).length) := by
        intro rem
        induction rem with
        | nil => intros; simp [execIovLoop]
        | cons p rest ih =>
          rcases p with ⟨base, bs⟩
          intro done hsub hbound
          have hm : (base, bs) ∈ segs := hsub _ List.mem_cons_self
          have hp_le : bs.length ≤ MAX_RW_COUNT := hlen_le (base, bs) hm
          have : MAX_RW_COUNT = 0x7ffff000 := rfl
          have hto : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
            simp only [BitVec.toNat_ofNat]; omega
          have hslt : (BitVec.ofNat 64 bs.length).slt 0#64 = false :=
            slt_zero64_false_of_lt (by rw [hto]; omega)
          obtain ⟨_, dq, fRest, hf⟩ := hbufs (base, bs) hm; dsimp only at hf
          have hrel_seg : LinuxMemRel env.cfg m os (LinuxMemFrag.fragPtsTo base dq bs) := by
            have hbuf_rel := linuxMemRel_mono_right hrel
            rw [hf] at hbuf_rel
            exact linuxMemRel_mono_left hbuf_rel
          have hcr := linuxMemRel_ptsTo_canRead hrel_seg
          have hrd := linuxMemRel_ptsTo_readBytes hrel_seg
          have hbs_le : done.length + bs.length ≤ (concatIovecBytes segs).length := by
            simp only [concatIovecBytes_cons, List.length_append] at hbound; omega
          have hst_eq := hstep done base bs hm hbs_le hcr hrd hto
          simp only [List.map_cons, execIovLoop]
          rw [hst_eq]; dsimp only [SyscallResult.retVal]
          simp only [hslt, Bool.false_eq_true, ↓reduceIte, hto, Nat.lt_irrefl]
          rw [show done.length + bs.length = (done ++ bs).length by simp,
            ih (done ++ bs) (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
              (by simp only [concatIovecBytes_cons, List.length_append] at hbound ⊢; omega)]
          simp [List.append_assoc]; rfl
      have hl0 := hloop segs [] (fun _ h => h) (by simp)
      rw [h0] at hl0
      simp only [List.length_nil, List.nil_append] at hl0
      cases hfds : os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
      | none => simp only [hfsize, Bool.false_eq_true, Bool.not_false, ↓reduceIte, hl0]
      | some d =>
        rw [hfds] at hpos_ok; dsimp only at hpos_ok
        simp only [Bool.or_false, hpos_ok, hfsize, Bool.false_eq_true,
          Bool.not_false, ↓reduceIte, hl0]

private theorem execWrite_stdio_step_sr {abi : SyscallAbi} {args : SyscallArgs} {mem : Memory}
    {os : LinuxOsState} {st : OutputStream} {base count : BitVec 64} {bs : List (BitVec 8)}
    {desc : FdEntry}
    (hfd : (args.a0.truncate 32 = 1#32 ∧ st = .stdout) ∨ (args.a0.truncate 32 = 2#32 ∧ st = .stderr))
    (hsfd : os.fs.fds ((args.a0.truncate 32).zeroExtend 64) = some desc)
    (hkind : desc.kind = .stdio)
    (hwr : desc.accMode.canWrite = true)
    (hopen : os.fs.isStdioClosed ((args.a0.truncate 32).zeroExtend 64) = false)
    (hx1 : args.a1 = base) (hx2 : args.a2 = count) (hlen : count.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT) (hva_buf : base.toNat + bs.length ≤ abi.userVaLimit.toNat)
    (hcr : mem.canRead base bs.length = true) (hrd : mem.readBytes base bs.length = bs) :
    AsmCore.execWrite abi args mem os =
      AsmCore.SyscallResult.retVal mem (os.appendTrace (TraceEvent.ofBytes st bs)) count := by
  unfold AsmCore.execWrite; dsimp only; rw [hx1, hx2]
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  by_cases h0 : count = 0#64
  · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa [h0] using hlen.symm)
    subst h0; subst hbs
    have hva_f : decide (base.toNat + (0#64).toNat > abi.userVaLimit.toNat) = false := by
      have hva' : base.toNat ≤ abi.userVaLimit.toNat := by simpa using hva_buf
      exact decide_eq_false (by simp; omega)
    rcases hfd with ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ <;>
      (rw [hx0] at hsfd hopen ⊢; simp only [hsfd, hkind, hst, hwr, hopen,
        show (1#32 : BitVec 32).slt 0#32 = false from rfl,
        show (2#32 : BitVec 32).slt 0#32 = false from rfl,
        show ((1#32 : BitVec 32).zeroExtend 64 == 1#64) = true from rfl,
        show ((2#32 : BitVec 32).zeroExtend 64 == 1#64) = false from rfl,
        show ((2#32 : BitVec 32).zeroExtend 64 == 2#64) = true from rfl,
        Bool.true_or, Bool.false_or, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, hva_f,
        LinuxOsState.appendTrace, TraceEvent.ofBytes, List.map_nil, List.append_nil])
  · have hva_f : decide (base.toNat + count.toNat > abi.userVaLimit.toNat) = false := by
      rw [hlen]; exact decide_eq_false (Nat.not_lt.mpr hva_buf)
    have hmin : min count.toNat MAX_RW_COUNT = bs.length := by rw [hlen]; exact Nat.min_eq_left hmax
    have hcnt : BitVec.ofNat 64 bs.length = count := by
      rw [← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rcases hfd with ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ <;>
      (rw [hx0] at hsfd hopen ⊢; simp only [hsfd, hkind, hst, hwr, hopen,
        show (1#32 : BitVec 32).slt 0#32 = false from rfl,
        show (2#32 : BitVec 32).slt 0#32 = false from rfl,
        show ((1#32 : BitVec 32).zeroExtend 64 == 1#64) = true from rfl,
        show ((2#32 : BitVec 32).zeroExtend 64 == 1#64) = false from rfl,
        show ((2#32 : BitVec 32).zeroExtend 64 == 2#64) = true from rfl,
        Bool.true_or, Bool.false_or, Bool.and_self, Bool.not_true, ↓reduceIte, hva_f,
        Bool.false_eq_true, beq_false_of_ne h0, hmin, hcr, hrd, hcnt]; rfl)

private theorem linuxStep_writev_stdio_aux {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd32 : BitVec 32} {fd64 : BitVec 64} {st : OutputStream}
    {fStream : List (BitVec 8) → LinuxMemFrag} {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {streamBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))}
    {fBufs : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : args.a0.truncate 32 = fd32)
    (hfd_st : (fd32 = 1#32 ∧ fd64 = 1#64 ∧ st = .stdout) ∨ (fd32 = 2#32 ∧ fd64 = 2#64 ∧ st = .stderr))
    (hOpen : ∀ {m : Memory} {os : LinuxOsState},
      LinuxMemRel env.cfg m os (fStream streamBytes) →
      os.fs.isStdioClosed fd64 = false ∧
      ∃ d, os.fs.fds fd64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (hUpd : ∀ {m : Memory} {os : LinuxOsState} {frame : LinuxMemFrag} {bs : List (BitVec 8)},
      LinuxMemRel env.cfg m os (fStream streamBytes • frame) →
      LinuxMemRel env.cfg m (os.appendTrace (TraceEvent.ofBytes st bs))
        (fStream (streamBytes ++ bs) • frame))
    (hiovcnt : (args.a2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → args.a1.toNat + 16 * segs.length ≤ env.cfg.vaLimit)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : LinuxIovecReadable env.cfg.vaLimit fBufs segs)
    (hdesc : desc.kind ≠ .localFile ∨
      desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE) :
    let written := concatIovecBytes segs
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWritev) args
      (LinuxMemFrag.fragFdOwn fd64 dqFd desc •
       (fStream streamBytes •
        (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs)))
      onExit onOom
      (fun ret fPost =>
        ret = BitVec.ofNat 64 written.length ∧
        fPost =
          LinuxMemFrag.fragFdOwn fd64 dqFd desc •
          (fStream (streamBytes ++ written) •
           (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs))) := by
  dsimp only
  let written := concatIovecBytes segs
  let iovFrag := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs)
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hsfd : os.fs.fds fd64 = some desc := (linuxMemRel_fd_eq (linuxMemRel_mono_left hrel)).2.2
  have ha0_st : (args.a0.truncate 32 = 1#32 ∧ st = .stdout) ∨
      (args.a0.truncate 32 = 2#32 ∧ st = .stderr) :=
    hfd_st.imp (fun ⟨h1, _, h3⟩ => ⟨hfd.trans h1, h3⟩) (fun ⟨h1, _, h3⟩ => ⟨hfd.trans h1, h3⟩)
  have ha0_ze : (args.a0.truncate 32).zeroExtend 64 = fd64 := by
    rcases hfd_st with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp [hfd]
  obtain ⟨hopen0, d0, hsfd0, hkd0, hwr0⟩ := hOpen (linuxMemRel_mono_left (linuxMemRel_mono_right hrel))
  have hdeq : d0 = desc := by rw [hsfd] at hsfd0; injection hsfd0 with h; exact h.symm
  subst hdeq
  have hopen : os.fs.isStdioClosed ((args.a0.truncate 32).zeroExtend 64) = false := by
    rw [ha0_ze]; exact hopen0
  have hsfd_ze : os.fs.fds ((args.a0.truncate 32).zeroExtend 64) = some d0 := by
    rw [ha0_ze]; exact hsfd
  have hprobe : (AsmCore.execWrite env.abi { args with a1 := 0#64, a2 := 0#64 } m os).status = .Running ∧
      (AsmCore.execWrite env.abi { args with a1 := 0#64, a2 := 0#64 } m os).ret = 0#64 := by
    rw [execWrite_stdio_step_sr (abi := env.abi) (args := { args with a1 := 0#64, a2 := 0#64 })
      (base := 0#64) (count := 0#64) (bs := []) ha0_st hsfd_ze hkd0 hwr0 hopen rfl rfl rfl (by decide)
      (by simp) rfl rfl]
    exact ⟨rfl, rfl⟩
  have hpos_ok : (match os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
      | some d => d.kind == .localFile && decide (d.offset + written.length > MAX_LFS_FILESIZE)
      | none => false) = false := by
    rw [ha0_ze, hsfd]; dsimp only [written]
    rcases hdesc with hnk | hlfs
    · cases hk : d0.kind <;> first | exact absurd hk hnk | rfl
    · rw [decide_eq_false (Nat.not_lt.mpr hlfs), Bool.and_false]
  let mkOs := fun d => os.appendTrace (TraceEvent.ofBytes st d)
  have heval : AsmCore.execWritev env.abi args m os =
      SyscallResult.retVal m (mkOs written) (BitVec.ofNat 64 written.length) := by
    refine execWritev_of_mkOs
      (linuxMemRel_mono_right (linuxMemRel_mono_right hrel))
      hiovcnt hmax_iov hvec_va htotal hbufs hpos_ok (by rw [hsig.2.2]) mkOs
      (by simp only [mkOs, LinuxOsState.appendTrace, TraceEvent.ofBytes, List.map_nil, List.append_nil])
      hprobe fun d base bs hm _ hcr hrd hto => ?_
    rw [execWrite_stdio_step_sr (abi := env.abi)
      (args := { args with a1 := base, a2 := BitVec.ofNat 64 bs.length })
      (os := mkOs d) (bs := bs) ha0_st hsfd_ze hkd0 hwr0 hopen rfl rfl hto
      (Nat.le_trans (seg_length_le_concatIovecBytes hm) htotal)
      (by rw [env.vaLimit_eq]; exact (hbufs (base, bs) hm).1) hcr hrd]
    simp [mkOs, LinuxOsState.appendTrace, TraceEvent.ofBytes, List.map_append, List.append_assoc]
  rw [heval]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragFdOwn fd64 dqFd d0 • (fStream (streamBytes ++ written) • (iovFrag • fBufs)),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 := hUpd (bs := written)
    (frame := LinuxMemFrag.fragFdOwn fd64 dqFd d0 • (iovFrag • (fBufs • frame)))
    (rel_perm (by dsimp only [iovFrag]; ac_rfl) hfr)
  exact rel_perm (by ac_rfl) h1

/-- `writev` (`AsmCore.execWritev`) on `stdout` (`fd = 1`) over `segs` backed by
    `LinuxIovecReadable env.cfg.vaLimit fBufs segs`. -/
theorem linuxStep_writev_stdout {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {outBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))}
    {fBufs : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : args.a0.truncate 32 = 1#32)
    (hiovcnt : (args.a2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → args.a1.toNat + 16 * segs.length ≤ env.cfg.vaLimit)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : LinuxIovecReadable env.cfg.vaLimit fBufs segs)
    (hdesc : desc.kind ≠ .localFile ∨
      desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWritev) args
      (LinuxMemFrag.fragFdOwn 1#64 dqFd desc •
       (LinuxMemFrag.fragStdout outBytes •
        (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs)))
      onExit onOom
      (fun ret fPost =>
        ret = BitVec.ofNat 64 written.length ∧
        fPost =
          LinuxMemFrag.fragFdOwn 1#64 dqFd desc •
          (LinuxMemFrag.fragStdout (outBytes ++ written) •
           (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs))) :=
  linuxStep_writev_stdio_aux hfd (.inl ⟨rfl, rfl, rfl⟩)
    (fun h => ⟨linuxMemRel_stdout_open h, linuxMemRel_stdout_fd1 h⟩)
    linuxMemRel_upd_stdout_append hiovcnt hmax_iov hvec_va htotal hbufs hdesc

/-- `writev` (`AsmCore.execWritev`) on `stderr` (`fd = 2`) over `segs` backed by
    `LinuxIovecReadable env.cfg.vaLimit fBufs segs`. -/
theorem linuxStep_writev_stderr {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {errBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))}
    {fBufs : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : args.a0.truncate 32 = 2#32)
    (hiovcnt : (args.a2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → args.a1.toNat + 16 * segs.length ≤ env.cfg.vaLimit)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : LinuxIovecReadable env.cfg.vaLimit fBufs segs)
    (hdesc : desc.kind ≠ .localFile ∨
      desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWritev) args
      (LinuxMemFrag.fragFdOwn 2#64 dqFd desc •
       (LinuxMemFrag.fragStderr errBytes •
        (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs)))
      onExit onOom
      (fun ret fPost =>
        ret = BitVec.ofNat 64 written.length ∧
        fPost =
          LinuxMemFrag.fragFdOwn 2#64 dqFd desc •
          (LinuxMemFrag.fragStderr (errBytes ++ written) •
           (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs))) :=
  linuxStep_writev_stdio_aux hfd (.inr ⟨rfl, rfl, rfl⟩)
    (fun h => ⟨linuxMemRel_stderr_open h, linuxMemRel_stderr_fd2 h⟩)
    linuxMemRel_upd_stderr_append hiovcnt hmax_iov hvec_va htotal hbufs hdesc

/-- `writev` (`AsmCore.execWritev`) on open `stdout` (`fd = 1`) in interactive channel mode:
    appends `(concatIovecBytes segs).map .stdoutByte` to `fragChannelTrace evs`. -/
theorem linuxStep_writev_stdout_channel {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : args.a0.truncate 32 = 1#32)
    (hopen : (closed &&& 2#3) = 0#3)
    (hiovcnt : (args.a2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → args.a1.toNat + 16 * segs.length ≤ env.cfg.vaLimit)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : LinuxIovecReadable env.cfg.vaLimit fBufs segs)
    (hdesc : desc.kind ≠ .localFile ∨
      desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWritev) args
      (LinuxMemFrag.fragFdOwn 1#64 dqFd desc •
       ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
         LinuxMemFrag.fragChannelTrace evs) •
        (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs)))
      onExit onOom
      (fun ret fPost =>
        ret = BitVec.ofNat 64 written.length ∧
        fPost =
          LinuxMemFrag.fragFdOwn 1#64 dqFd desc •
          ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            LinuxMemFrag.fragChannelTrace (evs ++ written.map .stdoutByte)) •
           (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs))) := by
  have hbit1 : ∀ c : BitVec 3, (c &&& 2#3) = 0#3 →
      (decide ((1#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (1#64 : BitVec 64).toNat) &&& 1) == 1)) = false := by
    decide
  have h := linuxStep_writev_stdio_aux (env := env) (args := args)
    (fStream := fun bs =>
      LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
      LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stdoutByte))
    (streamBytes := []) (dqFd := dqFd) (dqIov := dqIov) (desc := desc)
    (segs := segs) (fBufs := fBufs) (onExit := onExit) (onOom := onOom)
    hfd (.inl ⟨rfl, rfl, rfl⟩)
    (fun {m os} hrel => by
      have hsi := linuxMemRel_mono_left hrel
      have hcl := (linuxMemRel_stdinInteractive_full hsi).2.2.2.1
      have ho1 : os.fs.isStdioClosed 1#64 = false := by
        simp only [FsState.isStdioClosed, hcl]; exact hbit1 closed hopen
      exact ⟨ho1, (linuxMemRel_stdinInteractive_stdio12 hsi).1 ho1⟩)
    (fun {m os frame bs} hrel => by
      simp only [List.map_nil, List.append_nil, List.nil_append] at hrel ⊢
      have h1 : LinuxMemRel env.cfg m os
          (LinuxMemFrag.fragChannelTrace evs •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes • frame)) := by
        rw [Iris.ORA.comm (x := LinuxMemFrag.fragStdinInteractive _ _ _ _ _ _ _ _), ← Iris.ORA.assoc] at hrel
        exact hrel
      have h2 := linuxMemRel_upd_channel_stdout (bs := bs) h1
      rw [Iris.ORA.assoc, Iris.ORA.comm (x := LinuxMemFrag.fragChannelTrace _)] at h2
      exact h2)
    hiovcnt hmax_iov hvec_va htotal hbufs hdesc
  simpa only [List.map_nil, List.append_nil, List.nil_append] using h

/-- `writev` (`AsmCore.execWritev`) on open `stderr` (`fd = 2`) in interactive channel mode:
    appends `(concatIovecBytes segs).map .stderrByte` to `fragChannelTrace evs`. -/
theorem linuxStep_writev_stderr_channel {env : LinuxSyscallEnv} {args : SyscallArgs}
    {dqFd dqIov : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : args.a0.truncate 32 = 2#32)
    (hopen : (closed &&& 4#3) = 0#3)
    (hiovcnt : (args.a2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → args.a1.toNat + 16 * segs.length ≤ env.cfg.vaLimit)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : LinuxIovecReadable env.cfg.vaLimit fBufs segs)
    (hdesc : desc.kind ≠ .localFile ∨
      desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWritev) args
      (LinuxMemFrag.fragFdOwn 2#64 dqFd desc •
       ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
         LinuxMemFrag.fragChannelTrace evs) •
        (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs)))
      onExit onOom
      (fun ret fPost =>
        ret = BitVec.ofNat 64 written.length ∧
        fPost =
          LinuxMemFrag.fragFdOwn 2#64 dqFd desc •
          ((LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
            LinuxMemFrag.fragChannelTrace (evs ++ written.map .stderrByte)) •
           (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs))) := by
  have hbit2 : ∀ c : BitVec 3, (c &&& 4#3) = 0#3 →
      (decide ((2#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (2#64 : BitVec 64).toNat) &&& 1) == 1)) = false := by
    decide
  have h := linuxStep_writev_stdio_aux (env := env) (args := args)
    (fStream := fun bs =>
      LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes •
      LinuxMemFrag.fragChannelTrace (evs ++ bs.map .stderrByte))
    (streamBytes := []) (dqFd := dqFd) (dqIov := dqIov) (desc := desc)
    (segs := segs) (fBufs := fBufs) (onExit := onExit) (onOom := onOom)
    hfd (.inr ⟨rfl, rfl, rfl⟩)
    (fun {m os} hrel => by
      have hsi := linuxMemRel_mono_left hrel
      have hcl := (linuxMemRel_stdinInteractive_full hsi).2.2.2.1
      have ho2 : os.fs.isStdioClosed 2#64 = false := by
        simp only [FsState.isStdioClosed, hcl]; exact hbit2 closed hopen
      exact ⟨ho2, (linuxMemRel_stdinInteractive_stdio12 hsi).2.2.1 ho2⟩)
    (fun {m os frame bs} hrel => by
      simp only [List.map_nil, List.append_nil, List.nil_append] at hrel ⊢
      have h1 : LinuxMemRel env.cfg m os
          (LinuxMemFrag.fragChannelTrace evs •
            (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes • frame)) := by
        rw [Iris.ORA.comm (x := LinuxMemFrag.fragStdinInteractive _ _ _ _ _ _ _ _), ← Iris.ORA.assoc] at hrel
        exact hrel
      have h2 := linuxMemRel_upd_channel_stderr (bs := bs) h1
      rw [Iris.ORA.assoc, Iris.ORA.comm (x := LinuxMemFrag.fragChannelTrace _)] at h2
      exact h2)
    hiovcnt hmax_iov hvec_va htotal hbufs hdesc
  simpa only [List.map_nil, List.append_nil, List.nil_append] using h

/-- `writev` (`AsmCore.execWritev`) on an open writable non-append `.localFile` descriptor. -/
theorem linuxStep_writev_file {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fd : BitVec 64} {dqIov : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    {segs : List (BitVec 64 × List (BitVec 8))} {fBufs : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hiovcnt : (args.a2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → args.a1.toNat + 16 * segs.length ≤ env.cfg.vaLimit)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hsafe : desc.offset + (concatIovecBytes segs).length ≤ FS_SAFE_MAX_FILESIZE)
    (hbufs : LinuxIovecReadable env.cfg.vaLimit fBufs segs) :
    let written := concatIovecBytes segs
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset written
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execWritev) args
      (LinuxMemFrag.fragFdOwn fd (.own 1) desc •
       (LinuxMemFrag.fragFsEntries (.own 1) entries •
        (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs)))
      onExit onOom
      (fun ret fPost =>
        ret = BitVec.ofNat 64 written.length ∧
        fPost =
          LinuxMemFrag.fragFdOwn fd (.own 1) { desc with offset := desc.offset + written.length } •
          (LinuxMemFrag.fragFsEntries (.own 1) (updateFsEntries entries normPath (some (.file newContent))) •
           (LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs) • fBufs))) := by
  dsimp only
  let written := concatIovecBytes segs
  let iovFrag := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecs segs)
  refine linuxStep_file_splice (fMem := iovFrag • fBufs) fun m os _ hsig hsfd hentries hrel_m => ?_
  have hslt := slt_zero32_false_of_zeroExtend64 hfd (by have : FsState.maxOpenFds = 1024 := rfl; omega)
  have hlfs : desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE :=
    Nat.le_trans hsafe (by decide)
  have hfsize : os.rlimits.rlimFsize = none := by rw [hsig.2.2]
  have hpr := eval_execWrite_file_sr (abi := env.abi)
    (args := { args with a1 := 0#64, a2 := 0#64 }) (mem := m) (os := os)
    (buf := 0#64) (count := 0#64) (writeBytes := []) hslt hfd hfd_3 rfl rfl hsfd hentries
    hkind hwritable happend hpath hfile rfl (by simp; omega) (fun h => absurd rfl h)
    (by decide) (by simp) hfsize (fun h => absurd rfl h)
  have hpos_ok : (match os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
      | some d => d.kind == .localFile && decide (d.offset + written.length > MAX_LFS_FILESIZE)
      | none => false) = false := by
    rw [hfd, hsfd]; dsimp only [written]; rw [decide_eq_false (Nat.not_lt.mpr hlfs), Bool.and_false]
  let mkOs := fun d => fileLoopBaseOs os entries fd desc
    (spliceFileWrite content desc.offset d) (desc.offset + d.length) (TraceEvent.ofBytes (.fd fd) d)
  refine execWritev_of_mkOs hrel_m hiovcnt hmax_iov hvec_va htotal hbufs hpos_ok hfsize mkOs
    (by dsimp only [mkOs]; simp only [spliceFileWrite_nil, List.length_nil, Nat.add_zero,
          TraceEvent.ofBytes, List.map_nil]; exact fileLoopBaseOs_init hsfd hentries hfile)
    ⟨by rw [hpr]; rfl, by rw [hpr]; rfl⟩ fun d base bs hm hbs_le hcr hrd hto => ?_
  let lenBv := BitVec.ofNat 64 bs.length
  rw [eval_execWrite_file_sr (abi := env.abi)
    (args := { args with a1 := base, a2 := lenBv }) (mem := m) (os := mkOs d) (fd := fd)
    (buf := base) (count := lenBv)
    (desc := { desc with offset := desc.offset + d.length })
    (entries := updateFsEntries entries (normalizePath desc.path)
      (some (.file (spliceFileWrite content desc.offset d))))
    (content := spliceFileWrite content desc.offset d) (writeBytes := bs)
    hslt hfd hfd_3 rfl rfl
    (by simp [mkOs, fileLoopBaseOs, LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd])
    (by simp [mkOs, fileLoopBaseOs, LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd])
    hkind hwritable happend hpath (updateFsEntries_self _ _ _) hto.symm
    (by dsimp only at *; omega) (fun _ => by dsimp only at *; omega)
    (Nat.le_trans (seg_length_le_concatIovecBytes hm) htotal)
    (by rw [env.vaLimit_eq]; exact (hbufs (base, bs) hm).1)
    (by simpa [mkOs, fileLoopBaseOs, LinuxOsState.appendTrace, LinuxOsState.setFs] using hfsize)
    (fun _ => ⟨hto ▸ hcr, hto ▸ hrd⟩)]
  congr 1
  dsimp only [mkOs, fileLoopBaseOs, LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd]
  simp only [updateFsEntries_idem, spliceFileWrite_append, List.length_append, Nat.add_assoc,
    TraceEvent.ofBytes, List.map_append, List.append_assoc]
  congr 2; funext k; by_cases hk : k = fd <;> simp [hk]

end AtomSep
