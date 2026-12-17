/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.SyscallArch
public import ProofLib.Core.SyscallFsDefs
public import ProofLib.Core.ModelSyscalls
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelFileSyscallsCore
import ProofLib.Core.ModelReadvCore

/-!
# Raw AArch64 Directory Read & General Read-Only `openat` Syscall Soundness (`ProofLib.Core.ModelDirOpenSyscalls`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported privately by `ProofLib.Logic.Core`).
- **Purpose**: Proves `RawStepAt4` soundness for `SYS_read` (`63`) and 2-segment `SYS_readv` (`65`) on
  readable `.localDir` descriptors (returning `-EINVAL` on `MAX_LFS_FILESIZE` overflow or `-EISDIR`
  otherwise) and general `AT_FDCWD` read-only `SYS_openat` (`56`) across regular files, directories,
  and all lookup errors (`openatRdonlyLookup`), including `"."`, in-tree `".."`, and
  `pathBytes.length ≥ PATH_MAX`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## 1. `SYS_read` and 2-Segment `SYS_readv` on `.localDir` -/

private theorem execRead_dir_eq {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    (m : Memory) {os : LinuxOsState} {fd : BitVec 64} {desc : FdEntry}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (_hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hsfd : os.fs.fds fd = some desc)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hva : args.a1.toNat + args.a2.toNat ≤ env.abi.userVaLimit.toNat) :
    AsmCore.execRead env.abi args m os =
      AsmCore.SyscallResult.retVal m os
        (if desc.offset + args.a2.toNat > MAX_LFS_FILESIZE then -EINVAL else -EISDIR) := by
  have hnotneg : (args.a0.truncate 32).slt 0#32 = false := by
    have hlt31 : (args.a0.truncate 32).toNat < 2 ^ 31 := by
      have hze : ((args.a0.truncate 32).zeroExtend 64).toNat = (args.a0.truncate 32).toNat := by
        simpa [BitVec.toNat_setWidth] using
          (Nat.mod_eq_of_lt (Nat.lt_trans (args.a0.truncate 32).isLt (by decide : 2 ^ 32 < 2 ^ 64)))
      rw [← hze, hfd]
      simp only [FsState.maxOpenFds] at hfd_lt
      omega
    simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_false_iff_not]
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
    omega
  have hnotva : ¬ (args.a1.toNat + args.a2.toNat > env.abi.userVaLimit.toNat) := by omega
  dsimp only [AsmCore.execRead, AsmCore.execReadCommon]
  rw [show (false && args.a3.slt 0#64) = false from rfl]
  by_cases hlfs : desc.offset + args.a2.toNat > MAX_LFS_FILESIZE
  · simp only [Bool.false_eq_true, ↓reduceIte, hnotneg, hfd, hsfd, hkind, hread,
      show (FdKind.localDir == FdKind.localDir) = true from rfl, Bool.not_false, Bool.not_true,
      Bool.true_and, hnotva, hlfs, decide_true]
  · simp only [Bool.false_eq_true, ↓reduceIte, hnotneg, hfd, hsfd, hkind, hread,
      show (FdKind.localDir == FdKind.localDir) = true from rfl, Bool.not_false, Bool.not_true,
      Bool.true_and, hnotva, hlfs, decide_false]

/-- Generic `LinuxSyscallStep` for `SYS_read` on a readable `.localDir` descriptor. -/
theorem linuxStep_read_dir {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hva : args.a1.toNat + args.a2.toNat ≤ env.cfg.vaLimit) :
    let retVal := if desc.offset + args.a2.toNat > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execRead) args
      (LinuxMemFrag.fragFdOwn fd dq desc) onExit onOom
      (fun ret fPost => ret = retVal ∧ fPost = LinuxMemFrag.fragFdOwn fd dq desc) := by
  intro retVal
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hsfd : os.fs.fds fd = some desc := (linuxMemRel_fd_eq hrel).2.2
  have hva' : args.a1.toNat + args.a2.toNat ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; exact hva
  rw [execRead_dir_eq (env := env) m hfd hfd_3 hfd_lt hsfd hkind hread hva']
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
    LinuxMemFrag.fragFdOwn fd dq desc, fun _ hf => hf, rfl, rfl⟩

/-- AArch64 `RawStepAt4` for `SYS_read` on a readable `.localDir` descriptor. -/
theorem step_sys_read_dir_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hva : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT) :
    let retVal := if desc.offset + rb.x2.toNat > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) (ownFrag (fragFdOwn fd dq desc)))
      (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := retVal })) (ownFrag (fragFdOwn fd dq desc))) := by
  intro retVal
  have hdisp := syscall_standard_det_dispatch (nr := SYS_READ) (h := AsmCore.execRead)
    (hnd := Arm64.execRead) rfl (fun _ => rfl)
  refine rawStepAt4_of_linuxSyscallStep_eq halign (by rw [ofLinux_fragFdOwn, ownFrag_op]) hnr hdisp
    (linuxStep_read_dir (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb) hfd hfd_3 hfd_lt hkind hread hva) ?_
  rintro ret fPost ⟨rfl, rfl⟩; rw [ofLinux_fragFdOwn, ownFrag_op]; rfl

/-- Generic `LinuxSyscallStep` for 2-segment `SYS_readv` on a readable `.localDir` descriptor. -/
theorem linuxStep_readv2_dir {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fd : BitVec 64} {dqIov dqFd : Iris.DFrac} {desc : FdEntry} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hfd : (args.a0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hoff : desc.offset ≤ MAX_LFS_FILESIZE)
    (hvlen : (args.a2.truncate 32).toNat = 2)
    (hvec_va : args.a1.toNat + 32 ≤ env.cfg.vaLimit)
    (htot_pos : 0 < l0 + l1) (htot_max : l0 + l1 ≤ MAX_RW_COUNT)
    (hva0 : b0.toNat + l0 ≤ env.cfg.vaLimit) (hva1 : b1.toNat + l1 ≤ env.cfg.vaLimit) :
    let fPre := LinuxMemFrag.fragPtsTo args.a1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) •
      LinuxMemFrag.fragFdOwn fd dqFd desc
    let retVal := if desc.offset + (l0 + l1) > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execReadv) args fPre onExit onOom
      (fun ret fPost => ret = retVal ∧ fPost = fPre) := by
  intro fPre retVal
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hsfd : os.fs.fds fd = some desc := (linuxMemRel_fd_eq (linuxMemRel_mono_right hrel)).2.2
  have hl0_le : l0 ≤ MAX_RW_COUNT := by omega
  have hl1_le : l1 ≤ MAX_RW_COUNT := by omega
  have hiov : AsmCore.readIovecs m os args.a1 2 = .ok [(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)] := by
    simpa using readIovecs_lens_of_linuxMemRel (segs := [(b0, l0), (b1, l1)]) (by simp [UIO_MAXIOV])
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)
      (linuxMemRel_mono_left hrel)
  have hprobe : AsmCore.execRead env.abi { args with a1 := 0#64, a2 := 0#64 } m os =
      AsmCore.SyscallResult.retVal m os (-EISDIR) := by
    have h := execRead_dir_eq (env := env) (args := { args with a1 := 0#64, a2 := 0#64 })
      m hfd hfd_3 hfd_lt hsfd hkind hread (by simp)
    simpa [Nat.not_lt.mpr hoff] using h
  have hl0_nat : (BitVec.ofNat 64 l0).toNat = l0 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp only [MAX_RW_COUNT] at hl0_le; omega)
  have hl1_nat : (BitVec.ofNat 64 l1).toNat = l1 := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp only [MAX_RW_COUNT] at hl1_le; omega)
  have heq : AsmCore.execReadv env.abi args m os = AsmCore.SyscallResult.retVal m os retVal := by
    dsimp only [AsmCore.execReadv, AsmCore.execRwvCommon]; rw [hprobe, hvlen]
    have hnotvec : ¬ (args.a1.toNat + 16 * 2 > env.abi.userVaLimit.toNat) := by rw [env.vaLimit_eq]; omega
    have hnotany : ([(b0, BitVec.ofNat 64 l0), (b1, BitVec.ofNat 64 l1)].any
        fun p => decide (p.1.toNat + p.2.toNat > env.abi.userVaLimit.toNat)) = false := by
      rw [env.vaLimit_eq]
      simp only [List.any_cons, List.any_nil, hl0_nat, hl1_nat, Bool.or_false, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Nat.not_lt]; exact ⟨hva0, hva1⟩
    simp only [AsmCore.SyscallResult.retVal, show ((-EISDIR).slt 0#64 && !(true && (-EISDIR == -EISDIR))) = false by decide,
      show ¬ (2 > UIO_MAXIOV) by decide, show ¬ (2 = 0) by decide, hnotvec, hiov,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hl0_nat, hl1_nat, Nat.add_zero,
      show ¬ (l0 + l1 > MAX_RW_COUNT) by omega, hnotany, show ¬ (l0 + l1 = 0) by omega,
      hfd, hsfd, hkind, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      show (FdKind.localDir == FdKind.localFile) = false from rfl,
      show (FdKind.localDir == FdKind.localDir) = true from rfl, Bool.true_and, Bool.false_or]
    by_cases hov : desc.offset + (l0 + l1) > MAX_LFS_FILESIZE
    · simp only [retVal, hov, decide_true, ↓reduceIte]
    · have hl0_ok : ¬ (desc.offset + l0 > MAX_LFS_FILESIZE) := by omega
      have hseg0 : AsmCore.execRead env.abi { args with a1 := b0, a2 := BitVec.ofNat 64 l0 } m os =
          AsmCore.SyscallResult.retVal m os (-EISDIR) := by
        have h := execRead_dir_eq (env := env) (args := { args with a1 := b0, a2 := BitVec.ofNat 64 l0 })
          m hfd hfd_3 hfd_lt hsfd hkind hread (by rw [env.vaLimit_eq]; simp [hl0_nat]; exact hva0)
        simpa [hl0_nat, hl0_ok] using h
      simp only [retVal, hov, decide_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [AsmCore.execIovLoop]; rw [hseg0]
      simp only [AsmCore.SyscallResult.retVal, show (-EISDIR).slt 0#64 = true by decide, ↓reduceIte]
  rw [heq]; exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig, fPre, fun _ hf => hf, rfl, rfl⟩

/-- AArch64 `RawStepAt4` for 2-segment `SYS_readv` on a readable `.localDir` descriptor. -/
theorem step_sys_readv2_dir_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dqIov dqFd : Iris.DFrac} {desc : FdEntry} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hoff : desc.offset ≤ MAX_LFS_FILESIZE)
    (hvlen : (rb.x2.truncate 32).toNat = 2) (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htot_pos : 0 < l0 + l1) (htot_max : l0 + l1 ≤ MAX_RW_COUNT)
    (hva0 : b0.toNat + l0 ≤ USER_VA_LIMIT) (hva1 : b1.toNat + l1 ≤ USER_VA_LIMIT) :
    let retVal := if desc.offset + (l0 + l1) > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb))
        (Iris.BI.BIBase.sep (ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])))
          (ownFrag (fragFdOwn fd dqFd desc))))
      (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := retVal }))
        (Iris.BI.BIBase.sep (ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])))
          (ownFrag (fragFdOwn fd dqFd desc)))) := by
  intro retVal
  have hdisp := syscall_standard_det_dispatch (nr := SYS_READV) (h := AsmCore.execReadv)
    (hnd := Arm64.execReadv) rfl (fun _ => rfl)
  have hstep := linuxStep_readv2_dir (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (dqIov := dqIov) (dqFd := dqFd) (onExit := fun _ => False) (onOom := fun _ _ => False)
    hfd hfd_3 hfd_lt hkind hread hoff hvlen hvec_va htot_pos htot_max hva0 hva1
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by rw [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragFdOwn, ownFrag_op, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨rfl, rfl⟩; rw [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragFdOwn, ownFrag_op, ownFrag_op]; rfl

/-! ## 2. General Read-Only `SYS_openat` (`AT_FDCWD`, `openatRdonlyLookup`) -/

private theorem splitSlash_go_ne {c : Char} (hc : c ≠ '/') (cur rest : List Char) :
    AsmCore.splitSlash.go cur (c :: rest) = AsmCore.splitSlash.go (c :: cur) rest := by
  conv => lhs; unfold AsmCore.splitSlash.go
  split <;> (rename_i heq; cases heq)
  · exact (hc rfl).elim
  · rfl

private theorem splitSlash_go_no_slash (cur cs : List Char) (hcur : '/' ∉ cur) :
    ∀ s ∈ AsmCore.splitSlash.go cur cs, '/' ∉ s.toList := by
  induction cs generalizing cur with
  | nil =>
    intro s hs; simp only [AsmCore.splitSlash.go, List.mem_singleton] at hs; subst hs
    simpa [String.toList_ofList] using hcur
  | cons c rest ih =>
    by_cases hc : c = '/'
    · subst hc; intro s hs; simp only [AsmCore.splitSlash.go, List.mem_cons] at hs
      rcases hs with rfl | hmem
      · simpa [String.toList_ofList] using hcur
      · exact ih [] (by simp) s hmem
    · intro s hs; rw [splitSlash_go_ne hc] at hs
      exact ih (c :: cur) (by simp [Ne.symm hc, hcur]) s hs

private theorem splitSlash_go_append_no_slash (cur cs : List Char) (hcs : '/' ∉ cs) :
    AsmCore.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)] := by
  induction cs generalizing cur with
  | nil => simp [AsmCore.splitSlash.go]
  | cons c rest ih =>
    rw [splitSlash_go_ne (fun h => hcs (by simp [h])),
      ih (c :: cur) (fun h => hcs (by simp [h]))]; simp

private theorem splitSlash_go_append_slash (cur cs rest : List Char) (hcs : '/' ∉ cs) :
    AsmCore.splitSlash.go cur (cs ++ '/' :: rest) =
      String.ofList (cur.reverse ++ cs) :: AsmCore.splitSlash.go [] rest := by
  induction cs generalizing cur with
  | nil => simp [AsmCore.splitSlash.go]
  | cons c tail ih =>
    simp only [List.cons_append]
    rw [splitSlash_go_ne (fun h => hcs (by simp [h])),
      ih (c :: cur) (fun h => hcs (by simp [h]))]; simp

private theorem splitSlash_joinSlashChars (segs : FsPath) (hne : segs ≠ [])
    (hno : ∀ s ∈ segs, '/' ∉ s.toList) :
    AsmCore.splitSlash (String.ofList (joinSlashChars (segs.map String.toList))) = segs := by
  induction segs with
  | nil => contradiction
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [AsmCore.splitSlash, List.map_cons, List.map_nil, joinSlashChars, String.toList_ofList]
      rw [splitSlash_go_append_no_slash [] s.toList (hno s (by simp))]; simp
    | cons s2 tail =>
      simp only [AsmCore.splitSlash, List.map_cons, joinSlashChars, String.toList_ofList]
      rw [splitSlash_go_append_slash [] s.toList _ (hno s (by simp))]
      have hrest := ih (by simp) (fun x hx => hno x (by simp [hx]))
      simp only [AsmCore.splitSlash, List.map_cons, String.toList_ofList] at hrest; simp [hrest]

private theorem resolvePathSegments?_props {rawPath : String} {segs : FsPath}
    (h : AsmCore.resolvePathSegments? rawPath = some segs) :
    ∀ s ∈ segs, !s.isEmpty ∧ s ≠ "." ∧ '/' ∉ s.toList := by
  have hraw := splitSlash_go_no_slash [] rawPath.toList (by simp)
  unfold AsmCore.resolvePathSegments? at h
  by_cases hdd : AsmCore.hasDotDot rawPath
  · simp only [hdd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    suffices ∀ (xs acc res : FsPath), (∀ s ∈ xs, !s.isEmpty ∧ '/' ∉ s.toList) →
        (∀ s ∈ acc, !s.isEmpty ∧ s ≠ "." ∧ '/' ∉ s.toList) →
        AsmCore.resolvePathSegments?.go acc xs = some res →
        ∀ s ∈ res, !s.isEmpty ∧ s ≠ "." ∧ '/' ∉ s.toList by
      exact this _ [] segs (fun s hs => by simp only [List.mem_filter] at hs; exact ⟨hs.2, hraw s hs.1⟩)
        (by simp) h
    intro xs; induction xs with
    | nil =>
      intro acc res _ hacc hgo
      simp only [AsmCore.resolvePathSegments?.go, Option.some.injEq] at hgo
      subst hgo; exact hacc
    | cons x rest ih =>
      intro acc res hxs hacc hgo
      simp only [AsmCore.resolvePathSegments?.go] at hgo
      have hx := hxs x (by simp)
      have hrest : ∀ s ∈ rest, !s.isEmpty ∧ '/' ∉ s.toList := fun s hs => hxs s (by simp [hs])
      by_cases h1 : x == "."
      · simp only [h1, ↓reduceIte] at hgo; exact ih acc res hrest hacc hgo
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hgo
        by_cases h2 : x == ".."
        · simp only [h2, ↓reduceIte] at hgo
          by_cases hemp : acc.isEmpty
          · simp only [hemp, ↓reduceIte] at hgo; cases hgo
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hgo
            have hdl : ∀ s ∈ acc.dropLast, s ∈ acc := by
              clear hacc hxs hrest hx h1 h2 hemp hgo; induction acc with
              | nil => intro _ h; cases h
              | cons a as iha =>
                cases as with | nil => intro _ h; cases h | cons b bs =>
                  intro s hs; simp only [List.dropLast, List.mem_cons] at hs ⊢
                  rcases hs with rfl | htail
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons.mp (iha s htail))
            exact ih acc.dropLast res hrest (fun s hs => hacc s (hdl s hs)) hgo
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hgo
          refine ih (acc ++ [x]) res hrest (fun s hs => ?_) hgo
          simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hmem | rfl
          · exact hacc s hmem
          · exact ⟨hx.1, fun he => h1 (by simp [he]), hx.2⟩
  · simp only [hdd, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h; unfold AsmCore.normalizePath
    intro s hs; simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hs
    exact ⟨hs.2.1, hs.2.2, hraw s hs.1⟩

private theorem resolvePathSegments?_of_resolveCwdPath {rawPath : String} {segs : FsPath}
    (h : AsmCore.resolveCwdPath AT_FDCWD_W32 rawPath = .ok segs) :
    AsmCore.resolvePathSegments? rawPath = some segs := by
  unfold AsmCore.resolveCwdPath at h
  by_cases hemp : rawPath.isEmpty
  · simp [hemp] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at h
    by_cases hsl : AsmCore.hasLeadingSlash rawPath
    · simp [hsl] at h
    · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : AsmCore.resolvePathSegments? rawPath with
      | none => simp [hr] at h
      | some s => simp only [hr, AsmCore.FsResolve.ok.injEq] at h; subst h; rfl

private theorem normalizePath_storedPath_eq {rawPath : String} {segs : FsPath}
    (h : AsmCore.resolvePathSegments? rawPath = some segs) :
    AsmCore.normalizePath (if AsmCore.hasDotDot rawPath then segs.toPathString else rawPath) = segs := by
  by_cases hdd : AsmCore.hasDotDot rawPath
  · simp only [hdd, ↓reduceIte]
    have hprops := resolvePathSegments?_props h
    cases segs with
    | nil => decide
    | cons s rest =>
      simp only [FsPath.toPathString, AsmCore.normalizePath]
      rw [splitSlash_joinSlashChars (s :: rest) (by simp) (fun x hx => (hprops x hx).2.2)]
      refine List.filter_eq_self.mpr fun x hx => ?_
      have ⟨hne, hnd, _⟩ := hprops x hx; simp [hne, hnd]
  · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
    unfold AsmCore.resolvePathSegments? at h
    simp only [hdd, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    exact h

private theorem readCString_ge_pathMax_of_linuxMemRel {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {ptr : BitVec 64} {dq : Iris.DFrac} {pathBytes : List (BitVec 8)}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragPtsTo ptr dq (pathBytes ++ [0#8])))
    (hnul : 0#8 ∉ pathBytes) (hplen : PATH_MAX ≤ pathBytes.length) :
    AsmCore.readCString m ptr = .errno ENAMETOOLONG := by
  have hbytes := linuxMemRel_ptsTo_bytes hrel
  have aux : ∀ (fuel off : Nat) (acc : List Char), off + fuel ≤ pathBytes.length →
      AsmCore.readCStringAux m (ptr + BitVec.ofNat 64 off) fuel acc = .errno ENAMETOOLONG := by
    intro fuel; induction fuel with
    | zero => intro _ _ _; rfl
    | succ fuel ih =>
      intro off acc hle
      have ⟨hlf, hread, hr⟩ := hbytes off (by simp; omega)
      have hcan : m.canRead (ptr + BitVec.ofNat 64 off) 1 = true := by
        simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_true, hr, Bool.true_and]
        unfold Mem.metaReadable; unfold Mem.isLazyFree at hlf
        cases hc : m.cells (ptr + BitVec.ofNat 64 off) with
        | none => rfl
        | some p =>
          rcases p with ⟨op, b⟩; cases op with | none => rfl | some pv =>
            simp only [hc] at hlf; simpa [VmMeta.readable] using hlf
      have hread' : m.read8 (ptr + BitVec.ofNat 64 off) ≠ 0#8 := by
        rw [hread, List.getElem_append_left (by omega)]
        exact fun h => hnul (by rw [← h]; exact List.getElem_mem _)
      simp only [AsmCore.readCStringAux, hr, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        beq_iff_eq, hread']
      rw [show ptr + BitVec.ofNat 64 off + 1#64 = ptr + BitVec.ofNat 64 (off + 1) by bv_omega]
      exact ih (off + 1) _ (by omega)
  simpa [AsmCore.readCString] using aux PATH_MAX 0 [] (by omega)

private theorem strictAncestorWalkErrno_entries_congr {fs1 fs2 : FsState}
    (hent : fs1.entries = fs2.entries) (rawPath : String) :
    AsmCore.strictAncestorWalkErrno? fs1 rawPath = AsmCore.strictAncestorWalkErrno? fs2 rawPath := by
  have hwalk : ∀ (cur : FsPath) (segs : List String),
      AsmCore.ancestorWalkErrno?.walk fs1 cur segs = AsmCore.ancestorWalkErrno?.walk fs2 cur segs := by
    intro cur segs; induction segs generalizing cur with
    | nil => rfl
    | cons seg rest ih =>
      simp only [AsmCore.ancestorWalkErrno?.walk]
      split; · rfl
      split; · exact ih cur
      split; · exact ih cur.dropLast
      have hg : fs1.getEntry (cur ++ [seg]) = fs2.getEntry (cur ++ [seg]) := by
        simp [FsState.getEntry, hent]
      rw [hg]; cases fs2.getEntry (cur ++ [seg]) with
      | none => rfl
      | some e => cases e with | dir => exact ih (cur ++ [seg]) | file _ => rfl
  exact hwalk [] _

private theorem linuxMemRel_alloc_fd_under_stdio {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {fdNat : Nat} {desc : FdEntry} {fStdio rest frame : LinuxMemFrag}
    (hrange : 3 ≤ fdNat ∧ fdNat < FsState.maxOpenFds)
    (hnone : os.fs.fds (BitVec.ofNat 64 fdNat) = none)
    (hrel : LinuxMemRel cfg m os ((fStdio • (LinuxMemFrag.fragFdCredit 1 • rest)) • frame)) :
    LinuxMemRel cfg m (os.setFs (os.fs.setFd (BitVec.ofNat 64 fdNat) (some desc)))
      ((fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fdNat) (.own 1) desc • rest)) • frame) := by
  have hperm : ∀ x : LinuxMemFrag, (fStdio • (x • rest)) • frame = x • (fStdio • (rest • frame)) := by
    intro x
    rw [← Iris.ORA.assoc (x := fStdio), ← Iris.ORA.assoc (x := x),
        Iris.ORA.assoc (x := fStdio) (y := x), Iris.ORA.comm (x := fStdio) (y := x),
        ← Iris.ORA.assoc (x := x)]
  rw [hperm] at hrel ⊢
  exact linuxMemRel_alloc_fd hrange hnone hrel

private theorem bi_pure_sep_intro {PROP : Type} [Iris.BI PROP] [Iris.BI.BIAffine PROP]
    {P Q : PROP} {φ : Prop} (hφ : φ) (hPQ : P ⊢ Q) :
    P ⊢ Iris.BI.BIBase.sep (Iris.BI.BIBase.pure φ) Q :=
  Iris.BI.sep_intro_emp_valid_left (Iris.BI.pure_intro hφ) hPQ

private theorem bv32_and_eq_zero_of_masked {f mask c : BitVec 32}
    (hf : f &&& ~~~mask = 0#32) (hdisj : mask &&& c = 0#32) : f &&& c = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) hf
  have h2 := congrArg (fun v => v.getLsbD i) hdisj
  simp [hi] at h1 h2 ⊢
  cases hc : c.getLsbD i <;> cases hm : mask.getLsbD i <;> simp_all

private theorem arm64_openat_rdonly_flags {f : BitVec 32}
    (hflags : f &&& ~~~OPEN_AUX_MASK = 0#32) :
    AsmCore.checkOpenFlags Arm64.arm64Abi f = none ∧
    f &&& 3#32 = 0#32 ∧ f &&& O_CREAT_W32 = 0#32 ∧
    f &&& O_TRUNC_W32 = 0#32 ∧ f &&& Arm64.arm64Abi.oDirectory.truncate 32 = 0#32 := by
  have hrd : f &&& 3#32 = 0#32 := bv32_and_eq_zero_of_masked hflags (by decide)
  have hnc : f &&& O_CREAT_W32 = 0#32 := bv32_and_eq_zero_of_masked hflags (by decide)
  have hnt : f &&& O_TRUNC_W32 = 0#32 := bv32_and_eq_zero_of_masked hflags (by decide)
  have hnd : f &&& Arm64.arm64Abi.oDirectory.truncate 32 = 0#32 :=
    bv32_and_eq_zero_of_masked hflags (by decide)
  have hkn : f &&& ~~~(AsmCore.openatKnownMask Arm64.arm64Abi) = 0#32 :=
    bv32_and_eq_zero_of_masked hflags (by decide)
  refine ⟨?_, hrd, hnc, hnt, hnd⟩
  simp only [AsmCore.checkOpenFlags, hkn, hrd, hnc, bne_self_eq_false, Bool.false_or,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, show (0#32 == 3#32) = false by decide]

private theorem openatRdonlyLookup_ok_unpack {entries : FsPath → Option FsEntry}
    {pathBytes : List (BitVec 8)} {res : Option (List (BitVec 8))} {fs : FsState}
    (hentries : fs.entries = entries)
    (hopen : openatRdonlyLookup entries pathBytes = .ok res) :
    let rawPath := cStringOfBytes pathBytes
    ∃ segs : FsPath,
      pathBytes.length < PATH_MAX ∧
      AsmCore.resolveCwdPath AT_FDCWD_W32 rawPath = .ok segs ∧
      AsmCore.resolvePathSegments? rawPath = some segs ∧
      AsmCore.strictAncestorWalkErrno? fs rawPath = none ∧
      ((AsmCore.splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX) = false ∧
      (match res with
        | some bs => fs.getEntry segs = some (.file bs) ∧ AsmCore.trailingDir rawPath = false
        | none => fs.getEntry segs = some .dir) := by
  unfold openatRdonlyLookup at hopen
  have hplen : pathBytes.length < PATH_MAX :=
    Nat.lt_of_not_le fun hge => by simp [hge] at hopen
  have hnotge : ¬ (pathBytes.length ≥ PATH_MAX) := Nat.not_le.mpr hplen
  simp only [hnotge, ↓reduceIte] at hopen
  cases hres : AsmCore.resolveCwdPath AT_FDCWD_W32 (cStringOfBytes pathBytes) with
  | trap msg => simp [hres] at hopen
  | errno err => simp [hres] at hopen
  | ok segs =>
    simp only [hres] at hopen
    have hanc0 : AsmCore.strictAncestorWalkErrno? ({ entries := entries } : FsState) (cStringOfBytes pathBytes) = none := by
      cases hw : AsmCore.strictAncestorWalkErrno? ({ entries := entries } : FsState) (cStringOfBytes pathBytes) with
      | none => rfl | some _ => simp [hw] at hopen
    have hanc : AsmCore.strictAncestorWalkErrno? fs (cStringOfBytes pathBytes) = none := by
      rw [strictAncestorWalkErrno_entries_congr (fs2 := { entries := entries }) hentries]; exact hanc0
    simp only [hanc0] at hopen
    have hlast : ((AsmCore.splitSlash (cStringOfBytes pathBytes)).filter (!·.isEmpty)).getLast?.any
        (·.length > NAME_MAX) = false := by
      cases hl : ((AsmCore.splitSlash (cStringOfBytes pathBytes)).filter (!·.isEmpty)).getLast?.any
          (·.length > NAME_MAX) with
      | false => rfl | true => simp only [hl, ↓reduceIte] at hopen; cases hopen
    simp only [hlast, Bool.false_eq_true, ↓reduceIte] at hopen
    refine ⟨segs, hplen, hres, resolvePathSegments?_of_resolveCwdPath hres, hanc, hlast, ?_⟩
    have hgetEq : ({ entries := entries } : FsState).getEntry segs = fs.getEntry segs := by
      simp [FsState.getEntry, hentries]
    rw [hgetEq] at hopen
    cases hg : fs.getEntry segs with
    | none => simp [hg] at hopen
    | some ent =>
      cases ent with
      | dir => simp only [hg, AsmCore.FsResolve.ok.injEq] at hopen; subst hopen; rfl
      | file bs' =>
        simp only [hg] at hopen
        cases htd : AsmCore.trailingDir (cStringOfBytes pathBytes) with
        | true => simp [htd] at hopen
        | false =>
          simp only [htd, Bool.false_eq_true, ↓reduceIte, AsmCore.FsResolve.ok.injEq] at hopen
          subst hopen; exact ⟨rfl, rfl⟩

private theorem linuxStep_openat_rdonly_gen_file_aux {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fStdio : LinuxMemFrag} {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnoClosed : ∀ m os, LinuxMemRel env.cfg m os fStdio → os.fs.hasClosedFreeStdioSlot = false)
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnodir : args.a2.truncate 32 &&& env.abi.oDirectory.truncate 32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok (some bs)) :
    let fRest := LinuxMemFrag.fragFsEntries dqFs entries •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (fStdio • (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧ (AsmCore.normalizePath desc.path).isEmpty = false ∧
        ({ entries := entries } : FsState).files desc.path = some (.file bs) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) := by
  intro fRest
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hnc := hnoClosed m os (linuxMemRel_mono_left hrel)
  have hrelR := linuxMemRel_mono_right hrel
  have ⟨fd, hfdRange, halloc, hfdNone⟩ :=
    linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrelR)
  have hrelFs := linuxMemRel_mono_left (linuxMemRel_mono_right hrelR)
  have hentries : os.fs.entries = entries := (linuxMemRel_fsEntries_eq hrelFs).2
  have ⟨segs, hplen, hresCwd, hresSegs, hanc, hlastA, hget, htd⟩ :=
    openatRdonlyLookup_ok_unpack hentries hopen
  have hrc := readCString_of_linuxMemRel (linuxMemRel_mono_right (linuxMemRel_mono_right hrelR)) hnul hplen
  have hsegs_ne : segs.isEmpty = false := by
    cases hs : segs.isEmpty
    · rfl
    · simp [FsState.getEntry, hs] at hget
  let storedPath := if AsmCore.hasDotDot (cStringOfBytes pathBytes)
    then segs.toPathString
    else cStringOfBytes pathBytes
  let desc : FdEntry :=
    { path := storedPath, accMode := .rdonly,
      append := (args.a2.truncate 32 &&& O_APPEND_W32) != 0#32,
      cloexec := (args.a2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
      offset := 0, kind := .localFile }
  have heq : AsmCore.execOpenat env.abi args m os =
      AsmCore.SyscallResult.retVal m (os.setFs (os.fs.setFd (BitVec.ofNat 64 fd) (some desc)))
        (BitVec.ofNat 64 fd) := by
    dsimp only [AsmCore.execOpenat]; rw [hflags_ok, hnc]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrc]
    dsimp only [AsmCore.openatPure]; rw [hflags_ok, hnc]
    simp only [hrdonly, hnocreat, hnotrunc, hnodir, beq_self_eq_true, bne_self_eq_false,
      ↓reduceIte, hdfd, hresCwd, Bool.false_eq_true, halloc, hanc,
      Bool.false_and, hlastA, hget, htd, Bool.or_self, AsmCore.applyOpenVerdict]
    have hsetEq : os.fs.setEntry segs (some (.file bs)) = os.fs := by
      have hent : os.fs.entries segs = some (.file bs) := by
        simpa [FsState.getEntry, hsegs_ne] using hget
      have hfun : (fun q => if q == segs then some (.file bs) else os.fs.entries q) = os.fs.entries := by
        funext q; by_cases hq : q = segs
        · subst hq; simp [hent]
        · simp [beq_eq_false_iff_ne.mpr hq]
      dsimp only [FsState.setEntry]
      rw [hfun]
    rw [hsetEq]
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
    fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest),
    fun frame hf => linuxMemRel_alloc_fd_under_stdio hfdRange hfdNone hf,
    fd, desc, hfdRange.1, hfdRange.2, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · dsimp only [desc, storedPath]; rw [normalizePath_storedPath_eq hresSegs]; exact hsegs_ne
  · dsimp only [FsState.files, desc, storedPath]; rw [normalizePath_storedPath_eq hresSegs]
    simpa [FsState.getEntry, hentries] using hget

private theorem linuxStep_openat_rdonly_gen_dir_aux {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fStdio : LinuxMemFrag} {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnoClosed : ∀ m os, LinuxMemRel env.cfg m os fStdio → os.fs.hasClosedFreeStdioSlot = false)
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok none) :
    let fRest := LinuxMemFrag.fragFsEntries dqFs entries •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (fStdio • (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        ({ entries := entries } : FsState).files desc.path = some .dir ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) := by
  intro fRest
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hnc := hnoClosed m os (linuxMemRel_mono_left hrel)
  have hrelR := linuxMemRel_mono_right hrel
  have ⟨fd, hfdRange, halloc, hfdNone⟩ :=
    linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrelR)
  have hrelFs := linuxMemRel_mono_left (linuxMemRel_mono_right hrelR)
  have hentries : os.fs.entries = entries := (linuxMemRel_fsEntries_eq hrelFs).2
  have ⟨segs, hplen, hresCwd, hresSegs, hanc, hlastA, hget⟩ :=
    openatRdonlyLookup_ok_unpack hentries hopen
  have hrc := readCString_of_linuxMemRel (linuxMemRel_mono_right (linuxMemRel_mono_right hrelR)) hnul hplen
  let storedPath := if AsmCore.hasDotDot (cStringOfBytes pathBytes)
    then segs.toPathString
    else cStringOfBytes pathBytes
  let desc : FdEntry :=
    { path := storedPath, accMode := .rdonly,
      append := (args.a2.truncate 32 &&& O_APPEND_W32) != 0#32,
      cloexec := (args.a2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
      offset := 0, kind := .localDir }
  have heq : AsmCore.execOpenat env.abi args m os =
      AsmCore.SyscallResult.retVal m (os.setFs (os.fs.setFd (BitVec.ofNat 64 fd) (some desc)))
        (BitVec.ofNat 64 fd) := by
    dsimp only [AsmCore.execOpenat]; rw [hflags_ok, hnc]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrc]
    dsimp only [AsmCore.openatPure]; rw [hflags_ok, hnc]
    simp only [hrdonly, hnocreat, hnotrunc, beq_self_eq_true, bne_self_eq_false,
      ↓reduceIte, hdfd, hresCwd, Bool.false_eq_true, halloc, hanc,
      Bool.false_and, hlastA, hget, AsmCore.applyOpenVerdict]
    rfl
  rw [heq]
  refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig,
    fStdio • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest),
    fun frame hf => linuxMemRel_alloc_fd_under_stdio hfdRange hfdNone hf,
    fd, desc, hfdRange.1, hfdRange.2, rfl, rfl, rfl, ?_, rfl, rfl⟩
  dsimp only [FsState.files, desc, storedPath]; rw [normalizePath_storedPath_eq hresSegs]
  simpa [FsState.getEntry, hentries] using hget

private theorem linuxStep_openat_rdonly_gen_err_aux {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {fStdio : LinuxMemFrag} {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes : List (BitVec 8)} {err : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hnoClosed : ∀ m os, LinuxMemRel env.cfg m os fStdio → os.fs.hasClosedFreeStdioSlot = false)
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .errno err) :
    let fPre := fStdio • (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsEntries dqFs entries •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])))
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args fPre onExit onOom
      (fun ret fPost => ret = -err ∧ fPost = fPre) := by
  intro fPre
  refine LinuxSyscallStep.ofDetRunning fun m os hvaM hsig hrel => ?_
  have hnc := hnoClosed m os (linuxMemRel_mono_left hrel)
  have hrelR := linuxMemRel_mono_right hrel
  have ⟨_, _, halloc, _⟩ := linuxMemRel_allocFd_of_fdCredit (linuxMemRel_mono_left hrelR)
  have hrelFs := linuxMemRel_mono_left (linuxMemRel_mono_right hrelR)
  have hentries : os.fs.entries = entries := (linuxMemRel_fsEntries_eq hrelFs).2
  have hrelPath := linuxMemRel_mono_right (linuxMemRel_mono_right hrelR)
  have heq : AsmCore.execOpenat env.abi args m os = AsmCore.SyscallResult.retVal m os (-err) := by
    unfold openatRdonlyLookup at hopen
    by_cases hge : pathBytes.length ≥ PATH_MAX
    · simp only [hge, ↓reduceIte, AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
      dsimp only [AsmCore.execOpenat]; rw [hflags_ok, hnc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [readCString_ge_pathMax_of_linuxMemRel hrelPath hnul hge, halloc]
    · simp only [hge, ↓reduceIte] at hopen
      dsimp only [AsmCore.execOpenat]; rw [hflags_ok, hnc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [readCString_of_linuxMemRel hrelPath hnul (by omega)]
      dsimp only [AsmCore.openatPure]; rw [hflags_ok, hnc]
      simp only [Bool.false_eq_true, ↓reduceIte, hdfd]
      cases hres : AsmCore.resolveCwdPath AT_FDCWD_W32 (cStringOfBytes pathBytes) with
      | trap msg => simp [hres] at hopen
      | errno e =>
        simp only [hres, AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
        simp only [halloc, AsmCore.applyOpenVerdict]
      | ok segs =>
        simp only [hres] at hopen ⊢
        cases hw : AsmCore.strictAncestorWalkErrno? ({ entries := entries } : FsState) (cStringOfBytes pathBytes) with
        | some k =>
          simp only [hw, AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
          have hanc : AsmCore.strictAncestorWalkErrno? os.fs (cStringOfBytes pathBytes) = some k := by
            rw [strictAncestorWalkErrno_entries_congr (fs2 := { entries := entries }) hentries]; exact hw
          simp only [halloc, hanc, AsmCore.applyOpenVerdict]
        | none =>
          simp only [hw] at hopen
          have hanc : AsmCore.strictAncestorWalkErrno? os.fs (cStringOfBytes pathBytes) = none := by
            rw [strictAncestorWalkErrno_entries_congr (fs2 := { entries := entries }) hentries]; exact hw
          by_cases hlast : ((AsmCore.splitSlash (cStringOfBytes pathBytes)).filter (!·.isEmpty)).getLast?.any
              (·.length > NAME_MAX)
          · simp only [hlast, ↓reduceIte, AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
            simp only [hnocreat, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true, halloc, hanc,
              Bool.false_and, hlast, AsmCore.applyOpenVerdict]
          · have hlastF : ((AsmCore.splitSlash (cStringOfBytes pathBytes)).filter (!·.isEmpty)).getLast?.any
                (·.length > NAME_MAX) = false := Bool.eq_false_iff.mpr hlast
            simp only [hlastF, Bool.false_eq_true, ↓reduceIte] at hopen
            have hgetEq : ({ entries := entries } : FsState).getEntry segs = os.fs.getEntry segs := by
              simp [FsState.getEntry, hentries]
            rw [hgetEq] at hopen
            cases hg : os.fs.getEntry segs with
            | none =>
              simp only [hg, AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
              simp only [hnocreat, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true, halloc, hanc,
                Bool.false_and, hlastF, Bool.not_false, AsmCore.applyOpenVerdict]
            | some ent =>
              cases ent with
              | dir => simp [hg] at hopen
              | file bs' =>
                simp only [hg] at hopen
                by_cases htd : AsmCore.trailingDir (cStringOfBytes pathBytes)
                · simp only [htd, ↓reduceIte, AsmCore.FsResolve.errno.injEq] at hopen; subst hopen
                  simp only [hnocreat, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true, halloc, hanc,
                    Bool.false_and, hlastF, htd, Bool.true_or, AsmCore.applyOpenVerdict]
                · simp [htd] at hopen
  rw [heq]; exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hvaM, hsig, fPre, fun _ hf => hf, rfl, rfl⟩

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, batch `stdin`) opening a regular file. -/
theorem linuxStep_openat_rdonly_gen_file {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes bs rem : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnodir : args.a2.truncate 32 &&& env.abi.oDirectory.truncate 32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok (some bs)) :
    let fRest := LinuxMemFrag.fragFsEntries dqFs entries •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧ (AsmCore.normalizePath desc.path).isEmpty = false ∧
        ({ entries := entries } : FsState).files desc.path = some (.file bs) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) :=
  linuxStep_openat_rdonly_gen_file_aux (fun _ _ h => linuxMemRel_stdin_noClosedStdio h)
    hdfd hflags_ok hrdonly hnocreat hnotrunc hnodir hnul hopen

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, batch `stdin`) opening a directory. -/
theorem linuxStep_openat_rdonly_gen_dir {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes rem : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok none) :
    let fRest := LinuxMemFrag.fragFsEntries dqFs entries •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        ({ entries := entries } : FsState).files desc.path = some .dir ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) :=
  linuxStep_openat_rdonly_gen_dir_aux (fun _ _ h => linuxMemRel_stdin_noClosedStdio h)
    hdfd hflags_ok hrdonly hnocreat hnotrunc hnul hopen

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `!O_CREAT`, batch `stdin`) across all lookup errors. -/
theorem linuxStep_openat_rdonly_gen_err {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes rem : List (BitVec 8)} {err : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .errno err) :
    let fPre := LinuxMemFrag.fragStdin rem • (LinuxMemFrag.fragFdCredit 1 •
      (LinuxMemFrag.fragFsEntries dqFs entries • LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])))
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args fPre onExit onOom
      (fun ret fPost => ret = -err ∧ fPost = fPre) :=
  linuxStep_openat_rdonly_gen_err_aux (fun _ _ h => linuxMemRel_stdin_noClosedStdio h)
    hdfd hflags_ok hnocreat hnul hopen

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, interactive `stdin` with `closed = 0#3`)
    opening a regular file. -/
theorem linuxStep_openat_rdonly_gen_file_interactive {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnodir : args.a2.truncate 32 &&& env.abi.oDirectory.truncate 32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok (some bs)) :
    let fRest := LinuxMemFrag.fragFsEntries dqFs entries •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
        (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧ (AsmCore.normalizePath desc.path).isEmpty = false ∧
        ({ entries := entries } : FsState).files desc.path = some (.file bs) ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
          (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) :=
  linuxStep_openat_rdonly_gen_file_aux (fun _ _ h => linuxMemRel_stdinInteractive_noClosedStdio h)
    hdfd hflags_ok hrdonly hnocreat hnotrunc hnodir hnul hopen

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, interactive `stdin` with `closed = 0#3`)
    opening a directory. -/
theorem linuxStep_openat_rdonly_gen_dir_interactive {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hrdonly : args.a2.truncate 32 &&& 3#32 = 0#32)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnotrunc : args.a2.truncate 32 &&& O_TRUNC_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok none) :
    let fRest := LinuxMemFrag.fragFsEntries dqFs entries •
      LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args
      (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
        (LinuxMemFrag.fragFdCredit 1 • fRest)) onExit onOom
      (fun ret fPost => ∃ (fd : Nat) (desc : FdEntry),
        3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
        desc.accMode.canRead = true ∧
        ({ entries := entries } : FsState).files desc.path = some .dir ∧
        ret = BitVec.ofNat 64 fd ∧
        fPost = LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
          (LinuxMemFrag.fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc • fRest)) :=
  linuxStep_openat_rdonly_gen_dir_aux (fun _ _ h => linuxMemRel_stdinInteractive_noClosedStdio h)
    hdfd hflags_ok hrdonly hnocreat hnotrunc hnul hopen

/-- Generic `LinuxSyscallStep` for `SYS_openat` (`AT_FDCWD`, `!O_CREAT`, interactive `stdin` with `closed = 0#3`)
    across all lookup errors. -/
theorem linuxStep_openat_rdonly_gen_err_interactive {env : LinuxSyscallEnv} {args : AsmCore.SyscallArgs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {pathBytes : List (BitVec 8)} {err : BitVec 64}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hdfd : args.a0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : AsmCore.checkOpenFlags env.abi (args.a2.truncate 32) = none)
    (hnocreat : args.a2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .errno err) :
    let fPre := LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes •
      (LinuxMemFrag.fragFdCredit 1 • (LinuxMemFrag.fragFsEntries dqFs entries •
        LinuxMemFrag.fragPtsTo args.a1 dqPath (pathBytes ++ [0#8])))
    LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpenat) args fPre onExit onOom
      (fun ret fPost => ret = -err ∧ fPost = fPre) :=
  linuxStep_openat_rdonly_gen_err_aux (fun _ _ h => linuxMemRel_stdinInteractive_noClosedStdio h)
    hdfd hflags_ok hnocreat hnul hopen

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, batch `stdin`) opening a regular file. -/
theorem step_sys_openat_rdonly_gen_file_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry} {pathBytes bs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup entries pathBytes = .ok (some bs)) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
        (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
          (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.exists fun fd : Nat => Iris.BI.BIBase.exists fun desc : FdEntry =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure
          (3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧ (AsmCore.normalizePath desc.path).isEmpty = false ∧
           ({ entries := entries } : FsState).files desc.path = some (.file bs)))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }))
          (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
            (Iris.BI.BIBase.sep (ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc))
              (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))) := by
  have ⟨hfok, hrd, hnc, hnt, hnd⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_file (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (dqFs := dqFs) (dqPath := dqPath) (rem := rem) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hrd hnc hnt hnd hnul hopen
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨fd, desc, h3, hlt, hk, hoff, hcr, hne, hfiles, rfl, rfl⟩
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro fd)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro desc)
  refine bi_pure_sep_intro ⟨h3, hlt, hk, hoff, hcr, hne, hfiles⟩ ?_
  simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, batch `stdin`) opening a directory. -/
theorem step_sys_openat_rdonly_gen_dir_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry} {pathBytes rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup entries pathBytes = .ok none) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
        (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
          (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.exists fun fd : Nat => Iris.BI.BIBase.exists fun desc : FdEntry =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure
          (3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧ ({ entries := entries } : FsState).files desc.path = some .dir))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }))
          (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
            (Iris.BI.BIBase.sep (ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc))
              (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))) := by
  have ⟨hfok, hrd, hnc, hnt, _⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_dir (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (dqFs := dqFs) (dqPath := dqPath) (rem := rem) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hrd hnc hnt hnul hopen
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨fd, desc, h3, hlt, hk, hoff, hcr, hfiles, rfl, rfl⟩
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro fd)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro desc)
  refine bi_pure_sep_intro ⟨h3, hlt, hk, hoff, hcr, hfiles⟩ ?_
  simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `!O_CREAT`, batch `stdin`) across all lookup errors. -/
theorem step_sys_openat_rdonly_gen_err_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry} {pathBytes rem : List (BitVec 8)} {err : BitVec 64}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup entries pathBytes = .errno err) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
        (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
          (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := -err }))
        (Iris.BI.BIBase.sep (ownFrag (fragStdin rem))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8]))))))) := by
  have ⟨hfok, _, hnc, _, _⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_err (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (dqFs := dqFs) (dqPath := dqPath) (rem := rem) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hnc hnul hopen
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨rfl, rfl⟩
  simp only [ofLinux_op, ofLinux_fragStdin, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, interactive `stdin` with `closed = 0#3`)
    opening a regular file. -/
theorem step_sys_openat_rdonly_gen_file_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry} {pathBytes bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup entries pathBytes = .ok (some bs)) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb))
        (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.exists fun fd : Nat => Iris.BI.BIBase.exists fun desc : FdEntry =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure
          (3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧ (AsmCore.normalizePath desc.path).isEmpty = false ∧
           ({ entries := entries } : FsState).files desc.path = some (.file bs)))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }))
          (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
            (Iris.BI.BIBase.sep (ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc))
              (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))) := by
  have ⟨hfok, hrd, hnc, hnt, hnd⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_file_interactive (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (allBytes := allBytes)
    (dqFs := dqFs) (dqPath := dqPath) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hrd hnc hnt hnd hnul hopen
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨fd, desc, h3, hlt, hk, hoff, hcr, hne, hfiles, rfl, rfl⟩
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro fd)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro desc)
  refine bi_pure_sep_intro ⟨h3, hlt, hk, hoff, hcr, hne, hfiles⟩ ?_
  simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `O_RDONLY`, interactive `stdin` with `closed = 0#3`)
    opening a directory. -/
theorem step_sys_openat_rdonly_gen_dir_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry} {pathBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup entries pathBytes = .ok none) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb))
        (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.exists fun fd : Nat => Iris.BI.BIBase.exists fun desc : FdEntry =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure
          (3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧ ({ entries := entries } : FsState).files desc.path = some .dir))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 fd }))
          (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
            (Iris.BI.BIBase.sep (ownFrag (fragFdOwn (BitVec.ofNat 64 fd) (.own 1) desc))
              (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))) := by
  have ⟨hfok, hrd, hnc, hnt, _⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_dir_interactive (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (allBytes := allBytes)
    (dqFs := dqFs) (dqPath := dqPath) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hrd hnc hnt hnul hopen
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨fd, desc, h3, hlt, hk, hoff, hcr, hfiles, rfl, rfl⟩
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro fd)
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro desc)
  refine bi_pure_sep_intro ⟨h3, hlt, hk, hoff, hcr, hfiles⟩ ?_
  simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl

/-- AArch64 `RawStepAt4` for general `SYS_openat` (`AT_FDCWD`, `!O_CREAT`, interactive `stdin` with `closed = 0#3`)
    across all lookup errors. -/
theorem step_sys_openat_rdonly_gen_err_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {allBytes : Option (List (BitVec 8))}
    {dqFs dqPath : Iris.DFrac} {entries : FsPath → Option FsEntry} {pathBytes : List (BitVec 8)} {err : BitVec 64}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT) (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes) (hopen : openatRdonlyLookup entries pathBytes = .errno err) :
    RawStepAt4 0xd4000001#32 pc
      (Iris.BI.BIBase.sep (ownFrag (fragRegs rb))
        (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8])))))))
      (Iris.BI.BIBase.sep (ownFrag (fragRegs { rb with x0 := -err }))
        (Iris.BI.BIBase.sep (ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes))
          (Iris.BI.BIBase.sep (ownFrag (fragFdCredit 1))
            (Iris.BI.BIBase.sep (ownFrag (fragFsEntries dqFs entries)) (ownFrag (fragPtsTo rb.x1 dqPath (pathBytes ++ [0#8]))))))) := by
  have ⟨hfok, _, hnc, _, _⟩ := arm64_openat_rdonly_flags hflags
  have hdisp := syscall_standard_det_dispatch (nr := SYS_OPENAT) (h := AsmCore.execOpenat) (hnd := Arm64.execOpenat) rfl (fun _ => rfl)
  have hstep := linuxStep_openat_rdonly_gen_err_interactive (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
    (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (allBytes := allBytes)
    (dqFs := dqFs) (dqPath := dqPath) (onExit := fun _ => False) (onOom := fun _ _ => False) hdfd hfok hnc hnul hopen
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl) hnr hdisp hstep ?_
  rintro ret fPost ⟨rfl, rfl⟩
  simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragFdCredit, ofLinux_fragFsEntries, ofLinux_fragPtsTo, ownFrag_op]; rfl

end AtomSep
