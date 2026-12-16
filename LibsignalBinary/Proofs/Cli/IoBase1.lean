/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.Base
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# Auxiliary Leaf Proofs for `Cli.IoBase` (`LibsignalBinary.Proofs.Cli.IoBase1`)

Internal machine-code proof bodies for `musl_open_enoent_val_ok`, `musl_read_file_sym_ok`,
`musl_write_file_sym_ok`, and `ioFinishGrowAtom` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoBase1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  CodeAtomLoaded StackBelow Reaches
  regsOwn ptsTo ptsToU32 ptsToUninit tpidrOwn emp false_elim
  fdOwn fdCredit fsEntries stdinStream svc0InstrWord codeAt
  ValidRelFilePath cStringOfBytes updateFsEntries spliceFileWrite
  sepConj_elim_left sepConj_elim_right sepExists_intro
  codeAtomLoaded_word_noReloc atomAddr_add_off_add4 zeroExtend_truncate32_of_lt sbfm64_sxtw
)
open AtomSep.ObjLink (LinkPlacement CodeAtom relocSiteAt)
open VerifiedLibraries.MuslRust (
  readAtom writeAtom syscall_cpAtom syscall_cp_cAtom syscall_retAtom errno_locationAtom
  ErrnoOwn syscallErrThreshold syscallRetOkSpec syscall_ret_sym_fast_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open LibsignalBinary.Generated.Runtime (openAtom)
open LibsignalBinary.Proofs.Runtime.Defs (finishGrowU8FreshSpec finishGrowU8ReallocSpec
  stdioOpenTok openatCap openatCap_intro)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Generated.Cli (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom
)

abbrev ioFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom

/-! ## 1. Spec Mirrors -/

@[expose] def ErrnoValOwn1 (val : BitVec 32) : SepProp :=
  ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val

@[expose] def errnoLocationPtrSpec1 (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = tp - 0xa4#64⌝

@[expose] def muslOpenEnoentValSpec1 (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x0 = pathPtr ∧ rb.x1.truncate 32 = O_CLOEXEC_W32 ∧ 0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧ ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗ ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = -1#64⌝ ∗
    openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
    ErrnoValOwn1 2#32

@[expose] def muslReadFileSpec1 (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).slt 0#32 = false ∧ (rb.x0.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
      desc.accMode.canRead = true ∧ (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧
      (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    fdOwn fd .full desc ∗ fsEntries dqFs entries ∗ ptsToUninit rb.x1 rb.x2.toNat
  post := fun rb rb' =>
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
    fsEntries dqFs entries ∗ ptsTo rb.x1 .full chunk ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)

@[expose] def muslWriteFileSpec1 (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content writeBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).slt 0#32 = false ∧ (rb.x0.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
      desc.accMode.canWrite = true ∧ desc.append = false ∧
      (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      writeBytes.length = rb.x2.toNat ∧ desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
      writeBytes.length ≤ MAX_RW_COUNT ∧ (writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    fdOwn fd .full desc ∗ fsEntries .full entries ∗ ptsTo rb.x1 dqBuf writeBytes
  post := fun rb rb' =>
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset writeBytes
    ⌜rb'.x0 = rb.x2⌝ ∗
    fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
    fsEntries .full (updateFsEntries entries normPath (some (.file newContent))) ∗
    ptsTo rb.x1 dqBuf writeBytes

/-! ## 2. Arithmetic, Bitvector, and Syscall Helpers -/

@[local simp]
theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp]
theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    AtomSep.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]

@[local simp]
private theorem sbfm64_sxtw_raw (src : BitVec 64) :
    src &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if src.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (src.truncate 32).signExtend 64 :=
  sbfm64_sxtw src

@[local simp]
private theorem sbfm64_sxtw_ze32 (w : BitVec 32) :
    w.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if w.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      w.signExtend 64 := by
  have hbit : (w.zeroExtend 64).getLsbD 31 = w.getLsbD 31 := by simp [BitVec.zeroExtend]
  rw [← hbit, sbfm64_sxtw_raw, truncate32_zeroExtend64]

private theorem truncate32_signExtend64 (w : BitVec 32) :
    (w.signExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hi, hi64, decide_true, Bool.true_and, ↓reduceIte]

private theorem truncate32_or (a b : BitVec 64) :
    (a ||| b).truncate 32 = a.truncate 32 ||| b.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

private theorem truncate32_and (a b : BitVec 64) :
    (a &&& b).truncate 32 = a.truncate 32 &&& b.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

private theorem signExtend64_eq_zeroExtend64_of_slt_false {w : BitVec 32}
    (h : w.slt 0#32 = false) :
    w.signExtend 64 = w.zeroExtend 64 := by
  have hw_lt : w.toNat < 2 ^ 31 := by
    have hisLt := w.isLt
    unfold BitVec.slt BitVec.toInt at h
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [h0] at h
    by_cases hcond : 2 * w.toNat < 2 ^ 32
    · omega
    · simp only [hcond, ↓reduceIte, show (2 * 0 < 2 ^ 32) from by decide,
        decide_eq_false_iff_not] at h
      omega
  have hmsb : w.msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and, hmsb]
  by_cases hlt : i < 32
  · simp [hlt]
  · have hge : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hlt, BitVec.getLsbD, Nat.testBit_lt_two_pow hge]

private theorem with_ctx_svc_word {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) {pl : LinkPlacement} (off : Nat) {ctx rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hatom : ctx ⊢ CodeAtomLoaded atom pl)
    (hk :
      (ctx ⊢ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ rest) post)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw : word32OfBytesLE atom.bytes off = svc0InstrWord := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ rest) post := by
  have hw0 := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl)
    hoff_align hoff_bound hnone halign_atom
  have hpure : (ctx ∗ rest) ⊢ ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx rest)
      (Entails.trans hatom (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hcode : ctx ⊢ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) := by
    rw [← hw]; exact Entails.trans hatom (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

private theorem sccp_trampoline_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hc : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx spec) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx spec := by
  rw [hpl.sym_syscall_cp]
  have hcode : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hndef := hpl.ndef_syscall_cp_c
  have hven := hpl.ven_syscall_cp
  intro rb cap hsp hcap
  sym_jump
  rw [hpl.sym_syscall_cp_c]
  exact hc rb cap hsp hcap

/-! ## 3. `musl_open_enoent_val_ok` Proof Body -/

private theorem errno_location_three_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "___errno_location")
      (CodeAtomLoaded errno_locationAtom pl ∗ tpidrOwn .discarded tp)
      (errnoLocationPtrSpec1 tp) := by
  rw [hsym_errno]
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [errnoLocationPtrSpec1]; sym_steps; sym_ret

private def syscallRetEnoentSpec : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 = -ENOENT⌝ ∗ ErrnoOwn
  post := fun _ rb' => ⌜rb'.x0 = -1#64⌝ ∗ ErrnoValOwn1 2#32

private theorem syscall_ret_enoent_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetEnoentSpec := by
  rw [hpl.sym_syscall_ret]
  have hcode : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have herr_code : ctx ⊢ CodeAtomLoaded errno_locationAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_syscall_ret_errno
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [syscallRetEnoentSpec, ErrnoOwn]
  refine reaches_pure_4th fun hx0_neg => ?_
  sym_open_inv as ⟨tp, oldVal⟩
  refine Reaches.mono_pre
    (P' := (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
      ptsToU32 (tp - 0xa4#64) .full oldVal)
    (by sep_perm) ?_
  have hcode' : (ctx ∗ tpidrOwn .discarded tp) ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  have herr_call : AbiCallOk onExit (pl.symAddr "___errno_location")
      (ctx ∗ tpidrOwn .discarded tp) (errnoLocationPtrSpec1 tp) :=
    AbiCallOk.mono_ctx
      (by refine AtomSep.sepConj_mono herr_code Entails.rfl)
      (errno_location_three_sym_ok tp hpl.sym_errno_location)
  have hrb_eq : rb = { rb with x0 := -ENOENT } := by
    cases rb; dsimp only at hx0_neg; subst hx0_neg; rfl
  rw [show regsOwn rb = regsOwn { rb with x0 := -ENOENT } from congrArg regsOwn hrb_eq]
  sym_stack_alloc 32; sym_steps; sym_call herr_call
  apply Reaches.assert_pure (φ := rb_ret.x0 = tp - 0xa4#64) (by sep_frame)
  intro hx0_ptr; rw [hx0_ptr]; dsimp only [ptsToU32]; sym_steps
  have hval2 : BitVec.truncate 32 0#64 - BitVec.truncate 32 (-ENOENT) = 2#32 := by decide
  rw [hval2]; sym_stack_free
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗ StackBelow rb.sp 32 ∗
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 2#32))
    (by dsimp only [ptsToU32]; sep_cancel) ?_
  sym_ret; unfold ErrnoValOwn1; sym_pack_post [tp]

private def sccpOpenatEnoentSpec (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_OPENAT ∧ rb.x1.truncate 32 = AT_FDCWD_W32 ∧ rb.x2 = pathPtr ∧
      checkOpenFlags (rb.x3.truncate 32) = none ∧ rb.x3.truncate 32 &&& O_CREAT_W32 = 0#32 ∧
      0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧ ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = -ENOENT⌝ ∗
    openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8])

private theorem sccp_openat_enoent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpOpenatEnoentSpec pathPtr dqFs dqPath entries pathBytes) := by
  refine sccp_trampoline_ok hpl hctx ?_
  have hatom : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [sccpOpenatEnoentSpec]
  refine reaches_pure_4th
    fun ⟨hnr, hdfd, hx2, hchk, hnocreat, hnul, hplen, hpath, hmiss, hanc⟩ => ?_
  subst hx2; sym_steps
  refine with_ctx_svc_word syscall_cp_cAtom 0x1c hatom fun hsvc halign => ?_
  refine Reaches.mono_pre
    (P' := (∃ₛ rem : List (BitVec 8), stdinStream rem) ∗
      (ctx ∗ regsOwn
        { rb with x8 := rb.x0, x0 := rb.x1, x1 := rb.x2, x2 := rb.x3,
                  x3 := rb.x4, x4 := rb.x5, x5 := rb.x6 } ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsTo rb.x2 dqPath (pathBytes ++ [0#8]) ∗
      StackBelow rb.sp 0))
    (by unfold openatCap stdioOpenTok; sep_perm) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun rem => ?_
  let rbS : MachineRegs :=
    { rb with x8 := rb.x0, x0 := rb.x1, x1 := rb.x2, x2 := rb.x3,
              x3 := rb.x4, x4 := rb.x5, x5 := rb.x6 }
  refine Reaches.mono_pre (by dsimp only [rbS]; sep_perm)
    (Reaches.step_sys_openat_enoent_in_ctx (rb := rbS) (dqFs := dqFs) (dqPath := dqPath)
      (rem := rem) (R := StackBelow rb.sp 0) hsvc halign hnr hdfd hchk hnocreat
      hnul hplen hpath hmiss hanc ?_)
  rw [atomAddr_add_off_add4]; sym_steps
  refine Reaches.mono_pre (by sep_rw [openatCap_intro rem]; sep_perm) ?_
  sym_ret

theorem musl_open_enoent_val_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenEnoentValSpec1 pathPtr dqFs dqPath entries pathBytes) := by
  rw [hpl.sym_open]
  have hcode : ctx ⊢ CodeAtomLoaded openAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_sccp := hpl.ven_open_sccp
  have hven_ret := hpl.ven_open_ret
  have hsccp := sccp_openat_enoent_ok (onExit := onExit) pathPtr dqFs dqPath entries
    pathBytes hpl hctx
  have hret := syscall_ret_enoent_sym_ok (onExit := onExit) hpl hctx
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [muslOpenEnoentValSpec1]
  refine reaches_pure_4th fun ⟨hx0, hflags, hnul, hplen, hpath, hmiss, hanc⟩ => ?_
  subst hx0; sym_stack_alloc 80; sym_steps 6
  sym_branch hbr_creat
  · exfalso
    simp only [truncate32_or, truncate32_zeroExtend64, show BitVec.truncate 32 0#64 = 0#32 from rfl,
      BitVec.zero_or, hflags] at hbr_creat
    have hb6 : (O_CLOEXEC_W32.zeroExtend 64).getLsbD 6 = false := by decide
    rw [hb6] at hbr_creat; exact Bool.false_ne_true hbr_creat
  · sym_steps 4
    sym_branch hbr_notmp
    · sym_steps 6
      simp only [sbfm64_sxtw_ze32, truncate32_or, truncate32_zeroExtend64,
        show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_or, hflags]
      have hor32 :
          ((O_CLOEXEC_W32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32 =
            (O_CLOEXEC_W32 ||| BitVec.ofNat 32 131072) :=
        truncate32_signExtend64 _
      have hchk_sccp :
          checkOpenFlags
            (((O_CLOEXEC_W32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32) = none := by
        rw [hor32]; decide
      have hcreat_sccp :
          (((O_CLOEXEC_W32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32) &&&
            O_CREAT_W32 = 0#32 := by
        rw [hor32]; decide
      sym_call hsccp
      apply Reaches.assert_pure (φ := rb_ret.x0 = -ENOENT) (by sep_frame)
      intro hx0_err; rw [hx0_err]; sym_steps 3; norm_regs; sym_call hret
      apply Reaches.assert_pure (φ := rb_ret.x0 = -1#64) (by sep_frame)
      intro hx0_ret; sym_block to 0x98; norm_regs; sym_stack_free; sym_ret
    · exfalso
      simp only [truncate32_and, truncate32_zeroExtend64, hflags] at hbr_notmp
      have hne : (((O_CLOEXEC_W32 &&& 8372224#32) &&& 0xffc07fff#32) != 4210688#32) = true := by
        decide
      exact Bool.noConfusion (Eq.trans hne.symm hbr_notmp)

/-! ## 4. Musl `read` & `write` Proof Bodies -/

private def sccpReadFileSpec (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_READ ∧ (rb.x1.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
      desc.accMode.canRead = true ∧ (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      desc.offset + rb.x3.toNat ≤ MAX_LFS_FILESIZE ∧ rb.x3.toNat ≤ MAX_RW_COUNT ∧
      (rb.x3 = 0#64 → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    fdOwn fd .full desc ∗ fsEntries dqFs entries ∗ ptsToUninit rb.x2 rb.x3.toNat
  post := fun rb rb' =>
    let chunk := (content.drop desc.offset).take rb.x3.toNat
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
    fsEntries dqFs entries ∗ ptsTo rb.x2 .full chunk ∗
    ptsToUninit (rb.x2 + BitVec.ofNat 64 chunk.length) (rb.x3.toNat - chunk.length)

private theorem sccp_read_file_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpReadFileSpec fd dqFs desc entries content) := by
  refine sccp_trampoline_ok hpl hctx ?_
  have hatom : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [sccpReadFileSpec]
  refine reaches_pure_4th
    fun ⟨hnr, hfd, h3, hmax_fd, hkind, hread, hpath, hfile, hlfs, hmax_cnt, hzero⟩ => ?_
  sym_steps
  refine with_ctx_svc_word syscall_cp_cAtom 0x1c hatom fun hsvc halign => ?_
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn
      { rb with x8 := rb.x0, x0 := rb.x1, x1 := rb.x2, x2 := rb.x3,
                x3 := rb.x4, x4 := rb.x5, x5 := rb.x6 } ∗
    fdOwn fd .full desc ∗ fsEntries dqFs entries ∗ ptsToUninit rb.x2 rb.x3.toNat ∗
    StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_read_file_uninit_in_ctx hsvc halign hnr hfd h3 hmax_fd
    hkind hread hpath hfile hlfs hmax_cnt hzero ?_
  dsimp only; rw [atomAddr_add_off_add4]; sym_steps; sym_ret

theorem musl_read_file_sym_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content : List (BitVec 8))
    (hrt_pl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (_hcode : ctx ⊢ CodeAtomLoaded readAtom pl)
    (hsym_read : pl.symAddr "read" = pl.atomAddr readAtom.id)
    (_hven_cp : pl.veneerAt readAtom.id 0x28 = none)
    (_hven_ret : pl.veneerAt readAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "read") ctx
      (muslReadFileSpec1 fd dqFs desc entries content) := by
  rw [hsym_read]
  have hcp := sccp_read_file_ok (onExit := onExit) fd dqFs desc entries content hrt_pl hrt
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (syscall_ret_sym_fast_ok hrt_pl.sym_syscall_ret)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [muslReadFileSpec1]
  refine reaches_pure_4th
    fun ⟨hnonneg, hfd, h3, hmax_fd, hkind, hread, hpath, hfile, hlfs, hmax_cnt, hzero⟩ => ?_
  let chunk := (content.drop desc.offset).take rb.x2.toNat
  have hse_fd : (rb.x0.truncate 32).signExtend 64 = fd := by
    rw [signExtend64_eq_zeroExtend64_of_slt_false hnonneg, hfd]
  have hfd_ze : (fd.truncate 32).zeroExtend 64 = fd :=
    zeroExtend_truncate32_of_lt (by dsimp [FsState.maxOpenFds] at hmax_fd; omega)
  sym_stack_alloc 16; sym_steps; simp only [sbfm64_sxtw_raw]; rw [hse_fd]
  have hpure_cp :
      (63#64 : BitVec 64) = SYS_READ ∧ (fd.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
      desc.accMode.canRead = true ∧ (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧
      (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT) :=
    ⟨rfl, hfd_ze, h3, hmax_fd, hkind, hread, hpath, hfile, hlfs, hmax_cnt, hzero⟩
  sym_call hcp
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 chunk.length) (by sep_frame)
  intro hx0_cp; rw [hx0_cp]; sym_steps; sym_stack_free
  have hchunk_le : chunk.length ≤ MAX_RW_COUNT := by
    dsimp only [chunk]; rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) hmax_cnt
  have hlt_ret : BitVec.ofNat 64 chunk.length < syscallErrThreshold := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) hchunk_le) (by decide)
  sym_call hret

private def sccpWriteFileSpec (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content writeBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_WRITE ∧ (rb.x1.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
      desc.accMode.canWrite = true ∧ desc.append = false ∧
      (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      writeBytes.length = rb.x3.toNat ∧ desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
      writeBytes.length ≤ MAX_RW_COUNT ∧ (writeBytes = [] → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    fdOwn fd .full desc ∗ fsEntries .full entries ∗ ptsTo rb.x2 dqBuf writeBytes
  post := fun rb rb' =>
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset writeBytes
    ⌜rb'.x0 = rb.x3⌝ ∗
    fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
    fsEntries .full (updateFsEntries entries normPath (some (.file newContent))) ∗
    ptsTo rb.x2 dqBuf writeBytes

private theorem sccp_write_file_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content writeBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpWriteFileSpec fd dqBuf desc entries content writeBytes) := by
  refine sccp_trampoline_ok hpl hctx ?_
  have hatom : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [sccpWriteFileSpec]
  refine reaches_pure_4th
    fun ⟨hnr, hfd, h3, hmax_fd, hkind, hwrite, happ, hpath, hfile, hlen, hsafe, hmax_cnt, hzero⟩ => ?_
  sym_steps
  refine with_ctx_svc_word syscall_cp_cAtom 0x1c hatom fun hsvc halign => ?_
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn
      { rb with x8 := rb.x0, x0 := rb.x1, x1 := rb.x2, x2 := rb.x3,
                x3 := rb.x4, x4 := rb.x5, x5 := rb.x6 } ∗
    fdOwn fd .full desc ∗ fsEntries .full entries ∗ ptsTo rb.x2 dqBuf writeBytes ∗
    StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_write_file_in_ctx hsvc halign hnr hfd h3 hmax_fd
    hkind hwrite happ hpath hfile hlen hsafe hmax_cnt hzero ?_
  dsimp only; cases desc; dsimp only at happ; subst happ
  rw [atomAddr_add_off_add4]; sym_steps; sym_ret

theorem musl_write_file_sym_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (content writeBytes : List (BitVec 8))
    (hrt_pl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (_hcode : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hsym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (_hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (_hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "write") ctx
      (muslWriteFileSpec1 fd dqBuf desc entries content writeBytes) := by
  rw [hsym_write]
  have hcp := sccp_write_file_ok (onExit := onExit) fd dqBuf desc entries content writeBytes
    hrt_pl hrt
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (syscall_ret_sym_fast_ok hrt_pl.sym_syscall_ret)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [muslWriteFileSpec1]
  refine reaches_pure_4th
    fun ⟨hnonneg, hfd, h3, hmax_fd, hkind, hwrite, happ, hpath, hfile, hlen, hsafe, hmax_cnt, hzero⟩ => ?_
  have hse_fd : (rb.x0.truncate 32).signExtend 64 = fd := by
    rw [signExtend64_eq_zeroExtend64_of_slt_false hnonneg, hfd]
  have hfd_ze : (fd.truncate 32).zeroExtend 64 = fd :=
    zeroExtend_truncate32_of_lt (by dsimp [FsState.maxOpenFds] at hmax_fd; omega)
  sym_stack_alloc 16; sym_steps; simp only [sbfm64_sxtw_raw]; rw [hse_fd]
  have hpure_cp :
      (64#64 : BitVec 64) = SYS_WRITE ∧ (fd.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
      desc.accMode.canWrite = true ∧ desc.append = false ∧
      (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      writeBytes.length = rb.x2.toNat ∧ desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
      writeBytes.length ≤ MAX_RW_COUNT ∧ (writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT) :=
    ⟨rfl, hfd_ze, h3, hmax_fd, hkind, hwrite, happ, hpath, hfile, hlen, hsafe, hmax_cnt, hzero⟩
  sym_call hcp
  apply Reaches.assert_pure (φ := rb_ret.x0 = rb.x2) (by sep_frame)
  intro hx0_cp; rw [hx0_cp]; sym_steps; sym_stack_free
  have hlt_ret : rb.x2 < syscallErrThreshold := by
    rw [BitVec.lt_def, ← hlen]; exact Nat.lt_of_le_of_lt hmax_cnt (by decide)
  sym_call hret

/-! ## 5. `ioFinishGrowAtom` Proof Bodies -/

private theorem max_malloc_req_lt_pow63 :
    VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega

private theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have heq : x = BitVec.ofNat 64 x.toNat := by simp
  rw [heq, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hx]

theorem io_finish_grow_u8_fresh_atom_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (_hcode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl)
    (_hven_shim : pl.veneerAt ioFinishGrowAtom.id 84 = none)
    (_hven_alloc : pl.veneerAt ioFinishGrowAtom.id 96 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [finishGrowU8FreshSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  have hlt63 : rb.x3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32; sym_steps
  sym_branch hbr_bit63
  · exfalso; rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63; exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · sym_branch hbr_new0
      · exfalso; simp only [beq_iff_eq] at hbr_new0
        have hz : rb.x3.toNat = 0 := by rw [hbr_new0]; rfl
        omega
      · sym_call hshim; sym_steps
        have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
        have hpure_alloc :
            1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ rb.x3.toNat ∧
              VerifiedLibraries.Mallocng.Pure.mallocPhysCost rb.x3.toNat ≤ physAvail ∧
              VerifiedLibraries.Mallocng.Pure.mallocSlotsCost rb.x3.toNat ≤ slotsAvail := by
          rw [halign1]; exact ⟨hnew1, hnewMax, by omega, hnew1, hphys, hslots⟩
        sym_call halloc
        sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hx3_ofNat]; sym_ret; sym_pack_post [rb_ret.x0]
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
    · exfalso; simp [hx1] at hbr_old0

theorem io_finish_grow_u8_realloc_atom_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (_hcode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl)
    (_hven_realloc : pl.veneerAt ioFinishGrowAtom.id 40 = none)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
          (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail
            reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [finishGrowU8ReallocSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1_ne, hx2, hold_nz, hbsOld, holdNew,
      hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have hlt63 : rb.x3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32; sym_steps
  sym_branch hbr_bit63
  · exfalso; rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63; exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · exfalso; simp only [beq_iff_eq] at hbr_old0; exact hx1_ne hbr_old0
    · sym_steps
      have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      have hpure_realloc :
          rb.x2 ≠ 0#64 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ rb.x3.toNat ∧
            bs.length ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ rb.x3.toNat ∧ 1 ≤ rb.x3.toNat ∧
            rb.x3.toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
            VerifiedLibraries.Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
            VerifiedLibraries.Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail := by
        rw [halign1]
        exact ⟨hold_nz, by omega, hnew1, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
      have hcall_realloc := hrealloc rb.x1.toNat
      sym_call hcall_realloc
      sym_branch hbr_nz
      · sym_steps; sym_stack_free; rw [hx3_ofNat]; sym_ret; sym_pack_post [rb_ret.x0]
      · simp only [bne_eq_false_iff_eq] at hbr_nz
        simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)

end LibsignalBinary.Proofs.Cli.IoBase1
