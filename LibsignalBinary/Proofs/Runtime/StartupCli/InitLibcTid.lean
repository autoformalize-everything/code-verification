/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
import LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTid

/-!
# `__init_libc` Proof over `TransparentExecveStackLayout` Preserving `td->tid` (`StartupCli.InitLibcTid`)

Proves `init_libc_with_tid_atom_ok` and `init_libc_with_tid_sym_ok` (`initLibcTidSpec`) over
`TransparentExecveStackLayout`, persisting `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid`)
alongside `tpidrOwn .discarded tp`, `ErrnoOwn`, and `LibcPostInitCtx` for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.InitLibcTid

open Arm64 ProofLib
open Arm64.Process (ProcessInputs ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails AbiCallOk Reaches MachineRegs CalleeSavedPreserved StackBelow
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add tpidrOwn regsOwn bupd_intro bupd_sepConj
  sepConj_assoc sepConj_left_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  word64OfBytesLE_leBytes64 word64OfBytesLE_append_leBytes64_zero word64OfBytesLE_append_leBytes64_eight)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen RWDataAtomInit BssDataAtomInit
  dataAtomRealizesSlice_bounds)
open AtomSep.Process (execveEnvpPtr execveAuxvPtr execveAuxvPtr_eq_envpPtr_add)
open VerifiedLibraries.MuslRust (
  init_libcAtom init_tlsAtom copy_tlsAtom init_tpAtom set_thread_areaAtom init_sspAtom
  memsetAtom memcpyAtom main_tlsAtom builtin_tlsAtom default_stacksizeAtom environAtom
  hwcapAtom sysinfoAtom progname_fullAtom prognameAtom libcAtom
  ErrnoOwn LibcPostInitCtx dummyNoopSpec memsetUninitSpec memcpySpec init_ssp_sym_ok
  MuslRustInitLibcPlacement initLibcRustCtx initLibcRustGlobalsInit initLibcRustGlobalsPost)
open VerifiedLibraries.MuslRust.Pure (
  auxCnt initAuxTable scanAuxvPairs scanAuxvPairs_nil scanAuxvPairs_cons
  updateAuxSlot ule_0x25_iff_toNat_lt_auxCnt builtinTlsBytes copyTlsTp8)
open VerifiedLibraries.MuslRust.InitLibcInternal (
  initAuxTable_flatMap_leBytes64 flatMap_leBytes64_length readSlice_flatMap_leBytes64
  readSlice16_flatMap_leBytes64 writeSlice_flatMap_leBytes64 word64OfBytesLE_flatMap_leBytes64
  pure_scanAuxvPairs_init_eq_process InitLibcFramePreserved framePreserved_of_mk with_cur_regs
  sp_frame_aux_bound sp_frame_aligned16 pack_initLibcRustGlobalsPost
  freeze_libcPostInitCtx_and_threaded ptsTo_discarded_cons_split
  reaches_dup_pers reaches_dup_pers_pure reaches_dup_pers_exists zext64_beq_zero_ne_true)

private #derive_code_word_tree init_libcAtom
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentArgvStrBase transparentAuxvEntries TransparentExecveStackLayout
  tlsLibcOut staticInitTlsTidSpec initLibcTidSpec)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom (
  transparentEnvpAddr_ne_zero transparentAuxvEntries_tag_ne_zero
  scanAuxvPairs_transparentAuxvEntries)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackProj (
  valid_and_sp envp_ptr_ptsTo envp_null_ptsTo auxv_entry_ptsTo auxv_null_ptsTo argv0_cstr_ptsTo)
open LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTid (
  tlsLibcOut_length tlsLibcOut_disjoint_slices init_tls_with_tid_sym_ok)

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem sep_pure_pull_7 {A B C D E F G H : SepProp} {P : Prop} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ (⌜P⌝ ∗ G) ∗ H) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H) := by sep_perm

local infixr:25 " ∧ᵢ " => And.intro

private abbrev initLibcCalleeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗ GotSlotFrozen pl (.sym "_DYNAMIC" true) ∗
  GotSlotFrozen pl (.sym "__environ" false) ∗ GotSlotFrozen pl (.sym "__progname_full" false) ∗
  GotSlotFrozen pl (.sym "__progname" false) ∗
  CodeAtomLoaded memsetAtom pl ∗ CodeAtomLoaded memcpyAtom pl

private abbrev initLibcSavedFrame (rb0 : MachineRegs) : SepProp :=
  let sp' := rb0.sp - 0x190#64
  StackBelow sp' 96 ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗ ptsToUninit (sp' + 0x28#64) 56

private abbrev initLibcGlobBufs (pl : LinkPlacement) (stackSzBs envBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8)) : SepProp :=
  ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
  ptsTo (pl.symAddr "__environ") .full envBs ∗ ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
  ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗ ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
  ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗
  BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl

private theorem ofNat64_shiftLeft3 (j : Nat) : (BitVec.ofNat 64 j) <<< 3 = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem bv_shiftLeft3_eq_ofNat_mul8 {tag : BitVec 64} (htag : tag.toNat < auxCnt) :
    tag <<< 3 = BitVec.ofNat 64 (8 * tag.toNat) := by
  have _ : tag.toNat < 38 := htag
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [show tag.toNat <<< 3 = 8 * tag.toNat by omega, Nat.mod_eq_of_lt (by omega)]

/-! ## 1. Shared Context & Tail (`+0x84 .. +0x1d4`) -/

private structure InitLibcTailCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  rb0 : MachineRegs
  sp0 : BitVec 64
  inputs : ProcessInputs
  phdrAddr : BitVec 64
  phnum : Nat
  entryAddr : BitVec 64
  tdataVaddr : BitVec 64
  tlsIdx : Nat
  phdrBytes : List (BitVec 8)
  tdataBytes : List (BitVec 8)
  oldTp : BitVec 64
  tblFinal : List (BitVec 64)
  stackSzBs : List (BitVec 8)
  hpl : MuslRustInitLibcPlacement pl
  htls : ∀ libcBs' sysinfoBs', AbiCallOk onExit (pl.symAddr "__init_tls")
    (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl)
    (staticInitTlsTidSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
      .full (tblFinal.flatMap leBytes64) .discarded phdrBytes .discarded tdataBytes
      stackSzBs libcBs' .full sysinfoBs')
  hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
    (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) dummyNoopSpec
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_bound : 400 ≤ rb0.sp.toNat
  hphnum_lt : phnum < 2 ^ 64
  hphdr_pos : 0 < phdrAddr.toNat
  hphdr_len : phdrBytes.length = 56 * phnum
  hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64
  htls_lt : tlsIdx < phnum
  hphdr6 : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
    word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr
  htls_iff : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx
  htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr
  htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64
  htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64
  htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64
  htdata_align : tdataVaddr.toNat % 8 = 0
  htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64
  htdata_len : tdataBytes.length = 48
  htbl_len : tblFinal.length = auxCnt
  htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr
  htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64
  htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum
  htbl6 : tblFinal[6]'(by rw [htbl_len]; decide) = 4096#64
  htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide)
  htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide)
  htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64
  hstack_len : stackSzBs.length = default_stacksizeAtom.size

private def initLibcTailPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : InitLibcTailCtx onExit pl) (rb : MachineRegs)
    (hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8)) : SepProp :=
  (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗ initLibcSavedFrame c.rb0 ∗
    ptsTo ((c.rb0.sp - 0x190#64) + 0x60#64) .full (c.tblFinal.flatMap leBytes64) ∗
    TransparentExecveStackLayout c.sp0 c.inputs c.phdrAddr 56 c.phnum c.entryAddr ∗
    ptsTo c.phdrAddr .discarded c.phdrBytes ∗ ptsTo c.tdataVaddr .discarded c.tdataBytes ∗
    initLibcGlobBufs pl c.stackSzBs (leBytes64 (execveEnvpPtr c.sp0 c.inputs)) hwcapBs sysinfoBs progFullBs progBs libcBs ∗
    tpidrOwn .full c.oldTp

private def initLibcTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : InitLibcTailCtx onExit pl) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = c.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved c.rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow c.rb0.sp 496 ∗
    ⌜(copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)).toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) ∗
    ptsToU32 (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) - 0xa8#64) .discarded 1#32 ∗ ErrnoOwn ∗
    ptsTo (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64) .full (c.tdataBytes ++ List.replicate 32 0#8) ∗
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr c.sp0 c.inputs) ∗
    TransparentExecveStackLayout c.sp0 c.inputs c.phdrAddr 56 c.phnum c.entryAddr ∗
    ptsTo c.phdrAddr .discarded c.phdrBytes ∗ ptsTo c.tdataVaddr .discarded c.tdataBytes ∗
    initLibcRustGlobalsPost pl c.sp0 c.inputs

private theorem init_libc_tid_tail_at_0x104 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : InitLibcTailCtx onExit pl) (rb : MachineRegs)
    (hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hf : InitLibcFramePreserved c.rb0 rb) (hx4 : rb.x4 = (c.rb0.sp - 0x190#64) + 0x60#64)
    (hhw_len : hwcapBs.length = hwcapAtom.size) (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size) (hp_len : progBs.length = prognameAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr c.sp0 c.inputs))
    (hlibc30 : AtomSep.Pure.readSlice libcBs 0x30 8 = leBytes64 4096#64) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x104#64)
      (initLibcTailPre c rb hwcapBs sysinfoBs progFullBs progBs libcBs) (initLibcTailPost c) := by
  dsimp only [initLibcTailPre, initLibcTailPost, initLibcSavedFrame, initLibcGlobBufs]
  let sp' := c.rb0.sp - 0x190#64
  unfold InitLibcFramePreserved at hf
  have hsp_bound := c.hsp_bound; have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 c.hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have haux_len : (c.tblFinal.flatMap leBytes64).length = 304 := by rw [flatMap_leBytes64_length, c.htbl_len]; rfl
  have haux_bnd : (sp' + 0x60#64).toNat + (c.tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [haux_len]; exact sp_frame_aux_bound hsp_bound
  have hphnum_toNat : (BitVec.ofNat 64 c.phnum).toNat = c.phnum := Nat.mod_eq_of_lt c.hphnum_lt
  have hw24 : word64OfBytesLE (c.tblFinal.flatMap leBytes64) 0x18 = c.phdrAddr := by
    change word64OfBytesLE _ (8 * 3) = _; rw [word64OfBytesLE_flatMap_leBytes64 c.tblFinal 3 (by rw [c.htbl_len]; decide), c.htbl3]
  have hw32 : word64OfBytesLE (c.tblFinal.flatMap leBytes64) 0x20 = 56#64 := by
    change word64OfBytesLE _ (8 * 4) = _; rw [word64OfBytesLE_flatMap_leBytes64 c.tblFinal 4 (by rw [c.htbl_len]; decide), c.htbl4]
  have hw40 : word64OfBytesLE (c.tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 c.phnum := by
    change word64OfBytesLE _ (8 * 5) = _; rw [word64OfBytesLE_flatMap_leBytes64 c.tblFinal 5 (by rw [c.htbl_len]; decide), c.htbl5]
  have hven_tls := c.hpl.ven_init_tls; have hndef_ssp := c.hpl.ndef_init_ssp; have hven_ssp := c.hpl.ven_init_ssp
  have hx4' : rb.x4 = sp' + 0x60#64 := hx4
  sym_step; rw [hsp_eq, hx4']
  have haux48 : 48 ≤ (c.tblFinal.flatMap leBytes64).length := by omega
  have htdata_le : c.tdataVaddr.toNat ≤ 2 ^ 64 - 48 := by have := c.htdata_bound; omega
  have h1 := c.hphdr_len; have h2 := c.hphdr_bound; have h3 := c.htls_lt
  have h4 := c.hphdr6; have h5 := c.htls_iff; rw [← hphnum_toNat] at h1 h2 h3 h4 h5
  have hpure_tls := haux48 ∧ᵢ haux_bnd ∧ᵢ hw24 ∧ᵢ hw32 ∧ᵢ hw40 ∧ᵢ c.hphdr_pos ∧ᵢ h1 ∧ᵢ h2 ∧ᵢ h3 ∧ᵢ h4 ∧ᵢ h5 ∧ᵢ
    c.htls_vaddr ∧ᵢ c.htls_filesz ∧ᵢ c.htls_memsz ∧ᵢ c.htls_align ∧ᵢ c.htdata_align ∧ᵢ
    htdata_le ∧ᵢ c.htdata_len ∧ᵢ c.hpl.dynamic_sym ∧ᵢ c.hpl.main_tls_ne_zero ∧ᵢ
    c.hpl.builtin_tls_bound ∧ᵢ c.hstack_len ∧ᵢ hlibc_len ∧ᵢ hsys_len
  sym_call (c.htls libcBs sysinfoBs); sym_step; sym_call c.hssp; sym_steps 2
  rw [show AtomSep.Pure.readSlice (c.tblFinal.flatMap leBytes64) 88 16 =
      leBytes64 (c.tblFinal[11]'(by rw [c.htbl_len]; decide)) ++ leBytes64 (c.tblFinal[12]'(by rw [c.htbl_len]; decide)) from
      readSlice16_flatMap_leBytes64 c.tblFinal 11 (by rw [c.htbl_len]; decide),
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64, c.htbl_uid]
  sym_steps 3
  rw [show AtomSep.Pure.readSlice (c.tblFinal.flatMap leBytes64) 104 16 =
      leBytes64 (c.tblFinal[13]'(by rw [c.htbl_len]; decide)) ++ leBytes64 (c.tblFinal[14]'(by rw [c.htbl_len]; decide)) from
      readSlice16_flatMap_leBytes64 c.tblFinal 13 (by rw [c.htbl_len]; decide),
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64, c.htbl_gid]
  sym_steps 2
  rw [show AtomSep.Pure.readSlice (c.tblFinal.flatMap leBytes64) 184 8 =
      leBytes64 (c.tblFinal[23]'(by rw [c.htbl_len]; decide)) from
      readSlice_flatMap_leBytes64 c.tblFinal 23 (by rw [c.htbl_len]; decide),
    word64OfBytesLE_leBytes64, c.htbl_sec]
  sym_steps 5; dsimp only [sp']; sym_stack_free; rw [BitVec.sub_add_cancel]
  let libcOut := tlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs
  have hlibc_out_len : libcOut.length = 104 := tlsLibcOut_length _ hlibc_len
  obtain ⟨hs_out2, hs_out8, hs_out30⟩ := tlsLibcOut_disjoint_slices (pl.atomAddr main_tlsAtom.id) hlibc_len
  rw [hlibc2] at hs_out2; rw [hlibc8] at hs_out8; rw [hlibc30] at hs_out30
  unfold initLibcTailPost; sym_ret
  let gRest := (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr c.sp0 c.inputs)) ∗
    ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗ ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
    ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗ ptsTo (pl.symAddr "__progname") .full progBs
  exact Entails.trans (by dsimp only [gRest]; sep_cancel : _ ⊢ ptsTo (pl.symAddr "__libc") .full libcOut ∗ gRest)
    (Entails.trans (sepConj_mono_left gRest (freeze_libcPostInitCtx_and_threaded
        (pl.symAddr "__libc") (execveAuxvPtr c.sp0 c.inputs) libcOut hlibc_out_len hs_out2 hs_out8 hs_out30))
      (Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _))
        (Entails.trans (sepConj_mono Entails.rfl (Entails.trans (by dsimp only [gRest]; sep_perm)
          (pack_initLibcRustGlobalsPost pl c.sp0 c.inputs hhw_len hsys_len hpf_len hp_len)))
          (AtomSep.bupd_frame_r _ _))))

private theorem init_libc_basename_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (R : SepProp) (rb0 : MachineRegs) (rest : List (BitVec 8)) (rb : MachineRegs) (curPtr : BitVec 64)
    (progBs : List (BitVec 8)) (post : BitVec 64 → SepProp) (hf : InitLibcFramePreserved rb0 rb)
    (hx0 : rb.x0 = curPtr + 1#64) (hx2 : rb.x2 = pl.symAddr "__progname")
    (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64) (hnn : 0#8 ∉ rest) (hp_len : progBs.length = prognameAtom.size)
    (hcont : ∀ rb_out progBs_out, InitLibcFramePreserved rb0 rb_out →
      rb_out.x4 = (rb0.sp - 0x190#64) + 0x60#64 → progBs_out.length = prognameAtom.size →
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x104#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb_out ∗
          ptsTo (pl.symAddr "__progname") .full progBs_out ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0xec#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗
        ptsTo curPtr .discarded (rest ++ [0#8]) ∗ ptsTo (pl.symAddr "__progname") .full progBs ∗ R) post := by
  induction rest generalizing rb curPtr progBs with
  | nil =>
    simp only [List.nil_append]
    let rb' : MachineRegs := { rb with x0 := curPtr + 1#64, x2 := pl.symAddr "__progname", x4 := (rb0.sp - 0x190#64) + 0x60#64 }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx4]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_steps 2; apply with_cur_regs; intro rb_out
    exact Reaches.mono_pre (by sep_cancel) (hcont rb_out progBs (framePreserved_of_mk hf') rfl hp_len)
  | cons b rest' ih =>
    have hb_ne : b ≠ 0#8 := fun h => hnn (h ▸ List.mem_cons_self ..)
    have hnn' : 0#8 ∉ rest' := fun h => hnn (List.mem_cons_of_mem b h)
    have _ : progBs.length = 8 := hp_len
    simp only [List.cons_append]
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (ptsTo_discarded_cons_split curPtr b (rest' ++ [0#8]))))) ?_
    let rb' : MachineRegs := { rb with x0 := curPtr + 1#64, x2 := pl.symAddr "__progname", x4 := (rb0.sp - 0x190#64) + 0x60#64 }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx4]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_step; sym_branch hzero
    · exact absurd hzero (zext64_beq_zero_ne_true hb_ne)
    sym_step; sym_branch _hne
    · sym_step; apply with_cur_regs; intro rb1
      exact Reaches.mono_pre (by sep_cancel)
        (ih rb1 (curPtr + 1#64) progBs (framePreserved_of_mk hf')
          (by dsimp only [rb1]; rw [BitVec.add_assoc]; rfl) rfl rfl hnn' hp_len)
    · sym_steps 3; apply with_cur_regs; intro rb1
      exact Reaches.mono_pre (by sep_cancel)
        (ih rb1 (curPtr + 1#64) (leBytes64 (curPtr + 1#64)) (framePreserved_of_mk hf')
          (by dsimp only [rb1]; rw [BitVec.add_assoc]; rfl) rfl rfl hnn' (AtomSep.Pure.leBytes64_length _))

private theorem init_libc_tid_at_0xa0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : InitLibcTailCtx onExit pl) (rb : MachineRegs)
    (hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hf : InitLibcFramePreserved c.rb0 rb) (hx4 : rb.x4 = (c.rb0.sp - 0x190#64) + 0x60#64)
    (hx20 : rb.x20 = transparentArgvStrBase c.inputs) (hx21 : rb.x21 = Obj.pageOf (pl.symAddr "__libc"))
    (hhw_len : hwcapBs.length = hwcapAtom.size) (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size) (hp_len : progBs.length = prognameAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr c.sp0 c.inputs)) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0xa0#64)
      (initLibcTailPre c rb hwcapBs sysinfoBs progFullBs progBs libcBs) (initLibcTailPost c) := by
  dsimp only [initLibcTailPre, initLibcSavedFrame, initLibcGlobBufs]
  let sp' := c.rb0.sp - 0x190#64
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 c.hsp0 c.hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have _ : (c.tblFinal.flatMap leBytes64).length = 304 := by rw [flatMap_leBytes64_length, c.htbl_len]; rfl
  have _ : libcBs.length = 104 := hlibc_len; have _ : progFullBs.length = 8 := hpf_len; have _ : progBs.length = 8 := hp_len
  refine reaches_dup_pers_exists (by sep_cancel) argv0_cstr_ptsTo fun s0 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hnn, hbase_nz⟩ => ?_
  have hbase_beq : (transparentArgvStrBase c.inputs == 0#64) = false := beq_eq_false_iff_ne.mpr hbase_nz
  let rb' : MachineRegs :=
    { rb with sp := sp', x4 := (c.rb0.sp - 0x190#64) + 0x60#64, x20 := transparentArgvStrBase c.inputs,
              x21 := Obj.pageOf (pl.symAddr "__libc") }
  have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq, hx4, hx20, hx21]
  have hf' : InitLibcFramePreserved c.rb0 rb' := hrb ▸ hf
  rw [hrb]; dsimp only [rb']; sym_steps 2
  rw [show AtomSep.Pure.readSlice (c.tblFinal.flatMap leBytes64) 48 8 =
      leBytes64 (c.tblFinal[6]'(by rw [c.htbl_len]; decide)) from
      readSlice_flatMap_leBytes64 c.tblFinal 6 (by rw [c.htbl_len]; decide),
    word64OfBytesLE_leBytes64, c.htbl6,
    show Add.add (Obj.pageOf (pl.symAddr "__libc")) (Obj.lo12Of (pl.symAddr "__libc")) =
      pl.symAddr "__libc" from AtomSep.Pure.pageOf_add_lo12Of _]
  sym_steps 11
  let libcBs' := AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)
  have hcsz : libcAtom.size = 104 := rfl
  have hlibc'_len : libcBs'.length = libcAtom.size := by
    dsimp only [libcBs']
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide), hlibc_len]
  have hlibc'2 : AtomSep.Pure.readSlice libcBs' 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs']; rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc'8 : AtomSep.Pure.readSlice libcBs' 8 8 = leBytes64 (execveAuxvPtr c.sp0 c.inputs) := by
    dsimp only [libcBs']; rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc'30 : AtomSep.Pure.readSlice libcBs' 0x30 8 = leBytes64 4096#64 :=
    AtomSep.Pure.readSlice_writeSlice_same (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide)
  apply with_cur_regs; intro rb_ec
  exact Reaches.mono_pre (by dsimp only [initLibcSavedFrame]; sep_cancel)
    (init_libc_basename_loop onExit pl
      (initLibcSavedFrame c.rb0 ∗ ptsTo (sp' + 0x60#64) .full (c.tblFinal.flatMap leBytes64) ∗
        TransparentExecveStackLayout c.sp0 c.inputs c.phdrAddr 56 c.phnum c.entryAddr ∗
        ptsTo c.phdrAddr .discarded c.phdrBytes ∗ ptsTo c.tdataVaddr .discarded c.tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full c.stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr c.sp0 c.inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗ ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (transparentArgvStrBase c.inputs)) ∗
        ptsTo (pl.symAddr "__libc") .full libcBs' ∗ BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full c.oldTp)
      c.rb0 s0 rb_ec (transparentArgvStrBase c.inputs) (leBytes64 (transparentArgvStrBase c.inputs)) _
      (framePreserved_of_mk hf') rfl rfl rfl hnn (AtomSep.Pure.leBytes64_length _)
      fun rb_104 progBs_out hf_104 hx4_104 hp_out =>
        Reaches.mono_pre (by dsimp only [initLibcTailPre, initLibcSavedFrame, initLibcGlobBufs]; sep_cancel)
          (init_libc_tid_tail_at_0x104 c rb_104 hwcapBs sysinfoBs
            (leBytes64 (transparentArgvStrBase c.inputs)) progBs_out libcBs'
            hf_104 hx4_104 hhw_len hsys_len (AtomSep.Pure.leBytes64_length _) hp_out hlibc'_len
            hlibc'2 hlibc'8 hlibc'30))

private theorem init_libc_tid_at_0x84 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : InitLibcTailCtx onExit pl) (rb : MachineRegs)
    (hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hf : InitLibcFramePreserved c.rb0 rb) (hx4 : rb.x4 = (c.rb0.sp - 0x190#64) + 0x60#64)
    (hx20 : rb.x20 = transparentArgvStrBase c.inputs) (hx21 : rb.x21 = Obj.pageOf (pl.symAddr "__libc"))
    (hhw_len : hwcapBs.length = hwcapAtom.size) (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size) (hp_len : progBs.length = prognameAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr c.sp0 c.inputs)) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x84#64)
      (initLibcTailPre c rb hwcapBs sysinfoBs progFullBs progBs libcBs) (initLibcTailPost c) := by
  dsimp only [initLibcTailPre, initLibcSavedFrame, initLibcGlobBufs]
  let sp' := c.rb0.sp - 0x190#64
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 c.hsp0 c.hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have _ : (c.tblFinal.flatMap leBytes64).length = 304 := by rw [flatMap_leBytes64_length, c.htbl_len]; rfl
  have _ : hwcapBs.length = 8 := hhw_len; have _ : sysinfoBs.length = 8 := hsys_len
  let rb' : MachineRegs :=
    { rb with sp := sp', x4 := (c.rb0.sp - 0x190#64) + 0x60#64, x20 := transparentArgvStrBase c.inputs,
              x21 := Obj.pageOf (pl.symAddr "__libc") }
  have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq, hx4, hx20, hx21]
  have hf' : InitLibcFramePreserved c.rb0 rb' := hrb ▸ hf
  rw [hrb]; dsimp only [rb']; sym_steps 4; sym_branch _hsys
  · apply with_cur_regs; intro rb_a0
    exact Reaches.mono_pre (by dsimp only [initLibcTailPre, initLibcSavedFrame, initLibcGlobBufs]; sep_cancel)
      (init_libc_tid_at_0xa0 c rb_a0 _ sysinfoBs progFullBs progBs libcBs (framePreserved_of_mk hf')
        rfl rfl rfl (AtomSep.Pure.leBytes64_length _) hsys_len hpf_len hp_len hlibc_len hlibc2 hlibc8)
  · sym_steps 2; apply with_cur_regs; intro rb_a0
    exact Reaches.mono_pre (by dsimp only [initLibcTailPre, initLibcSavedFrame, initLibcGlobBufs]; sep_cancel)
      (init_libc_tid_at_0xa0 c rb_a0 _ _ progFullBs progBs libcBs (framePreserved_of_mk hf') rfl rfl rfl
        (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _) hpf_len hp_len hlibc_len hlibc2 hlibc8)

/-! ## 2. `auxv` / `envp` Scan Loops (`+0x40 .. +0x80`) & Top-Level `__init_libc` Theorems -/

private theorem aux_table_slots_of_valid {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (hv : inputs.Valid) :
    let pairs := transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr
    let tbl := scanAuxvPairs pairs initAuxTable
    tbl.length = auxCnt ∧ tbl[3]'(by simp [tbl]; decide) = phdrAddr ∧
    tbl[4]'(by simp [tbl]; decide) = 56#64 ∧ tbl[5]'(by simp [tbl]; decide) = BitVec.ofNat 64 phnum ∧
    tbl[6]'(by simp [tbl]; decide) = 4096#64 ∧
    tbl[11]'(by simp [tbl]; decide) = tbl[12]'(by simp [tbl]; decide) ∧
    tbl[13]'(by simp [tbl]; decide) = tbl[14]'(by simp [tbl]; decide) ∧
    tbl[23]'(by simp [tbl]; decide) = 0#64 := by
  intro pairs tbl
  have hscan := scanAuxvPairs_transparentAuxvEntries phdrAddr 56 phnum entryAddr hv.2.1.1
  dsimp only at hscan
  obtain ⟨_, h3, h4, h5, h6, h11, h12, h13, h14, _, h23, _, _, huid_eq, hgid_eq⟩ := hscan
  have heq : ∀ (tag : BitVec 64) (htag : tag.toNat < auxCnt),
      tbl[tag.toNat]'(by simp [tbl, htag]) = AtomSep.Process.scanAuxvPairs pairs tag :=
    fun tag htag => pure_scanAuxvPairs_init_eq_process pairs tag htag
  refine ⟨by simp [tbl], (heq 3#64 (by decide)).trans h3, (heq 4#64 (by decide)).trans h4,
    (heq 5#64 (by decide)).trans h5, (heq 6#64 (by decide)).trans h6,
    ((heq 11#64 (by decide)).trans (h11.trans huid_eq)).trans ((heq 12#64 (by decide)).trans h12).symm,
    ((heq 13#64 (by decide)).trans (h13.trans hgid_eq)).trans ((heq 14#64 (by decide)).trans h14).symm,
    (heq 23#64 (by decide)).trans h23⟩

private theorem init_libc_auxv_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (R : SepProp)
    (rb0 : MachineRegs) (sp' sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (rem k : Nat) (rb : MachineRegs) (tbl : List (BitVec 64))
    (post : BitVec 64 → SepProp) (hv : inputs.Valid)
    (hk_rem : k + rem = (transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).length)
    (htbl_len : tbl.length = auxCnt) (hf : InitLibcFramePreserved rb0 rb)
    (hx0 : rb.x0 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)) (hx4 : rb.x4 = sp' + 0x60#64)
    (hx20 : rb.x20 = transparentArgvStrBase inputs) (hx21 : rb.x21 = Obj.pageOf (pl.symAddr "__libc"))
    (hcont : ∀ rb_84, InitLibcFramePreserved rb0 rb_84 → rb_84.x4 = sp' + 0x60#64 →
      rb_84.x20 = transparentArgvStrBase inputs → rb_84.x21 = Obj.pageOf (pl.symAddr "__libc") →
      let pairs := transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x84#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb_84 ∗
          ptsTo (sp' + 0x60#64) .full ((scanAuxvPairs (pairs.drop k) tbl).flatMap leBytes64) ∗
          TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x68#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗
        ptsTo (sp' + 0x60#64) .full (tbl.flatMap leBytes64) ∗
        TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post := by
  induction rem generalizing k rb tbl with
  | zero =>
    have hk : k = (transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
    refine reaches_dup_pers (by sep_cancel) (Entails.trans auxv_null_ptsTo (sepConj_elim_left _ _)) ?_
    dsimp only [ptsToU64]
    let rb' : MachineRegs :=
      { rb with x0 := execveAuxvPtr sp0 inputs +
                  BitVec.ofNat 64 (16 * (transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).length),
                x4 := sp' + 0x60#64, x20 := transparentArgvStrBase inputs, x21 := Obj.pageOf (pl.symAddr "__libc") }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hk, hx4, hx20, hx21]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_steps 2; apply with_cur_regs; intro rb_84
    have hdrop : scanAuxvPairs ((transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl = tbl := by
      rw [List.drop_eq_nil_of_le (by omega), scanAuxvPairs_nil]
    have hc := hcont rb_84 (framePreserved_of_mk hf') rfl rfl rfl; dsimp only at hc; rw [hdrop] at hc
    exact Reaches.mono_pre (by sep_cancel) hc
  | succ rem' ih =>
    have hk : k < (transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
    let e := (transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk
    have htag_nz : e.1 ≠ 0#64 :=
      transparentAuxvEntries_tag_ne_zero phdrAddr 56 phnum entryAddr hv.2.1.1 e (List.getElem_mem hk)
    refine reaches_dup_pers (by sep_cancel) (Entails.trans (auxv_entry_ptsTo hk) (sepConj_elim_left _ _)) ?_
    dsimp only [ptsToU64]
    let rb' : MachineRegs :=
      { rb with x0 := execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k),
                x4 := sp' + 0x60#64, x20 := transparentArgvStrBase inputs, x21 := Obj.pageOf (pl.symAddr "__libc") }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx4, hx20, hx21]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_step; sym_branch hz
    · exact absurd (beq_iff_eq.mp hz) htag_nz
    sym_step; sym_branch hhi
    · have hnot_lt : ¬ e.1.toNat < auxCnt :=
        mt (ule_0x25_iff_toNat_lt_auxCnt e.1).mpr (BitVec.not_le.mpr (of_decide_eq_true hhi))
      have hdrop : scanAuxvPairs ((transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl =
          scanAuxvPairs ((transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop (k + 1)) tbl := by
        rw [List.drop_eq_getElem_cons hk, scanAuxvPairs_cons, show updateAuxSlot tbl e.1 e.2 = tbl by simp [updateAuxSlot, hnot_lt]]
      sym_step; apply with_cur_regs; intro rb_next
      exact Reaches.mono_pre (by sep_cancel)
        (ih (k + 1) rb_next tbl (by omega) htbl_len (framePreserved_of_mk hf')
          (by dsimp only [rb_next]; exact congrArg (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)) rfl rfl rfl
          fun rb_84 hf_84 hx4_84 hx20_84 hx21_84 => by
            have hc := hcont rb_84 hf_84 hx4_84 hx20_84 hx21_84; dsimp only at hc; rwa [hdrop] at hc)
    · have hlt : e.1.toNat < auxCnt := (ule_0x25_iff_toNat_lt_auxCnt e.1).mp (BitVec.not_lt.mp (of_decide_eq_false hhi))
      let tbl' := updateAuxSlot tbl e.1 e.2
      have htbl'_len : tbl'.length = auxCnt := by simp [tbl', htbl_len]
      have hupd : tbl' = tbl.set e.1.toNat e.2 := by simp [tbl', updateAuxSlot, hlt]
      have hdrop : scanAuxvPairs ((transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl =
          scanAuxvPairs ((transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop (k + 1)) tbl' := by
        rw [List.drop_eq_getElem_cons hk, scanAuxvPairs_cons]
      refine reaches_dup_pers (by sep_cancel) (Entails.trans (auxv_entry_ptsTo hk) (sepConj_elim_right _ _)) ?_
      dsimp only [ptsToU64]; sym_step
      have hbnd_off : 8 * e.1.toNat + 8 ≤ (tbl.flatMap leBytes64).length := by
        rw [flatMap_leBytes64_length, htbl_len]; have : auxCnt = 38 := rfl; omega
      have hlen_64 : (tbl.flatMap leBytes64).length ≤ 2 ^ 64 := by rw [flatMap_leBytes64_length, htbl_len]; decide
      have hsplit_slot : ptsTo (sp' + 0x60#64) .full (tbl.flatMap leBytes64) =
          (ptsTo ((sp' + 0x60#64) + (e.1 <<< 3)) .full (leBytes64 (tbl[e.1.toNat]'(htbl_len ▸ hlt))) ∗
            ptsTo (sp' + 0x60#64) .full ((tbl.flatMap leBytes64).take (8 * e.1.toNat)) ∗
            ptsTo ((sp' + 0x60#64) + BitVec.ofNat 64 (8 * e.1.toNat + 8)) .full
              ((tbl.flatMap leBytes64).drop (8 * e.1.toNat + 8))) := by
        rw [AtomSep.ptsTo_split_slice (base := sp' + 0x60#64) hbnd_off hlen_64,
          readSlice_flatMap_leBytes64 tbl e.1.toNat (htbl_len ▸ hlt), ← bv_shiftLeft3_eq_ofNat_mul8 hlt, sepConj_left_comm]
      rw [hsplit_slot]; sym_steps 3; apply with_cur_regs; intro rb_next
      have hrecomb : (ptsTo ((sp' + 0x60#64) + (e.1 <<< 3)) .full (leBytes64 e.2) ∗
            ptsTo (sp' + 0x60#64) .full ((tbl.flatMap leBytes64).take (8 * e.1.toNat)) ∗
            ptsTo ((sp' + 0x60#64) + BitVec.ofNat 64 (8 * e.1.toNat + 8)) .full
              ((tbl.flatMap leBytes64).drop (8 * e.1.toNat + 8))) =
          ptsTo (sp' + 0x60#64) .full (tbl'.flatMap leBytes64) := by
        have hbnd_w : 8 * e.1.toNat + (leBytes64 e.2).length ≤ (tbl.flatMap leBytes64).length := by
          rw [AtomSep.Pure.leBytes64_length]; exact hbnd_off
        have h1 := AtomSep.ptsTo_writeSlice_recombine (base := sp' + 0x60#64) (dq := .full) hbnd_w hlen_64
        rw [AtomSep.Pure.leBytes64_length] at h1
        rw [sepConj_left_comm, bv_shiftLeft3_eq_ofNat_mul8 hlt, h1,
          writeSlice_flatMap_leBytes64 tbl e.1.toNat e.2 (htbl_len ▸ hlt), hupd]
      refine Reaches.mono_pre (by rw [← hrecomb]; sep_cancel)
        (ih (k + 1) rb_next tbl' (by omega) htbl'_len (framePreserved_of_mk hf')
          (by dsimp only [rb_next]; exact congrArg (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)) rfl rfl rfl
          fun rb_84 hf_84 hx4_84 hx20_84 hx21_84 => by
            have hc := hcont rb_84 hf_84 hx4_84 hx20_84 hx21_84; dsimp only at hc; rwa [hdrop] at hc)

private theorem unpack_initLibcRustGlobalsInit (pl : LinkPlacement) (hpl : MuslRustInitLibcPlacement pl) :
    initLibcRustGlobalsInit pl ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        initLibcGlobBufs pl stackSzBs (List.replicate environAtom.size 0#8) (List.replicate hwcapAtom.size 0#8)
          (List.replicate sysinfoAtom.size 0#8) (List.replicate progname_fullAtom.size 0#8)
          (List.replicate prognameAtom.size 0#8) (List.replicate libcAtom.size 0#8) := by
  unfold initLibcRustGlobalsInit RWDataAtomInit
  rw [← hpl.default_stacksize_sym, sepExists_sepConj_left]
  refine sepExists_mono fun stackSzBs => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hreal => ?_
  dsimp only [initLibcGlobBufs, BssDataAtomInit]
  rw [hpl.environ_sym, hpl.hwcap_sym, hpl.sysinfo_sym, hpl.progname_full_sym, hpl.progname_sym, hpl.libc_sym]
  exact pure_sepConj_intro_left (dataAtomRealizesSlice_bounds hreal).1 (by sep_cancel)

private theorem init_libc_envp_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (R : SepProp)
    (rb0 : MachineRegs) (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (rem j : Nat) (rb : MachineRegs) (post : BitVec 64 → SepProp)
    (hv : inputs.Valid) (hj_rem : j + rem = inputs.envp.length) (hf : InitLibcFramePreserved rb0 rb)
    (hx2 : rb.x2 = BitVec.ofNat 64 j) (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hx19 : rb.x19 = execveEnvpPtr sp0 inputs) (hx20 : rb.x20 = transparentArgvStrBase inputs)
    (hcont : ∀ rb_4c, InitLibcFramePreserved rb0 rb_4c →
      rb_4c.x2 = BitVec.ofNat 64 (inputs.envp.length + 1) → rb_4c.x4 = (rb0.sp - 0x190#64) + 0x60#64 →
      rb_4c.x19 = execveEnvpPtr sp0 inputs → rb_4c.x20 = transparentArgvStrBase inputs →
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x4c#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb_4c ∗
          TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x40#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗
        TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post := by
  induction rem generalizing j rb with
  | zero =>
    have hj : j = inputs.envp.length := by omega
    refine reaches_dup_pers (by sep_cancel) envp_null_ptsTo ?_
    dsimp only [ptsToU64]; rw [← ofNat64_shiftLeft3 inputs.envp.length]
    let rb' : MachineRegs :=
      { rb with x2 := BitVec.ofNat 64 inputs.envp.length, x4 := (rb0.sp - 0x190#64) + 0x60#64,
                x19 := execveEnvpPtr sp0 inputs, x20 := transparentArgvStrBase inputs }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx2, hj, hx4, hx19, hx20]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_steps 3; apply with_cur_regs; intro rb_4c
    exact Reaches.mono_pre (by sep_cancel)
      (hcont rb_4c (framePreserved_of_mk hf') (BitVec.ofNat_add inputs.envp.length 1).symm rfl rfl rfl)
  | succ rem' ih =>
    have hj : j < inputs.envp.length := by omega
    refine reaches_dup_pers (by sep_cancel) (envp_ptr_ptsTo hj) ?_
    dsimp only [ptsToU64]; rw [← ofNat64_shiftLeft3 j]
    let rb' : MachineRegs :=
      { rb with x2 := BitVec.ofNat 64 j, x4 := (rb0.sp - 0x190#64) + 0x60#64,
                x19 := execveEnvpPtr sp0 inputs, x20 := transparentArgvStrBase inputs }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx2, hx4, hx19, hx20]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_steps 2; sym_branch hnz
    · apply with_cur_regs; intro rb_next
      exact Reaches.mono_pre (by sep_cancel)
        (ih (j + 1) rb_next (by omega) (framePreserved_of_mk hf') (BitVec.ofNat_add j 1).symm rfl rfl rfl)
    · exact absurd (bne_eq_false_iff_eq.mp hnz) (transparentEnvpAddr_ne_zero hv hj)

theorem init_libc_with_tid_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat) (phdrBytes tdataBytes : List (BitVec 8))
    (oldTp : BitVec 64) (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcRustCtx pl)
      (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx phdrBytes tdataBytes oldTp) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [initLibcTidSpec]
  have hctx_eq : initLibcRustCtx pl = (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) := rfl
  rw [hctx_eq]; rw [hctx_eq] at hmemset hmemcpy
  have htls : ∀ stackSzBs auxBytes libcBs sysinfoBs,
      AbiCallOk onExit (pl.symAddr "__init_tls") (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl)
        (staticInitTlsTidSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
          .full auxBytes .discarded phdrBytes .discarded tdataBytes stackSzBs libcBs .full sysinfoBs) :=
    fun stackSzBs auxBytes libcBs sysinfoBs =>
      init_tls_with_tid_sym_ok oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
        .full auxBytes .discarded phdrBytes .discarded tdataBytes stackSzBs libcBs .full sysinfoBs
        hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
        hpl.ven_copy_tls hpl.ven_memcpy hpl.ven_init_tp hpl.ven_set_tp
        (by unfold initLibcCalleeCtx; sep_cancel) (by unfold initLibcCalleeCtx; sep_cancel)
        (by unfold initLibcCalleeCtx; sep_cancel) (by unfold initLibcCalleeCtx; sep_cancel)
        (by unfold initLibcCalleeCtx; sep_cancel) hmemcpy
  have hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) dummyNoopSpec :=
    AbiCallOk.mono_ctx (by unfold initLibcCalleeCtx; sep_cancel) (init_ssp_sym_ok hpl.init_ssp_sym)
  refine reaches_dup_pers_pure (by sep_cancel)
    (valid_and_sp (sp := sp0) (inputs := inputs) (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr))
    fun ⟨hv, _⟩ => ?_
  refine reaches_pure_4th fun ⟨hx0, hx1, hphnum_lt, hphdr_pos, hphdr_len,
    hphdr_bound, htls_lt, hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
    htdata_align, htdata_bound, htdata_len⟩ => ?_
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (unpack_initLibcRustGlobalsInit pl hpl)))))))) (by
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      exact sepExists_mono fun _ => sep_pure_pull_7))
    (Reaches.exists_left fun stackSzBs => Reaches.pure_left fun hstack_len => ?_)
  dsimp only [initLibcGlobBufs]
  sym_stack_alloc 400
  have hsp_al : (rb0.sp - 0x190#64).toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hven_memset := hpl.ven_memset
  sym_steps 10; rw [hx0, hx1]; simp only [BitVec.add_assoc]
  have hsplit_uninit : ptsToUninit ((rb0.sp - 0x190#64) + 0x28#64) 360 =
      (ptsToUninit ((rb0.sp - 0x190#64) + 0x28#64) 56 ∗ ptsToUninit ((rb0.sp - 0x190#64) + 0x60#64) 304) := by
    have hadd := ptsToUninit_add (addr := (rb0.sp - 0x190#64) + 0x28#64) (m := 56) (n := 304) (by decide)
    rwa [show ((rb0.sp - 0x190#64) + 0x28#64) + BitVec.ofNat 64 56 = (rb0.sp - 0x190#64) + 0x60#64 by
      rw [BitVec.add_assoc]; rfl] at hadd
  rw [show (16#64 : BitVec 64) + 16#64 = 0x20#64 from rfl,
      show (16#64 : BitVec 64) + (16#64 + 8#64) = 0x28#64 from rfl, hsplit_uninit]
  have hmemset_bnd : ((rb0.sp - 0x190#64) + 0x60#64).toNat + (0x130#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    sp_frame_aux_bound hsp_bound
  generalize hn_aux : (0x130#64 : BitVec 64) = n_aux at hmemset_bnd ⊢
  have hn_304 : n_aux.toNat = 304 := by subst hn_aux; rfl
  rw [← hn_304]; sym_call hmemset
  rw [hn_304, show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) = 0#8 from rfl,
    ← initAuxTable_flatMap_leBytes64]
  apply Reaches.assert_pure (φ := rb_ret.x0 = (rb0.sp - 0x190#64) + 0x60#64) (by sep_cancel); intro hpure
  have _ : (List.replicate environAtom.size 0#8).length = 8 := rfl
  sym_step; rw [hpure]; sym_steps 4; apply with_cur_regs; intro rb_40
  have hf_40 : InitLibcFramePreserved rb0 rb_40 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
  refine Reaches.mono_pre (by dsimp only [initLibcSavedFrame, initLibcGlobBufs]; sep_cancel) (init_libc_envp_loop onExit pl
    (initLibcSavedFrame rb0 ∗ ptsTo ((rb0.sp - 0x190#64) + 0x60#64) .full (initAuxTable.flatMap leBytes64) ∗
      ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcGlobBufs pl stackSzBs (leBytes64 (execveEnvpPtr sp0 inputs))
        (List.replicate hwcapAtom.size 0#8) (List.replicate sysinfoAtom.size 0#8)
        (List.replicate progname_fullAtom.size 0#8) (List.replicate prognameAtom.size 0#8)
        (List.replicate libcAtom.size 0#8) ∗ tpidrOwn .full oldTp)
    rb0 sp0 inputs phdrAddr phnum entryAddr inputs.envp.length 0 rb_40 _
    hv (Nat.zero_add _) hf_40 rfl rfl rfl rfl fun rb_4c hf_4c hx2_4c hx4_4c hx19_4c hx20_4c => ?_)
  dsimp only [initLibcGlobBufs]
  have _ : (List.replicate libcAtom.size 0#8).length = 104 := rfl
  let rb_4c' : MachineRegs :=
    { rb_4c with sp := rb0.sp - 0x190#64, x2 := BitVec.ofNat 64 (inputs.envp.length + 1),
                 x4 := (rb0.sp - 0x190#64) + 0x60#64, x19 := execveEnvpPtr sp0 inputs,
                 x20 := transparentArgvStrBase inputs }
  have hrb4c : rb_4c = rb_4c' := by
    unfold InitLibcFramePreserved at hf_4c
    rw [AtomSep.MachineRegs.eta_eq rb_4c, hf_4c.sp_eq, hx2_4c, hx4_4c, hx19_4c, hx20_4c]
  have hf_4c' : InitLibcFramePreserved rb0 rb_4c' := hrb4c ▸ hf_4c
  rw [hrb4c]; dsimp only [rb_4c']; sym_steps 4
  rw [show Add.add (Obj.pageOf (pl.symAddr "__libc")) (Obj.lo12Of (pl.symAddr "__libc")) =
    pl.symAddr "__libc" from AtomSep.Pure.pageOf_add_lo12Of _]
  sym_steps 3; apply with_cur_regs; intro rb_68
  have hauxv_ptr : execveEnvpPtr sp0 inputs + (BitVec.ofNat 64 (inputs.envp.length + 1)) <<< 3 =
      execveAuxvPtr sp0 inputs := by rw [ofNat64_shiftLeft3, execveAuxvPtr_eq_envpPtr_add]
  have hx0_68 : rb_68.x0 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * 0) := by
    dsimp only [rb_68]; rw [hauxv_ptr, show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]
  let libcBs0 := AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8 (leBytes64 (execveAuxvPtr sp0 inputs))
  rw [show AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
      (leBytes64 (execveEnvpPtr sp0 inputs + (BitVec.ofNat 64 (inputs.envp.length + 1)) <<< 3)) = libcBs0 by rw [hauxv_ptr]]
  have hlibc0_len : libcBs0.length = libcAtom.size := by
    dsimp only [libcBs0]
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)]
    exact List.length_replicate
  have hlibc0_2 : AtomSep.Pure.readSlice libcBs0 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs0]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide) (Or.inl (by decide))]; decide
  have hlibc0_8 : AtomSep.Pure.readSlice libcBs0 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) :=
    AtomSep.Pure.readSlice_writeSlice_same (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)
  obtain ⟨htbl_len, htbl3, htbl4, htbl5, htbl6, htbl_uid, htbl_gid, htbl_sec⟩ :=
    aux_table_slots_of_valid phdrAddr phnum entryAddr hv
  let tailC : InitLibcTailCtx onExit pl :=
    { rb0, sp0, inputs, phdrAddr, phnum, entryAddr, tdataVaddr, tlsIdx, phdrBytes, tdataBytes, oldTp,
      tblFinal := scanAuxvPairs (transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr) initAuxTable,
      stackSzBs, hpl, htls := fun libcBs' sysinfoBs' => htls stackSzBs _ libcBs' sysinfoBs', hssp,
      hsp0, hsp_bound, hphnum_lt, hphdr_pos, hphdr_len, hphdr_bound, htls_lt, hphdr6, htls_iff,
      htls_vaddr, htls_filesz, htls_memsz, htls_align, htdata_align, htdata_bound, htdata_len,
      htbl_len, htbl3, htbl4, htbl5, htbl6, htbl_uid, htbl_gid, htbl_sec, hstack_len }
  refine Reaches.mono_pre (by dsimp only [initLibcSavedFrame, initLibcGlobBufs]; sep_cancel)
    (init_libc_auxv_loop onExit pl
      (initLibcSavedFrame rb0 ∗ ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcGlobBufs pl stackSzBs (leBytes64 (execveEnvpPtr sp0 inputs))
          (List.replicate hwcapAtom.size 0#8) (List.replicate sysinfoAtom.size 0#8)
          (List.replicate progname_fullAtom.size 0#8) (List.replicate prognameAtom.size 0#8)
          libcBs0 ∗ tpidrOwn .full oldTp)
      rb0 (rb0.sp - 0x190#64) sp0 inputs phdrAddr phnum entryAddr
      (transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr).length 0 rb_68 initAuxTable _
      hv (Nat.zero_add _) (by decide) (framePreserved_of_mk hf_4c') hx0_68 rfl rfl rfl
      fun rb_84 hf_84 hx4_84 hx20_84 hx21_84 => by
        dsimp only [List.drop_zero]
        exact Reaches.mono_pre (by dsimp only [initLibcTailPre]; sep_cancel)
          (init_libc_tid_at_0x84 tailC rb_84 (List.replicate hwcapAtom.size 0#8)
            (List.replicate sysinfoAtom.size 0#8) (List.replicate progname_fullAtom.size 0#8)
            (List.replicate prognameAtom.size 0#8) libcBs0 hf_84 hx4_84 hx20_84 hx21_84
            List.length_replicate List.length_replicate List.length_replicate List.length_replicate
            hlibc0_len hlibc0_2 hlibc0_8))

theorem init_libc_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat) (phdrBytes tdataBytes : List (BitVec 8))
    (oldTp : BitVec 64) (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx phdrBytes tdataBytes oldTp) := by
  rw [hpl.init_libc_sym]
  exact init_libc_with_tid_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
    phdrBytes tdataBytes oldTp hpl hmemset hmemcpy

end LibsignalBinary.Proofs.Runtime.StartupCli.InitLibcTid
