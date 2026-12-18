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

/-!
# `__init_tp` & `static_init_tls` Proofs Persisting `td->tid` (`StartupCli.StaticInitTlsTid`)

Verifies `init_tpAtom` (`__init_tp(td)`, `stackNeed := 32`) against `initTpTidSpec` and
`init_tlsAtom` (`static_init_tls(aux)` / `__init_tls(aux)`, `stackNeed := 96`) against
`staticInitTlsTidSpec`, persisting `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid = 1#32`)
for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTid

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails AbiCallOk Reaches SimdRegs MachineRegs StackBelow
  ptsTo ptsToU32 ptsToUninit tpidrOwn tpidrOwn_persist ptsTo_persist regsOwn pers_dup
  bupd_mono bupd_frame_r bupd_sepConj sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepConj_left_comm sepExists_intro
  ptsTo_split_slice word32OfBytesLE_leBytes32 word64OfBytesLE_leBytes64
  step_atom_svc_set_tid_address_noReloc)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen BssDataAtomInit)
open AtomSep.Pure (leBytes32_word32OfBytesLE)
open VerifiedLibraries.MuslRust (ErrnoOwn init_tlsAtom copy_tlsAtom init_tpAtom set_thread_areaAtom
  setThreadAreaSpec set_thread_area_sym_ok
  main_tlsAtom main_tlsAtomId builtin_tlsAtom builtin_tlsAtomId default_stacksizeAtom
  libcAtom sysinfoAtom mainTlsModuleBytes mainTlsModuleBytes_def
  copyTlsRustTdBs copyTlsRustTdBs_length copyTlsRustSpec copy_tls_sym_ok memcpySpec)
open VerifiedLibraries.MuslRust.Pure (builtinTlsBytes pthreadPrefixBytes tp_sub_0xa4_eq_td_add_0x24
  copyTlsTd8 copyTlsTp8 staticInitTls_size_pad_zero staticInitTls_offset_mask_zero)
open VerifiedLibraries.MuslRust.StaticInitTlsInternal (ofNat64_succ_sub_one ofNat64_succ_ne_zero
  readSlice8_eq_leBytes64_word64 readSlice4_curPhdr_eq_leBytes32 readSlice8_curPhdr_eq_leBytes64
  recombine_phdr_slice StaticTlsFramePreserved framePreserved_of_mk with_cur_regs
  with_cur_regs_ptsTo)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (tlsLibcSetup tlsLibcOut initTpTidSpec
  staticInitTlsTidSpec)

private #derive_code_word_tree init_tlsAtom

/-! ## 0. `__init_tp` Proof Persisting `td->tid` -/

theorem tp_sub_0xa8_eq_td_add_0x20 (td : BitVec 64) : (td + 0xc8#64) - 0xa8#64 = td + 0x20#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (td + ·) (by decide)

private theorem split_td_for_init_tp_tid (td : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = pthreadPrefixBytes) :
    ptsTo td .full bs ⊢ |==> (ptsToUninit td 32 ∗
      ptsTo (td + 0x20#64) .full (leBytes32 (word32OfBytesLE bs 0x20)) ∗
      ptsToU32 ((td + 0xc8#64) - 0xa4#64) .full (word32OfBytesLE bs 0x24) ∗
      ptsToUninit (td + 40#64) 160) := by
  have hc8 : pthreadPrefixBytes = 200 := rfl
  rw [tp_sub_0xa4_eq_td_add_0x24]; dsimp only [ptsToU32]
  rw [leBytes32_word32OfBytesLE (by omega : 0x20 + 4 ≤ bs.length),
      leBytes32_word32OfBytesLE (by omega : 0x24 + 4 ≤ bs.length)]
  sep_frame

private theorem freeze_tpidr_tid_and_errnoOwn (tp : BitVec 64) (errnoVal : BitVec 32) :
    (tpidrOwn .full tp ∗ ptsToU32 (tp - 0xa8#64) .full 1#32 ∗
      ptsToU32 (tp - 0xa4#64) .full errnoVal) ⊢
      |==> (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗ ErrnoOwn) := by
  have hpers : (tpidrOwn .full tp ∗ ptsToU32 (tp - 0xa8#64) .full 1#32) ⊢
      |==> (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32) :=
    Entails.trans (sepConj_mono (tpidrOwn_persist .full tp)
      (ptsTo_persist (tp - 0xa8#64) .full (leBytes32 1#32))) (bupd_sepConj _ _)
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (Entails.trans (sepConj_mono_left _ hpers) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (by sep_cancel :
      tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal))
    (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  unfold ErrnoOwn
  exact Entails.trans (sepExists_intro (fun ev => tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full ev) errnoVal)
    (sepExists_intro (fun t => ∃ₛ ev, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full ev) tp)

private theorem mk_with_x0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64)
    (pstate : PState) (fpsr : BitVec 32) (simd : SimdRegs) (v : BitVec 64) :
    ({ MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
        x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd
       with x0 := v } : MachineRegs) =
    MachineRegs.mk v x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
      x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd := rfl

theorem init_tp_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "__init_tp")
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpTidSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  have hset_tp : AbiCallOk onExit
      (pl.callTarget init_tpAtom.id 0x18 (.sym "__set_thread_area" false))
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (setThreadAreaSpec oldTp) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_set]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) (set_thread_area_sym_ok oldTp hsym_set)
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [initTpTidSpec]
  apply Reaches.assert_pure
    (φ := rb.x0.toNat + pthreadPrefixBytes ≤ 2 ^ 64 ∧ tdBs.length = pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧ sysinfoBs.length = sysinfoAtom.size) (by sep_cancel)
  rintro ⟨_, _, hlibc_len, hsys_len⟩
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hsys_len' : sysinfoBs.length = 8 := hsys_len
  sep_apply split_td_for_init_tp_tid
  sym_stack_alloc 32; sym_steps; sym_call hset_tp
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
  intro hx0; rw [hx0]; sym_steps
  apply step_atom_svc_set_tid_address_noReloc (atom := init_tpAtom) (pl := pl) (off := 0x48)
    (ctx := CodeAtomLoaded init_tpAtom pl) Entails.rfl
  · rfl
  · rw [show (pl.atomAddr init_tpAtom.id + BitVec.ofNat 64 0x48) + 4#64 =
        pl.atomAddr init_tpAtom.id + 76#64 by rw [BitVec.add_assoc]; rfl, mk_with_x0]
    sym_steps; sym_stack_free
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl,
      show ptsTo (rb.x0 + 0x20#64) .full (leBytes32 (BitVec.truncate 32 Arm64.SIM_TID)) =
        ptsToU32 ((rb.x0 + 0xc8#64) - 0xa8#64) .full 1#32 by rw [tp_sub_0xa8_eq_td_add_0x20]; rfl]
    sep_apply freeze_tpidr_tid_and_errnoOwn; sym_ret

/-! ## 1. `tlsLibcSetup` / `tlsLibcOut` & `main_tls` Byte-Slice Helpers -/

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

local infixr:25 " ∧ᵢ " => And.intro

private theorem ws_len {bs patch : List (BitVec 8)} {off n : Nat}
    (hbs : bs.length = n) (hbd : off + patch.length ≤ n) :
    (AtomSep.Pure.writeSlice bs off patch).length = n := by
  rw [AtomSep.Pure.writeSlice_length (by omega), hbs]

theorem tlsLibcSetup_length (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    (tlsLibcSetup mainTlsAddr libcBs).length = libcAtom.size := by
  have h104 : libcBs.length = 104 := hlen
  have h1 := ws_len (off := 0x10) (patch := leBytes64 mainTlsAddr) h104 (by simp)
  have h2 := ws_len (off := 0x28) (patch := leBytes64 1#64) h1 (by simp)
  change (AtomSep.Pure.writeSlice _ 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)).length = 104
  exact ws_len (off := 0x18) (patch := leBytes64 0x140#64 ++ leBytes64 8#64) h2 (by simp)

theorem tlsLibcOut_length (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    (tlsLibcOut mainTlsAddr libcBs).length = libcAtom.size :=
  ws_len (off := 0) (patch := [1#8]) (tlsLibcSetup_length mainTlsAddr hlen) (by decide)

private theorem tlsLibcOut_read_disj (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) {off len : Nat}
    (h0 : 1 ≤ off) (h10 : off + len ≤ 0x10 ∨ 0x30 ≤ off) :
    AtomSep.Pure.readSlice (tlsLibcOut mainTlsAddr libcBs) off len =
      AtomSep.Pure.readSlice libcBs off len := by
  have h104 : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)
  have hs1 : s1.length = 104 := ws_len h104 (by simp)
  have hs2 : s2.length = 104 := ws_len hs1 (by simp)
  have hs3 : s3.length = 104 := tlsLibcSetup_length mainTlsAddr hlen
  unfold tlsLibcOut tlsLibcSetup
  change AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) off len = _
  rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (Or.inr (by simp; omega)),
      AtomSep.Pure.readSlice_writeSlice_disjoint (by simp [hs2]) (by simp; omega),
      AtomSep.Pure.readSlice_writeSlice_disjoint (by simp [hs1]) (by simp; omega),
      AtomSep.Pure.readSlice_writeSlice_disjoint (by simp [h104]) (by simp; omega)]

theorem tlsLibcOut_disjoint_slices (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (tlsLibcOut mainTlsAddr libcBs) 2 2 = AtomSep.Pure.readSlice libcBs 2 2 ∧
    AtomSep.Pure.readSlice (tlsLibcOut mainTlsAddr libcBs) 8 8 = AtomSep.Pure.readSlice libcBs 8 8 ∧
    AtomSep.Pure.readSlice (tlsLibcOut mainTlsAddr libcBs) 0x30 8 = AtomSep.Pure.readSlice libcBs 0x30 8 :=
  ⟨tlsLibcOut_read_disj mainTlsAddr hlen (by decide) (Or.inl (by decide)),
   tlsLibcOut_read_disj mainTlsAddr hlen (by decide) (Or.inl (by decide)),
   tlsLibcOut_read_disj mainTlsAddr hlen (by decide) (Or.inr (by decide))⟩

private theorem pack_stacksize_out (pl : LinkPlacement) (bs : List (BitVec 8))
    (hlen : bs.length = default_stacksizeAtom.size) :
    ptsTo (pl.symAddr "__default_stacksize") .full bs ⊢
      ∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut :=
  Entails.trans (by sep_frame) (sepExists_intro _ bs)

private theorem size_pad_sub_zero {tdataVaddr : BitVec 64} (halign : tdataVaddr.toNat % 8 = 0) :
    (0#64 - (0x50#64 + tdataVaddr)) &&& 7#64 = 0#64 := by
  rw [BitVec.zero_sub]; exact staticInitTls_size_pad_zero halign

private theorem offset_mask_zero_7 {tdataVaddr : BitVec 64} (halign : tdataVaddr.toNat % 8 = 0) :
    (tdataVaddr - 0x10#64) &&& 7#64 = 0#64 := staticInitTls_offset_mask_zero halign

private theorem take_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by rw [List.take_append_of_le_length (by omega), ← h, List.take_length]

private theorem drop_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by rw [List.drop_append_of_le_length (by omega), ← h, List.drop_length, List.nil_append]

private theorem writeSlice_app_mid {pre mid suf patch : List (BitVec 8)} (hmid : mid.length = patch.length) :
    AtomSep.Pure.writeSlice (pre ++ mid ++ suf) pre.length patch = pre ++ patch ++ suf := by
  unfold AtomSep.Pure.writeSlice
  have ht : (pre ++ mid ++ suf).take pre.length = pre := by
    rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hd : (pre ++ mid ++ suf).drop (pre.length + patch.length) = suf := by
    rw [← hmid, ← List.length_append, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  rw [ht, hd, List.append_assoc]

private theorem writeSlices_mainTls_eq (tdataVaddr : BitVec 64) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
      32 (leBytes64 8#64)) 24 (leBytes64 0x50#64)) 40 (leBytes64 0x10#64) = mainTlsModuleBytes tdataVaddr := by
  let b0 := leBytes64 0#64; let b1 := leBytes64 tdataVaddr; let b2 := leBytes64 0x30#64
  let b3 := leBytes64 0x50#64; let b4 := leBytes64 8#64; let b5 := leBytes64 0x10#64
  have hl : ∀ w : BitVec 64, (leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length
  have hrep : List.replicate 48 0#8 = b0 ++ (b0 ++ b0) ++ (b0 ++ b0 ++ b0) := by decide
  rw [hrep, mainTlsModuleBytes_def]
  have hs1 := writeSlice_app_mid (pre := b0) (mid := b0 ++ b0) (suf := b0 ++ b0 ++ b0) (patch := b1 ++ b2) (by simp [b0, b1, b2, hl])
  have hs2 := writeSlice_app_mid (pre := b0 ++ b1 ++ b2 ++ b0) (mid := b0) (suf := b0) (patch := b4) (by simp [b0, b4, hl])
  have hs3 := writeSlice_app_mid (pre := b0 ++ b1 ++ b2) (mid := b0) (suf := b4 ++ b0) (patch := b3) (by simp [b0, b3, hl])
  have hs4 := writeSlice_app_mid (pre := b0 ++ b1 ++ b2 ++ b3 ++ b4) (mid := b0) (suf := []) (patch := b5) (by simp [b0, b5, hl])
  simp only [b0, b1, b2, b3, b4, b5, List.length_append, hl, List.append_nil] at hs1 hs2 hs3 hs4
  rw [hs1, show b0 ++ (b1 ++ b2) ++ (b0 ++ b0 ++ b0) = (b0 ++ b1 ++ b2 ++ b0) ++ b0 ++ b0 by simp [List.append_assoc],
      hs2, show b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0 = (b0 ++ b1 ++ b2) ++ b0 ++ (b4 ++ b0) by simp [List.append_assoc],
      hs3, show b0 ++ b1 ++ b2 ++ b3 ++ (b4 ++ b0) = (b0 ++ b1 ++ b2 ++ b3 ++ b4) ++ b0 by simp [List.append_assoc], hs4]

private theorem tlsLibcSetup_slices (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (tlsLibcSetup mainTlsAddr libcBs) 0x10 16 = leBytes64 mainTlsAddr ++ leBytes64 0x140#64 ∧
    AtomSep.Pure.readSlice (tlsLibcSetup mainTlsAddr libcBs) 0x20 8 = leBytes64 8#64 ∧
    AtomSep.Pure.readSlice (tlsLibcSetup mainTlsAddr libcBs) 0x28 8 = leBytes64 1#64 := by
  have h104 : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)
  have hs1 : s1.length = 104 := ws_len h104 (by simp)
  have hs2 : s2.length = 104 := ws_len hs1 (by simp)
  have hs3 : s3.length = 104 := tlsLibcSetup_length mainTlsAddr hlen
  have hsp : ∀ a, AtomSep.Pure.readSlice s3 a 16 =
      AtomSep.Pure.readSlice s3 a 8 ++ AtomSep.Pure.readSlice s3 (a + 8) 8 := fun a => by
    unfold AtomSep.Pure.readSlice; rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have hr10 : AtomSep.Pure.readSlice s3 0x10 8 = leBytes64 mainTlsAddr := by
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by simp [hs2]) (by simp),
      AtomSep.Pure.readSlice_writeSlice_disjoint (by simp [hs1]) (by simp)]
    simpa [s1] using AtomSep.Pure.readSlice_writeSlice_same (bs := libcBs) (off := 0x10)
      (patch := leBytes64 mainTlsAddr) (by simp [h104])
  have hr18_16 : AtomSep.Pure.readSlice s3 0x18 16 = leBytes64 0x140#64 ++ leBytes64 8#64 := by
    simpa [s3] using AtomSep.Pure.readSlice_writeSlice_same (bs := s2) (off := 0x18)
      (patch := leBytes64 0x140#64 ++ leBytes64 8#64) (by simp [hs2])
  have hlen18 : (AtomSep.Pure.readSlice s3 0x18 8).length = 8 := by
    unfold AtomSep.Pure.readSlice; exact List.length_take_of_le (by rw [List.length_drop, hs3]; decide)
  have hr18 : AtomSep.Pure.readSlice s3 0x18 8 = leBytes64 0x140#64 := by
    have ht := congrArg (List.take 8) hr18_16
    rwa [hsp 0x18, take_append_exact hlen18, take_append_exact (AtomSep.Pure.leBytes64_length _)] at ht
  have hr20 : AtomSep.Pure.readSlice s3 0x20 8 = leBytes64 8#64 := by
    have hd := congrArg (List.drop 8) hr18_16
    rwa [hsp 0x18, drop_append_exact hlen18, drop_append_exact (AtomSep.Pure.leBytes64_length _)] at hd
  have hr28 : AtomSep.Pure.readSlice s3 0x28 8 = leBytes64 1#64 := by
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by simp [hs2]) (by simp)]
    simpa [s2] using AtomSep.Pure.readSlice_writeSlice_same (bs := s1) (off := 0x28)
      (patch := leBytes64 1#64) (by simp [hs1])
  change AtomSep.Pure.readSlice s3 0x10 16 = _ ∧ AtomSep.Pure.readSlice s3 0x20 8 = _ ∧ AtomSep.Pure.readSlice s3 0x28 8 = _
  rw [hsp 0x10, hr10, hr18]; exact ⟨rfl, hr20, hr28⟩

/-! ## 2. Tail (`+0xb0 .. +0x1a0`) & Program-Header Scan Loop (`+0x3c .. +0xac`) -/

private structure TlsTailCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  rb0 : MachineRegs
  oldTp : BitVec 64
  phdrAddr : BitVec 64
  phnum : BitVec 64
  tdataVaddr : BitVec 64
  tlsIdx : Nat
  auxDq : Dfrac
  auxBytes : List (BitVec 8)
  phdrDq : Dfrac
  phdrBytes : List (BitVec 8)
  tdataDq : Dfrac
  tdataBytes : List (BitVec 8)
  stackSzBs : List (BitVec 8)
  libcBs : List (BitVec 8)
  sysinfoDq : Dfrac
  sysinfoBs : List (BitVec 8)
  hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl
  hcopy : ∀ libcBs', AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
    ctx (copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr .full tdataDq .full tdataBytes libcBs')
  hinit_tp : ∀ tdBs libcBs', AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
    ctx (initTpTidSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_bound : 16 ≤ rb0.sp.toNat
  htdata_align : tdataVaddr.toNat % 8 = 0
  htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64
  htdata_len : tdataBytes.length = 48
  hmain_ne : pl.atomAddr main_tlsAtom.id ≠ 0#64
  hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + builtinTlsBytes ≤ 2 ^ 64
  hlibc_len : libcBs.length = libcAtom.size
  hsys_len : sysinfoBs.length = sysinfoAtom.size

private def tlsTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : TlsTailCtx onExit pl ctx) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = c.rb0.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreserved c.rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow c.rb0.sp 96 ∗
    (staticInitTlsTidSpec pl c.oldTp c.phdrAddr c.phnum c.tdataVaddr c.tlsIdx
      c.auxDq c.auxBytes c.phdrDq c.phdrBytes c.tdataDq c.tdataBytes
      c.stackSzBs c.libcBs c.sysinfoDq c.sysinfoBs).post c.rb0 rb'

private theorem static_init_tls_tid_at_0xec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : TlsTailCtx onExit pl ctx)
    (rb : MachineRegs) (stackSzCur : List (BitVec 8)) (hf : StaticTlsFramePreserved c.rb0 rb)
    (hx2 : rb.x2 = Arm64.Obj.pageOf (pl.atomAddr main_tlsAtomId)) (hx3 : rb.x3 = c.tdataVaddr)
    (hx4 : rb.x4 = Arm64.Obj.pageOf (pl.symAddr "__libc")) (hx5 : rb.x5 = 8#64) (hx6 : rb.x6 = 0x50#64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (c.rb0.sp - 16#64) 80 ∗
        ptsTo (c.rb0.sp - 16#64) .full (leBytes64 c.rb0.x29 ++ leBytes64 c.rb0.x30) ∗
        ptsTo c.rb0.x0 c.auxDq c.auxBytes ∗ ptsTo c.phdrAddr c.phdrDq c.phdrBytes ∗
        ptsTo c.tdataVaddr c.tdataDq c.tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice c.libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtom.id))) 0x28 (leBytes64 1#64)) ∗
        ptsTo (pl.symAddr "__sysinfo") c.sysinfoDq c.sysinfoBs ∗
        ptsTo (pl.atomAddr main_tlsAtom.id) .full (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 (leBytes64 c.tdataVaddr ++ leBytes64 0x30#64))
          32 (leBytes64 8#64)) ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full c.oldTp) (tlsTailPost c) := by
  have _ := c.hcode; have _ := c.hsp0; have _ := c.hsp_bound; have _ := hstack_len
  have h104 : c.libcBs.length = 104 := c.hlibc_len
  have hlibc_cur_len : (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice c.libcBs 0x10
      (leBytes64 (pl.atomAddr main_tlsAtom.id))) 0x28 (leBytes64 1#64)).length = 104 :=
    ws_len (ws_len h104 (by simp)) (by simp)
  have hmain_cur_len : (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
      (leBytes64 c.tdataVaddr ++ leBytes64 0x30#64)) 32 (leBytes64 8#64)).length = 48 :=
    ws_len (ws_len (by simp : (List.replicate 48 (0#8 : BitVec 8)).length = 48) (by simp)) (by simp)
  have hmain_cur3_len : (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8 (leBytes64 c.tdataVaddr ++ leBytes64 0x30#64))
      32 (leBytes64 8#64)) 24 (leBytes64 0x50#64)).length = 48 := ws_len hmain_cur_len (by simp)
  unfold StaticTlsFramePreserved at hf; have hsp_cur : rb.sp = c.rb0.sp - 16#64 := hf.sp_eq
  have hregs : regsOwn rb = regsOwn
      { rb with x2 := Arm64.Obj.pageOf (pl.atomAddr main_tlsAtomId), x3 := c.tdataVaddr,
                x4 := Arm64.Obj.pageOf (pl.symAddr "__libc"), x5 := 8#64, x6 := 0x50#64,
                sp := c.rb0.sp - 16#64 } := by rw [← hx2, ← hx3, ← hx4, ← hx5, ← hx6, ← hsp_cur]
  rw [hregs]; dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom] at hlibc_cur_len ⊢
  sym_steps 9
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of, size_pad_sub_zero c.htdata_align, offset_mask_zero_7 c.htdata_align, BitVec.zero_add]
  sym_steps 6
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of]
  sym_steps; rw [writeSlices_mainTls_eq c.tdataVaddr]
  rw [show AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice c.libcBs 0x10
      (leBytes64 (pl.atomAddr main_tlsAtomId))) 0x28 (leBytes64 1#64)) 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64) =
      tlsLibcSetup (pl.atomAddr main_tlsAtom.id) c.libcBs from rfl]
  have hsetup_len := tlsLibcSetup_length (pl.atomAddr main_tlsAtom.id) c.hlibc_len
  have ⟨hs10, hs20, hs28⟩ := tlsLibcSetup_slices (pl.atomAddr main_tlsAtom.id) c.hlibc_len
  have htdata_le : c.tdataVaddr.toNat ≤ 2 ^ 64 - 48 := by have := c.htdata_bound; omega
  have hcopy_pre := c.hbuiltin_bound ∧ᵢ c.hmain_ne ∧ᵢ htdata_le ∧ᵢ c.htdata_len ∧ᵢ
    hsetup_len ∧ᵢ hs10 ∧ᵢ hs20 ∧ᵢ hs28
  sym_call (c.hcopy (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) c.libcBs))
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = copyTlsTd8 (pl.atomAddr builtin_tlsAtomId) ∧
      (copyTlsTd8 (pl.atomAddr builtin_tlsAtomId)).toNat + pthreadPrefixBytes ≤ 2 ^ 64 ∧
      copyTlsTp8 (pl.atomAddr builtin_tlsAtomId) = copyTlsTd8 (pl.atomAddr builtin_tlsAtomId) + 0xc8#64 ∧
      (copyTlsTp8 (pl.atomAddr builtin_tlsAtomId)).toNat % 8 = 0) (by sep_cancel)
  rintro ⟨hx0_td, htd_bound, htp_eq_td, htp_mod8⟩
  have hinit_pre := htd_bound ∧ᵢ copyTlsRustTdBs_length (pl.atomAddr builtin_tlsAtomId) ∧ᵢ hsetup_len ∧ᵢ c.hsys_len
  conv => arg 3; rw [hx0_td]
  sym_call (c.hinit_tp (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtomId))
    (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) c.libcBs))
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel); intro hx0_zero
  conv => arg 3; rw [hx0_zero, ← htp_eq_td]
  sym_steps 2; sym_stack_free; sep_apply pack_stacksize_out
  rw [show AtomSep.Pure.writeSlice (tlsLibcSetup (pl.atomAddr main_tlsAtom.id) c.libcBs) 0 [1#8] =
      tlsLibcOut (pl.atomAddr main_tlsAtom.id) c.libcBs from rfl]
  unfold tlsTailPost; dsimp only [staticInitTlsTidSpec]; sym_ret

private theorem static_init_tls_tid_at_0xb0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : TlsTailCtx onExit pl ctx)
    (rb : MachineRegs) (stackSzCur : List (BitVec 8))
    (hf : StaticTlsFramePreserved c.rb0 rb) (hx3 : rb.x3 = 0#64)
    (hx6 : rb.x6 = c.phdrAddr + BitVec.ofNat 64 (56 * c.tlsIdx))
    (hphdr_pos : 0 < c.phdrAddr.toNat) (hphdr_len : c.phdrBytes.length = 56 * c.phnum.toNat)
    (hphdr_bound : c.phdrAddr.toNat + 56 * c.phnum.toNat ≤ 2 ^ 64) (htls_lt : c.tlsIdx < c.phnum.toNat)
    (htls_vaddr : word64OfBytesLE c.phdrBytes (56 * c.tlsIdx + 0x10) = c.tdataVaddr)
    (htls_filesz : word64OfBytesLE c.phdrBytes (56 * c.tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE c.phdrBytes (56 * c.tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE c.phdrBytes (56 * c.tlsIdx + 0x30) = 8#64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xb0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (c.rb0.sp - 16#64) 80 ∗
        ptsTo (c.rb0.sp - 16#64) .full (leBytes64 c.rb0.x29 ++ leBytes64 c.rb0.x30) ∗
        ptsTo c.rb0.x0 c.auxDq c.auxBytes ∗ ptsTo c.phdrAddr c.phdrDq c.phdrBytes ∗
        ptsTo c.tdataVaddr c.tdataDq c.tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full c.libcBs ∗ ptsTo (pl.symAddr "__sysinfo") c.sysinfoDq c.sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full c.oldTp)
      (tlsTailPost c) := by
  have _ := c.hcode; have h104 : c.libcBs.length = 104 := c.hlibc_len
  have htls_ne_zero : c.phdrAddr + BitVec.ofNat 64 (56 * c.tlsIdx) ≠ 0#64 := fun hz => by
    have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    change c.phdrAddr.toNat + 56 * c.tlsIdx = 0 at ht; omega
  have hcur_len : (AtomSep.Pure.readSlice c.phdrBytes (56 * c.tlsIdx) 56).length = 56 :=
    AtomSep.Pure.readSlice_length (by omega)
  rw [ptsTo_split_slice (base := c.phdrAddr) (dq := c.phdrDq) (fullBs := c.phdrBytes)
      (off := 56 * c.tlsIdx) (width := 56) (by omega) (by omega)]
  generalize htls_eq : c.phdrAddr + BitVec.ofNat 64 (56 * c.tlsIdx) = tlsPhdr at hx6 htls_ne_zero ⊢
  rw [show regsOwn rb = regsOwn { rb with x3 := 0#64, x6 := tlsPhdr } by rw [← hx3, ← hx6]]
  dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom]
  sym_steps 1; sym_branch hcbz6
  · exfalso; exact htls_ne_zero (beq_iff_eq.mp hcbz6)
  sym_steps 4
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of]
  rw [readSlice8_curPhdr_eq_leBytes64 (bs := c.phdrBytes) (off := 56 * c.tlsIdx) (sub := 0x10) (by decide) (by omega),
      word64OfBytesLE_leBytes64, htls_vaddr]
  sym_steps 3
  rw [readSlice8_curPhdr_eq_leBytes64 (bs := c.phdrBytes) (off := 56 * c.tlsIdx) (sub := 0x20) (by decide) (by omega),
      word64OfBytesLE_leBytes64, htls_filesz]
  sym_steps 2
  rw [readSlice8_curPhdr_eq_leBytes64 (bs := c.phdrBytes) (off := 56 * c.tlsIdx) (sub := 0x30) (by decide) (by omega),
      word64OfBytesLE_leBytes64, htls_align]
  have hm1_len : (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
      (leBytes64 c.tdataVaddr ++ leBytes64 0x30#64)).length = 48 :=
    ws_len (by simp : (List.replicate 48 (0#8 : BitVec 8)).length = 48) (by simp)
  have hl1_len : (AtomSep.Pure.writeSlice c.libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId))).length = 104 :=
    ws_len h104 (by simp)
  sym_steps 3
  rw [readSlice8_curPhdr_eq_leBytes64 (bs := c.phdrBytes) (off := 56 * c.tlsIdx) (sub := 0x28) (by decide) (by omega),
      word64OfBytesLE_leBytes64, htls_memsz]
  sym_steps 1; subst htls_eq
  sep_apply (Entails.of_eq (recombine_phdr_slice c.phdrAddr c.phdrDq c.phdrBytes (56 * c.tlsIdx) (by omega) (by omega)))
  rw [sepConj_left_comm]; conv => arg 3; arg 2; rw [sepConj_left_comm]
  apply with_cur_regs; intro rb_next
  refine Reaches.mono_pre (by dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom]; sep_cancel)
    (static_init_tls_tid_at_0xec c rb_next stackSzCur (framePreserved_of_mk hf) rfl rfl rfl rfl rfl hstack_len)

section PhdrScan

private def PhdrScanInv (rb0 : MachineRegs) (phdrAddr : BitVec 64) (tlsIdx : Nat)
    (pl : LinkPlacement) (idx rem tlsLim : Nat) (rb : MachineRegs) (stackSzCur : List (BitVec 8)) : Prop :=
  StaticTlsFramePreserved rb0 rb ∧ rb.x0 = rb0.x0 ∧
  rb.x1 = phdrAddr + BitVec.ofNat 64 (56 * idx) ∧ rb.x3 = 0#64 ∧
  rb.x4 = BitVec.ofNat 64 rem ∧ rb.x5 = 0#64 ∧
  rb.x6 = (if tlsIdx < tlsLim then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) ∧
  rb.x7 = pl.symAddr "__default_stacksize" ∧ rb.x9 = phdrAddr ∧
  rb.x10 = 0x6474e551#64 ∧ rb.x11 = 0x800000#64 ∧ stackSzCur.length = default_stacksizeAtom.size

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
  {rb0 : MachineRegs} {phdrAddr phnum : BitVec 64} {tlsIdx : Nat}
  {auxDq : Dfrac} {auxBytes : List (BitVec 8)} {phdrDq : Dfrac} {phdrBytes : List (BitVec 8)}
  {post : BitVec 64 → SepProp}
  (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
  (haux_len : 48 ≤ auxBytes.length) (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
  (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
  (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)

include hcode haux_len haux32 hphdr_len hphdr_bound in
private theorem phdr_scan_latch_at_0x54 (rb : MachineRegs) (stackSzCur : List (BitVec 8)) (rem' idx : Nat)
    (hsum : idx + (rem' + 1) = phnum.toNat)
    (hinv : PhdrScanInv rb0 phdrAddr tlsIdx pl idx (rem' + 1) (idx + 1) rb stackSzCur)
    (ih : ∀ rb' stackSz', PhdrScanInv rb0 phdrAddr tlsIdx pl (idx + 1) rem' (idx + 1) rb' stackSz' →
      Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x60#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSz' ∗ R) post) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x54#64)
      (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 auxDq auxBytes ∗
        (ptsTo phdrAddr phdrDq (phdrBytes.take (56 * idx)) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx)) phdrDq (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx + 56)) phdrDq (phdrBytes.drop (56 * idx + 56))) ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ R) post := by
  rcases hinv with ⟨hf, hx0, hx1, hx3, hx4, hx5, hx6, hx7, hx9, hx10, hx11, hstack_len⟩
  have _ := hcode
  rw [recombine_phdr_slice phdrAddr phdrDq phdrBytes (56 * idx) (by omega) (by omega)]
  rw [show regsOwn rb = regsOwn
      { rb with x0 := rb0.x0, x1 := phdrAddr + BitVec.ofNat 64 (56 * idx),
                x4 := BitVec.ofNat 64 (rem' + 1) } by rw [← hx0, ← hx1, ← hx4]]
  sym_steps 1
  rw [readSlice8_eq_leBytes64_word64 (bs := auxBytes) (off := 0x20) (by omega), word64OfBytesLE_leBytes64, haux32]
  sym_steps 2; apply with_cur_regs; intro rb_next
  exact Reaches.mono_pre (by sep_cancel) (ih rb_next stackSzCur ⟨framePreserved_of_mk hf, rfl,
    by dsimp only [rb_next]; exact congrArg (phdrAddr + BitVec.ofNat 64 ·) (by omega),
    hx3, ofNat64_succ_sub_one rem', hx5, hx6, hx7, hx9, hx10, hx11, hstack_len⟩)

include hcode haux_len haux32 hphdr_len hphdr_bound in
private theorem phdr_scan_at_0x88 (rb : MachineRegs) (stackSzCur : List (BitVec 8)) (rem' idx : Nat)
    (hsum : idx + (rem' + 1) = phnum.toNat)
    (hinv : PhdrScanInv rb0 phdrAddr tlsIdx pl idx (rem' + 1) (idx + 1) rb stackSzCur)
    (ih : ∀ rb' stackSz', PhdrScanInv rb0 phdrAddr tlsIdx pl (idx + 1) rem' (idx + 1) rb' stackSz' →
      Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x60#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSz' ∗ R) post) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x88#64)
      (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 auxDq auxBytes ∗
        (ptsTo phdrAddr phdrDq (phdrBytes.take (56 * idx)) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx)) phdrDq (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx + 56)) phdrDq (phdrBytes.drop (56 * idx + 56))) ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ R) post := by
  rcases hinv with ⟨hf, hx0, hx1, hx3, hx4, hx5, hx6, hx7, hx9, hx10, hx11, hstack_len⟩
  have _ := hcode
  have hcur_len : (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56).length = 56 := AtomSep.Pure.readSlice_length (by omega)
  have hstack_len4 : stackSzCur.length = 4 := hstack_len
  generalize hcur_eq : phdrAddr + BitVec.ofNat 64 (56 * idx) = curPhdr at hx1 ⊢
  rw [show regsOwn rb = regsOwn
      { rb with x1 := curPhdr, x7 := pl.symAddr "__default_stacksize",
                x10 := 0x6474e551#64, x11 := 0x800000#64 } by rw [← hx1, ← hx7, ← hx10, ← hx11]]
  sym_steps 1; sym_branch hb_gnu
  · subst hcur_eq; apply with_cur_regs; intro rb_next
    exact Reaches.mono_pre (by sep_cancel) (phdr_scan_latch_at_0x54 hcode haux_len haux32 hphdr_len
      hphdr_bound rb_next stackSzCur rem' idx hsum ⟨framePreserved_of_mk hf, hx0, rfl, hx3, hx4, hx5, hx6,
        rfl, hx9, rfl, rfl, hstack_len⟩ ih)
  sym_steps 3; sym_branch hb_ls
  · subst hcur_eq; apply with_cur_regs; intro rb_next
    exact Reaches.mono_pre (by sep_cancel) (phdr_scan_latch_at_0x54 hcode haux_len haux32 hphdr_len
      hphdr_bound rb_next stackSzCur rem' idx hsum ⟨framePreserved_of_mk hf, hx0, rfl, hx3, hx4, hx5, hx6,
        rfl, hx9, rfl, rfl, hstack_len⟩ ih)
  sym_steps 4; subst hcur_eq; apply with_cur_regs_ptsTo; intro rb_next stackSzNext
  exact Reaches.mono_pre (by sep_cancel) (phdr_scan_latch_at_0x54 hcode haux_len haux32 hphdr_len
    hphdr_bound rb_next stackSzNext rem' idx hsum ⟨framePreserved_of_mk hf, hx0, rfl, hx3, hx4, hx5, hx6,
      rfl, hx9, rfl, rfl, rfl⟩ ih)

include hcode haux_len haux32 hphdr_len hphdr_bound in
private theorem phdr_scan_loop_at_0x60
    (htls_lt : tlsIdx < phnum.toNat)
    (hphdr6 : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)
    (hcont : ∀ rb_b0 stackSzCur, StaticTlsFramePreserved rb0 rb_b0 → rb_b0.x3 = 0#64 →
      rb_b0.x6 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) → stackSzCur.length = default_stacksizeAtom.size →
      Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xb0#64)
        (ctx ∗ regsOwn rb_b0 ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ R) post) :
    ∀ rem idx, idx + rem = phnum.toNat → ∀ rb stackSzCur,
      PhdrScanInv rb0 phdrAddr tlsIdx pl idx rem idx rb stackSzCur →
      Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x60#64)
        (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    rintro idx hsum rb stackSzCur ⟨hf, _, _, hx3, hx4, _, hx6, _, _, _, _, hstack_len⟩
    have _ := hcode
    have hx6_tls : rb.x6 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) := by rw [hx6]; split <;> first | rfl | omega
    rw [show regsOwn rb = regsOwn { rb with x4 := 0#64 } by rw [← hx4]]
    sym_steps 1; apply with_cur_regs; intro rb_next
    exact Reaches.mono_pre (by sep_cancel) (hcont rb_next stackSzCur (framePreserved_of_mk hf) hx3 hx6_tls hstack_len)
  | succ rem' ih =>
    rintro idx hsum rb stackSzCur ⟨hf, hx0, hx1, hx3, hx4, hx5, hx6, hx7, hx9, hx10, hx11, hstack_len⟩
    have _ := hcode; have hphnum_lt : phnum.toNat < 2 ^ 64 := phnum.isLt
    have hrem_ne : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := ofNat64_succ_ne_zero (by omega)
    have hcur_len : (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56).length = 56 := AtomSep.Pure.readSlice_length (by omega)
    have ih_step := ih (idx + 1) (by omega)
    have hx6_keep (hne : idx ≠ tlsIdx) :
        (if tlsIdx < idx then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) =
          (if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) := by
      split <;> split <;> first | rfl | omega
    rw [ptsTo_split_slice (base := phdrAddr) (dq := phdrDq) (fullBs := phdrBytes)
        (off := 56 * idx) (width := 56) (by omega) (by omega)]
    generalize hcur_eq : phdrAddr + BitVec.ofNat 64 (56 * idx) = curPhdr at hx1 ⊢
    rw [show regsOwn rb = regsOwn
        { rb with x1 := curPhdr, x4 := BitVec.ofNat 64 (rem' + 1), x5 := 0#64, x9 := phdrAddr } by
      rw [← hx1, ← hx4, ← hx5, ← hx9]]
    sym_branch hcbz4
    · exfalso; exact hrem_ne (beq_iff_eq.mp hcbz4)
    sym_steps 2
    rw [readSlice4_curPhdr_eq_leBytes32 (bs := phdrBytes) (off := 56 * idx) (by omega), word32OfBytesLE_leBytes32]
    sym_branch hb6
    · have hp6 := beq_iff_eq.mp hb6
      have hne_tls : idx ≠ tlsIdx := fun heq => by have hp7 := (htls_iff idx (by omega)).mpr heq; rw [hp6] at hp7; cases hp7
      sym_steps 1
      rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * idx) (sub := 0x10) (by decide) (by omega),
          word64OfBytesLE_leBytes64, hphdr6 idx (by omega) hp6]
      sym_steps 2; subst hcur_eq; apply with_cur_regs; intro rb_next
      exact Reaches.mono_pre (by sep_cancel) (phdr_scan_latch_at_0x54 hcode haux_len haux32 hphdr_len
        hphdr_bound rb_next stackSzCur rem' idx hsum ⟨framePreserved_of_mk hf, hx0, rfl, rfl, rfl, rfl,
          by dsimp only [rb_next]; rw [hx6, hx6_keep hne_tls], hx7, rfl, hx10, hx11, hstack_len⟩ ih_step)
    sym_steps 1; sym_branch hb2
    · sym_steps 1; sym_branch hb7
      · have hne_tls : idx ≠ tlsIdx := mt (htls_iff idx (by omega)).mpr (bne_iff_ne.mp hb7)
        subst hcur_eq; apply with_cur_regs; intro rb_next
        exact Reaches.mono_pre (by sep_cancel) (phdr_scan_at_0x88 hcode haux_len haux32 hphdr_len
          hphdr_bound rb_next stackSzCur rem' idx hsum ⟨framePreserved_of_mk hf, hx0, rfl, hx3, rfl, rfl,
            by dsimp only [rb_next]; rw [hx6, hx6_keep hne_tls], hx7, rfl, hx10, hx11, hstack_len⟩ ih_step)
      · have heq_tls : idx = tlsIdx := (htls_iff idx (by omega)).mp (bne_eq_false_iff_eq.mp hb7)
        sym_steps 1; subst hcur_eq; apply with_cur_regs; intro rb_next
        exact Reaches.mono_pre (by sep_cancel) (phdr_scan_latch_at_0x54 hcode haux_len haux32 hphdr_len
          hphdr_bound rb_next stackSzCur rem' idx hsum ⟨framePreserved_of_mk hf, hx0, rfl, hx3, rfl, rfl,
            by dsimp only [rb_next]; rw [heq_tls]; split <;> first | rfl | omega, hx7, rfl, hx10, hx11, hstack_len⟩ ih_step)
    · have hp2 := bne_eq_false_iff_eq.mp hb2
      have hne_tls : idx ≠ tlsIdx := fun heq => by have hp7 := (htls_iff idx (by omega)).mpr heq; rw [hp2] at hp7; cases hp7
      sym_steps 1; subst hcur_eq; apply with_cur_regs; intro rb_next
      exact Reaches.mono_pre (by sep_cancel) (phdr_scan_latch_at_0x54 hcode haux_len haux32 hphdr_len
        hphdr_bound rb_next stackSzCur rem' idx hsum ⟨framePreserved_of_mk hf, hx0, rfl, hx3, rfl, rfl,
          by dsimp only [rb_next]; rw [hx6, hx6_keep hne_tls], hx7, rfl, hx10, hx11, hstack_len⟩ ih_step)

end PhdrScan

/-! ## 3. Top-Level `static_init_tls` (`__init_tls`) Theorems -/

theorem static_init_tls_tid_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8)) (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8)) (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl) (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ libcBs', AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
      ctx (copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ tdBs libcBs', AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
      ctx (initTpTidSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  have _ := hcode; have _ := hgot
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [staticInitTlsTidSpec]
  refine reaches_pure_4th fun ⟨haux_len, _, haux24, haux32, haux40,
    hphdr_pos, hphdr_len, hphdr_bound, htls_lt, hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz,
    htls_align, htdata_align, htdata_bound, htdata_len, hdyn_zero, hmain_ne, hbuiltin_bound,
    hstack_len, hlibc_len, hsys_len⟩ => ?_
  have hf0 : StaticTlsFramePreserved rb0 { rb0 with sp := rb0.sp - 16#64 } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_stack_alloc 16; sym_steps 5
  rw [readSlice8_eq_leBytes64_word64 (bs := auxBytes) (off := 0x18) (by omega), word64OfBytesLE_leBytes64, haux24]
  sym_steps 3
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of]
  sym_steps 6
  rw [readSlice8_eq_leBytes64_word64 (bs := auxBytes) (off := 0x28) (by omega), word64OfBytesLE_leBytes64, haux40]
  sym_steps 1; apply with_cur_regs; intro rb_next
  let tailC : TlsTailCtx onExit pl ctx :=
    { rb0, oldTp, phdrAddr, phnum, tdataVaddr, tlsIdx, auxDq, auxBytes, phdrDq, phdrBytes,
      tdataDq, tdataBytes, stackSzBs, libcBs, sysinfoDq, sysinfoBs, hcode, hcopy, hinit_tp,
      hsp0, hsp_bound, htdata_align, htdata_bound, htdata_len, hmain_ne, hbuiltin_bound, hlibc_len, hsys_len }
  refine Reaches.mono_pre (by sep_cancel)
    (phdr_scan_loop_at_0x60 (R := StackBelow (rb0.sp - 16#64) 80 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      hcode haux_len haux32 hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
      (fun rb_b0 stackSzCur hf_b0 hx3_b0 hx6_b0 hsz_b0 =>
        Reaches.mono_pre (by sep_cancel)
          (static_init_tls_tid_at_0xb0 tailC rb_b0 stackSzCur hf_b0 hx3_b0 hx6_b0 hphdr_pos hphdr_len
            hphdr_bound htls_lt htls_vaddr htls_filesz htls_memsz htls_align hsz_b0))
      phnum.toNat 0 (Nat.zero_add phnum.toNat) rb_next stackSzBs
      ⟨framePreserved_of_mk hf0, rfl, by dsimp only [rb_next]; exact (BitVec.add_zero phdrAddr).symm,
       rfl, by dsimp only [rb_next]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
       by dsimp only [rb_next]; exact hdyn_zero, rfl, rfl, rfl, rfl, rfl, hstack_len⟩)

theorem init_tls_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8)) (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8)) (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_tid_ok_of_ctx onExit pl ctx oldTp phdrAddr phnum tdataVaddr tlsIdx
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs hcode_init hgot
  · intro libcBs'; rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'; rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_with_tid_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

end LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTid
