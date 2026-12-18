/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `libsignal_cli::stores::Dir::put::<String>` & `Dir::get` Scan Helpers (`Cli.StoresDir2`)

Proves `0-sorry` `AbiCallOk` contract `dir_put_string_ok` (`73i`) and shared `Dir::get` scan-loop
helpers (`CsAboveX24`, `get_elem_mismatch`, `get_scan_miss`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDir2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsToUninit_add
  emp_sepConj sepConj_mono_right sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlDeallocNoRefundSpec unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec bcmpSpec_frameX16 bcmpSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseDefs (growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap
  unifiedRawVecGrowOneFreshSpec unifiedRawVecGrowOneFreshSpec_frameX16 unifiedRawVecGrowOneFreshSpec_frameX30
  unifiedRawVecGrowOneGrowSpec unifiedRawVecGrowOneGrowSpec_frameX16 unifiedRawVecGrowOneGrowSpec_frameX30
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30
  ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirEntrySliceOwn DirOwn
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 pure_eq_true
  reaches_bind_framed reaches_forget_vecHdr24 ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirUpsert dirPutStringSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1
  CliStoresDirPutCtx CliStoresLoadedCtx CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.StoresDir1 (dropPl_of_stores dirUpsert_eq_append_of_lookup_none
  dirUpsert_length_of_lookup_some VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
  reaches_forget_vec_tail ptsToUninit_48_split fold_dirOwn_nonempty dirEntrySliceOwn_cons
  dirEntrySliceOwn_append dirEntryHdrBytes dirEntryHdrBytes_len dirEntrySliceOwn_to_hdrs
  dirEntrySliceOwn_of_hdrs next_entry_bnd max_malloc_req_lt_pow63
  stores_grow_one_dir_entry_fresh_sym_ok stores_grow_one_dir_entry_grow_sym_ok
  CsAboveX27 ofNat64_inj mul48_shift_eq sub48_ofNat64 madd48_eq add1_ofNat64)
open LibsignalBinary.Generated.Cli (
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom)

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl

@[local simp] theorem leBytes128_word128_pair (a b : BitVec 64) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0) (by simp)

theorem leBytes128_append64 (hi lo : BitVec 64) :
    Arm64.leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  unfold Arm64.leBytes128
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    ext i hi64; rw [BitVec.getElem_extractLsb', Nat.zero_add]
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi64, ↓reduceIte]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    ext i hi64; rw [BitVec.getElem_extractLsb']
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
      show ¬ (64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]
  rw [hlo, hhi]

theorem mul48_shift_simple {n : Nat} (_hbnd : 48 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

attribute [local simp]
  bcmpSpec_frameX16 bcmpSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
  unifiedRawVecGrowOneFreshSpec_frameX16 unifiedRawVecGrowOneFreshSpec_frameX30
  unifiedRawVecGrowOneGrowSpec_frameX16 unifiedRawVecGrowOneGrowSpec_frameX30
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30

abbrev dirPutStringAtom :=
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
abbrev dirGetAtom := rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
#derive_code_word_tree dirGetAtom

theorem reaches_finish_tail_dealloc_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : A.freeStackNeed ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1) (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ A.Block ptr req ∗ A.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ A.Heap pa sa)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hcall := ((A.dealloc_ok ptr req pa sa).frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AtomSep.AbiSpec.frame, unifiedRdlDeallocNoRefundSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

@[expose] def unifiedDirPutStringSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyStringPtr ∧ rb.x2 = valVecPtr ∧
      growReq ≤ A.maxReq ∧
      Nat.max (A.allocPhys 192) (A.reallocPhys growReq) ≤ physAvail ∧
      Nat.max (A.allocSlots 192) (A.reallocSlots growReq) ≤ slotsAvail⌝ ∗
    DirOwn A.Block dirPtr pathPtr pathLen .full changed ∗
    RustVecU8Own A.Block keyStringPtr .full nameBytes ∗
    RustVecU8Own A.Block valVecPtr .full valBytes ∗
    A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsToUninit keyStringPtr 24 ∗ ptsToUninit valVecPtr 24 ∗
    A.Heap (physAvail - Nat.max (A.allocPhys 192) (A.reallocPhys growReq))
      (slotsAvail - Nat.max (A.allocSlots 192) (A.reallocSlots growReq))

/-! ## 1. `Dir::put::<String>` (`dir_put_string_gen_ok` / `dir_put_string_ok`, `73i`) -/

private def PutStrLoopRegs (rb0 : MachineRegs) (spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64)
    (keyCap changedLen remCount nameLen : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spFrame ∧ rb.x19 = keyBuf ∧ rb.x20 = BitVec.ofNat 64 keyCap ∧ rb.x21 = valVecPtr ∧ rb.x22 = dirPtr ∧
  rb.x23 = BitVec.ofNat 64 nameLen ∧ rb.x24 = BitVec.ofNat 64 changedLen ∧ rb.x25 = bufPtr ∧ rb.x26 = elemPtr + 32#64 ∧
  rb.x27 = BitVec.ofNat 64 (48 * remCount) ∧ CsAboveX27 rb0 rb

private theorem putStrLoopRegs_subst {rb0 : MachineRegs} {spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64}
    {keyCap changedLen remCount nameLen : Nat} {rb : MachineRegs}
    (h : PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen remCount nameLen rb) :
    rb =
      { rb with
        sp := spFrame, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap, x21 := valVecPtr, x22 := dirPtr,
        x23 := BitVec.ofNat 64 nameLen, x24 := BitVec.ofNat 64 changedLen, x25 := bufPtr, x26 := elemPtr + 32#64,
        x27 := BitVec.ofNat 64 (48 * remCount) } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩; cases rb; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

private theorem put_str_elem_mismatch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStringAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0)
    (rb0 rb : MachineRegs) (keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64) (keyCap changedLen remCount : Nat) (k nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) (hk_ne : k ≠ nameBytes)
    (hregs : PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr dirPutStringAtom.id + 0x50#64) (pl.atomAddr dirPutStringAtom.id + 0x44#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes)
      (∃ₛ rb' : MachineRegs, ⌜PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen remCount nameBytes.length rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice A.Block elemPtr .full k]; sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven68 := hpl.no_veneers dirPutStringAtom.id 0x68; sym_steps; sym_branch hbne
  · sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
    sym_bind_regs rbCur; sym_pack_post [rbCur]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_dir_cs⟩
  · have hlen_eq : k.length = nameBytes.length := by simp only [bne_eq_false_iff_eq] at hbne; exact (ofNat64_inj (by omega) (by omega)).mp (beq_iff_eq.mpr hbne)
    sym_steps
    have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = k.length ∧ k.length = nameBytes.length ∧
        kBuf.toNat + k.length ≤ 2 ^ 64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hlen_eq.symm, hlen_eq, hkSliceBnd, hk_bnd⟩
    sym_call (hbcmp kBuf keyBuf .full .full k nameBytes)
    refine reaches_pure_4th fun hiff => ?_; sym_branch hcbnz
    · sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
      sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_dir_cs⟩
    · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hk_ne (hiff.mp hcbnz)

private theorem put_str_scan_miss {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStringAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0)
    (rb0 : MachineRegs) (keyBuf valVecPtr dirPtr bufPtr : BitVec 64) (keyCap changedLen : Nat) (nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = none → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr dirPutStringAtom.id + 0x50#64) (pl.atomAddr dirPutStringAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spFrame ∧ rb'.x19 = keyBuf ∧ rb'.x20 = BitVec.ofNat 64 keyCap ∧ rb'.x21 = valVecPtr ∧ rb'.x22 = dirPtr ∧
            rb'.x23 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x24 = BitVec.ofNat 64 changedLen ∧ rb'.x25 = bufPtr ∧ CsAboveX27 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes) := by
  intro (k, v) rest
  induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs
    unfold ReachesAt; dsimp only [dirLookup] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v [])]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (put_str_elem_mismatch A hpl hcode hbcmp spFrame remStack hsp_al rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
        keyCap changedLen 1 k nameBytes hname63 hk_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs1]
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v []).symm]
    sym_steps to 0xc4; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩
    intro elemPtr rb hlook hbnd hlen63 hregs
    unfold ReachesAt
    rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes =
      if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v ((k2, v2) :: rest2))]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    simp only [hk_ne, ↓reduceIte] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (put_str_elem_mismatch A hpl hcode hbcmp spFrame remStack hsp_al rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
        keyCap changedLen ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs1]
    sym_steps; sym_branch hbeq
    · exfalso; simp only [List.length_cons] at hlen63 hbeq
      have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
    · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd)
          (by simp only [List.length_cons] at hlen63 ⊢; omega)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by dsimp +zetaDelta only [rbNext]; bv_omega,
            by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub,
            by prove_dir_cs⟩) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hx21', hx22', hx23', hx24', hx25', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v ((k2, v2) :: rest2)).symm]
      sym_pack_post [rb']

set_option maxHeartbeats 400000 in
private theorem put_str_elem_hit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStringAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (spFrame : BitVec 64) (pa sa remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (hfree : A.freeStackNeed ≤ remStack)
    (rb0 rb : MachineRegs) (keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64) (keyCap changedLen remCount : Nat)
    (v nameBytes valBytes : List (BitVec 8)) (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (hregs : PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr dirPutStringAtom.id + 0x50#64) (pl.atomAddr dirPutStringAtom.id + 0x98#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
        RustVecU8Own A.Block elemPtr .full nameBytes ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗
        ptsTo keyBuf .full nameBytes ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = keyBuf ∧ rb'.x20 = BitVec.ofNat 64 keyCap ∧ CsAboveX27 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗
        RustVecU8Own A.Block elemPtr .full nameBytes ∗ RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗
        ptsTo keyBuf .full nameBytes ∗ ptsToUninit valVecPtr 24 ∗ A.Heap pa sa) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice A.Block elemPtr .full nameBytes]
  sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven68 := hpl.no_veneers dirPutStringAtom.id 0x68; have hven84 := hpl.no_veneers dirPutStringAtom.id 0x84
  sym_steps
  have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length ∧ nameBytes.length = nameBytes.length ∧
      kBuf.toNat + nameBytes.length ≤ 2 ^ 64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl, hkSliceBnd, hk_bnd⟩
  sym_call (hbcmp kBuf keyBuf .full .full nameBytes nameBytes)
  refine reaches_pure_4th fun hiff => ?_; sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
  sym_branch hcbnz
  · exfalso; rw [hiff.mpr trivial] at hcbnz; simp at hcbnz
  · sep_rw [rustVecU8Own_open_slice A.Block (elemPtr + 24#64) .full v]
    sym_open_inv as ⟨vCap, vBuf, hv24, hvLe, hv63, hvNe0, hvCapBnd, _⟩
    sep_rw [rustVecU8Own_open_slice A.Block valVecPtr .full valBytes]
    sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
    by_cases hvCap0 : vCap = 0
    · subst hvCap0; have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hv0
      rw [show VecU8Tail A.Block 0 vBuf .full [] = emp from rfl,
          show ptsTo vBuf .full ([] : List (BitVec 8)) = emp from ptsTo_nil vBuf .full]
      sym_steps to 0x88
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) 0#64 vBuf)]; sym_steps to 0x98
      rw [leBytes128_append64]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [rustVecU8Own_close_slice A.Block hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
      refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs
    · have hv_ne0 : (BitVec.ofNat 64 vCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hvCap0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      sym_steps to 0x84
      refine reaches_forget_vec_tail hvCap0 hvLe (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_call (A.dealloc_ok vBuf vCap pa sa)
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 vCap) vBuf)]; sym_steps to 0x98
      rw [leBytes128_append64]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [rustVecU8Own_close_slice A.Block hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
      refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

private theorem put_str_scan_hit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStringAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (spFrame : BitVec 64) (pa sa remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (hfree : A.freeStackNeed ≤ remStack)
    (rb0 : MachineRegs) (keyBuf valVecPtr dirPtr bufPtr : BitVec 64) (keyCap changedLen : Nat)
    (nameBytes valBytes oldVal : List (BitVec 8)) (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = some oldVal → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr dirPutStringAtom.id + 0x50#64) (pl.atomAddr dirPutStringAtom.id + 0x98#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗
          ptsTo keyBuf .full nameBytes ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = keyBuf ∧ rb'.x20 = BitVec.ofNat 64 keyCap ∧ CsAboveX27 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn A.Block elemPtr .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗
          ptsTo keyBuf .full nameBytes ∗ ptsToUninit valVecPtr 24 ∗ A.Heap pa sa) := by
  intro (k, v) rest
  induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs
    unfold ReachesAt; dsimp only [dirLookup] at hlook
    by_cases hk : k = nameBytes
    · simp only [dirUpsert, hk, ↓reduceIte]; rw [dirEntrySliceOwn_cons]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_elem_hit A hpl hcode hbcmp spFrame pa sa remStack hsp_al hfree rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
          keyCap changedLen 1 v nameBytes valBytes hname63 hk_bnd hregs) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full nameBytes valBytes []).symm]
      sym_pack_post [rb']
    · simp [hk] at hlook
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩
    intro elemPtr rb hlook hbnd hlen63 hregs
    unfold ReachesAt
    by_cases hk : k = nameBytes
    · simp only [dirUpsert, hk, ↓reduceIte]; rw [dirEntrySliceOwn_cons]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_elem_hit A hpl hcode hbcmp spFrame pa sa remStack hsp_al hfree rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
          keyCap changedLen ((k, v) :: (k2, v2) :: rest2).length v nameBytes valBytes hname63 hk_bnd hregs) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full nameBytes valBytes ((k2, v2) :: rest2)).symm]
      sym_pack_post [rb']
    · rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes =
        if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
      rw [show dirUpsert ((k, v) :: (k2, v2) :: rest2) nameBytes valBytes =
        if k = nameBytes then (k, valBytes) :: (k2, v2) :: rest2
        else (k, v) :: dirUpsert ((k2, v2) :: rest2) nameBytes valBytes from rfl]
      simp only [hk, ↓reduceIte] at hlook ⊢
      rw [dirEntrySliceOwn_cons]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_elem_mismatch A hpl hcode hbcmp spFrame remStack hsp_al rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
          keyCap changedLen ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk hregs) ?_
      sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs1]
      sym_steps; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen63 hbeq
        have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
      · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd)
            (by simp only [List.length_cons] at hlen63 ⊢; omega)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              by dsimp +zetaDelta only [rbNext]; bv_omega,
              by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub,
              by prove_dir_cs⟩) ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
        sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v (dirUpsert ((k2, v2) :: rest2) nameBytes valBytes)).symm]
        sym_pack_post [rb']

private theorem put_str_append_at_d0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dirPutStringAtom pl) (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0)
    (rb0 rb : MachineRegs) (dirPtr pathPtr valVecPtr keyBuf newBuf : BitVec 64) (pathLen keyCap newCap : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8))
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64) (hkLe : nameBytes.length ≤ keyCap) (hk63 : keyCap < 2 ^ 63)
    (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + keyCap ≤ 2 ^ 64)
    (hcap_ge : changed.length + 1 ≤ newCap) (h48_new63 : 48 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl8 : newBuf.toNat % 8 = 0) (hnewBnd : newBuf.toNat + 48 * newCap ≤ 2 ^ 64)
    (hlook : dirLookup changed nameBytes = none)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = keyBuf) (hx20 : rb.x20 = BitVec.ofNat 64 keyCap)
    (hx21 : rb.x21 = valVecPtr) (hx22 : rb.x22 = dirPtr) (hx23 : rb.x23 = BitVec.ofNat 64 nameBytes.length)
    (hx24 : rb.x24 = BitVec.ofNat 64 changed.length) (hx25 : rb.x25 = newBuf) (_hcs : CsAboveX27 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dirPutStringAtom.id + 0xd0#64) (pl.atomAddr dirPutStringAtom.id + 0xf8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
        ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (dirPtr + 8#64) .full newBuf ∗
        ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗ ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
        ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗ DirEntrySliceOwn A.Block newBuf .full changed ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (newCap - changed.length)) ∗
        A.Block newBuf (48 * newCap) ∗ ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block keyCap keyBuf .full nameBytes ∗
        RustVecU8Own A.Block valVecPtr .full valBytes)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ CsAboveX27 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame remStack ∗
        DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗ ptsToUninit valVecPtr 24) := by
  unfold ReachesAt
  obtain ⟨slotPtr, hslot_def⟩ : ∃ s, newBuf + BitVec.ofNat 64 (48 * changed.length) = s := ⟨_, rfl⟩
  have hslot_eq : slotPtr.toNat = newBuf.toNat + 48 * changed.length := by
    rw [← hslot_def, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hslot_next : slotPtr + 48#64 = newBuf + BitVec.ofNat 64 (48 * (changed.length + 1)) := by
    rw [← hslot_def, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (48 * changed.length % 2 ^ 64 + 48) % 2 ^ 64 = 48 * (changed.length + 1) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 48 * changed.length + 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 48 * (changed.length + 1) < 2 ^ 64)]; omega
  have hr : rb =
      { rb with
        sp := spFrame, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap, x21 := valVecPtr,
        x22 := dirPtr, x23 := BitVec.ofNat 64 nameBytes.length, x24 := BitVec.ofNat 64 changed.length, x25 := newBuf } := by
    cases rb; subst hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  rw [hr, hslot_def, show 48 * (newCap - changed.length) = 48 + 48 * (newCap - (changed.length + 1)) by omega,
      ptsToUninit_add (addr := slotPtr) (m := 48) (by omega), show slotPtr + BitVec.ofNat 64 48 = slotPtr + 48#64 from rfl,
      hslot_next, ptsToUninit_48_split slotPtr]
  sep_rw [rustVecU8Own_open_slice A.Block valVecPtr .full valBytes]
  sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
  sym_steps to 0xe8; rw [madd48_eq newBuf (by omega), hslot_def, add1_ofNat64 (by omega)]; sym_steps to 0xf8
  rw [leBytes128_append64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq slotPtr (BitVec.ofNat 64 keyCap) keyBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (slotPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
  rw [show slotPtr + 40#64 = (slotPtr + 24#64) + 16#64 by bv_omega]
  have hslot24_bnd : (slotPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, hslot_eq, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [rustVecU8Own_close_slice A.Block (by omega : slotPtr.toNat + 24 ≤ 2 ^ 64) hkLe hk63 hkNe0 hkCapBnd]
  sep_rw [rustVecU8Own_close_slice A.Block hslot24_bnd hvalLe hval63 hvalNe0 hvalCapBnd]
  refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (show (RustVecU8Own A.Block slotPtr .full nameBytes ∗ RustVecU8Own A.Block (slotPtr + 24#64) .full valBytes) =
    DirEntrySliceOwn A.Block slotPtr .full [(nameBytes, valBytes)] by simp [DirEntrySliceOwn])]
  rw [← hslot_def]
  sep_rw [Entails.of_eq (dirEntrySliceOwn_append A.Block newBuf .full changed [(nameBytes, valBytes)] (by omega))]
  rw [← dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook]
  have hup_len : (dirUpsert changed nameBytes valBytes).length = changed.length + 1 := by
    rw [dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook, List.length_append, List.length_singleton]
  have hup_le : (dirUpsert changed nameBytes valBytes).length ≤ newCap := by rw [hup_len]; omega
  have hup_pos : newCap ≠ 0 := by omega
  rw [← hup_len]
  sep_rw [fold_dirOwn_nonempty A.Block hdir40 hup_le (by omega) h48_new63 hup_pos hnewNe hnewAl8 hnewBnd]
  sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

set_option maxHeartbeats 400000 in
theorem dir_put_string_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hgrowFresh : ∀ selfPtr oldPtr pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 pa sa))
    (hgrowGrow : ∀ selfPtr oldPtr oldCap bs pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs pa sa)) :
    AbiCallOk onExit (pl.atomAddr dirPutStringAtom.id) ctx
      (unifiedDirPutStringSpec A dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded dirPutStringAtom pl := Entails.trans hdirPut (by unfold CliStoresDirPutCtx; sep_cancel)
  have hven_c0 := hpl.no_veneers dirPutStringAtom.id 0xc0; have hven_118 := hpl.no_veneers dirPutStringAtom.id 0x118
  have h63 := max_malloc_req_lt_pow63
  have hmaxLe := A.maxReq_le
  let growReq := 48 * rawVecGrowOneCap changed.length
  let costP := Nat.max (A.allocPhys 192) (A.reallocPhys growReq)
  let costS := Nat.max (A.allocSlots 192) (A.reallocSlots growReq)
  let maxSt := Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  let stackTotal := 240 + maxSt
  let remStack := 144 + maxSt
  have hm_le : 112 + A.allocStackNeed ≤ remStack :=
    Nat.add_le_add (by decide : 112 ≤ 144) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _))
  have hr_le : 112 + A.reallocStackNeed ≤ remStack :=
    Nat.add_le_add (by decide : 112 ≤ 144)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _)))
  have hf_le : A.freeStackNeed ≤ remStack :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right 64 _) (Nat.le_add_left _ 144)))
  have hf_tot : A.freeStackNeed ≤ stackTotal :=
    Nat.le_trans hf_le (Nat.add_le_add_right (by decide : 144 ≤ 240) _)
  have hst_eq : 144 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)) + 96 =
      240 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) := by
    change 144 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) + 96 = _; omega
  have hst_eq2 : 96 + remStack =
      240 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) := by
    dsimp +zetaDelta only [remStack, maxSt]; omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [unifiedDirPutStringSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hgrowMax, hphys, hslots⟩ => ?_; subst hx0 hx1 hx2
  rw [show 240 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) = 96 + remStack by
    dsimp +zetaDelta only [remStack, maxSt]; omega]
  sep_rw [Entails.of_eq (by unfold DirOwn; rfl : DirOwn A.Block rb0.x0 pathPtr pathLen .full changed = _)]
  simp only [↓reduceIte]; sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  sep_rw [rustVecU8Own_open_slice A.Block rb0.x1 .full nameBytes]
  sym_open_inv as ⟨keyCap, keyBuf, _, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x1 (BitVec.ofNat 64 keyCap) keyBuf)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 changed.length))]
  sym_stack_alloc 96; let spFrame := rb0.sp - 96#64
  have hsp_al : spFrame.toNat % 16 = 0 := by
    dsimp +zetaDelta only [spFrame]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 96 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 96) % 16 = 0; omega
  sym_steps to 0x30
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x1 (BitVec.ofNat 64 keyCap) keyBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 changed.length)).symm]
  rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
  refine reaches_forget_vecHdr24 rb0.x1 _ _ _ (by sep_frame; exact Entails.rfl) ?_
  cases hlook : dirLookup changed nameBytes with
  | some oldVal =>
    rcases changed with _ | ⟨kv, rest⟩
    · simp [dirLookup] at hlook
    · have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
      have hcapPos : cap ≠ 0 := by simp at hchLe; omega
      simp only [hcapPos, ↓reduceIte]
      have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; omega
      sym_steps to 0x50
      rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
      sym_bind_regs rbLoop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_scan_hit A hpl hcode hbcmp spFrame physAvail slotsAvail remStack hsp_al hf_le
          rb0 keyBuf rb0.x2 rb0.x0 bufPtr keyCap (kv :: rest).length nameBytes valBytes oldVal (by omega) hkSliceBnd
          kv rest bufPtr rbLoop hlook (by omega) h48ch
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by dsimp +zetaDelta only [rbLoop]; rfl, by prove_dir_cs⟩) ?_
      sym_open_inv as ⟨rbHit, hspHit, hx19Hit, hx20Hit, hcsHit⟩
      rw [← dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
      sep_rw [fold_dirOwn_nonempty A.Block hdir40 (by rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]; exact hchLe)
        hcap63 h48cap63 hcapPos hbufNe hbufAl8 hbufBnd]
      rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
      have hrHit : rbHit = { rbHit with sp := rb0.sp - 96#64, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap } := by
        (try dsimp +zetaDelta only [spFrame] at hspHit); cases rbHit; subst hspHit hx19Hit hx20Hit; rfl
      (try dsimp +zetaDelta only [spFrame]); rw [hrHit]
      by_cases hkCap0 : keyCap = 0
      · subst hkCap0; have hn0 : nameBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hn0; simp only [VecU8Tail, ↓reduceIte, ptsTo_nil]; sym_steps to 0x110; sym_stack_free
        (try rw [hst_eq]); (try rw [hst_eq2]); unpack_dir_cs hcsHit; sym_ret
        sep_rw [A.Heap_mono (Nat.sub_le physAvail costP) (Nat.sub_le slotsAvail costS)]; sep_frame
      · have hk_ne0 : (BitVec.ofNat 64 keyCap == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz; exact hkCap0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
        refine reaches_forget_vec_tail hkCap0 hkLe (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0xc0; sym_stack_free
        (try rw [hst_eq]); (try rw [hst_eq2]); sym_step; sym_bind_regs rbTail
        refine Reaches.mono_post (fun _ => ?_)
          (reaches_finish_tail_dealloc_gen
            (R := DirOwn A.Block rb0.x0 pathPtr pathLen .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗
              ptsToUninit rb0.x1 24 ∗ ptsToUninit rb0.x2 24)
            A rb0 rbTail keyBuf keyCap physAvail slotsAvail
            (240 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)))
            hsp0 hf_tot rfl (by prove_dir_cs) ⟨hkNe0, rfl⟩ (by sep_cancel))
        refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
        sep_rw [A.Heap_mono (Nat.sub_le physAvail costP) (Nat.sub_le slotsAvail costS)]; sep_cancel
  | none =>
    let P_dir : SepProp := if cap = 0 then emp else DirEntrySliceOwn A.Block bufPtr .full changed ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗ A.Block bufPtr (48 * cap)
    sym_bind_regs rbAt30
    have hstep_c4 : ReachesAt onExit (pl.atomAddr dirPutStringAtom.id + 0x30#64) (pl.atomAddr dirPutStringAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rbAt30 ∗ StackBelow spFrame remStack ∗ P_dir ∗ ptsTo keyBuf .full nameBytes)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = keyBuf ∧ rb'.x20 = BitVec.ofNat 64 keyCap ∧
            rb'.x21 = rb0.x2 ∧ rb'.x22 = rb0.x0 ∧ rb'.x23 = BitVec.ofNat 64 nameBytes.length ∧
            rb'.x24 = BitVec.ofNat 64 changed.length ∧ rb'.x25 = bufPtr ∧ CsAboveX27 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ P_dir ∗ ptsTo keyBuf .full nameBytes) := by
      unfold ReachesAt
      rcases changed with _ | ⟨kv, rest⟩
      · dsimp +zetaDelta only [rbAt30]; simp only [List.length_nil] at *; sym_steps to 0xc4; sym_bind_regs rbCur
        sym_pack_post [rbCur]; prove_dir_cs
      · have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
        have hcapPos : cap ≠ 0 := by simp at hchLe; omega
        dsimp +zetaDelta only [P_dir, rbAt30]; simp only [hcapPos, ↓reduceIte]
        have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; omega
        sym_steps to 0x50
        rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
        sym_bind_regs rbLoop
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (put_str_scan_miss A hpl hcode hbcmp spFrame remStack hsp_al rb0 keyBuf rb0.x2 rb0.x0 bufPtr keyCap
            (kv :: rest).length nameBytes (by omega) hkSliceBnd kv rest bufPtr rbLoop hlook (by omega) h48ch
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              by dsimp +zetaDelta only [rbLoop]; rfl, by prove_dir_cs⟩) ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hx21', hx22', hx23', hx24', hx25', hcs'⟩
        sym_pack_post [rb']
    refine reaches_bind_framed (by dsimp +zetaDelta only [P_dir, spFrame]; sep_frame; exact Entails.rfl) hstep_c4 ?_
    dsimp +zetaDelta only [P_dir]
    sym_open_inv as ⟨rbC4, hspC4, hx19C4, hx20C4, hx21C4, hx22C4, hx23C4, hx24C4, hx25C4, _hcsC4⟩
    have hrC4 : rbC4 =
        { rbC4 with
          sp := rb0.sp - 96#64, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap,
          x21 := rb0.x2, x22 := rb0.x0, x23 := BitVec.ofNat 64 nameBytes.length,
          x24 := BitVec.ofNat 64 changed.length, x25 := bufPtr } := by
      cases rbC4; (try dsimp +zetaDelta only [spFrame] at hspC4)
      dsimp only at hspC4 hx19C4 hx20C4 hx21C4 hx22C4 hx23C4 hx24C4 hx25C4
      rw [hspC4, hx19C4, hx20C4, hx21C4, hx22C4, hx23C4, hx24C4, hx25C4]
    rw [hrC4]
    by_cases hfull : changed.length = cap
    · by_cases hcap0 : cap = 0
      · subst hcap0; have hnil : changed = [] := List.eq_nil_of_length_eq_zero hfull
        subst hnil; simp only [List.length_nil, ↓reduceIte]; sym_steps to 0x118
        have hp192 : A.allocPhys 192 ≤ physAvail := Nat.le_trans (Nat.le_max_left _ _) hphys
        have hs192 : A.allocSlots 192 ≤ slotsAvail := Nat.le_trans (Nat.le_max_left _ _) hslots
        sym_call (hgrowFresh rb0.x0 bufPtr physAvail slotsAvail)
        sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_steps to 0xd0; sym_bind_regs rbD0
        have hp_m : physAvail - costP ≤ physAvail - A.allocPhys (48 * 4) := by
          have : A.allocPhys (48 * 4) ≤ costP := Nat.le_max_left _ _; omega
        have hs_m : slotsAvail - costS ≤ slotsAvail - A.allocSlots (48 * 4) := by
          have : A.allocSlots (48 * 4) ≤ costS := Nat.le_max_left _ _; omega
        sep_rw [A.Heap_mono hp_m hs_m]
        have happ := put_str_append_at_d0 A hcode spFrame remStack hsp_al rb0 rbD0 rb0.x0 pathPtr rb0.x2 keyBuf newBuf
          pathLen keyCap 4 [] nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd (by decide) (by decide) hnewNe (by omega) (by omega) hlook
          rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rbD0]; prove_dir_cs)
        simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
          show DirEntrySliceOwn A.Block newBuf .full [] = emp from rfl, emp_sepConj] at happ
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_
        sym_open_inv as ⟨rbF8, hspF8, hcsF8⟩
        have hrF8 : rbF8 = { rbF8 with sp := rb0.sp - 96#64 } := by
          (try dsimp +zetaDelta only [spFrame] at hspF8); cases rbF8; subst hspF8; rfl
        (try dsimp +zetaDelta only [spFrame]); rw [hrF8]; sym_steps to 0x110; sym_stack_free
        (try rw [hst_eq]); (try rw [hst_eq2]); unpack_dir_cs hcsF8
        dsimp +zetaDelta only [costP, costS, growReq, List.length]; sym_ret
      · simp only [hcap0, ↓reduceIte, hfull]
        sep_rw [dirEntrySliceOwn_to_hdrs A.Block bufPtr changed (by omega)]; sym_open_inv as ⟨hs, hhs_len⟩
        have hhdr_len : (dirEntryHdrBytes hs).length = 48 * cap := by rw [dirEntryHdrBytes_len, hhs_len, hfull]
        rw [show 48 * (cap - cap) = 48 * cap - (dirEntryHdrBytes hs).length by rw [hhdr_len]; omega]
        sep_rw [Entails.of_eq (show ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * cap)) (48 * cap - (dirEntryHdrBytes hs).length) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 (dirEntryHdrBytes hs).length) (48 * cap - (dirEntryHdrBytes hs).length) by rw [hhdr_len])]
        sym_steps to 0x118
        have hgrowMax' : 48 * rawVecGrowOneCap cap ≤ A.maxReq := by rwa [hfull] at hgrowMax
        have hpGrow : A.reallocPhys (48 * rawVecGrowOneCap cap) ≤ physAvail := by
          have := Nat.le_trans (Nat.le_max_right _ _) hphys; rwa [hfull] at this
        have hsGrow : A.reallocSlots (48 * rawVecGrowOneCap cap) ≤ slotsAvail := by
          have := Nat.le_trans (Nat.le_max_right _ _) hslots; rwa [hfull] at this
        sym_call (hgrowGrow rb0.x0 bufPtr cap (dirEntryHdrBytes hs) physAvail slotsAvail)
        sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_steps to 0xd0; sym_bind_regs rbD0
        let newCap := rawVecGrowOneCap cap
        have hnewCap_ge : changed.length + 1 ≤ newCap := by
          dsimp +zetaDelta only [newCap, rawVecGrowOneCap]; rw [hfull]; change cap + 1 ≤ max (2 * cap) 4; omega
        have hnewBnd2 : newBuf.toNat + 48 * newCap ≤ 2 ^ 64 := hnewBnd
        rw [hhdr_len, show 48 * newCap - 48 * cap = 48 * (newCap - changed.length) by rw [hfull]; omega]
        sep_rw [dirEntrySliceOwn_of_hdrs A.Block newBuf hs changed hhs_len (by omega)]
        have hp_m : physAvail - costP ≤ physAvail - A.reallocPhys (48 * rawVecGrowOneCap cap) + A.freeRefund (48 * cap) := by
          have : A.reallocPhys (48 * rawVecGrowOneCap cap) ≤ costP := by
            dsimp +zetaDelta only [costP, growReq]; rw [hfull]; exact Nat.le_max_right _ _
          omega
        have hs_m : slotsAvail - costS ≤ slotsAvail - A.reallocSlots (48 * rawVecGrowOneCap cap) := by
          have : A.reallocSlots (48 * rawVecGrowOneCap cap) ≤ costS := by
            dsimp +zetaDelta only [costS, growReq]; rw [hfull]; exact Nat.le_max_right _ _
          omega
        sep_rw [A.Heap_mono hp_m hs_m]
        have h48_new63 : 48 * newCap < 2 ^ 63 := by dsimp +zetaDelta only [newCap]; omega
        have happ := put_str_append_at_d0 A hcode spFrame remStack hsp_al rb0 rbD0 rb0.x0 pathPtr rb0.x2 keyBuf newBuf
          pathLen keyCap newCap changed nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd hnewCap_ge
          h48_new63 hnewNe (by omega) hnewBnd2 hlook
          rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rbD0]; rw [hfull]) rfl (by dsimp +zetaDelta only [rbD0]; prove_dir_cs)
        (try simp only [hfull] at happ); refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_
        sym_open_inv as ⟨rbF8, hspF8, hcsF8⟩
        have hrF8 : rbF8 = { rbF8 with sp := rb0.sp - 96#64 } := by
          (try dsimp +zetaDelta only [spFrame] at hspF8); cases rbF8; subst hspF8; rfl
        (try dsimp +zetaDelta only [spFrame]); rw [hrF8]; sym_steps to 0x110; sym_stack_free
        (try rw [hst_eq]); (try rw [hst_eq2]); unpack_dir_cs hcsF8
        rw [hfull]; sym_ret
    · have hcapPos : cap ≠ 0 := by omega
      simp only [hcapPos, ↓reduceIte]
      have hne_cap : (BitVec.ofNat 64 changed.length == BitVec.ofNat 64 cap) = false := by
        rw [Bool.eq_false_iff]; intro heq; exact hfull ((ofNat64_inj (by omega) (by omega)).mp heq)
      sym_steps to 0xd0; sym_bind_regs rbD0; sep_rw [A.Heap_mono (Nat.sub_le physAvail costP) (Nat.sub_le slotsAvail costS)]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_append_at_d0 A hcode spFrame remStack hsp_al rb0 rbD0 rb0.x0 pathPtr rb0.x2 keyBuf bufPtr
          pathLen keyCap cap changed nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd (by omega) h48cap63 hbufNe hbufAl8 hbufBnd hlook
          rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rbD0]; prove_dir_cs)) ?_
      sym_open_inv as ⟨rbF8, hspF8, hcsF8⟩
      have hrF8 : rbF8 = { rbF8 with sp := rb0.sp - 96#64 } := by
        (try dsimp +zetaDelta only [spFrame] at hspF8); cases rbF8; subst hspF8; rfl
      (try dsimp +zetaDelta only [spFrame]); rw [hrF8]; sym_steps to 0x110; sym_stack_free
      (try rw [hst_eq]); (try rw [hst_eq2]); unpack_dir_cs hcsF8; sym_ret

theorem dir_put_string_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    AbiCallOk onExit (pl.atomAddr dirPutStringAtom.id) ctx
      (dirPutStringSpec m dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail) := by
  let A := CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr bs o pa sa => rust_realloc_in_runtime_ctx m ptr bs o pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
  refine AbiCallOk.conseq
    (spec := unifiedDirPutStringSpec A dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail)
    (by dsimp only [unifiedDirPutStringSpec, dirPutStringSpec, A, CliAllocIface.ofMallocng]
        change 240 + max 64 (max m.mallocStackNeed (max (max 64 m.reallocStackNeed) m.freeStackNeed)) ≤
          240 + max 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)); omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (dir_put_string_gen_ok A dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes physAvail slotsAvail hpl hdirPut
      (fun p1 p2 dq1 dq2 bs1 bs2 => hext.runtime.bcmp_ok p1 p2 dq1 dq2 bs1 bs2 hext.runtimeCtx)
      (fun s o pa sa => stores_grow_one_dir_entry_fresh_sym_ok m s o pa sa hpl hctx hext.runtimeCtx hext.mallocCtx)
      (fun s o oc bs pa sa => stores_grow_one_dir_entry_grow_sym_ok m s o oc bs pa sa hpl hctx hext.runtimeCtx hext.mallocCtx))

theorem dir_put_string_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    ∀ dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa,
      AbiCallOk onExit (pl.atomAddr dirPutStringAtom.id) ctx
        (dirPutStringSpec m dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa) :=
  fun dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa =>
    dir_put_string_atom_ok dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa hpl hctx hdirPut hext

/-! ## 2. `CsAboveX24` & `Dir::get` Scan-Loop Helpers -/

@[expose] def CsAboveX24 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp } rb

macro "prove_get_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX24] at *
   repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_, x24_eq := ?_, x25_eq := ?_,
            x26_eq := ?_, x27_eq := ?_, x28_eq := ?_, x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_,
            d10_eq := ?_, d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first | rfl | assumption | exact Eq.trans ‹_› ‹_› | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
         | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)) | simp))

macro "unpack_get_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX24] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

@[expose] def GetLoopRegs (rb0 : MachineRegs) (spFrame sretPtr dirPtr namePtr elemPtr : BitVec 64)
    (remCount nameLen : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spFrame ∧ rb.x19 = sretPtr ∧ rb.x20 = BitVec.ofNat 64 nameLen ∧ rb.x21 = dirPtr ∧
  rb.x22 = namePtr ∧ rb.x23 = elemPtr + 40#64 ∧ rb.x24 = BitVec.ofNat 64 (48 * remCount) ∧ CsAboveX24 rb0 rb

theorem getLoopRegs_subst {rb0 : MachineRegs} {spFrame sretPtr dirPtr namePtr elemPtr : BitVec 64}
    {remCount nameLen : Nat} {rb : MachineRegs}
    (h : GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr remCount nameLen rb) :
    rb =
      { rb with
        sp := spFrame, x19 := sretPtr, x20 := BitVec.ofNat 64 nameLen, x21 := dirPtr,
        x22 := namePtr, x23 := elemPtr + 40#64, x24 := BitVec.ofNat 64 (48 * remCount) } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩; cases rb; subst h1 h2 h3 h4 h5 h6 h7; rfl

theorem get_elem_mismatch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (dqDir dqName : Dfrac)
    (rb0 rb : MachineRegs) (sretPtr dirPtr namePtr elemPtr : BitVec 64) (remCount : Nat) (k nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hn_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) (hk_ne : k ≠ nameBytes)
    (hregs : GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr dirGetAtom.id + 0x50#64) (pl.atomAddr dirGetAtom.id + 0x44#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own m.Block elemPtr dqDir k ∗ ptsTo namePtr dqName nameBytes)
      (∃ₛ rb' : MachineRegs, ⌜GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr remCount nameBytes.length rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own m.Block elemPtr dqDir k ∗ ptsTo namePtr dqName nameBytes) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2; rw [getLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice m.Block elemPtr dqDir k]; sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven68 := hpl.no_veneers dirGetAtom.id 0x68; sym_steps; sym_branch hbne
  · sep_rw [rustVecU8Own_close_slice m.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
    sym_bind_regs rbCur; sym_pack_post [rbCur]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_get_cs⟩
  · have hlen_eq : k.length = nameBytes.length := by simp only [bne_eq_false_iff_eq] at hbne; exact (ofNat64_inj (by omega) (by omega)).mp (beq_iff_eq.mpr hbne)
    sym_steps
    have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = k.length ∧ k.length = nameBytes.length ∧
        kBuf.toNat + k.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hlen_eq.symm, hlen_eq, hkSliceBnd, hn_bnd⟩
    sym_call (hext.runtime.bcmp_ok kBuf namePtr dqDir dqName k nameBytes hext.runtimeCtx)
    refine reaches_pure_4th fun hiff => ?_; sym_branch hcbnz
    · sep_rw [rustVecU8Own_close_slice m.Block hk24 hkLe hk63 hkNe0 hkCapBnd]
      sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_get_cs⟩
    · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hk_ne (hiff.mp hcbnz)

theorem get_scan_miss {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (dqDir dqName : Dfrac)
    (rb0 : MachineRegs) (sretPtr dirPtr namePtr : BitVec 64) (nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hn_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = none → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr dirGetAtom.id + 0x50#64) (pl.atomAddr dirGetAtom.id + 0xa4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn m.Block elemPtr dqDir (kv :: rest) ∗ ptsTo namePtr dqName nameBytes)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = sretPtr ∧ rb'.x20 = BitVec.ofNat 64 nameBytes.length ∧
            rb'.x21 = dirPtr ∧ rb'.x22 = namePtr ∧ CsAboveX24 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn m.Block elemPtr dqDir (kv :: rest) ∗ ptsTo namePtr dqName nameBytes) := by
  intro (k, v) rest
  induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs
    unfold ReachesAt; dsimp only [dirLookup] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir k v [])]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (get_elem_mismatch hpl hcode hext spFrame remStack hsp_al dqDir dqName rb0 rb sretPtr dirPtr namePtr elemPtr
        1 k nameBytes hname63 hn_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2; rw [getLoopRegs_subst hregs1]
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir k v []).symm]
    sym_steps to 0xa4; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_get_cs
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩
    intro elemPtr rb hlook hbnd hlen63 hregs
    unfold ReachesAt
    rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes =
      if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir k v ((k2, v2) :: rest2))]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    simp only [hk_ne, ↓reduceIte] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (get_elem_mismatch hpl hcode hext spFrame remStack hsp_al dqDir dqName rb0 rb sretPtr dirPtr namePtr elemPtr
        ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hn_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2; rw [getLoopRegs_subst hregs1]
    sym_steps; sym_branch hbeq
    · exfalso; simp only [List.length_cons] at hlen63 hbeq
      have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
    · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd)
          (by simp only [List.length_cons] at hlen63 ⊢; omega)
          ⟨rfl, rfl, rfl, rfl, rfl,
            by dsimp +zetaDelta only [rbNext]; bv_omega,
            by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub,
            by prove_get_cs⟩) ?_
      sym_open_inv as ⟨rb', h1, h2, h3, h4, h5, hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir k v ((k2, v2) :: rest2)).symm]
      sym_pack_post [rb']

end LibsignalBinary.Proofs.Cli.StoresDir2
