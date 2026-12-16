/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecCommit1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecCommit

/-!
# `libsignal-cli` `Stores::commit` & Post-Commit `write_stdout` (`Cli.MainExecMain1`)

Proves single-`Dir` commit (`+0x8bc .. +0xad8`), full 8-`Dir` `Stores::commit` (`+0x8ac .. +0xf74`),
and the post-commit `write_stdout` + `out`/`stdin` buffer cleanup + exit `0` epilogue
(`+0xf74 .. +0xfc0 -> +0xb70`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain1

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Entails AbiCallOk CodeAtomLoaded RODataAtomLoaded MachineRegs
  StackBelow CalleeSavedPreserved Reaches emp ptsTo ptsToU64 ptsToUninit regsOwn fdCredit
  fsEntries stdoutStream pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono
  sepConj_mono_left sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirEntrySliceOwn DirOwn StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes oneTimePreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainDataCtx CliMainDataCtxPart1 CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges cliAllLoadedCtx_to_mainCore)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx write_stdout_sym_ok writeStdoutSpec_frameX16 writeStdoutSpec_frameX30)
open LibsignalBinary.Proofs.Cli.IoDefs (
  RustVecU8Buf readSavedFrame reaches_inspect_regs reaches_bupd_focus reaches_extract_pure reaches_dealloc_vec_buf
  rustVecU8Buf_zero_pure bv_add_nat64 out24_to_uninit readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.MainExecDefs (pubDirBytes CommitDirValid commitDirChanges totalStoresEntries
  commitStoresEntries CommitStoresValid CommitStoresValidBounded COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS COMMIT_PHYS COMMIT_SLOTS
  DirHeapOwn MainCalleeDeps MainSimdPreserved mainStackNeed)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (MainCstrBufOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props main_ret_exit_epilogue)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn vecHeapOwn_dealloc)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (CommitEnv CommitDirKeyOk reaches_bind_ctx
  getLsbD_63_false_of_lt FreeLoopRegs main_commit_free_dir_at_ac0_gen main_commit_dir_empty_loop_gen)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_rw2 reaches_ent1 reaches_forget_dirHdr40
  dirOwn_open_hdr4 main_commit_after_loop_a70_gen main_commit_dir_nonempty_loop_gen)
open LibsignalBinary.Generated.Cli (mainAtom cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom)

attribute [local simp]
  writeStdoutSpec_frameX16 writeStdoutSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Single-`Dir` Commit (`+0x8bc .. +0xad8`) & Full `Stores::commit` (`+0x8ac .. +0xf74`) -/

theorem rodata_extract {pl : LinkPlacement} {ctx : SepProp} (atom : ObjDataAtom)
    (bs : List (BitVec 8)) (hctx : ctx ⊢ RODataAtomLoaded atom pl)
    (hsub : 0 + bs.length ≤ atom.size := by decide) (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (htake : atom.bytes.take bs.length = bs := by decide) :
    (ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝) ∧
    (ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded bs) := by
  constructor
  · refine Entails.trans hctx (Entails.trans (roDataAtomLoaded_bounds atom pl) ?_)
    rw [← AtomSep.sepConj_emp (P := ⌜_⌝), ← AtomSep.sepConj_emp (P := ⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝)]
    exact pure_sepConj_elim_left fun ⟨_, hb⟩ => pure_sepConj_intro_left (by omega) Entails.rfl
  · have hsl := Entails.trans hctx (roDataAtomLoaded_extract_slice (off := 0) (len := bs.length) hsub hnorel hlen)
    dsimp only [List.drop] at hsl; rw [BitVec.add_zero, htake] at hsl; exact hsl

private theorem save_slots_repack (spF w0 w1 w2 w3 : BitVec 64) :
    (ptsTo (spF + 0x18#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsTo (spF + 0x28#64) .full (leBytes64 w2 ++ leBytes64 w3)) =
    (ptsTo (spF + 0x18#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x20#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (spF + 0x30#64) .full (leBytes64 w3)) := by
  rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]; dsimp only [ptsToU64]
  rw [show (spF + 0x18#64) + 8#64 = spF + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x20#64) + 8#64 = spF + 0x28#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x28#64) + 8#64 = spF + 0x30#64 by rw [BitVec.add_assoc]; rfl]
  simp only [AtomSep.sepConj_assoc]

private theorem dirHeapOwn_nil (block : BitVec 64 → Nat → SepProp) (dirCap : Nat) (bufPtr : BitVec 64) :
    DirHeapOwn block dirCap bufPtr [] ⊢
      if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ block bufPtr (48 * dirCap) := by
  unfold DirHeapOwn DirEntrySliceOwn
  apply pure_sepConj_elim_left; intro _
  by_cases hc : dirCap = 0 <;>
    simp only [hc, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      BitVec.add_zero, AtomSep.emp_sepConj] <;> exact Entails.rfl

private theorem dirHeapOwn_cons_open (block : BitVec 64 → Nat → SepProp)
    {dirCap : Nat} (hne : dirCap ≠ 0) (bufPtr : BitVec 64)
    (kv : List (BitVec 8) × List (BitVec 8)) (chRest : DirChanges) :
    DirHeapOwn block dirCap bufPtr (kv :: chRest) ⊢
      DirEntrySliceOwn block bufPtr .full (kv :: chRest) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: chRest).length))
        (48 * (dirCap - (kv :: chRest).length)) ∗
      block bufPtr (48 * dirCap) := by
  unfold DirHeapOwn; simp only [hne, ↓reduceIte]; exact pure_sepConj_elim_left fun _ => Entails.rfl

private theorem reaches_close_dirHeap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) {dirCap : Nat} (hne : dirCap ≠ 0) {bufPtr : BitVec 64}
    {kv : List (BitVec 8) × List (BitVec 8)} {chRest : DirChanges}
    (hp : (kv :: chRest).length ≤ dirCap ∧ dirCap < 2 ^ 63 ∧ 48 * dirCap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * dirCap ≤ 2 ^ 64)
    (hperm : P ⊢ (DirEntrySliceOwn block bufPtr .full (kv :: chRest) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: chRest).length))
        (48 * (dirCap - (kv :: chRest).length)) ∗
      block bufPtr (48 * dirCap)) ∗ Frame)
    (hcont : Reaches onExit pc (DirHeapOwn block dirCap bufPtr (kv :: chRest) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left Frame ?_)) hcont
  unfold DirHeapOwn; simp only [hne, ↓reduceIte]; exact pure_sepConj_intro_left hp Entails.rfl

private theorem lsl48_len {n : Nat} (hn : n ≤ 256) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = 3 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_shiftLeft, h2, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 4 = 16 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem cmn1_ne_zero {cap : Nat} (hc : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro hb; have htn : (BitVec.ofNat 64 cap + 1#64).toNat = 0 := congrArg BitVec.toNat hb
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; omega

private theorem commit_phys_def : COMMIT_PHYS = 6 * COMMIT_ENTRY_PHYS := rfl
private theorem commit_slots_def : COMMIT_SLOTS = 6 * COMMIT_ENTRY_SLOTS := rfl

@[expose] def CommitStoresKeyOk (KeyOk : Nat → List (BitVec 8) → Prop) (st : StoresState) : Prop :=
  CommitDirKeyOk KeyOk 0 st.identityOwn ∧ CommitDirKeyOk KeyOk 10 st.identityPeers ∧
  CommitDirKeyOk KeyOk 15 st.signed ∧ CommitDirKeyOk KeyOk 23 st.kyberOneTime ∧
  CommitDirKeyOk KeyOk 26 st.kyberLastResort ∧ CommitDirKeyOk KeyOk 17 st.oneTime ∧
  CommitDirKeyOk KeyOk 8 st.sessions ∧ CommitDirKeyOk KeyOk 6 st.pubDir

set_option maxHeartbeats 400000 in
private theorem main_commit_one_dir_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 : MachineRegs} (rb : MachineRegs) {cstrBufPtr storesBase : BitVec 64}
    (dirPtr pathPtr : BitVec 64) (idx : Nat) {pairsLen : Nat} (pathLen pa sa : Nat)
    {dirBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry} {changed : DirChanges}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hidx : idx < 8) (hdir : storesBase + BitVec.ofNat 64 idx * 40#64 = dirPtr)
    (hlen_le : changed.length ≤ 256)
    (hpath : (pathLen = 0 ∧ dirBytes = []) ∨
      (1 ≤ dirBytes.length ∧ dirBytes.length ≤ 32 ∧ pathLen = dirBytes.length ∧
        (ctx ⊢ ⌜pathPtr.toNat + dirBytes.length ≤ 2 ^ 64⌝) ∧ (ctx ⊢ ptsTo pathPtr .discarded dirBytes)))
    (hval : CommitDirValid dirBytes entries changed) (hkeys : CommitDirKeyOk E.KeyOk dirBytes.length changed)
    (hphys : changed.length * E.entryPhys ≤ pa) (hslots : changed.length * E.entrySlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h23 : rb.x23 = BitVec.ofNat 64 idx) (h24 : rb.x24 = BitVec.ofNat 64 pairsLen)
    (h25 : rb.x25 = storesBase) (h26 : rb.x26 = 40#64)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x23 = BitVec.ofNat 64 (idx + 1) → rb'.x24 = BitVec.ofNat 64 pairsLen →
      rb'.x25 = storesBase → rb'.x26 = 40#64 → rb'.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
          fsEntries .full (commitDirChanges dirBytes entries changed) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
          ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ptsToUninit dirPtr 40 ∗
          E.alloc.Heap (pa - changed.length * E.entryPhys) (sa - changed.length * E.entrySlots) ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x8bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
        fsEntries .full entries ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        DirOwn E.alloc.Block dirPtr pathPtr pathLen .full changed ∗
        E.alloc.Heap pa sa ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono_left _ (dirOwn_open_hdr4 E.alloc.Block dirPtr pathPtr pathLen changed)))))))))) ?_
  sym_open_inv as ⟨dirCap, bufPtr, hle_cap, hc63, h48, hbuf_nz, hbuf_al, hbuf_bnd⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x23 := BitVec.ofNat 64 idx,
              x24 := BitVec.ofNat 64 pairsLen, x25 := storesBase, x26 := 40#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h23 h24 h25 h26 h29 ⊢; subst hsp h19 h23 h24 h25 h26 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 2
  rw [hdir, bv_add_nat64 (a := idx) (b := 1) (by omega)]
  sym_steps 2; sym_branch hbr_cmn
  · exact absurd (beq_iff_eq.mp hbr_cmn) (cmn1_ne_zero hc63)
  · sym_steps 1; sym_branch hbr_empty
    · have hch_nil : changed = [] :=
        List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hbr_empty)
      subst hch_nil
      refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap)
        bufPtr 0#64 pathPtr (BitVec.ofNat 64 pathLen) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_ent1 (dirHeapOwn_nil E.alloc.Block dirCap bufPtr) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbAc hrbAc => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbAc ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
          (if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ E.alloc.Block bufPtr (48 * dirCap)) ∗
          E.alloc.Heap pa sa ∗ (openatCap ∗ fsEntries .full entries ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
            ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ptsToUninit dirPtr 40 ∗ rest))
        (by sep_perm) ?_
      have hregsAc : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr (idx + 1) pairsLen dirCap storesBase rbAc := by
        rw [hrbAc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
      exact main_commit_free_dir_at_ac0_gen E hsp0_al hsp0_bnd hc63 hbuf_nz hregsAc
        (fun rb' hsp' h19' h23' h24' h25' h26' h29' hsimd' => by
          have hk' := hk rb' hsp' h19' h23' h24' h25' h26' h29' hsimd'
          rw [List.length_nil, Nat.zero_mul, Nat.zero_mul, Nat.sub_zero, Nat.sub_zero] at hk'
          exact Reaches.mono_pre (by sep_perm) hk')
    · cases hc_eq : changed with
      | nil => exfalso; subst hc_eq; simp at hbr_empty
      | cons kv chRest =>
        subst hc_eq
        have hlen_pos : 1 ≤ (kv :: chRest).length := by simp
        have hcap_ne : dirCap ≠ 0 := by omega
        have hu32 : ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 =
            (ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 16 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x28#64) 16) := by
          rw [AtomSep.ptsToUninit_add (m := 16) (n := 16) (by decide), BitVec.add_assoc]; rfl
        sym_steps 3; sym_branch hbr_plen0
        · rcases hpath with ⟨hplen0, hdir_nil⟩ | ⟨hd_pos, _, hplen_eq, _, _⟩
          · subst hplen0 hdir_nil; rw [hu32]; sym_steps 3
            refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap)
              bufPtr (BitVec.ofNat 64 (kv :: chRest).length) pathPtr 0#64 (by sep_frame; exact Entails.rfl) ?_
            refine reaches_ent1 (dirHeapOwn_cons_open E.alloc.Block hcap_ne bufPtr kv chRest)
              (by sep_frame; exact Entails.rfl) ?_
            refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbE0 hrbE0 => ?_
            refine reaches_ent1 (A := ctx) Entails.rfl (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bind_ctx
              (main_commit_dir_empty_loop_gen E hsp0_al hsp0_bnd kv chRest bufPtr entries pa sa rbE0
                hlen_le (by omega) hval hkeys hphys hslots (by rw [hrbE0]) (by rw [hrbE0]) (by rw [hrbE0])
                (by rw [hrbE0]) (by rw [hrbE0]) (by rw [hrbE0]; exact lsl48_len hlen_le)
                (by rw [hrbE0]) (by rw [hrbE0]; exact hsimd))
              (by sep_frame; exact Entails.rfl) ?_
            sym_open_inv as ⟨rbA7, hsp7, h197, h207, h247, h297, hsimd7⟩
            refine reaches_rw2 (save_slots_repack (rb0.sp - 1248#64) (BitVec.ofNat 64 dirCap)
              bufPtr storesBase (BitVec.ofNat 64 (idx + 1))) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_close_dirHeap E.alloc.Block hcap_ne ⟨hle_cap, hc63, h48, hbuf_nz, hbuf_al, hbuf_bnd⟩
              (by sep_frame; exact Entails.rfl) ?_
            refine Reaches.mono_pre
              (P' := ctx ∗ regsOwn rbA7 ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
                ptsTo ((rb0.sp - 1248#64) + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
                ptsTo ((rb0.sp - 1248#64) + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 storesBase) ∗
                ptsTo ((rb0.sp - 1248#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
                DirHeapOwn E.alloc.Block dirCap bufPtr (kv :: chRest) ∗
                E.alloc.Heap (pa - (kv :: chRest).length * E.entryPhys) (sa - (kv :: chRest).length * E.entrySlots) ∗
                (openatCap ∗ fsEntries .full (commitDirChanges [] entries (kv :: chRest)) ∗
                  ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
                  ptsToUninit dirPtr 40 ∗ rest))
              (by sep_perm) ?_
            exact main_commit_after_loop_a70_gen E hsp0_al hsp0_bnd hlen_pos hlen_le hsp7 h197 h207 h247 h297 hsimd7
              (fun rb' hsp' h19' h23' h24' h25' h26' h29' hsimd' =>
                Reaches.mono_pre (by sep_perm) (hk rb' hsp' h19' h23' h24' h25' h26' h29' hsimd'))
          · subst hplen_eq; exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_plen0) (by omega)
        · rcases hpath with ⟨hplen0, _⟩ | ⟨hd_pos, hd_le, hplen_eq, hctx_pbnd, hctx_pbytes⟩
          · exfalso; subst hplen0; simp at hbr_plen0
          · subst hplen_eq
            refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) hctx_pbnd) fun hpath_bnd => ?_
            sym_branch hbr_tbnz
            · exfalso; rw [getLsbD_63_false_of_lt (by omega)] at hbr_tbnz; simp at hbr_tbnz
            · have hu16 : ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 =
                  (ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 8 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8) := by
                rw [AtomSep.ptsToUninit_add (m := 8) (n := 8) (by decide), BitVec.add_assoc]; rfl
              rw [hu32, hu16]; sym_steps 5
              refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap)
                bufPtr (BitVec.ofNat 64 (kv :: chRest).length) pathPtr (BitVec.ofNat 64 dirBytes.length)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_ent1 (dirHeapOwn_cons_open E.alloc.Block hcap_ne bufPtr kv chRest)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbN0 hrbN0 => ?_
              refine reaches_ent1 (A := ctx) Entails.rfl (by sep_frame; exact Entails.rfl) ?_
              refine reaches_bind_ctx
                (main_commit_dir_nonempty_loop_gen E hsp0_al hsp0_bnd hd_pos hd_le hpath_bnd hctx_pbytes
                  kv chRest bufPtr entries pa sa rbN0 hlen_le (by omega) hval hkeys hphys hslots
                  ⟨by rw [hrbN0], by rw [hrbN0], by rw [hrbN0], by rw [hrbN0], by rw [hrbN0],
                   by rw [hrbN0], by rw [hrbN0]; exact hsimd⟩
                  (by rw [hrbN0]; exact lsl48_len hlen_le) (by rw [hrbN0]))
                (by sep_frame; exact Entails.rfl) ?_
              sym_open_inv as ⟨rbA7, hregs7⟩; rcases hregs7 with ⟨hsp7, h197, h207, h247, _, h297, hsimd7⟩
              refine reaches_forget_ptsTo ((rb0.sp - 1248#64) + 0x40#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
              refine reaches_merge_uninit ((rb0.sp - 1248#64) + 0x40#64) 8 8 (by decide)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_rw2 (save_slots_repack (rb0.sp - 1248#64) (BitVec.ofNat 64 dirCap)
                bufPtr storesBase (BitVec.ofNat 64 (idx + 1))) (by sep_frame; exact Entails.rfl) ?_
              refine reaches_close_dirHeap E.alloc.Block hcap_ne ⟨hle_cap, hc63, h48, hbuf_nz, hbuf_al, hbuf_bnd⟩
                (by sep_frame; exact Entails.rfl) ?_
              refine Reaches.mono_pre
                (P' := ctx ∗ regsOwn rbA7 ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 storesBase) ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
                  DirHeapOwn E.alloc.Block dirCap bufPtr (kv :: chRest) ∗
                  E.alloc.Heap (pa - (kv :: chRest).length * E.entryPhys) (sa - (kv :: chRest).length * E.entrySlots) ∗
                  (openatCap ∗ fsEntries .full (commitDirChanges dirBytes entries (kv :: chRest)) ∗
                    ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
                    ptsToUninit dirPtr 40 ∗ rest))
                (by sep_perm) ?_
              exact main_commit_after_loop_a70_gen E hsp0_al hsp0_bnd hlen_pos hlen_le hsp7 h197 h207 h247 h297 hsimd7
                (fun rb' hsp' h19' h23' h24' h25' h26' h29' hsimd' =>
                  Reaches.mono_pre (by sep_perm) (hk rb' hsp' h19' h23' h24' h25' h26' h29' hsimd'))

private theorem step_ad8_lt7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {nextIdx : Nat} {rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl) (hne : BitVec.ofNat 64 nextIdx != 8#64 := by decide)
    (hx23 : rb.x23 = BitVec.ofNat 64 nextIdx) (hsm : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb.sp → rb'.x19 = rb.x19 → rb'.x23 = BitVec.ofNat 64 nextIdx →
      rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x29 = rb.x29 →
      MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x8bc#64) (ctx ∗ regsOwn rb' ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64) (ctx ∗ regsOwn rb ∗ rest) post := by
  have heq : rb = { rb with x23 := BitVec.ofNat 64 nextIdx } := by cases rb; dsimp only at hx23 ⊢; subst hx23; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn heq]; clear heq
  sym_steps 1; sym_branch hbr
  refine reaches_inspect_regs fun rb' hrb' => hk rb' (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by unfold MainSimdPreserved at hsm ⊢; rw [hrb']; exact hsm)

private theorem reaches_ctx_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx tail : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ A ∗ B ∗ tail) post) :
    Reaches onExit pc (A ∗ B ∗ ctx ∗ tail) post :=
  Reaches.mono_pre (by sep_perm) h

private theorem reaches_perm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P' post) (hp : P ⊢ P') : Reaches onExit pc P post :=
  Reaches.mono_pre hp h

private theorem reaches_merge_uninit_8x40 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (_hbnd : p.toNat + 320 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
      ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗
      ptsToUninit (p + 240#64) 40 ∗ ptsToUninit (p + 280#64) 40) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit p 320 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have heq : (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
      ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗
      ptsToUninit (p + 240#64) 40 ∗ ptsToUninit (p + 280#64) 40) = ptsToUninit p 320 := by
    rw [AtomSep.ptsToUninit_add (addr := p) (m := 40) (n := 280) (by omega),
        AtomSep.ptsToUninit_add (addr := p + 40#64) (m := 40) (n := 240) (by bv_omega),
        show (p + 40#64) + 40#64 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := p + 80#64) (m := 40) (n := 200) (by bv_omega),
        show (p + 80#64) + 40#64 = p + 120#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := p + 120#64) (m := 40) (n := 160) (by bv_omega),
        show (p + 120#64) + 40#64 = p + 160#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := p + 160#64) (m := 40) (n := 120) (by bv_omega),
        show (p + 160#64) + 40#64 = p + 200#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := p + 200#64) (m := 40) (n := 80) (by bv_omega),
        show (p + 200#64) + 40#64 = p + 240#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := p + 240#64) (m := 40) (n := 40) (by bv_omega),
        show (p + 240#64) + 40#64 = p + 280#64 by rw [BitVec.add_assoc]; rfl]
  rw [heq] at hperm; exact Reaches.mono_pre hperm hcont

set_option maxHeartbeats 400000 in
/-- Allocator-parametric `Stores::commit` (`+0x8ac .. +0xf74`) across all 8 `Dir`s (`0..7`) over
any `CommitEnv` (`MallocngIface` or pooled `.gib2` `DeserHeap0`), charging exact per-entry cost
`totalStoresEntries st' * E.entryPhys` / `totalStoresEntries st' * E.entrySlots`. -/
theorem main_stores_commit_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 rb : MachineRegs} {cstrBufPtr : BitVec 64} {pairsLen pa sa maxEntries : Nat}
    {entries : FsPath → Option FsEntry} {st' : StoresState} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hval : CommitStoresValidBounded maxEntries entries st')
    (hdir_le : st'.identityOwn.length ≤ 256 ∧ st'.identityPeers.length ≤ 256 ∧
      st'.signed.length ≤ 256 ∧ st'.kyberOneTime.length ≤ 256 ∧
      st'.kyberLastResort.length ≤ 256 ∧ st'.oneTime.length ≤ 256 ∧
      st'.sessions.length ≤ 256 ∧ st'.pubDir.length ≤ 256)
    (hkeys : CommitStoresKeyOk E.KeyOk st')
    (hphys : totalStoresEntries st' * E.entryPhys ≤ pa) (hslots : totalStoresEntries st' * E.entrySlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairsLen) (h25 : rb.x25 = (rb0.sp - 1248#64) + 0x1c8#64)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x22 = 0#64 → rb'.x24 = BitVec.ofNat 64 pairsLen → rb'.x29 = rb0.sp - 96#64 →
      MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xf74#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
          fsEntries .full (commitStoresEntries entries st') ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x1c8#64) 320 ∗
          ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          E.alloc.Heap (pa - totalStoresEntries st' * E.entryPhys) (sa - totalStoresEntries st' * E.entrySlots) ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x8ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
        fsEntries .full entries ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗
        StoresOwn pl E.alloc.Block ((rb0.sp - 1248#64) + 0x1c8#64) .full st' ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ E.alloc.Heap pa sa ∗ rest) post := by
  have hrm := cliAllLoadedCtx_to_mainCore E.hctx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  have hmd1 : ctx ⊢ CliMainDataCtxPart1 pl :=
    Entails.trans hrm (by unfold CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)
  have hr1 := rodata_extract Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom identitiesDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr2 := rodata_extract Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom signedPreKeysDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr3 := rodata_extract Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom oneTimeKyberDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr4 := rodata_extract Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom lastResortKyberDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr5 := rodata_extract Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom oneTimePreKeysDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr6 := rodata_extract Generated.Cli.cst8Atom sessionsDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr7 := rodata_extract Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom pubDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  rcases hval with ⟨_, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩
  rcases hdir_le with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩
  rcases hkeys with ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩
  dsimp only [totalStoresEntries] at hphys hslots ⊢
  simp only [Nat.add_mul] at hphys hslots ⊢
  unfold StoresOwn; sym_open_inv as ⟨hstores_bnd⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x24 := BitVec.ofNat 64 pairsLen,
              x25 := (rb0.sp - 1248#64) + 0x1c8#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h24 h25 h29 ⊢; subst hsp h19 h24 h25 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 4
  refine reaches_forget_ptsTo ((rb0.sp - 1248#64) + 0x58#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r0 hr0 => reaches_ctx_front ?_
  refine reaches_perm
    (main_commit_one_dir_gen E r0 (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen) (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      ((rb0.sp - 1248#64) + 0x1c8#64) 1#64 0 0 pa sa hsp0_al hsp0_bnd (by decide) (by simp) hl0 (.inl ⟨rfl, rfl⟩) hv0 hk0
      (by omega) (by omega)
      (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0]; rfl) (by rw [hr0])
      (by rw [hr0]; exact hsimd) fun r1 hs1 h19_1 h23_1 h24_1 h25_1 h26_1 h29_1 hsm1 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_1 hsm1 fun r1' hs1' h19_1' h23_1' h24_1' h25_1' h26_1' h29_1' hsm1' => ?_
  refine reaches_perm
    (main_commit_one_dir_gen E r1' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen) (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 1 10
      (pa - st'.identityOwn.length * E.entryPhys) (sa - st'.identityOwn.length * E.entrySlots)
      hsp0_al hsp0_bnd (by decide) rfl hl1 (.inr ⟨by decide, by decide, by decide, hr1.1, hr1.2⟩) hv1 hk1
      (by omega) (by omega)
      (hs1'.trans hs1) (h19_1'.trans h19_1) h23_1' (h24_1'.trans h24_1) (h25_1'.trans h25_1) (h26_1'.trans h26_1) (h29_1'.trans h29_1) hsm1'
      fun r2 hs2 h19_2 h23_2 h24_2 h25_2 h26_2 h29_2 hsm2 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_2 hsm2 fun r2' hs2' h19_2' h23_2' h24_2' h25_2' h26_2' h29_2' hsm2' => ?_
  refine reaches_perm
    (main_commit_one_dir_gen E r2' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen) (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 2 15
      (pa - st'.identityOwn.length * E.entryPhys - st'.identityPeers.length * E.entryPhys)
      (sa - st'.identityOwn.length * E.entrySlots - st'.identityPeers.length * E.entrySlots)
      hsp0_al hsp0_bnd (by decide) rfl hl2 (.inr ⟨by decide, by decide, by decide, hr2.1, hr2.2⟩) hv2 hk2
      (by omega) (by omega)
      (hs2'.trans hs2) (h19_2'.trans h19_2) h23_2' (h24_2'.trans h24_2) (h25_2'.trans h25_2) (h26_2'.trans h26_2) (h29_2'.trans h29_2) hsm2'
      fun r3 hs3 h19_3 h23_3 h24_3 h25_3 h26_3 h29_3 hsm3 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_3 hsm3 fun r3' hs3' h19_3' h23_3' h24_3' h25_3' h26_3' h29_3' hsm3' => ?_
  refine reaches_perm
    (main_commit_one_dir_gen E r3' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen) (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 3 23
      (pa - st'.identityOwn.length * E.entryPhys - st'.identityPeers.length * E.entryPhys - st'.signed.length * E.entryPhys)
      (sa - st'.identityOwn.length * E.entrySlots - st'.identityPeers.length * E.entrySlots - st'.signed.length * E.entrySlots)
      hsp0_al hsp0_bnd (by decide) rfl hl3 (.inr ⟨by decide, by decide, by decide, hr3.1, hr3.2⟩) hv3 hk3
      (by omega) (by omega)
      (hs3'.trans hs3) (h19_3'.trans h19_3) h23_3' (h24_3'.trans h24_3) (h25_3'.trans h25_3) (h26_3'.trans h26_3) (h29_3'.trans h29_3) hsm3'
      fun r4 hs4 h19_4 h23_4 h24_4 h25_4 h26_4 h29_4 hsm4 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_4 hsm4 fun r4' hs4' h19_4' h23_4' h24_4' h25_4' h26_4' h29_4' hsm4' => ?_
  refine reaches_perm
    (main_commit_one_dir_gen E r4' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen) (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 160#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 4 26
      (pa - st'.identityOwn.length * E.entryPhys - st'.identityPeers.length * E.entryPhys - st'.signed.length * E.entryPhys - st'.kyberOneTime.length * E.entryPhys)
      (sa - st'.identityOwn.length * E.entrySlots - st'.identityPeers.length * E.entrySlots - st'.signed.length * E.entrySlots - st'.kyberOneTime.length * E.entrySlots)
      hsp0_al hsp0_bnd (by decide) rfl hl4 (.inr ⟨by decide, by decide, by decide, hr4.1, hr4.2⟩) hv4 hk4
      (by omega) (by omega)
      (hs4'.trans hs4) (h19_4'.trans h19_4) h23_4' (h24_4'.trans h24_4) (h25_4'.trans h25_4) (h26_4'.trans h26_4) (h29_4'.trans h29_4) hsm4'
      fun r5 hs5 h19_5 h23_5 h24_5 h25_5 h26_5 h29_5 hsm5 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_5 hsm5 fun r5' hs5' h19_5' h23_5' h24_5' h25_5' h26_5' h29_5' hsm5' => ?_
  refine reaches_perm
    (main_commit_one_dir_gen E r5' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen) (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 5 17
      (pa - st'.identityOwn.length * E.entryPhys - st'.identityPeers.length * E.entryPhys - st'.signed.length * E.entryPhys - st'.kyberOneTime.length * E.entryPhys - st'.kyberLastResort.length * E.entryPhys)
      (sa - st'.identityOwn.length * E.entrySlots - st'.identityPeers.length * E.entrySlots - st'.signed.length * E.entrySlots - st'.kyberOneTime.length * E.entrySlots - st'.kyberLastResort.length * E.entrySlots)
      hsp0_al hsp0_bnd (by decide) rfl hl5 (.inr ⟨by decide, by decide, by decide, hr5.1, hr5.2⟩) hv5 hk5
      (by omega) (by omega)
      (hs5'.trans hs5) (h19_5'.trans h19_5) h23_5' (h24_5'.trans h24_5) (h25_5'.trans h25_5) (h26_5'.trans h26_5) (h29_5'.trans h29_5) hsm5'
      fun r6 hs6 h19_6 h23_6 h24_6 h25_6 h26_6 h29_6 hsm6 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_6 hsm6 fun r6' hs6' h19_6' h23_6' h24_6' h25_6' h26_6' h29_6' hsm6' => ?_
  refine reaches_perm
    (main_commit_one_dir_gen E r6' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen) (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 6 8
      (pa - st'.identityOwn.length * E.entryPhys - st'.identityPeers.length * E.entryPhys - st'.signed.length * E.entryPhys - st'.kyberOneTime.length * E.entryPhys - st'.kyberLastResort.length * E.entryPhys - st'.oneTime.length * E.entryPhys)
      (sa - st'.identityOwn.length * E.entrySlots - st'.identityPeers.length * E.entrySlots - st'.signed.length * E.entrySlots - st'.kyberOneTime.length * E.entrySlots - st'.kyberLastResort.length * E.entrySlots - st'.oneTime.length * E.entrySlots)
      hsp0_al hsp0_bnd (by decide) rfl hl6 (.inr ⟨by decide, by decide, by decide, hr6.1, hr6.2⟩) hv6 hk6
      (by omega) (by omega)
      (hs6'.trans hs6) (h19_6'.trans h19_6) h23_6' (h24_6'.trans h24_6) (h25_6'.trans h25_6) (h26_6'.trans h26_6) (h29_6'.trans h29_6) hsm6'
      fun r7 hs7 h19_7 h23_7 h24_7 h25_7 h26_7 h29_7 hsm7 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_7 hsm7 fun r7' hs7' h19_7' h23_7' h24_7' h25_7' h26_7' h29_7' hsm7' => ?_
  refine reaches_perm
    (main_commit_one_dir_gen E r7' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen) (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 280#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 7 6
      (pa - st'.identityOwn.length * E.entryPhys - st'.identityPeers.length * E.entryPhys - st'.signed.length * E.entryPhys - st'.kyberOneTime.length * E.entryPhys - st'.kyberLastResort.length * E.entryPhys - st'.oneTime.length * E.entryPhys - st'.sessions.length * E.entryPhys)
      (sa - st'.identityOwn.length * E.entrySlots - st'.identityPeers.length * E.entrySlots - st'.signed.length * E.entrySlots - st'.kyberOneTime.length * E.entrySlots - st'.kyberLastResort.length * E.entrySlots - st'.oneTime.length * E.entrySlots - st'.sessions.length * E.entrySlots)
      hsp0_al hsp0_bnd (by decide) rfl hl7 (.inr ⟨by decide, by decide, by decide, hr7.1, hr7.2⟩) hv7 hk7
      (by omega) (by omega)
      (hs7'.trans hs7) (h19_7'.trans h19_7) h23_7' (h24_7'.trans h24_7) (h25_7'.trans h25_7) (h26_7'.trans h26_7) (h29_7'.trans h29_7) hsm7'
      fun r8 hs8 h19_8 h23_8 h24_8 _ _ h29_8 hsm8 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  have hr8_eq : r8 = { r8 with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x23 := 8#64,
                               x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 } := by
    cases r8; dsimp only at hs8 h19_8 h23_8 h24_8 h29_8 ⊢; subst hs8 h19_8 h23_8 h24_8 h29_8; rfl
  rw [show regsOwn r8 = regsOwn _ from congrArg regsOwn hr8_eq]; clear hr8_eq
  sym_steps 1; sym_branch hbr_done; sym_steps 3; sym_branch hbr_c60
  refine reaches_inspect_regs fun rbFin hrbFin => ?_
  have hpa_fin : pa - totalStoresEntries st' * E.entryPhys ≤
      pa - st'.identityOwn.length * E.entryPhys - st'.identityPeers.length * E.entryPhys -
        st'.signed.length * E.entryPhys - st'.kyberOneTime.length * E.entryPhys -
        st'.kyberLastResort.length * E.entryPhys - st'.oneTime.length * E.entryPhys -
        st'.sessions.length * E.entryPhys - st'.pubDir.length * E.entryPhys := by
    dsimp only [totalStoresEntries]; simp only [Nat.add_mul]; omega
  have hsa_fin : sa - totalStoresEntries st' * E.entrySlots ≤
      sa - st'.identityOwn.length * E.entrySlots - st'.identityPeers.length * E.entrySlots -
        st'.signed.length * E.entrySlots - st'.kyberOneTime.length * E.entrySlots -
        st'.kyberLastResort.length * E.entrySlots - st'.oneTime.length * E.entrySlots -
        st'.sessions.length * E.entrySlots - st'.pubDir.length * E.entrySlots := by
    dsimp only [totalStoresEntries]; simp only [Nat.add_mul]; omega
  refine reaches_merge_uninit_8x40 ((rb0.sp - 1248#64) + 0x1c8#64) hstores_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_ent1 (E.alloc.Heap_mono hpa_fin hsa_fin) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_perm (hk rbFin (by rw [hrbFin]) (by rw [hrbFin]) (by rw [hrbFin]; rfl) (by rw [hrbFin]) (by rw [hrbFin])
    (by rw [hrbFin]; exact hsm8)) (by sep_perm)

/-- Executes `Stores::commit` (`+0x8ac .. +0xf74`) across all 8 `Dir`s (`0..7`), updating
`fsEntries` to `commitStoresEntries entries st'` and reclaiming the 320-byte `Stores` stack slot. -/
theorem main_stores_commit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr : BitVec 64} {pairsLen pa sa : Nat}
    {entries : FsPath → Option FsEntry} {st' : StoresState} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hval : CommitStoresValid entries st')
    (hphys : COMMIT_PHYS ≤ pa) (hslots : COMMIT_SLOTS ≤ sa)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairsLen) (h25 : rb.x25 = (rb0.sp - 1248#64) + 0x1c8#64)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x22 = 0#64 → rb'.x24 = BitVec.ofNat 64 pairsLen → rb'.x29 = rb0.sp - 96#64 →
      MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xf74#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ openatCap ∗
          fsEntries .full (commitStoresEntries entries st') ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x1c8#64) 320 ∗
          ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          m.Heap (pa - COMMIT_PHYS) (sa - COMMIT_SLOTS) ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x8ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ openatCap ∗
        fsEntries .full entries ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗
        StoresOwn pl m.Block ((rb0.sp - 1248#64) + 0x1c8#64) .full st' ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ m.Heap pa sa ∗ rest) post := by
  have htot : totalStoresEntries st' ≤ 6 := hval.1
  have hdir_le : st'.identityOwn.length ≤ 256 ∧ st'.identityPeers.length ≤ 256 ∧
      st'.signed.length ≤ 256 ∧ st'.kyberOneTime.length ≤ 256 ∧
      st'.kyberLastResort.length ≤ 256 ∧ st'.oneTime.length ≤ 256 ∧
      st'.sessions.length ≤ 256 ∧ st'.pubDir.length ≤ 256 := by
    dsimp only [totalStoresEntries] at htot; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hp_le : totalStoresEntries st' * COMMIT_ENTRY_PHYS ≤ COMMIT_PHYS := by
    rw [commit_phys_def]; exact Nat.mul_le_mul_right COMMIT_ENTRY_PHYS htot
  have hs_le : totalStoresEntries st' * COMMIT_ENTRY_SLOTS ≤ COMMIT_SLOTS := by
    rw [commit_slots_def]; exact Nat.mul_le_mul_right COMMIT_ENTRY_SLOTS htot
  have hgen := main_stores_commit_gen (pa := pa) (sa := sa) (entries := entries) (rest := rest)
    (CommitEnv.ofMainCalleeDeps deps) hsp0_al
    (by dsimp [mainStackNeed] at hsp0_bnd; omega) hval hdir_le
    (by
      rw [CommitEnv.ofMainCalleeDeps_KeyOk]
      exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
        fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩)
    (by rw [CommitEnv.ofMainCalleeDeps_entryPhys]; omega)
    (by rw [CommitEnv.ofMainCalleeDeps_entrySlots]; omega)
    hsp h19 h24 h25 h29 hsimd fun rb' hs' h19' h22' h24' h29' hsm' => by
      rw [CommitEnv.ofMainCalleeDeps_Heap, CommitEnv.ofMainCalleeDeps_remCap,
        CommitEnv.ofMainCalleeDeps_entryPhys, CommitEnv.ofMainCalleeDeps_entrySlots]
      exact reaches_ent1 (m.Heap_mono (Nat.sub_le_sub_left hp_le pa) (Nat.sub_le_sub_left hs_le sa))
        (by sep_frame; exact Entails.rfl)
        (reaches_perm (hk rb' hs' h19' h22' h24' h29' hsm') (by sep_perm))
  simpa only [CommitEnv.ofMainCalleeDeps_Heap, CommitEnv.ofMainCalleeDeps_Block,
    CommitEnv.ofMainCalleeDeps_remCap] using hgen

/-! ## 2. Post-Commit `write_stdout`, Buffer Cleanup, & Exit `0` (`+0xf74 .. +0xfc0 -> +0xb70`) -/

private theorem reaches_forget_post_frame1152 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (spF w0 w1 w2 w3 w4 : BitVec 64) (_hbnd : spF.toNat + 1152 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo spF .full (leBytes64 w0) ∗ ptsTo (spF + 0x08#64) .full (leBytes64 w1) ∗
      ptsTo (spF + 0x10#64) .full (leBytes64 w2) ∗ ptsToUninit (spF + 0x18#64) 32 ∗
      ptsTo (spF + 0x38#64) .full (leBytes64 w3) ∗ ptsToUninit (spF + 0x40#64) 16 ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 w4) ∗ ptsToUninit (spF + 0x58#64) 1064) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit spF 1152 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb24 := out24_to_uninit spF w0 w1 w2; dsimp only [ptsToU64] at hb24
  have hb : (ptsTo spF .full (leBytes64 w0) ∗ ptsTo (spF + 0x08#64) .full (leBytes64 w1) ∗
      ptsTo (spF + 0x10#64) .full (leBytes64 w2) ∗ ptsToUninit (spF + 0x18#64) 32 ∗
      ptsTo (spF + 0x38#64) .full (leBytes64 w3) ∗ ptsToUninit (spF + 0x40#64) 16 ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 w4) ∗ ptsToUninit (spF + 0x58#64) 1064) ⊢
      |==> ptsToUninit spF 1152 := by
    rw [AtomSep.ptsToUninit_add (addr := spF) (m := 24) (n := 1128) (by omega),
        AtomSep.ptsToUninit_add (addr := spF + 0x18#64) (m := 32) (n := 1096) (by bv_omega),
        show (spF + 0x18#64) + 32#64 = spF + 0x38#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x38#64) (m := 8) (n := 1088) (by bv_omega),
        show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x40#64) (m := 16) (n := 1072) (by bv_omega),
        show (spF + 0x40#64) + 16#64 = spF + 0x50#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x50#64) (m := 8) (n := 1064) (by bv_omega),
        show (spF + 0x50#64) + 8#64 = spF + 0x58#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> (ptsToUninit spF 24 ∗ (ptsToUninit (spF + 0x18#64) 32 ∗
      (ptsToUninit (spF + 0x38#64) (leBytes64 w3).length ∗ (ptsToUninit (spF + 0x40#64) 16 ∗
      (ptsToUninit (spF + 0x50#64) (leBytes64 w4).length ∗ ptsToUninit (spF + 0x58#64) 1064)))))
    rw [AtomSep.ptsToUninit_add (addr := spF) (m := 8) (n := 16) (by omega),
        AtomSep.ptsToUninit_add (addr := spF + 8#64) (m := 8) (n := 8) (by bv_omega),
        show (spF + 8#64) + 8#64 = spF + 0x10#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> ((ptsToUninit spF (leBytes64 w0).length ∗
      (ptsToUninit (spF + 0x08#64) (leBytes64 w1).length ∗
        ptsToUninit (spF + 0x10#64) (leBytes64 w2).length)) ∗ _)
    sep_frame
  exact reaches_bupd_focus hb hperm Entails.rfl hcont

private theorem main_post_stdout_at_fac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr stdinPtr w0 w1 w2 : BitVec 64}
    {stdinCap pa sa : Nat} {stdinBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × List (BitVec 8))}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hn_le : pairs.length ≤ 2048) (hcin_lt : stdinCap < 2 ^ 63)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h20 : rb.x20 = BitVec.ofNat 64 stdinCap) (h24 : rb.x24 = BitVec.ofNat 64 pairs.length)
    (h26 : rb.x26.truncate 32 = 0#32) (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = 0#64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xfac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsTo (rb0.sp - 1248#64) .full (leBytes64 w0) ∗ ptsTo ((rb0.sp - 1248#64) + 0x08#64) .full (leBytes64 w1) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x10#64) .full (leBytes64 w2) ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗
        ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 stdinCap)) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗ ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 1064 ∗ readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
        RustVecU8Buf m.Block stdinCap stdinPtr stdinBs ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hven_fbc := deps.placement.hrm.no_veneers mainAtom.id 0xfbc
  obtain ⟨_, hspF_al, _, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 stdinCap,
              x24 := BitVec.ofNat 64 pairs.length }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h20 h24 ⊢; subst hsp h19 h20 h24; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_branch hbr_in0
  · have hc0 : stdinCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_in0
    subst hc0
    refine reaches_extract_pure (by sep_frame; exact Entails.rfl)
      (rustVecU8Buf_zero_pure m.Block stdinPtr stdinBs) fun _ => ?_
    refine reaches_forget_post_frame1152 (rb0.sp - 1248#64) w0 w1 w2 0#64 stdinPtr hspF_bnd
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB7 hrbB7 => ?_
    exact reaches_perm
      (main_ret_exit_epilogue (rb := rbB7) (cstrBufPtr := cstrBufPtr) (exitCode32 := 0#32)
        (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hn_le
        (by rw [hrbB7]) (by rw [hrbB7]) (by rw [hrbB7]) (by rw [hrbB7]; exact h26) (by rw [hrbB7]; exact hsimd) hpost)
      (by sep_perm)
  · have hc_ne : stdinCap ≠ 0 := fun h0 => by subst h0; simp at hbr_in0
    refine reaches_dealloc_vec_buf hc_ne (by sep_frame; exact Entails.rfl) fun hptr_nz => ?_
    sym_steps 3
    have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
    sym_call (dealloc_no_refund_in_runtime_ctx m stdinPtr stdinCap pa sa
      deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
    have hsimd_fr := mainSimdPreserved_step hsimd hcs
    sym_steps 1
    refine reaches_forget_post_frame1152 (rb0.sp - 1248#64) w0 w1 w2 (BitVec.ofNat 64 stdinCap) stdinPtr hspF_bnd
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB7 hrbB7 => ?_
    exact reaches_perm
      (main_ret_exit_epilogue (rb := rbB7) (cstrBufPtr := cstrBufPtr) (exitCode32 := 0#32)
        (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hn_le
        (by rw [hrbB7]) (by rw [hrbB7]) (by rw [hrbB7])
        (by rw [hrbB7]; exact hcs.x26_eq.symm ▸ h26) (by rw [hrbB7]; exact hsimd_fr) hpost)
      (by sep_perm)

set_option maxHeartbeats 400000 in
/-- Executes `+0xf74 .. +0xfc0 -> +0xb70`: writes `out` to stdout, frees `out` and `stdin`,
reclaims `MainCstrBufOwn` and the 1248-byte stack frame, and returns `0#64` to `rb0.x30`. -/
theorem main_post_commit_stdout_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr outPtr stdinPtr : BitVec 64}
    {outCap stdinCap pa sa : Nat} {out prevOut stdinBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × List (BitVec 8))}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hn_le : pairs.length ≤ 2048) (hcin_lt : stdinCap < 2 ^ 63)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr) (h22 : rb.x22 = 0#64)
    (h24 : rb.x24 = BitVec.ofNat 64 pairs.length) (h29 : rb.x29 = rb0.sp - 96#64)
    (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = 0#64 →
        (stdoutStream (prevOut ++ out) ∗ m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xf74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsTo (rb0.sp - 1248#64) .full (leBytes64 (BitVec.ofNat 64 out.length)) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x08#64) .full (leBytes64 outPtr) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗
        ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 stdinCap)) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
        ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 1064 ∗
        readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
        VecHeapOwn m.Block outCap outPtr out ∗ RustVecU8Buf m.Block stdinCap stdinPtr stdinBs ∗
        stdoutStream prevOut ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hrm := cliAllLoadedCtx_to_mainCore deps.loadedCtx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hio_ctx : ctx ⊢ IoLoadedCtx pl := Entails.trans hrm (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hven_f88 := deps.placement.hrm.no_veneers mainAtom.id 0xf88
  have hven_fa8 := deps.placement.hrm.no_veneers mainAtom.id 0xfa8
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hws_stk : 96 ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x22 := 0#64,
              x24 := BitVec.ofNat 64 pairs.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h22 h24 h29 ⊢; subst hsp h19 h22 h24 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  by_cases hout0 : outCap = 0
  · subst hout0
    refine reaches_extract_pure (by sep_frame; exact Entails.rfl)
      (by unfold VecHeapOwn; simp only [↓reduceIte, AtomSep.sepConj_emp]; exact Entails.rfl :
        VecHeapOwn m.Block 0 outPtr out ⊢ ⌜out.length ≤ 0 ∧ 0 < 2 ^ 63 ∧ outPtr ≠ 0#64 ∧ outPtr.toNat + 0 ≤ 2 ^ 64⌝)
      fun ⟨hout_le0, _, _, hout_bnd⟩ => ?_
    have hout_nil : out = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hout_nil
    rw [show stdoutStream prevOut = (ptsTo outPtr .full [] ∗ stdoutStream prevOut) by
      simp [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]]
    sym_steps 2; sym_branch hbr_w22; sym_steps 2
    have hx1_tn : (0#64 : BitVec 64).toNat = ([] : List (BitVec 8)).length := rfl
    sym_call (AbiCallOk.mono_ctx hio_ctx (write_stdout_sym_ok outPtr .full [] prevOut deps.placement.io Entails.rfl))
    have hsimd_ws := mainSimdPreserved_step hsimd hcs
    sym_open_inv as ⟨hx0_ws⟩; rw [hx0_ws]; sym_steps 4; sym_branch hbr_out0
    rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbFac hrbFac => ?_
    exact reaches_perm
      (main_post_stdout_at_fac (rb := rbFac) (cstrBufPtr := cstrBufPtr) (stdinPtr := stdinPtr)
        (w0 := BitVec.ofNat 64 ([] : List (BitVec 8)).length) (w1 := outPtr) (w2 := 0#64) (stdinBs := stdinBs)
        (pa := pa) (sa := sa) (rest := stdoutStream prevOut ∗ rest)
        deps hsp0_al hsp0_bnd hn_le hcin_lt
        (by rw [hrbFac]) (by rw [hrbFac]) (by rw [hrbFac]) (by rw [hrbFac]) (by rw [hrbFac]; rfl)
        (by rw [hrbFac]; exact hsimd_ws)
        (fun pa' rb' hpa hr0 => Entails.trans (by simp only [List.append_nil]; sep_perm) (hpost pa' rb' hpa hr0)))
      (by sep_perm)
  · refine Reaches.mono_pre
      (P' := ⌜out.length ≤ outCap ∧ outCap < 2 ^ 63 ∧ outPtr ≠ 0#64 ∧ outPtr.toNat + outCap ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb_in ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsTo (rb0.sp - 1248#64) .full (leBytes64 (BitVec.ofNat 64 out.length)) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x08#64) .full (leBytes64 outPtr) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 stdinCap)) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗ ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinPtr) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 1064 ∗ readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          ptsTo outPtr .full out ∗ ptsToUninit (outPtr + BitVec.ofNat 64 out.length) (outCap - out.length) ∗
          m.Block outPtr outCap ∗ RustVecU8Buf m.Block stdinCap stdinPtr stdinBs ∗ stdoutStream prevOut ∗ m.Heap pa sa ∗ rest))
      (by unfold VecHeapOwn; simp only [hout0, ↓reduceIte]; sep_perm)
      (Reaches.pure_left fun ⟨hout_le, hoc63, hout_nz, hout_bnd⟩ => ?_)
    have hout_tn : (BitVec.ofNat 64 out.length).toNat = out.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hout_b : outPtr.toNat + out.length ≤ 2 ^ 64 := by omega
    sym_steps 2; sym_branch hbr_w22; sym_steps 2
    sym_call (AbiCallOk.mono_ctx hio_ctx (write_stdout_sym_ok outPtr .full out prevOut deps.placement.io Entails.rfl))
    have hsimd_ws := mainSimdPreserved_step hsimd hcs
    sym_open_inv as ⟨hx0_ws⟩; rw [hx0_ws]; sym_steps 4; sym_branch hbr_out0
    · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_out0) hout0
    · refine reaches_forget_ptsTo outPtr out.length (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit outPtr out.length (outCap - out.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show out.length + (outCap - out.length) = outCap by omega]
      sym_steps 2
      have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
      sym_call (dealloc_no_refund_in_runtime_ctx m outPtr outCap pa sa
        deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
      have hsimd_fr := mainSimdPreserved_step hsimd_ws hcs
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbFac hrbFac => ?_
      exact reaches_perm
        (main_post_stdout_at_fac (rb := rbFac) (cstrBufPtr := cstrBufPtr) (stdinPtr := stdinPtr)
          (w0 := BitVec.ofNat 64 out.length) (w1 := outPtr) (w2 := BitVec.ofNat 64 outCap) (stdinBs := stdinBs)
          (pa := pa) (sa := sa) (rest := stdoutStream (prevOut ++ out) ∗ rest)
          deps hsp0_al hsp0_bnd hn_le hcin_lt
          (by rw [hrbFac]) (by rw [hrbFac]) (by rw [hrbFac]) (by rw [hrbFac])
          (by rw [hrbFac]; rfl) (by rw [hrbFac]; exact hsimd_fr)
          (fun pa' rb' hpa hr0 => Entails.trans (by sep_perm) (hpost pa' rb' hpa hr0)))
        (by sep_perm)

end LibsignalBinary.Proofs.Cli.MainExecMain1
