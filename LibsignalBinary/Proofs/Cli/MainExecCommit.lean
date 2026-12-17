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
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecCommit1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2

/-!
# `libsignal-cli` `Stores::commit` Non-Empty Prefix Loop (`Cli.MainExecCommit`)

Proves the in-place stack/header uninit reclamation helpers, post-loop `Dir` cleanup
(`+0xa70 .. +0xad8`), and the non-empty directory prefix commit loop (`+0x900 .. +0xa70`)
parametrically over `CommitEnv` (`CliAllocIface`), with thin `MainCalleeDeps` wrappers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecCommit

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  Reaches ReachesAt emp ptsTo ptsToU64 ptsToUninit ptsTo_append regsOwn fdCredit fsEntries
  cStringOfBytes updateFsEntries sepExists_intro sepExists_elim pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepConj_elim_right pers_dup)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rawVecGrowCapGen rawVecGrowCapGen_ge_req)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirEntrySliceOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse)
open LibsignalBinary.Proofs.Cli.IoDefs (
  reaches_inspect_regs reaches_bupd_focus bv_sub_of_le64 bv_add_nat64 out24_to_uninit
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.Io (writeFileOkSpec_frameX16 writeFileOkSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  ptsToU64_pair_eq unifiedDoReserveGrowSpec_frameX16 unifiedDoReserveGrowSpec_frameX30
  cli_do_reserve_grow_gen_ok
)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirEffectivePath)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
  ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (CommitEntryValid CommitDirValid commitDirChanges
  COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS DirHeapOwn MainCalleeDeps MainSimdPreserved mainStackNeed)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (
  CommitEnv CommitDirKeyOk reaches_here DirEntryRest dirEntry_borrow dirEntry_restore
  reaches_bind_ctx rawVecGrowCapGen_le_bound mul48_cons2_ne_256 FreeLoopRegs
  main_commit_free_entries_loop_gen main_commit_free_dir_at_ac0_gen
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
  unifiedDoReserveGrowSpec_frameX16 unifiedDoReserveGrowSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. In-Place Uninit Reclamation & Post-Loop Cleanup (`+0xa70 .. +0xad8`) -/

theorem reaches_inspect_regs3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {U ctx : SepProp}
    {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ r : MachineRegs, r = rb → Reaches onExit pc (U ∗ ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (U ∗ ctx ∗ regsOwn rb ∗ rest) post := hk rb rfl

theorem reaches_inspect_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp}
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hperm : P ⊢ regsOwn rb ∗ Frame)
    (hk : ∀ r : MachineRegs, r = rb → Reaches onExit pc (regsOwn r ∗ Frame) post) :
    Reaches onExit pc P post := Reaches.mono_pre hperm (hk rb rfl)

theorem reaches_rw2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P A B AB Frame : SepProp}
    {post : BitVec 64 → SepProp} (heq : (A ∗ B) = AB) (hperm : P ⊢ (A ∗ B) ∗ Frame)
    (hcont : Reaches onExit pc (AB ∗ Frame) post) : Reaches onExit pc P post := by
  rw [heq] at hperm; exact Reaches.mono_pre hperm hcont

theorem reaches_ent1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P A B Frame : SepProp}
    {post : BitVec 64 → SepProp} (hab : A ⊢ B) (hperm : P ⊢ A ∗ Frame)
    (hcont : Reaches onExit pc (B ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left Frame hab)) hcont

private theorem spF_aligned {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (_hbnd : 1248 ≤ sp.toNat) :
    (sp - 1248#64).toNat % 16 = 0 := by bv_omega

private theorem reaches_forget_saved32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (spF w0 w1 w2 w3 : BitVec 64)
    (hperm : P ⊢ (ptsTo (spF + 0x18#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x20#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (spF + 0x30#64) .full (leBytes64 w3)) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit (spF + 0x18#64) 32 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb : (ptsTo (spF + 0x18#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x20#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (spF + 0x30#64) .full (leBytes64 w3)) ⊢ |==> ptsToUninit (spF + 0x18#64) 32 := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x18#64) (m := 8) (n := 24) (by decide),
        show (spF + 0x18#64) + BitVec.ofNat 64 8 = spF + 0x20#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x20#64) (m := 16) (n := 8) (by decide),
        show (spF + 0x20#64) + BitVec.ofNat 64 16 = spF + 0x30#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> (ptsToUninit _ (leBytes64 w0).length ∗
      (ptsToUninit _ (leBytes64 w1 ++ leBytes64 w2).length ∗ ptsToUninit _ (leBytes64 w3).length))
    sep_frame
  exact reaches_bupd_focus hb hperm Entails.rfl hcont

theorem reaches_forget_dirHdr40 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 w2 w3 w4 : BitVec 64)
    (hperm : P ⊢ (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (p + 24#64) .full (leBytes64 w3) ∗ ptsTo (p + 32#64) .full (leBytes64 w4)) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit p 40 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (p + 24#64) .full (leBytes64 w3) ∗ ptsTo (p + 32#64) .full (leBytes64 w4)) ⊢
      |==> ptsToUninit p 40 := by
    rw [AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 32) (by decide),
        AtomSep.ptsToUninit_add (addr := p + 8#64) (m := 16) (n := 16) (by decide),
        show (p + 8#64) + BitVec.ofNat 64 16 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 8) (by decide),
        show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> (ptsToUninit _ (leBytes64 w0).length ∗ (ptsToUninit _ (leBytes64 w1 ++ leBytes64 w2).length ∗
      (ptsToUninit _ (leBytes64 w3).length ∗ ptsToUninit _ (leBytes64 w4).length)))
    sep_frame
  exact reaches_bupd_focus hb hperm Entails.rfl hcont

private theorem reaches_forget_rawvec24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 w2 : BitVec 64)
    (hperm : P ⊢ (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit p 24 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) ⊢
      |==> ptsToUninit p 24 := by
    rw [← ptsToU64_pair_eq]; dsimp only [ptsToU64]
    rw [show (p + 8#64) + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
    have h := out24_to_uninit p w0 w1 w2; dsimp only [ptsToU64] at h; exact h
  exact reaches_bupd_focus hb hperm Entails.rfl hcont

theorem dirOwn_open_hdr4 (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (changed : DirChanges) :
    DirOwn block ptr pathPtr pathLen .full changed ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜changed.length ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
        ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (ptr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 changed.length)) ∗
        ptsTo (ptr + 24#64) .full (leBytes64 pathPtr) ∗
        ptsTo (ptr + 32#64) .full (leBytes64 (BitVec.ofNat 64 pathLen)) ∗
        DirHeapOwn block cap bufPtr changed := by
  unfold DirOwn DirHeapOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_, hle, hc63, h48, hnz, hal, hbnd⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hle, hc63, h48, hnz, hal, hbnd⟩ ?_
  have hp16 : (ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 changed.length)) =
      ptsTo (ptr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 changed.length)) := by
    rw [show ptr + 16#64 = (ptr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl, ← ptsToU64_pair_eq]
  rw [← hp16]; unfold ptsToU64
  refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (pure_sepConj_intro_left ⟨hle, hc63, h48, hnz, hal, hbnd⟩ Entails.rfl)))))
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

theorem main_commit_after_loop_a70_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 rb : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap pa sa : Nat} {changed : DirChanges} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hlen_pos : 1 ≤ changed.length) (hlen_le : changed.length ≤ 256)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h20 : rb.x20 = BitVec.ofNat 64 changed.length) (h24 : rb.x24 = BitVec.ofNat 64 pairsLen)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x23 = BitVec.ofNat 64 nextIdx → rb'.x24 = BitVec.ofNat 64 pairsLen →
      rb'.x25 = storesBase → rb'.x26 = 40#64 → rb'.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ E.alloc.Heap pa sa ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xa70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
        ptsTo ((rb0.sp - 1248#64) + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 storesBase) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 nextIdx)) ∗
        DirHeapOwn E.alloc.Block dirCap bufPtr changed ∗ E.alloc.Heap pa sa ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  cases hc_list : changed with
  | nil => simp [hc_list] at hlen_pos
  | cons kv chRest =>
    subst hc_list; unfold DirHeapOwn; sym_open_inv as ⟨hle_cap, hc63, _, hbuf_nz, _, hbuf_bnd⟩
    have hcap_ne : dirCap ≠ 0 := by simp at hle_cap; omega
    simp only [hcap_ne, ↓reduceIte]
    let rb_in : MachineRegs :=
      { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 (kv :: chRest).length,
                x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 }
    have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h20 h24 h29 ⊢; subst hsp h19 h20 h24 h29; rfl
    rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
    sym_steps 6
    refine reaches_forget_saved32 (rb0.sp - 1248#64) (BitVec.ofNat 64 dirCap) bufPtr storesBase
      (BitVec.ofNat 64 nextIdx) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_inspect_regs3 fun rbL hrbL => ?_
    have hregsL : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rbL := by
      rw [hrbL]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
    refine reaches_ent1 (A := ctx) Entails.rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bind_ctx
      (main_commit_free_entries_loop_gen (pa := pa) (sa := sa) E hsp0_al hsp0_bnd kv chRest bufPtr rbL
        (by simp at hlen_le ⊢; omega) (by omega) hregsL (by rw [hrbL]) (by rw [hrbL]))
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rbAc, hregsAc⟩
    have hu_full : ptsToUninit bufPtr (48 * dirCap) =
        (ptsToUninit bufPtr (48 * (kv :: chRest).length) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: chRest).length)) (48 * (dirCap - (kv :: chRest).length))) := by
      conv => lhs; rw [show 48 * dirCap = 48 * (kv :: chRest).length + 48 * (dirCap - (kv :: chRest).length) from by omega]
      exact AtomSep.ptsToUninit_add (by omega)
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbAc ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
        (if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ E.alloc.Block bufPtr (48 * dirCap)) ∗
        E.alloc.Heap pa sa ∗ (ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ rest))
      (by simp only [hcap_ne, ↓reduceIte, hu_full]; sep_perm) ?_
    exact main_commit_free_dir_at_ac0_gen E hsp0_al hsp0_bnd hc63 hbuf_nz hregsAc
      (fun rb' hsp' h19' h23' h24' h25' h26' h29' hsimd' =>
        Reaches.mono_pre (by sep_perm) (hk rb' hsp' h19' h23' h24' h25' h26' h29' hsimd'))

theorem main_commit_after_loop_a70 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap pa sa : Nat} {changed : DirChanges} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hlen_pos : 1 ≤ changed.length) (hlen_le : changed.length ≤ 16)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h20 : rb.x20 = BitVec.ofNat 64 changed.length) (h24 : rb.x24 = BitVec.ofNat 64 pairsLen)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x23 = BitVec.ofNat 64 nextIdx → rb'.x24 = BitVec.ofNat 64 pairsLen →
      rb'.x25 = storesBase → rb'.x26 = 40#64 → rb'.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ m.Heap pa sa ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xa70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 storesBase) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 nextIdx)) ∗
        DirHeapOwn m.Block dirCap bufPtr changed ∗ m.Heap pa sa ∗ rest) post := by
  simpa only [CommitEnv.ofMainCalleeDeps_Heap, CommitEnv.ofMainCalleeDeps_Block,
    CommitEnv.ofMainCalleeDeps_remCap] using
    main_commit_after_loop_a70_gen (CommitEnv.ofMainCalleeDeps deps) hsp0_al
      (by dsimp [mainStackNeed] at hsp0_bnd; omega) hlen_pos (by omega) hsp h19 h20 h24 h29 hsimd
      (by simpa only [CommitEnv.ofMainCalleeDeps_Heap, CommitEnv.ofMainCalleeDeps_remCap] using hk)

/-! ## 2. Non-Empty Prefix (`1 ≤ dirBytes.length`) Entry Loop (`+0x900 .. +0xa70`) -/

/-- Preserved registers across the non-empty directory prefix commit loop (`+0x900 .. +0xa70`). -/
@[expose] def NonemptyLoopRegs (rb0 : MachineRegs) (spF cstrBufPtr : BitVec 64)
    (totalLen pairsLen dirLen : Nat) (r : MachineRegs) : Prop :=
  r.sp = spF ∧ r.x19 = cstrBufPtr ∧ r.x20 = BitVec.ofNat 64 totalLen ∧
  r.x24 = BitVec.ofNat 64 pairsLen ∧ r.x28 = BitVec.ofNat 64 dirLen ∧
  r.x29 = rb0.sp - 96#64 ∧ MainSimdPreserved rb0 r

set_option maxHeartbeats 400000 in
private theorem main_commit_nonempty_tail_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 rb : MachineRegs} {cstrBufPtr elemPtr kPtr vPtr buf2 x26v : BitVec 64}
    {totalLen pairsLen cap2 paFin saFin : Nat} {entries : FsPath → Option FsEntry} {dirBytes k v : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hdir_pos : 1 ≤ dirBytes.length) (hval : CommitEntryValid entries dirBytes k v)
    (hcap_fit : dirBytes.length + 1 + k.length ≤ cap2) (hcap_le : cap2 ≤ 8192)
    (hbuf2_nz : buf2 ≠ 0#64) (hbuf2_bnd : buf2.toNat + cap2 ≤ 2 ^ 64)
    (hk_bnd : kPtr.toNat + k.length ≤ 2 ^ 64) (hv_bnd : vPtr.toNat + v.length ≤ 2 ^ 64)
    (hregs : NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb)
    (hx21 : rb.x21 = BitVec.ofNat 64 k.length) (hx22 : rb.x22 = buf2)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap2) (hx25 : rb.x25 = BitVec.ofNat 64 (dirBytes.length + 1))
    (hx26 : rb.x26 = x26v) (hx27 : rb.x27 = elemPtr + 40#64) :
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0x974#64) (pl.atomAddr mainAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
        fsEntries .full entries ∗ ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 kPtr) ∗
        ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr ++ leBytes64 (BitVec.ofNat 64 k.length)) ∗
        ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest E.alloc.Block elemPtr kPtr vPtr k v ∗
        ptsTo buf2 .full (dirBytes ++ [0x2f#8]) ∗
        ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) ∗
        E.alloc.Block buf2 cap2 ∗ E.alloc.Heap paFin saFin)
      (∃ₛ rb' : MachineRegs,
        ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb' ∧
          rb'.x26 = x26v ∧ rb'.x27 = elemPtr + 40#64⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
        fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
        (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v) ∗
        E.alloc.Heap paFin saFin) := by
  unfold ReachesAt
  have hrm_ctx := cliAllLoadedCtx_to_mainCore E.hctx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrm_ctx (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hven_980 := E.hpl.hrm.no_veneers mainAtom.id 0x980
  have hven_990 := E.hpl.hrm.no_veneers mainAtom.id 0x990
  have hven_9a8 := E.hpl.hrm.no_veneers mainAtom.id 0x9a8
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  rcases hval with ⟨hk_pos, hk_le4096, _, heff_lt, heff_nnul, hv_max, heff_rel, heff_ndir, heff_anc⟩
  have hdir_ne : dirBytes.isEmpty = false := by cases dirBytes with | nil => simp at hdir_pos | cons _ _ => rfl
  have heff_eq : dirEffectivePath dirBytes k = dirBytes ++ [0x2f#8] ++ k := by simp [dirEffectivePath, hdir_ne, pathBytes]
  have heff_len : (dirEffectivePath dirBytes k).length = dirBytes.length + 1 + k.length := by
    rw [heff_eq]; simp [List.length_append]; omega
  rcases hregs with ⟨hsp, h19, h20, h24, h28, h29, hsimd0⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 totalLen,
              x21 := BitVec.ofNat 64 k.length, x22 := buf2, x23 := BitVec.ofNat 64 cap2,
              x24 := BitVec.ofNat 64 pairsLen, x25 := BitVec.ofNat 64 (dirBytes.length + 1),
              x26 := x26v, x27 := elemPtr + 40#64, x28 := BitVec.ofNat 64 dirBytes.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h19 h20 hx21 hx22 hx23 h24 hx25 hx26 hx27 h28 h29 ⊢
    subst hsp h19 h20 hx21 hx22 hx23 h24 hx25 hx26 hx27 h28 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd1_bnd : (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat = buf2.toNat + (dirBytes.length + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hu_split : ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) =
      (ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) k.length ∗
        ptsToUninit ((buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 k.length)
          (cap2 - (dirBytes.length + 1 + k.length))) := by
    conv => lhs; rw [show cap2 - (dirBytes.length + 1) = k.length + (cap2 - (dirBytes.length + 1 + k.length)) by omega]
    exact AtomSep.ptsToUninit_add (by omega)
  rw [hu_split]; sym_steps 3
  have hmc_dst : (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by
    rw [hd1_bnd, hk_tn]; omega
  have hmc_src : kPtr.toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hk_tn]; exact hk_bnd
  rw [show ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) k.length =
    ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (BitVec.ofNat 64 k.length).toNat by rw [hk_tn]]
  sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full k E.hpl.hrm.sym_memcpy))
  have hsimd_mc := mainSimdPreserved_step hsimd0 hcs
  sym_open_inv as ⟨_⟩; sym_steps 3
  have hp_eff : (ptsTo buf2 .full (dirBytes ++ [0x2f#8]) ∗
      ptsTo (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) .full k) = ptsTo buf2 .full (dirEffectivePath dirBytes k) := by
    rw [heff_eq]; have h := AtomSep.ptsTo_append (addr := buf2) (dq := .full) (bs1 := dirBytes ++ [0x2f#8]) (bs2 := k)
      (by simp [List.length_append]; omega)
    simp only [List.length_append, List.length_singleton] at h; exact h.symm
  have hadd_len : BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length =
      BitVec.ofNat 64 (dirEffectivePath dirBytes k).length := by rw [heff_len, bv_add_nat64 (by omega)]
  have hwf_stk : 4304 ≤ E.remCap := E.hrem_wf
  have hbuf2_eff : buf2.toNat + (dirEffectivePath dirBytes k).length ≤ 2 ^ 64 := by rw [heff_len]; omega
  refine reaches_rw2 hp_eff (by sep_frame; exact Entails.rfl) ?_; rw [hadd_len]
  sym_call (E.hwrite buf2 vPtr .full .full entries (dirEffectivePath dirBytes k) v)
  have hsimd_wf := mainSimdPreserved_step hsimd_mc hcs; sym_open_inv as ⟨hx0_wf⟩; rw [hx0_wf]; sym_branch hbr_err
  refine reaches_forget_ptsTo buf2 (dirBytes.length + 1 + k.length) (by sep_frame; exact Entails.rfl) heff_len ?_
  rw [show (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 k.length =
      buf2 + BitVec.ofNat 64 (dirBytes.length + 1 + k.length) by rw [BitVec.add_assoc, bv_add_nat64 (by omega)]]
  refine reaches_merge_uninit buf2 (dirBytes.length + 1 + k.length)
    (cap2 - (dirBytes.length + 1 + k.length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show (dirBytes.length + 1 + k.length) + (cap2 - (dirBytes.length + 1 + k.length)) = cap2 by omega]
  sym_branch hbr_cbz
  · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_cbz) (by omega)
  · sym_steps 3; have hfree_stk : E.alloc.freeStackNeed ≤ E.remCap := E.hrem_free
    sym_call (E.alloc.dealloc_ok buf2 cap2 paFin saFin)
    have hsimd_fr := mainSimdPreserved_step hsimd_wf hcs
    refine reaches_forget_ptsTo ((rb0.sp - 1248#64) + 0x48#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
    rw [← ptsToU64_pair_eq (elemPtr + 8#64), show (elemPtr + 8#64) + 8#64 = elemPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbE hrbE =>
      reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
    refine pure_sepConj_intro_left
      ⟨⟨by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE],
        by rw [hrbE]; exact hsimd_fr⟩, by rw [hrbE], by rw [hrbE]⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
      fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
      ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
      (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
        ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
        ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest E.alloc.Block elemPtr kPtr vPtr k v) ∗
      E.alloc.Heap paFin saFin) ?_
    refine Entails.trans (sepConj_elim_right ctx _) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono_left _ (dirEntry_restore E.alloc.Block elemPtr kPtr vPtr k v))))))

private theorem selfPtr_bnd {sp : BitVec 64} (h : 1248 ≤ sp.toNat) :
    ((sp - 96#64) - 0x28#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
private theorem selfPtr_add16 (sp : BitVec 64) :
    ((sp - 96#64) - 0x28#64) + BitVec.ofNat 64 16 = (sp - 96#64) - 0x18#64 := by bv_omega
private theorem selfPtr_add8 (sp : BitVec 64) :
    (sp - 96#64) - 0x20#64 = ((sp - 96#64) - 0x28#64) + 8#64 := by bv_omega

set_option maxHeartbeats 400000 in
private theorem main_commit_nonempty_one_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 rb : MachineRegs} {cstrBufPtr pathPtr elemPtr x26v : BitVec 64}
    {totalLen pairsLen pa sa : Nat} {entries : FsPath → Option FsEntry} {dirBytes k v : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 32)
    (hpath_bnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hctx_dir : ctx ⊢ ptsTo pathPtr .discarded dirBytes)
    (hval : CommitEntryValid entries dirBytes k v) (hkey : E.KeyOk dirBytes.length k)
    (hphys : E.entryPhys ≤ pa) (hslots : E.entrySlots ≤ sa)
    (hregs : NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb)
    (hx26 : rb.x26 = x26v) (hx27 : rb.x27 = elemPtr + 40#64) :
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0x900#64) (pl.atomAddr mainAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
        fsEntries .full entries ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v) ∗
        E.alloc.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb' ∧
          rb'.x26 = x26v ∧ rb'.x27 = elemPtr + 40#64⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
        fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v) ∗
        E.alloc.Heap (pa - E.entryPhys) (sa - E.entrySlots)) := by
  unfold ReachesAt
  have hrm_ctx := cliAllLoadedCtx_to_mainCore E.hctx
  have hp_ctx := cliAllLoadedCtx_to_parse E.hctx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrm_ctx (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hven_908 := E.hpl.hrm.no_veneers mainAtom.id 0x908
  have hven_914 := E.hpl.hrm.no_veneers mainAtom.id 0x914
  have hven_928 := E.hpl.hrm.no_veneers mainAtom.id 0x928
  have hven_948 := E.hpl.hrm.no_veneers mainAtom.id 0x948
  have hven_9d0 := E.hpl.hrm.no_veneers mainAtom.id 0x9d0
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  have hk_pos := hval.1; have hk_le4096 := hval.2.1; have htot_8192 := hval.2.2.1
  have heff_lt4096 : dirBytes.length + 1 + k.length < 4096 := by
    have hdir_ne : dirBytes.isEmpty = false := by cases dirBytes with | nil => simp at hdir_pos | cons _ _ => rfl
    have h := hval.2.2.2.1
    simp [dirEffectivePath, hdir_ne, pathBytes, List.length_append] at h; omega
  obtain ⟨hbud_p, hbud_s⟩ := E.hnonempty_budget dirBytes.length k hdir_pos hdir_le heff_lt4096 hkey
  have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd_tn : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Reaches.mono_pre
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono_left _ (dirEntry_borrow E.alloc.Block elemPtr k v)))))))))) ?_
  sym_open_inv as ⟨kPtr, vPtr, hk_bnd, hv_bnd⟩
  have hkpair : (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length))) =
      ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr ++ leBytes64 (BitVec.ofNat 64 k.length)) := by
    rw [show elemPtr + 16#64 = (elemPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact ptsToU64_pair_eq (elemPtr + 8#64) _ _
  refine reaches_rw2 hkpair (by sep_frame; exact Entails.rfl) ?_
  rcases hregs with ⟨hsp, h19, h20, h24, h28, h29, hsimd0⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 totalLen,
              x24 := BitVec.ofNat 64 pairsLen, x26 := x26v, x27 := elemPtr + 40#64,
              x28 := BitVec.ofNat 64 dirBytes.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h19 h20 h24 hx26 hx27 h28 h29 ⊢
    subst hsp h19 h20 h24 hx26 hx27 h28 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 2; sym_call (rust_no_alloc_shim_in_runtime_ctx E.hpl.hrm.runtime E.hrt)
  have hsimd_sh := mainSimdPreserved_step hsimd0 hcs
  sym_steps 2
  have halloc_stk : E.alloc.allocStackNeed ≤ E.remCap := E.hrem_alloc
  have hal_1 : 1 ≤ (BitVec.ofNat 64 dirBytes.length).toNat := by rw [hd_tn]; exact hdir_pos
  have hal_max : (BitVec.ofNat 64 dirBytes.length).toNat ≤ E.alloc.maxReq := by
    rw [hd_tn]; have := E.hmax_req; omega
  have hal_al : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 dirBytes.length).toNat := by
    rw [hd_tn]; change 1 ≤ dirBytes.length; exact hdir_pos
  have hal_p : E.alloc.allocPhys (BitVec.ofNat 64 dirBytes.length).toNat ≤ pa := by rw [hd_tn]; omega
  have hal_s : E.alloc.allocSlots (BitVec.ofNat 64 dirBytes.length).toNat ≤ sa := by rw [hd_tn]; omega
  sym_call (E.alloc.alloc_ok pa sa)
  have hsimd_al := mainSimdPreserved_step hsimd_sh hcs
  obtain ⟨buf0, hbuf0_eq⟩ : ∃ p, rb_ret.x0 = p := ⟨rb_ret.x0, rfl⟩
  sym_open_inv as ⟨hbuf0_nz, _, _, hbuf0_bnd⟩
  rw [hbuf0_eq] at hbuf0_nz hbuf0_bnd ⊢; rw [hd_tn] at hbuf0_bnd ⊢
  let pa1 := pa - E.alloc.allocPhys dirBytes.length
  let sa1 := sa - E.alloc.allocSlots dirBytes.length
  sym_branch hbr_oom
  · exact absurd (beq_iff_eq.mp hbr_oom) hbuf0_nz
  · sym_steps 3
    refine Reaches.mono_pre (sepConj_mono_left _ (by
      conv => lhs; rw [pers_dup (P := ctx)]
      exact sepConj_mono Entails.rfl hctx_dir)) ?_
    rw [AtomSep.sepConj_assoc]
    have hcode_p : (ctx ∗ ptsTo pathPtr .discarded dirBytes) ⊢ CodeAtomLoaded mainAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    have hmc_p : (ctx ∗ ptsTo pathPtr .discarded dirBytes) ⊢ CodeAtomLoaded memcpyAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hmc_ctx
    have hmc_dst : buf0.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by rw [hd_tn]; exact hbuf0_bnd
    have hmc_src : pathPtr.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by rw [hd_tn]; exact hpath_bnd
    rw [show ptsToUninit buf0 dirBytes.length =
      ptsToUninit buf0 (BitVec.ofNat 64 dirBytes.length).toNat by rw [hd_tn]]
    sym_call (AbiCallOk.mono_ctx hmc_p (memcpy_uninit_sym_ok .discarded dirBytes E.hpl.hrm.sym_memcpy))
    have hsimd_mc := mainSimdPreserved_step hsimd_al hcs
    sym_open_inv as ⟨_⟩
    refine Reaches.mono_pre
      (by rw [← AtomSep.sepConj_assoc]; exact sepConj_mono_left _ (sepConj_elim_left _ _)) ?_
    have hself_bnd : ((rb0.sp - 96#64) - 0x28#64).toNat + 16 ≤ 2 ^ 64 := selfPtr_bnd hsp0_bnd
    have hself_split : ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ⊢
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x18#64) 8 := by
      rw [AtomSep.ptsToUninit_add (addr := (rb0.sp - 96#64) - 0x28#64) (m := 16) (n := 8) (by decide),
          selfPtr_add16 rb0.sp]
      exact Entails.rfl
    refine reaches_ent1 hself_split (by sep_frame; exact Entails.rfl) ?_
    sym_steps 7
    rw [← selfPtr_add16 rb0.sp, show BitVec.ofNat 64 16 = 16#64 from rfl,
        ← ptsToU64_pair_eq ((rb0.sp - 96#64) - 0x28#64)]
    let cap1 := rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1)
    have hcap1_le64 : cap1 ≤ 64 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
    have hcap1_ge : dirBytes.length + 1 ≤ cap1 := rawVecGrowCapGen_ge_req 1 dirBytes.length (dirBytes.length + 1)
    have hdr1_eq : rawVecGrowCapGen 1 dirBytes.length
        ((BitVec.ofNat 64 dirBytes.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) = cap1 := by
      rw [hd_tn]; rfl
    have hdr1_max : 1 * rawVecGrowCapGen 1 dirBytes.length
        ((BitVec.ofNat 64 dirBytes.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ≤ E.alloc.maxReq := by
      rw [hdr1_eq, Nat.one_mul]; have := E.hmax_req; omega
    have hdr1_p : E.alloc.reallocPhys (1 * rawVecGrowCapGen 1 dirBytes.length
        ((BitVec.ofNat 64 dirBytes.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat)) ≤ pa1 := by
      rw [hdr1_eq, Nat.one_mul]; dsimp [pa1, cap1] at *; omega
    have hdr1_s : E.alloc.reallocSlots (1 * rawVecGrowCapGen 1 dirBytes.length
        ((BitVec.ofNat 64 dirBytes.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat)) ≤ sa1 := by
      rw [hdr1_eq, Nat.one_mul]; dsimp [sa1, cap1] at *; omega
    have hdr_stk : 112 + E.alloc.reallocStackNeed ≤ E.remCap := E.hrem_realloc
    rw [show E.alloc.Block buf0 dirBytes.length =
      (ptsToUninit (buf0 + BitVec.ofNat 64 dirBytes.length) (1 * dirBytes.length - dirBytes.length) ∗
        E.alloc.Block buf0 (1 * dirBytes.length)) by simp [AtomSep.ptsToUninit_zero, AtomSep.emp_sepConj]]
    sym_call (cli_do_reserve_grow_gen_ok E.alloc ((rb0.sp - 96#64) - 0x28#64) buf0 1 1 dirBytes.length dirBytes pa1 sa1
      E.hpl.parse hp_ctx)
    have hsimd_dr1 := mainSimdPreserved_step hsimd_mc hcs
    sym_open_inv as ⟨buf1, hbuf1_nz, _, _, hbuf1_bnd⟩
    rw [hdr1_eq, Nat.one_mul] at hbuf1_bnd; rw [hdr1_eq, Nat.one_mul, Nat.one_mul]
    let pa2 := pa1 - E.alloc.reallocPhys cap1 + E.alloc.freeRefund dirBytes.length
    let sa2 := sa1 - E.alloc.reallocSlots cap1
    have hp16_1 : (ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf1) ∗
        ptsTo (((rb0.sp - 96#64) - 0x28#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 dirBytes.length))) =
        ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf1 ++ leBytes64 (BitVec.ofNat 64 dirBytes.length)) := by
      rw [show ((rb0.sp - 96#64) - 0x28#64) + 16#64 = (((rb0.sp - 96#64) - 0x28#64) + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsToU64_pair_eq (((rb0.sp - 96#64) - 0x28#64) + 8#64) _ _
    have hu1_split : ptsToUninit (buf1 + BitVec.ofNat 64 dirBytes.length) (cap1 - dirBytes.length) =
        (ptsToUninit (buf1 + BitVec.ofNat 64 dirBytes.length) 1 ∗
          ptsToUninit (buf1 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap1 - (dirBytes.length + 1))) := by
      conv => lhs; rw [show cap1 - dirBytes.length = 1 + (cap1 - (dirBytes.length + 1)) by omega]
      rw [AtomSep.ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_nat64 (by omega)]
    unfold ptsToU64 at *; rw [hu1_split]
    refine reaches_rw2 hp16_1 (by sep_frame; exact Entails.rfl) ?_
    rw [← selfPtr_add8 rb0.sp]
    sym_steps 5; rw [selfPtr_add8 rb0.sp, ← hp16_1, selfPtr_add16 rb0.sp]; sym_steps 3
    have hslash_join : (ptsTo buf1 .full dirBytes ∗ ptsTo (buf1 + BitVec.ofNat 64 dirBytes.length) .full [0x2f#8]) =
        ptsTo buf1 .full (dirBytes ++ [0x2f#8]) :=
      (AtomSep.ptsTo_append (addr := buf1) (dq := .full) (bs1 := dirBytes) (bs2 := [0x2f#8]) (by simp; omega)).symm
    refine reaches_rw2 hslash_join (by sep_frame; exact Entails.rfl) ?_
    have hd1_add : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) := bv_add_nat64 (by omega)
    have hrem_sub : BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 dirBytes.length + 1#64) =
        BitVec.ofNat 64 (cap1 - (dirBytes.length + 1)) := by rw [hd1_add, bv_sub_of_le64 (by omega) hcap1_ge]
    have hfin : ∀ (rbFin : MachineRegs),
        NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rbFin →
        rbFin.x26 = x26v → rbFin.x27 = elemPtr + 40#64 →
        (regsOwn rbFin ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
          fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
          (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v) ∗
          E.alloc.Heap (pa - E.entryPhys) (sa - E.entrySlots) ∗
          (ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ctx ∗
            ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr))) ⊢
          ∃ₛ rb' : MachineRegs,
            ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb' ∧
              rb'.x26 = x26v ∧ rb'.x27 = elemPtr + 40#64⌝ ∗
            regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
            fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
            ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
            (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v) ∗
            E.alloc.Heap (pa - E.entryPhys) (sa - E.entrySlots) := by
      intro rbFin hregsFin hx26Fin hx27Fin
      refine Entails.trans ?_ (sepExists_intro _ rbFin)
      refine pure_sepConj_intro_left ⟨hregsFin, hx26Fin, hx27Fin⟩ ?_
      exact Entails.trans (by sep_perm : _ ⊢ ctx ∗ (regsOwn rbFin ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
        openatCap ∗ fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v) ∗
        E.alloc.Heap (pa - E.entryPhys) (sa - E.entrySlots))) (sepConj_elim_right ctx _)
    sym_branch hbr_hi
    · have hk_gt : ¬ (dirBytes.length + 1 + k.length ≤ cap1) := by
        rw [hrem_sub] at hbr_hi; simp only [decide_eq_true_eq] at hbr_hi
        rw [BitVec.lt_def, hk_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hbr_hi; omega
      sym_steps 5
      let cap2 := rawVecGrowCapGen 1 cap1 ((dirBytes.length + 1) + k.length)
      have hcap2_le : cap2 ≤ 8192 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
      have hcap2_fit : dirBytes.length + 1 + k.length ≤ cap2 := rawVecGrowCapGen_ge_req 1 cap1 ((dirBytes.length + 1) + k.length)
      have hd1_tn : (BitVec.ofNat 64 (dirBytes.length + 1)).toNat = dirBytes.length + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hdr2_eq : rawVecGrowCapGen 1 cap1
          ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat) = cap2 := by rw [hd1_add, hd1_tn, hk_tn]
      have hbud_p' : E.alloc.allocPhys dirBytes.length + E.alloc.reallocPhys cap1 + E.alloc.reallocPhys cap2 ≤ E.entryPhys := by
        simpa only [cap1, cap2, hk_gt, ↓reduceIte] using hbud_p
      have hbud_s' : E.alloc.allocSlots dirBytes.length + E.alloc.reallocSlots cap1 + E.alloc.reallocSlots cap2 ≤ E.entrySlots := by
        simpa only [cap1, cap2, hk_gt, ↓reduceIte] using hbud_s
      have hdr2_max : 1 * rawVecGrowCapGen 1 cap1
          ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat) ≤ E.alloc.maxReq := by
        rw [hdr2_eq, Nat.one_mul]; have := E.hmax_req; omega
      have hdr2_p : E.alloc.reallocPhys (1 * rawVecGrowCapGen 1 cap1
          ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat)) ≤ pa2 := by
        rw [hdr2_eq, Nat.one_mul]; dsimp [pa2, pa1]; omega
      have hdr2_s : E.alloc.reallocSlots (1 * rawVecGrowCapGen 1 cap1
          ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat)) ≤ sa2 := by
        rw [hdr2_eq, Nat.one_mul]; dsimp [sa2, sa1]; omega
      have hdr2_len : (dirBytes ++ [0x2f#8]).length ≤ 1 * cap1 := by simp [List.length_append]; omega
      rw [show cap1 - (dirBytes.length + 1) = 1 * cap1 - (dirBytes.length + 1) by rw [Nat.one_mul],
          show E.alloc.Block buf1 cap1 = E.alloc.Block buf1 (1 * cap1) by rw [Nat.one_mul],
          ← selfPtr_add16 rb0.sp]
      sym_call (cli_do_reserve_grow_gen_ok E.alloc ((rb0.sp - 96#64) - 0x28#64) buf1 1 1 cap1 (dirBytes ++ [0x2f#8]) pa2 sa2
        E.hpl.parse hp_ctx)
      have hsimd_dr2 := mainSimdPreserved_step hsimd_dr1 hcs
      sym_open_inv as ⟨buf2, hbuf2_nz, _, _, hbuf2_bnd⟩
      rw [hdr2_eq, Nat.one_mul] at hbuf2_bnd; rw [hdr2_eq, Nat.one_mul, Nat.one_mul]
      let pa3 := pa2 - E.alloc.reallocPhys cap2 + E.alloc.freeRefund cap1
      let sa3 := sa2 - E.alloc.reallocSlots cap2
      have hp16_2 : (ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf2) ∗
          ptsTo (((rb0.sp - 96#64) - 0x28#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 dirBytes.length + 1#64))) =
          ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf2 ++ leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1))) := by
        rw [hd1_add, show ((rb0.sp - 96#64) - 0x28#64) + 16#64 = (((rb0.sp - 96#64) - 0x28#64) + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
        exact ptsToU64_pair_eq (((rb0.sp - 96#64) - 0x28#64) + 8#64) _ _
      unfold ptsToU64 at *; refine reaches_rw2 hp16_2 (by sep_frame; exact Entails.rfl) ?_
      rw [← selfPtr_add8 rb0.sp]; sym_steps 3; rw [selfPtr_add8 rb0.sp]
      refine reaches_forget_rawvec24 ((rb0.sp - 96#64) - 0x28#64) (BitVec.ofNat 64 cap2) buf2
        (BitVec.ofNat 64 (dirBytes.length + 1)) (by sep_frame; exact Entails.rfl)
        (reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbT hrbT => ?_)
      have hpa3_le : pa - E.entryPhys ≤ pa3 := by dsimp [pa3, pa2, pa1]; omega
      have hsa3_le : sa - E.entrySlots ≤ sa3 := by dsimp [sa3, sa2, sa1]; omega
      refine reaches_ent1 (E.alloc.Heap_mono hpa3_le hsa3_le) (by dsimp only [pa3, sa3]; sep_frame; exact Entails.rfl) ?_
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (main_commit_nonempty_tail_gen (paFin := pa - E.entryPhys) (saFin := sa - E.entrySlots)
          E hsp0_al hsp0_bnd hdir_pos hval hcap2_fit hcap2_le hbuf2_nz hbuf2_bnd hk_bnd hv_bnd
          ⟨by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT],
           by rw [hrbT]; exact hsimd_dr2⟩
          (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])) ?_
      sym_open_inv as ⟨rbFin, hregsFin, hx26Fin, hx27Fin⟩
      exact reaches_here (Entails.trans (by sep_perm) (hfin rbFin hregsFin hx26Fin hx27Fin))
    · have hk_fit : dirBytes.length + 1 + k.length ≤ cap1 := by
        have hc64 : cap1 ≤ 64 := hcap1_le64
        rw [hrem_sub] at hbr_hi; simp only [decide_eq_false_iff_not] at hbr_hi
        rw [BitVec.lt_def, hk_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hbr_hi; omega
      have hbud_p' : E.alloc.allocPhys dirBytes.length + E.alloc.reallocPhys cap1 ≤ E.entryPhys := by
        simpa only [cap1, hk_fit, ↓reduceIte, Nat.add_zero] using hbud_p
      have hbud_s' : E.alloc.allocSlots dirBytes.length + E.alloc.reallocSlots cap1 ≤ E.entrySlots := by
        simpa only [cap1, hk_fit, ↓reduceIte, Nat.add_zero] using hbud_s
      sym_branch hbr_cbz
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_cbz) (by omega)
      · rw [← selfPtr_add16 rb0.sp]
        refine reaches_forget_vecHdr24 ((rb0.sp - 96#64) - 0x28#64) (BitVec.ofNat 64 cap1) buf1
          (BitVec.ofNat 64 dirBytes.length + 1#64) (by sep_frame; exact Entails.rfl)
          (reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbT hrbT => ?_)
        have hpa2_le : pa - E.entryPhys ≤ pa2 := by dsimp [pa2, pa1]; omega
        have hsa2_le : sa - E.entrySlots ≤ sa2 := by dsimp [sa2, sa1]; omega
        refine reaches_ent1 (E.alloc.Heap_mono hpa2_le hsa2_le) (by dsimp only [pa2, sa2]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (main_commit_nonempty_tail_gen (paFin := pa - E.entryPhys) (saFin := sa - E.entrySlots)
            E hsp0_al hsp0_bnd hdir_pos hval hk_fit (by omega) hbuf1_nz hbuf1_bnd hk_bnd hv_bnd
            ⟨by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT],
             by rw [hrbT]; exact hsimd_dr1⟩
            (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]; exact hd1_add) (by rw [hrbT]) (by rw [hrbT])) ?_
        sym_open_inv as ⟨rbFin, hregsFin, hx26Fin, hx27Fin⟩
        exact reaches_here (Entails.trans (by sep_perm) (hfin rbFin hregsFin hx26Fin hx27Fin))

theorem main_commit_dir_nonempty_loop_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 : MachineRegs} {cstrBufPtr pathPtr : BitVec 64} {totalLen pairsLen : Nat} {dirBytes : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 32)
    (hpath_bnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64) (hctx_dir : ctx ⊢ ptsTo pathPtr .discarded dirBytes) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges)
      (elemPtr : BitVec 64) (entries : FsPath → Option FsEntry) (pa sa : Nat) (rb : MachineRegs),
      (kv :: rest).length ≤ 256 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      CommitDirValid dirBytes entries (kv :: rest) → CommitDirKeyOk E.KeyOk dirBytes.length (kv :: rest) →
      (kv :: rest).length * E.entryPhys ≤ pa → (kv :: rest).length * E.entrySlots ≤ sa →
      NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb →
      rb.x26 = BitVec.ofNat 64 (48 * (kv :: rest).length) → rb.x27 = elemPtr + 40#64 →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0x900#64) (pl.atomAddr mainAtom.id + 0xa70#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
          fsEntries .full entries ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          DirEntrySliceOwn E.alloc.Block elemPtr .full (kv :: rest) ∗ E.alloc.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
          fsEntries .full (commitDirChanges dirBytes entries (kv :: rest)) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          DirEntrySliceOwn E.alloc.Block elemPtr .full (kv :: rest) ∗
          E.alloc.Heap (pa - (kv :: rest).length * E.entryPhys) (sa - (kv :: rest).length * E.entrySlots)) := by
  intro kv rest
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  induction rest generalizing kv with
  | nil =>
    rcases kv with ⟨k, v⟩; intro elemPtr entries pa sa rb hlen hbnd hval hkeys hphys hslots hregs h26 h27
    unfold ReachesAt; dsimp only [DirEntrySliceOwn, CommitDirValid, commitDirChanges] at hval ⊢
    rcases hval with ⟨hval1, _⟩
    have hkey1 : E.KeyOk dirBytes.length k := hkeys (k, v) (List.mem_cons_self ..)
    refine reaches_bind_ctx
      (main_commit_nonempty_one_gen (pa := pa) (sa := sa) E hsp0_al hsp0_bnd hdir_pos hdir_le
        hpath_bnd hctx_dir hval1 hkey1 (by simp at hphys; omega) (by simp at hslots; omega) hregs h26 h27)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx26_1, hx27_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 = { rb1 with sp := rb0.sp - 1248#64, x26 := 48#64, x27 := elemPtr + 40#64 } := by
      cases rb1; dsimp only [List.length_singleton, Nat.mul_one] at hsp1 hx26_1 hx27_1 ⊢; subst hsp1 hx26_1 hx27_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    simp only [List.length_singleton, Nat.one_mul]; sym_steps 2; sym_branch hbr_ne; sym_steps 1
    refine reaches_inspect_regs fun rbE hrbE => reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
    have hpE : NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rbE := by
      rw [hrbE]; exact ⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1,
        hregs1.2.2.2.2.2.1, hregs1.2.2.2.2.2.2⟩
    exact pure_sepConj_intro_left hpE (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))
  | cons kv2 rest2 ih =>
    rcases kv with ⟨k, v⟩; intro elemPtr entries pa sa rb hlen hbnd hval hkeys hphys hslots hregs h26 h27
    unfold ReachesAt
    rw [show DirEntrySliceOwn E.alloc.Block elemPtr .full ((k, v) :: kv2 :: rest2) =
      (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v ∗
        DirEntrySliceOwn E.alloc.Block (elemPtr + 48#64) .full (kv2 :: rest2)) from rfl]
    rcases hval with ⟨hval1, hval_rest⟩
    have hkey1 : E.KeyOk dirBytes.length k := hkeys (k, v) (List.mem_cons_self ..)
    have hkeys_rest : CommitDirKeyOk E.KeyOk dirBytes.length (kv2 :: rest2) := fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
    refine reaches_bind_ctx
      (main_commit_nonempty_one_gen (pa := pa) (sa := sa) E hsp0_al hsp0_bnd hdir_pos hdir_le
        hpath_bnd hctx_dir hval1 hkey1
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hphys; omega)
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hslots; omega) hregs h26 h27)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx26_1, hx27_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 =
        { rb1 with sp := rb0.sp - 1248#64, x26 := BitVec.ofNat 64 (48 * (((k, v) :: kv2 :: rest2).length)),
                   x27 := elemPtr + 40#64 } := by
      cases rb1; dsimp only at hsp1 hx26_1 hx27_1 ⊢; subst hsp1 hx26_1 hx27_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    sym_steps 2; sym_branch hbr_ne
    · refine reaches_inspect_regs fun rbNext hrbNext => ?_
      obtain ⟨entries1, hent1⟩ :
          ∃ e, e = updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v)) :=
        ⟨_, rfl⟩
      rw [show commitDirChanges dirBytes entries ((k, v) :: kv2 :: rest2) =
        commitDirChanges dirBytes (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v)))
          (kv2 :: rest2) from rfl]
      rw [← hent1] at hval_rest ⊢
      have hregsN : NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rbNext := by
        rw [hrbNext]; exact ⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1,
          hregs1.2.2.2.2.2.1, hregs1.2.2.2.2.2.2⟩
      have hx26N : rbNext.x26 = BitVec.ofNat 64 (48 * ((kv2 :: rest2).length)) := by
        rw [hrbNext]; dsimp only [List.length_cons]
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
            bv_sub_of_le64 (by simp only [List.length_cons] at hlen; omega) (by omega)]; congr 1
      have hx27N : rbNext.x27 = (elemPtr + 48#64) + 40#64 := by rw [hrbNext]; dsimp only; rw [BitVec.add_assoc]; rfl
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih kv2 (elemPtr + 48#64) entries1 (pa - E.entryPhys) (sa - E.entrySlots) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
                Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
              simp only [List.length_cons] at hbnd ⊢; omega)
          hval_rest hkeys_rest
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hphys ⊢; omega)
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hslots ⊢; omega)
          hregsN hx26N hx27N) ?_
      sym_open_inv as ⟨rbE, hregsE⟩
      rw [show (pa - E.entryPhys) - (kv2 :: rest2).length * E.entryPhys =
            pa - ((k, v) :: kv2 :: rest2).length * E.entryPhys by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
          show (sa - E.entrySlots) - (kv2 :: rest2).length * E.entrySlots =
            sa - ((k, v) :: kv2 :: rest2).length * E.entrySlots by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega]
      refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
      exact pure_sepConj_intro_left hregsE (by sep_perm)
    · exact absurd (by simpa [Bool.not_eq_true, bne_eq_false_iff_eq] using hbr_ne) (mul48_cons2_ne_256 hlen)

theorem main_commit_dir_nonempty_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {cstrBufPtr pathPtr : BitVec 64} {totalLen pairsLen : Nat} {dirBytes : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 32)
    (hpath_bnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64) (hctx_dir : ctx ⊢ ptsTo pathPtr .discarded dirBytes) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges)
      (elemPtr : BitVec 64) (entries : FsPath → Option FsEntry) (pa sa : Nat) (rb : MachineRegs),
      (kv :: rest).length ≤ 16 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      CommitDirValid dirBytes entries (kv :: rest) →
      (kv :: rest).length * COMMIT_ENTRY_PHYS ≤ pa → (kv :: rest).length * COMMIT_ENTRY_SLOTS ≤ sa →
      NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb →
      rb.x26 = BitVec.ofNat 64 (48 * (kv :: rest).length) → rb.x27 = elemPtr + 40#64 →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0x900#64) (pl.atomAddr mainAtom.id + 0xa70#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ openatCap ∗
          fsEntries .full entries ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          DirEntrySliceOwn m.Block elemPtr .full (kv :: rest) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ openatCap ∗
          fsEntries .full (commitDirChanges dirBytes entries (kv :: rest)) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          DirEntrySliceOwn m.Block elemPtr .full (kv :: rest) ∗
          m.Heap (pa - (kv :: rest).length * COMMIT_ENTRY_PHYS) (sa - (kv :: rest).length * COMMIT_ENTRY_SLOTS)) :=
  fun kv rest elemPtr entries pa sa rb hlen hbnd hval => by
    simpa only [CommitEnv.ofMainCalleeDeps_Heap, CommitEnv.ofMainCalleeDeps_Block,
      CommitEnv.ofMainCalleeDeps_remCap, CommitEnv.ofMainCalleeDeps_entryPhys,
      CommitEnv.ofMainCalleeDeps_entrySlots, CommitEnv.ofMainCalleeDeps_KeyOk] using
      main_commit_dir_nonempty_loop_gen (CommitEnv.ofMainCalleeDeps deps) hsp0_al
        (by dsimp [mainStackNeed] at hsp0_bnd; omega) hdir_pos hdir_le hpath_bnd hctx_dir
        kv rest elemPtr entries pa sa rb (by omega) hbnd hval
        (by rw [CommitEnv.ofMainCalleeDeps_KeyOk]; exact fun _ _ => trivial)

end LibsignalBinary.Proofs.Cli.MainExecCommit
