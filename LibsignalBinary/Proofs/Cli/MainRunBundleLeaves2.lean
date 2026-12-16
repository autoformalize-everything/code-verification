/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Cli.Io -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `public::{split_signed, read_bundle::{closure#0}}` Contracts (`Cli.MainRunBundleLeaves2`)

Proves `0-sorry` contracts `split_signed_atom_ok` (`92i`) and `read_bundle_closure_atom_ok` (`54i`)
for `libsignal_cli::run` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunBundleLeaves2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches MachineRegs
  regsOwn StackBelow
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add
  fdCredit fsEntries roDataAtomLoaded_noRelocs
  bupd_intro bupd_mono sepExists_intro sepExists_elim
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord
  RustVecU8Own SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Cli.IoBase (IoPlacement IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  splitId splitSigned pathBytes SplitIdResultOwn SplitSignedResultOwn
  CliParsePlacement CliParseLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  cli_drop_glue_spe_any_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  BundleFileValidRead bundleReadFileOpt
  storesPathSpec_frameX16 storesPathSpec_frameX30 CliMainRunLeafDeps
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice pack_spe_invalid_state
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  splitSignedAtom readBundleClosureAtom
  pers_pair reaches_drop_ro len_leBytes32 len_leBytes64 len_leBytes128 le128_append64
  ze64_tr32_4 ze64_tr32_6 ze64_tr32_14 ze64_tr32_22
  reaches_pull_pure_4 reaches_mat_uninit aligned_off_props ptsToU64_pair_eq
  reaches_prep_overlap14 reaches_prep_overlap22 extract_malformed_words extract_unreadable_slices
  readFileBundleSpec_frameX16 readFileBundleSpec_frameX30 read_file_bundle_sym_ok
  splitIdSpec_frameX16 splitIdSpec_frameX30 split_id_atom_ok
)
open LibsignalBinary.Generated.Cli (
  cst4_offcAtom cst16_off0Atom cst16_off20Atom
  lanon_003f00a79e91920624d59726495b7b90_64Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30

theorem reaches_stack_bound {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B rest : SepProp} {sp : BitVec 64} {cap : Nat} {post : BitVec 64 → SepProp}
    (hk : cap ≤ sp.toNat → Reaches onExit pc (A ∗ B ∗ StackBelow sp cap ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ StackBelow sp cap ∗ rest) post := by
  have hdup : StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
    unfold StackBelow
    exact Entails.trans (sepConj_mono_left _ (pers_pair Entails.rfl Entails.rfl))
      (Entails.of_eq (sepConj_assoc _ _ _))
  refine Reaches.mono_pre (by sep_rw [hdup]; sep_perm) (Reaches.pure_left hk)

private theorem le128_w128_quad (a b c d : BitVec 64) :
    leBytes128 (word128OfBytesLE
      (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
      leBytes64 c ++ leBytes64 d := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE
    (xs := leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) (off := 16)
    (by change 16 + 16 ≤ 32; decide)]
  rfl

private theorem leBytes32_split_u64 (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
  have hb (a b : BitVec 8)
      (h : ∀ i < 8, a.getLsbD i = b.getLsbD i) : a = b :=
    BitVec.eq_of_getLsbD_eq h
  dsimp only [leBytes32, leBytes64, List.cons_append, List.nil_append]
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) rfl

private theorem ptsToU64_eq_u32_pair (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w =
      (ptsToU32 p dq (w.truncate 32) ∗ ptsToU32 (p + 4#64) dq ((w >>> 32).truncate 32)) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [← leBytes32_split_u64 w, ptsTo_append (addr := p) (by simp)]
  simp

private theorem splitId_rest_le {bs rest : List (BitVec 8)} {id : BitVec 32}
    (h : splitId bs = some (id, rest)) : rest.length + 4 = bs.length := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩⟩ <;> simp [splitId] at h
  rcases h with ⟨_, rfl⟩; simp

private theorem pack_malf14_cst20_spe {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst bufPtr : BitVec 64)
    (hdst48 : dst.toNat + 48 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + 14 ≤ 2 ^ 64) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE cst16_off20Atom.bytes 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
      ptsTo (dst + 32#64) .full
        (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
          leBytes64 6#64) ∗
      (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
        ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) ∗
      m.Block bufPtr 14) ⊢
    SignalProtocolErrorAnyOwn m.Block dst .full := by
  have hcst_eq : leBytes128 (word128OfBytesLE cst16_off20Atom.bytes 0) =
      leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 14#64 := by decide
  have hbuf14 : (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
      ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) =
      ptsTo bufPtr .full
        ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) := by
    have h := ptsTo_append (addr := bufPtr) (dq := .full)
      (bs1 := (leBytes64 0x656d726f666c616d#64).take 6)
      (bs2 := leBytes64 0x656c69662064656d#64) (by decide)
    simpa using h.symm
  have hhdr24 : (dst + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hvec : (ptsToU64 (dst + 8#64) .full 14#64 ∗
      ptsTo (dst + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
      ptsTo bufPtr .full
        ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) ∗
      m.Block bufPtr 14) ⊢
      RustVecU8Own m.Block (dst + 8#64) .full
        ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) := by
    rw [← ptsToU64_pair_eq (dst + 16#64) bufPtr 14#64]
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 14)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [show (14 : Nat) ≠ 0 by decide, ↓reduceIte,
      show ((leBytes64 0x656d726f666c616d#64).take 6 ++
        leBytes64 0x656c69662064656d#64).length = 14 by decide,
      Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨hhdr24, Nat.le_refl _, by decide, hbuf_ne, hbuf_bnd⟩
      (by sep_cancel)
  rw [hcst_eq, ← ptsToU64_pair_eq dst (speTagBaseWord + 1#64) 14#64, hbuf14]
  sep_rw [hvec]
  exact Entails.trans (by sep_perm)
    (pack_spe_invalid_state m.Block
      (msgBs := (leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64)
      (tail16 := leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
        leBytes64 6#64)
      hdst48 rfl)

private theorem reaches_forget_splitId_ok48 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w2 w3 : BitVec 64) (id : BitVec 32)
    (pad4 tail16 : List (BitVec 8)) (hpad4 : pad4.length = 4) (htail16 : tail16.length = 16)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full id ∗
      ptsTo (p + 12#64) .full pad4 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full tail16) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 8#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 12#64) 4 (by sep_frame; exact Entails.rfl) hpad4 ?_
  refine reaches_forget_ptsTo (p + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 24#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 32#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
  refine reaches_merge_uninit p 8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 12 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 32 16 (by decide) (by sep_frame) hk

/-! ## 1. `public::split_signed` (`splitSignedAtom`, `92i`) -/

@[expose] def splitSignedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr filePtr : BitVec 64) (dqFile : Dfrac)
    (fileBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 192 + Nat.max m.mallocStackNeed (32 + m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = filePtr ∧ rb.x2 = BitVec.ofNat 64 fileBs.length ∧
      fileBs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBs.length ≤ 2 ^ 64 ∧
      2 * mallocPhysCost 14 ≤ physAvail ∧ 2 * mallocSlotsCost 14 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo filePtr dqFile fileBs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    SplitSignedResultOwn m.Block sretPtr filePtr fileBs ∗
    ptsTo filePtr dqFile fileBs ∗
    m.Heap (physAvail - 2 * mallocPhysCost 14) (slotsAvail - 2 * mallocSlotsCost 14)

#derive_abi_frames splitSignedSpec

set_option maxHeartbeats 400000 in
theorem split_signed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr filePtr : BitVec 64) (dqFile : Dfrac) (fileBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl_p : CliParsePlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_p : ctx ⊢ CliParseLoadedCtx pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr splitSignedAtom.id) ctx
      (splitSignedSpec m sretPtr filePtr dqFile fileBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded splitSignedAtom pl :=
    Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel)
  have hro_malf : ctx ⊢
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
        0x656d726f666c616d#64 ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
        0x656c69662064656d#64 :=
    Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
      (extract_malformed_words pl)
  have hro_cst20 : ctx ⊢ ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded cst16_off20Atom.bytes :=
    Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
      (roDataAtomLoaded_noRelocs rfl (by decide))
  have v1c := hpl_p.no_veneers splitSignedAtom.id 0x1c
  have v3c := hpl_p.no_veneers splitSignedAtom.id 0x3c
  have v48 := hpl_p.no_veneers splitSignedAtom.id 0x48
  have vdc := hpl_p.no_veneers splitSignedAtom.id 0xdc
  have ve8 := hpl_p.no_veneers splitSignedAtom.id 0xe8
  have v130 := hpl_p.no_veneers splitSignedAtom.id 0x130
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_p.runtime hrt
  let pa1 := physAvail - mallocPhysCost 14
  let sa1 := slotsAvail - mallocSlotsCost 14
  have halloc := rust_alloc_in_runtime_ctx m pa1 sa1 hpl_p.runtime hrt hm
  have hpure_a :
      1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hadd_ro : ctx ⊢ ctx ∗ CodeAtomLoaded splitSignedAtom pl ∗
      (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
        0x656d726f666c616d#64 ∗
       ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
        0x656c69662064656d#64) ∗
      ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded cst16_off20Atom.bytes :=
    pers_pair Entails.rfl (pers_pair hcode (pers_pair hro_malf hro_cst20))
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [splitSignedSpec]
  refine reaches_pull_pure_4 ?_
  rintro ⟨hx0, hx1, hx2, hlen63, hsret48, hf_bnd, hphys2, hslots2⟩
  subst hx0 hx1
  sep_rw [hadd_ro]
  sym_stack_alloc 96
  have hsp48 : (rb.sp - 96#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 96 ≤ rb.sp.toNat; omega)]
    have := rb.sp.isLt; change rb.sp.toNat - 96 + 48 ≤ 2 ^ 64; omega
  sym_steps; rw [hx2]
  have hpure_sid : mallocPhysCost 14 ≤ physAvail ∧ mallocSlotsCost 14 ≤ slotsAvail :=
    ⟨by omega, by omega⟩
  sym_call (split_id_atom_ok m (rb.sp - 96#64) rb.x1 dqFile fileBs physAvail slotsAvail
    hpl_p hpl_d hctx_p hctx_d hrt hm)
  have hpa_sub : pa1 - mallocPhysCost 14 = physAvail - 2 * mallocPhysCost 14 := by
    dsimp [pa1]; omega
  have hsa_sub : sa1 - mallocSlotsCost 14 = slotsAvail - 2 * mallocSlotsCost 14 := by
    dsimp [sa1]; omega
  cases hsid : splitId fileBs with
  | none =>
    have hss_none : splitSigned fileBs = none := by simp [splitSigned, hsid]
    dsimp only [SplitIdResultOwn, SplitSignedResultOwn]; rw [hsid, hss_none]
    dsimp only
    sep_rw [speAnyOwn_detach6 m.Block (rb.sp - 96#64)]
    sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne2, _⟩
    rw [ptsToU64_eq_u32_pair ((rb.sp - 96#64) + 8#64) .full w1]
    have hp16_23 := ptsToU64_pair_eq ((rb.sp - 96#64) + 16#64) w2 w3
    have hp16_45 := ptsToU64_pair_eq ((rb.sp - 96#64) + 32#64) w4 w5
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp16_23 hp16_45 ⊢
    sep_rw [Entails.of_eq hp16_23]; sep_rw [Entails.of_eq hp16_45]
    rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := rb.x0 + 8#64) (m := 8) (n := 32) (by decide),
        ptsToUninit_add (addr := (rb.x0 + 8#64) + 8#64) (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps; sym_branch hbne
    · sym_steps
      have hmono := m.Heap_mono
        (phys := physAvail - mallocPhysCost 14) (phys' := physAvail - 2 * mallocPhysCost 14)
        (slots := slotsAvail - mallocSlotsCost 14) (slots' := slotsAvail - 2 * mallocSlotsCost 14)
        (by omega) (by omega)
      refine Reaches.mono_pre (by sep_rw [hmono]; exact Entails.rfl) ?_
      sym_stack_free; sym_ret
      rw [le128_append64, leBytes32_split_u64 w1,
          ← ptsToU64_pair_eq (rb.x0 + 16#64) w2 w3,
          ← ptsToU64_pair_eq (rb.x0 + 32#64) w4 w5]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hre := speAnyOwn_reattach6 m.Block (dst := rb.x0)
        (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) hsret48
      refine Entails.trans ?_ (bupd_intro _)
      sep_rw [hre]; sep_cancel
    · exfalso
      simp at hbne
      have hw0 : w0 = resultOkNeg2Word := by dsimp [resultOkNeg2Word]; bv_omega
      exact hw0_ne2 hw0
  | some p =>
    rcases p with ⟨id, rest⟩
    have hrest_eq := splitId_rest_le hsid
    have hrest_tn : (BitVec.ofNat 64 rest.length).toNat = rest.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [SplitIdResultOwn]; rw [hsid]; dsimp only
    sym_open_inv as ⟨pad4, tail16, _, hpad4, htail16⟩
    sym_steps; sym_branch hbhs
    · have h64 : 64 ≤ rest.length := by
        simp only [decide_eq_true_eq, BitVec.le_def] at hbhs
        rw [hrest_tn] at hbhs
        exact hbhs
      have hss_ok : splitSigned fileBs =
          some (id, rest.take (rest.length - 64), rest.drop (rest.length - 64)) := by
        simp [splitSigned, hsid, h64]
      dsimp only [SplitSignedResultOwn]; rw [hss_ok]; dsimp only
      have hsub64 : BitVec.ofNat 64 rest.length - 64#64 =
          BitVec.ofNat 64 (rest.length - 64) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hrest_tn]; exact h64), hrest_tn]
        have hlt2 : rest.length - 64 < 2 ^ 64 := by omega
        change rest.length - 64 = (rest.length - 64) % 2 ^ 64
        exact (Nat.mod_eq_of_lt hlt2).symm
      have hklen : (rest.take (rest.length - 64)).length = rest.length - 64 := by
        rw [List.length_take]; omega
      sym_step
      refine reaches_forget_splitId_ok48 (rb.sp - 96#64) _ _ _ _ pad4 tail16 hpad4 htail16
        (by sep_frame; exact Entails.rfl) ?_
      sym_call hshim; sym_steps
      have hpure_alloc :
          1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat ∧
          mallocPhysCost (14#64 : BitVec 64).toNat ≤ pa1 ∧
          mallocSlotsCost (14#64 : BitVec 64).toNat ≤ sa1 :=
        ⟨hpure_a.1, hpure_a.2.1, hpure_a.2.2.1, hpure_a.2.2.2, by dsimp [pa1]; omega,
          by dsimp [sa1]; omega⟩
      sym_call halloc
      sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
      obtain ⟨bufPtr, hbuf_eq⟩ : ∃ b, rb_ret.x0 = b := ⟨_, rfl⟩
      rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
      change bufPtr.toNat + 14 ≤ 2 ^ 64 at hbuf_bnd
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 14#64)).toNat = 14 from rfl]
      sym_branch hoom
      · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
      · rw [ptsToUninit_add (addr := bufPtr) (m := 8) (n := 6) (by decide),
            ptsToUninit_add (addr := rb.sp - 96#64) (m := 16) (n := 32) (by decide),
            ptsToUninit_add (addr := (rb.sp - 96#64) + 16#64) (m := 16) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0x10c
        refine reaches_prep_overlap14 bufPtr hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_
        sym_steps to 0x130
        sep_rw [pack_malf14_cst20_spe m (rb.sp - 96#64) bufPtr hsp48 hbuf_ne hbuf_bnd]
        sym_call (cli_drop_glue_spe_any_atom_ok m (rb.sp - 96#64)
          (pa1 - mallocPhysCost 14) (sa1 - mallocSlotsCost 14) hpl_d hctx_d hrt hm)
        rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide),
            ptsToUninit_add (addr := rb.x0 + 8#64) (m := 16) (n := 24) (by decide),
            ptsToUninit_add (addr := (rb.x0 + 8#64) + 16#64) (m := 4) (n := 20) (by decide),
            ptsToUninit_add (addr := ((rb.x0 + 8#64) + 16#64) + 4#64) (m := 4) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_mat_uninit (rb.x0 + 28#64) 4 (by sep_frame; exact Entails.rfl)
          fun outPad4 houtPad4 => ?_
        rw [hsub64]
        sym_steps; sym_stack_free
        rw [hpa_sub, hsa_sub]
        sym_ret
        have hze64 : BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 := rfl
        have hadd4 : BitVec.ofNat 64 (4 + (rest.length - 64)) =
            4#64 + BitVec.ofNat 64 (rest.length - 64) := by
          simp [BitVec.ofNat_add]
        rw [hklen, hze64, hadd4,
            ← ptsToU64_pair_eq (rb.x0 + 8#64) (rb.x1 + 4#64)
              (BitVec.ofNat 64 (rest.length - 64)),
            ← ptsToU64_pair_eq (rb.x0 + 32#64)
              (rb.x1 + (4#64 + BitVec.ofNat 64 (rest.length - 64))) 64#64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ outPad4)
        exact pure_sepConj_intro_left ⟨by omega, houtPad4⟩ (by sep_cancel)
    · have hlt64 : ¬ 64 ≤ rest.length := by
        simp only [decide_eq_false_iff_not, BitVec.le_def] at hbhs
        rw [hrest_tn] at hbhs
        exact hbhs
      have hss_none : splitSigned fileBs = none := by simp [splitSigned, hsid, hlt64]
      dsimp only [SplitSignedResultOwn]; rw [hss_none]; dsimp only
      refine reaches_forget_splitId_ok48 (rb.sp - 96#64) _ _ _ _ pad4 tail16 hpad4 htail16
        (by sep_frame; exact Entails.rfl) ?_
      sym_call hshim; sym_steps
      have hpure_alloc :
          1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat ∧
          mallocPhysCost (14#64 : BitVec 64).toNat ≤ pa1 ∧
          mallocSlotsCost (14#64 : BitVec 64).toNat ≤ sa1 :=
        ⟨hpure_a.1, hpure_a.2.1, hpure_a.2.2.1, hpure_a.2.2.2, by dsimp [pa1]; omega,
          by dsimp [sa1]; omega⟩
      sym_call halloc
      sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
      obtain ⟨bufPtr, hbuf_eq⟩ : ∃ b, rb_ret.x0 = b := ⟨_, rfl⟩
      rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
      change bufPtr.toNat + 14 ≤ 2 ^ 64 at hbuf_bnd
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 14#64)).toNat = 14 from rfl]
      sym_branch hoom
      · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
      · rw [ptsToUninit_add (addr := bufPtr) (m := 8) (n := 6) (by decide),
            ptsToUninit_add (addr := rb.sp - 96#64) (m := 16) (n := 32) (by decide),
            ptsToUninit_add (addr := (rb.sp - 96#64) + 16#64) (m := 16) (n := 16) (by decide),
            ptsToUninit_add (addr := rb.x0) (m := 16) (n := 32) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0x80
        refine reaches_prep_overlap14 bufPtr hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_
        sym_steps; sym_stack_free
        rw [hpa_sub, hsa_sub]
        sym_ret
        rw [ze64_tr32_14, ze64_tr32_6, le128_append64, le128_w128_quad]
        have hid64 : LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64AtomId =
            lanon_003f00a79e91920624d59726495b7b90_64Atom.id := rfl
        rw [hid64]
        have hsp16_32 :
            ptsTo (rb.x0 + 16#64) .full
              ((leBytes64 bufPtr ++ leBytes64 14#64) ++
               (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
                leBytes64 6#64)) =
            (ptsTo (rb.x0 + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
             ptsTo (rb.x0 + 32#64) .full
              (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
               leBytes64 6#64)) := by
          rw [ptsTo_append (addr := rb.x0 + 16#64) (by change 16 + 16 ≤ 2 ^ 64; decide)]
          simp only [show (leBytes64 bufPtr ++ leBytes64 14#64).length = 16 from rfl,
            BitVec.add_assoc, BitVec.reduceAdd]
        rw [hsp16_32]
        refine Entails.trans ?_ (bupd_intro _)
        sep_rw [pack_malf14_cst20_spe m rb.x0 bufPtr hsret48 hbuf_ne hbuf_bnd]
        sep_cancel

/-! ## 2. `public::read_bundle::{closure#0}` (`readBundleClosureAtom`, `54i`) -/

@[expose] def readBundleClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64)
    (dqDir dqName dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 80 + 8496 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = BitVec.ofNat 64 dirBytes.length ∧
      rb.x3 = namePtr ∧ rb.x4 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      BundleFileValidRead entries dirBytes nameBytes ∧
      PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ physAvail ∧
      PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ (pa' sa' : Nat),
      ⌜physAvail - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa' ∧
        slotsAvail - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa'⌝ ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full
        (bundleReadFileOpt entries dirBytes nameBytes) ∗
      ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa'

#derive_abi_frames readBundleClosureSpec

set_option maxHeartbeats 400000 in
theorem read_bundle_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr dirPtr namePtr : BitVec 64)
    (dqDir dqName dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_io : IoPlacement pl) (hpl_p : CliParsePlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_io : ctx ⊢ IoLoadedCtx pl) (hctx_p : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr readBundleClosureAtom.id) ctx
      (readBundleClosureSpec m sretPtr dirPtr namePtr dqDir dqName dqFs entries
        dirBytes nameBytes physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded readBundleClosureAtom pl :=
    Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel)
  have hro_unread := Entails.trans
    (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
    (extract_unreadable_slices pl)
  have hro_cst0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded cst16_off0Atom.bytes :=
    Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
      (roDataAtomLoaded_noRelocs rfl (by decide))
  have v18 := hpl_p.no_veneers readBundleClosureAtom.id 0x18
  have v28 := hpl_p.no_veneers readBundleClosureAtom.id 0x28
  have v5c := hpl_p.no_veneers readBundleClosureAtom.id 0x5c
  have v70 := hpl_p.no_veneers readBundleClosureAtom.id 0x70
  have v7c := hpl_p.no_veneers readBundleClosureAtom.id 0x7c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_p.runtime hrt
  have hadd_ro : ctx ⊢ ctx ∗ CodeAtomLoaded readBundleClosureAtom pl ∗
      (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
        (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
        ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ∗
      ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded cst16_off0Atom.bytes :=
    pers_pair Entails.rfl (pers_pair hcode (pers_pair hro_unread hro_cst0))
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [readBundleClosureSpec]
  refine reaches_stack_bound fun hsp_cap => ?_
  refine reaches_pull_pure_4 ?_
  rintro ⟨hx0, hx1, hx2, hx3, hx4, hsret48, hd_bnd, hn_bnd, hvalid, hphys, hslots⟩
  subst hx0 hx1 hx3
  sep_rw [hadd_ro]
  sym_stack_alloc 80
  have hsp_ge : 8576 ≤ rb.sp.toNat := by omega
  have hspF_tn : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 80 ≤ rb.sp.toNat; omega)]; rfl
  have hspF_al : (rb.sp - 80#64).toNat % 8 = 0 := by omega
  have hspF_nz : rb.sp - 80#64 ≠ 0#64 := by
    intro h0; have hz : (rb.sp - 80#64).toNat = 0 := by rw [h0]; rfl
    omega
  have hspF_24 : (rb.sp - 80#64).toNat + 24 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have hsp24_24 : ((rb.sp - 80#64) + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by have := rb.sp.isLt; omega)]
    have := rb.sp.isLt; omega
  sym_steps
  rw [ptsToUninit_add (addr := rb.sp - 80#64) (m := 24) (n := 24) (by decide), hx2, hx4]
  have hpure_p : dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
      PATH_PHYS ≤ physAvail ∧ PATH_SLOTS ≤ slotsAvail := ⟨hvalid.1, by omega, by omega⟩
  sym_call (deps.path_ok ((rb.sp - 80#64) + 24#64) rb.x1 rb.x3 dqDir dqName
    dirBytes nameBytes physAvail slotsAvail)
  let p := pathBytes dirBytes nameBytes
  have hp_pos : 1 ≤ p.length := by simp [p, pathBytes]; omega
  sep_rw [rustVecU8Own_open_slice m.Block ((rb.sp - 80#64) + 24#64) .full p]
  sym_open_inv as ⟨pCap, pPtr, _, hp_le_cap, hp_c63, hp_ne, hp_cbnd, hp_bnd⟩
  have hpCap_ne : pCap ≠ 0 := by omega
  have hpCap_bv_ne : BitVec.ofNat 64 pCap ≠ 0#64 := by
    intro hz; have ht : (BitVec.ofNat 64 pCap).toNat = 0 := by rw [hz]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pCap < 2 ^ 64)] at ht; omega
  have hp16_path := ptsToU64_pair_eq (((rb.sp - 80#64) + 24#64) + 8#64) pPtr
    (BitVec.ofNat 64 p.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp16_path ⊢
  sep_rw [Entails.of_eq hp16_path]
  sym_steps
  let pa1 := physAvail - PATH_PHYS
  let sa1 := slotsAvail - PATH_SLOTS
  have hpure_r : IO_CALL_PHYS ≤ pa1 ∧ IO_CALL_SLOTS ≤ sa1 := ⟨by dsimp [pa1]; omega, by dsimp [sa1]; omega⟩
  sym_call (read_file_bundle_sym_ok m (rb.sp - 80#64) pPtr dqFs .full entries
    dirBytes nameBytes pa1 sa1 hpl_io hctx_io hm)
  cases hbopt : bundleReadFileOpt entries dirBytes nameBytes with
  | some outBs =>
    dsimp only [ResultNeg2AnyErrOwn]
    sym_open_inv as ⟨fCap, fPtr, pa2, sa2, _, _hf_fc, hpa2, hsa2, ho_le, hf_63, hf_ne, hf_bnd⟩
    have hf_ne_neg1 : BitVec.ofNat 64 fCap + 1#64 ≠ 0#64 := by
      intro h0
      have ht : (BitVec.ofNat 64 fCap + 1#64).toNat = 0 := by rw [h0]; rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
      omega
    sym_steps; sym_branch hcmn
    · exfalso
      simp only [beq_iff_eq] at hcmn
      have : BitVec.ofNat 64 fCap + 1#64 = 0#64 := by bv_omega
      exact hf_ne_neg1 this
    · have hp16_0 := ptsToU64_pair_eq (rb.sp - 80#64) (BitVec.ofNat 64 fCap) fPtr
      have hp16_1 := ptsToU64_pair_eq ((rb.sp - 80#64) + 16#64)
        (BitVec.ofNat 64 outBs.length) (BitVec.ofNat 64 pCap)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp16_1 ⊢
      sep_rw [Entails.of_eq hp16_0]; sep_rw [Entails.of_eq hp16_1]
      rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide),
          ptsToUninit_add (addr := rb.x0 + 8#64) (m := 16) (n := 24) (by decide),
          ptsToUninit_add (addr := (rb.x0 + 8#64) + 16#64) (m := 8) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_mat_uninit (rb.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl)
        fun pad16 hpad16 => ?_
      sym_steps; sym_branch hcbz
      · exfalso; exact hpCap_bv_ne (beq_iff_eq.mp hcbz)
      · dsimp only [VecU8Tail]; simp only [hpCap_ne, ↓reduceIte]
        refine reaches_forget_ptsTo pPtr p.length (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_merge_uninit pPtr p.length (pCap - p.length) (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap pa2 sa2 hpl_d hrt hm)
        sym_steps; sym_stack_free; sym_ret
        rw [le128_append64,
            ← ptsToU64_pair_eq (rb.x0 + 8#64) (BitVec.ofNat 64 fCap) fPtr]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hhdr24 : (rb.x0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        have hclose := rustVecU8Own_close_slice m.Block (hdrPtr := rb.x0 + 8#64) (bufPtr := fPtr)
          (cap := fCap) (dq := .full) (bs := outBs) hhdr24 ho_le hf_63 hf_ne hf_bnd
        dsimp only [VecU8Tail] at hclose
        simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hclose
        have hu24 : ptsTo (rb.x0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 outBs.length)) =
            ptsToU64 (rb.x0 + 24#64) .full (BitVec.ofNat 64 outBs.length) := rfl
        rw [hu24]
        refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa2))
        refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa2))
        refine Entails.trans ?_ (bupd_intro _)
        refine pure_sepConj_intro_left ⟨by dsimp [pa1] at hpa2; omega,
          by dsimp [sa1] at hsa2; omega⟩ ?_
        sep_rw [hclose]
        have hu0 : ptsTo rb.x0 .full (leBytes64 0xfffffffffffffffe#64) =
            ptsToU64 rb.x0 .full resultOkNeg2Word := rfl
        rw [hu0]
        have hok48 : (ptsToU64 rb.x0 .full resultOkNeg2Word ∗
            RustVecU8Own m.Block (rb.x0 + 8#64) .full outBs ∗
            ptsTo (rb.x0 + 32#64) .full pad16) ⊢
            (∃ₛ pad : List (BitVec 8),
              ⌜rb.x0.toNat ≤ 18446744073709551568 ∧ True ∧ pad.length = 16⌝ ∗
              ptsToU64 rb.x0 .full resultOkNeg2Word ∗
              RustVecU8Own m.Block (rb.x0 + 8#64) .full outBs ∗
              ptsTo (rb.x0 + 32#64) .full pad) := by
          refine Entails.trans ?_ (sepExists_intro _ pad16)
          exact pure_sepConj_intro_left ⟨by omega, trivial, hpad16⟩ Entails.rfl
        sep_rw [hok48]; sep_cancel
  | none =>
    dsimp only [ResultNeg2AnyErrOwn]
    sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
    sym_steps; sym_call hshim; sym_steps
    have hpure_a22 :
        1 ≤ (22#64 : BitVec 64).toNat ∧ (22#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (22#64 : BitVec 64).toNat ∧
        mallocPhysCost (22#64 : BitVec 64).toNat ≤ pa2 ∧
        mallocSlotsCost (22#64 : BitVec 64).toNat ≤ sa2 :=
      ⟨by decide, by decide, by decide, by decide,
        by dsimp [pa1] at hpa2; change mallocPhysCost 22 ≤ pa2; omega,
        by dsimp [sa1] at hsa2; change mallocSlotsCost 22 ≤ sa2; omega⟩
    sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl_p.runtime hrt hm)
    sym_open_inv as ⟨herr_ne, _, _, herr_bnd⟩
    obtain ⟨errBuf, herr_eq⟩ : ∃ b, rb_ret.x0 = b := ⟨_, rfl⟩
    rw [herr_eq] at herr_ne herr_bnd ⊢
    change errBuf.toNat + 22 ≤ 2 ^ 64 at herr_bnd
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)).toNat = 22 from rfl]
    sym_branch hoom
    · exfalso; exact herr_ne (beq_iff_eq.mp hoom)
    · rw [ptsToUninit_add (addr := errBuf) (m := 16) (n := 6) (by decide),
          ptsToUninit_add (addr := rb.x0) (m := 16) (n := 32) (by decide),
          ptsToUninit_add (addr := rb.x0 + 16#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0xa4
      refine reaches_prep_overlap22 errBuf herr_bnd (by sep_frame; exact Entails.rfl) rfl ?_
      sym_steps; sym_branch hcbnz
      · dsimp only [VecU8Tail]; simp only [hpCap_ne, ↓reduceIte]
        refine reaches_forget_ptsTo pPtr p.length (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_merge_uninit pPtr p.length (pCap - p.length) (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap
          (pa2 - mallocPhysCost 22) (sa2 - mallocSlotsCost 22) hpl_d hrt hm)
        sym_steps; sym_stack_free; sym_ret
        rw [ze64_tr32_22, ze64_tr32_4]
        let q0bs := leBytes128
          (word128OfBytesLE (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0)
        let x8bs := leBytes64
          (word64OfBytesLE
            ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0)
        have hbuf22 : (ptsTo errBuf .full (q0bs.take 14) ∗
            ptsTo (errBuf + 14#64) .full x8bs) = ptsTo errBuf .full (q0bs.take 14 ++ x8bs) := by
          have h := (ptsTo_append (addr := errBuf) (dq := .full)
            (bs1 := q0bs.take 14) (bs2 := x8bs) (by simp [q0bs, x8bs])).symm
          rwa [show (q0bs.take 14).length = 14 by simp [q0bs]] at h
        have hcst0 : leBytes128 (word128OfBytesLE cst16_off0Atom.bytes 0) =
            leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 22#64 := by decide
        have hhdr24 : (rb.x0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        have hvec : (ptsToU64 (rb.x0 + 8#64) .full 22#64 ∗
            ptsTo (rb.x0 + 16#64) .full (leBytes64 errBuf ++ leBytes64 22#64) ∗
            ptsTo errBuf .full (q0bs.take 14 ++ x8bs) ∗
            m.Block errBuf 22) ⊢
            RustVecU8Own m.Block (rb.x0 + 8#64) .full (q0bs.take 14 ++ x8bs) := by
          rw [← ptsToU64_pair_eq (rb.x0 + 16#64) errBuf 22#64]
          unfold RustVecU8Own
          refine Entails.trans ?_ (sepExists_intro _ 22)
          refine Entails.trans ?_ (sepExists_intro _ errBuf)
          have h22len : (q0bs.take 14 ++ x8bs).length = 22 := by
            simp [q0bs, x8bs]
          simp only [show (22 : Nat) ≠ 0 by decide, ↓reduceIte, h22len,
            Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
          exact pure_sepConj_intro_left ⟨hhdr24, Nat.le_refl _, by decide, herr_ne, herr_bnd⟩
            (by sep_cancel)
        have hspe : (ptsTo rb.x0 .full (leBytes128 (word128OfBytesLE cst16_off0Atom.bytes 0)) ∗
            ptsTo (rb.x0 + 16#64) .full (leBytes64 errBuf ++ leBytes64 22#64) ∗
            ptsTo (rb.x0 + 32#64) .full
              (leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64) ∗
            (ptsTo errBuf .full (q0bs.take 14) ∗ ptsTo (errBuf + 14#64) .full x8bs) ∗
            m.Block errBuf 22) ⊢
            SignalProtocolErrorAnyOwn m.Block rb.x0 .full := by
          rw [hcst0, ← ptsToU64_pair_eq rb.x0 (speTagBaseWord + 1#64) 22#64, hbuf22]
          sep_rw [hvec]
          exact Entails.trans (by sep_perm)
            (pack_spe_invalid_state m.Block
              (msgBs := q0bs.take 14 ++ x8bs)
              (tail16 := leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64)
              hsret48 rfl)
        refine Entails.trans ?_ (bupd_mono (sepExists_intro _ (pa2 - mallocPhysCost 22)))
        refine Entails.trans ?_ (bupd_mono (sepExists_intro _ (sa2 - mallocSlotsCost 22)))
        refine Entails.trans ?_ (bupd_intro _)
        refine pure_sepConj_intro_left
          ⟨by dsimp [pa1] at hpa2; omega, by dsimp [sa1] at hsa2; omega⟩ ?_
        sep_rw [hspe]; sep_cancel
      · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hpCap_bv_ne hcbnz

end LibsignalBinary.Proofs.Cli.MainRunBundleLeaves2
