/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresKyber3a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import GeneratedLean.CliAtoms

/-!
# `KyberPreKeyFiles::mark_kyber_pre_key_used::{closure#0}` Last-Resort Blocks (`Cli.StoresKyber3`)

Proves the shared `ReachesAt` blocks (`reaches_mark_lr_0f0_to_174`, `reaches_mark_lr_184_to_1dc`,
`reaches_mark_lr_2e8_to_330`) for `KyberPreKeyFiles::mark_kyber_pre_key_used::{closure#0}` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt regsOwn emp fdCredit fsEntries ptsTo ptsToU64 ptsToU128 ptsToUninit ptsToUninit_zero ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_le_of_bounds doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word PublicKeyAt ResultNeg2AnyErrOwn RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS mallocPhysCost_le_io_step reallocPhysCost_le_io_step mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos decimalBytes_u32_length_le_ten)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (CliExactByteVecOwn cliSliceConcat2ExactSpec optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS baseKeysSuffixBytes DirValidRead dirGetOpt BoxSliceRegsOwn decimalSpec_frameX16 decimalSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30 CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (mov_w_id)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (reaches_reset_dir_get_slot)
open LibsignalBinary.Proofs.Cli.StoresKyber1 (markKyberPreKeyUsedPollAtom rodata_base_keys_word8 stores_do_reserve_grow_ok stores_slice_concat2_ne_ok)
open LibsignalBinary.Proofs.Cli.StoresKyber3a (SimdCsEq eq_restore_gpr_cs ptsTo_leBytes64_pair ptsTo_add_assoc bv_add_ofNat merge_base_keys_suffix)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_29Atom)

private #derive_abi_frames cliSliceConcat2ExactSpec

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30 decimalSpec_frameX16 decimalSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30 publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30 cliSliceConcat2ExactSpec_frameX16 cliSliceConcat2ExactSpec_frameX30

/-! ## 1. Shared `ReachesAt` Blocks for Last-Resort Path (`+0x0f0..+0x174`, `+0x184..+0x1dc`, `+0x2e8..+0x330`) -/

set_option maxHeartbeats 400000 in
theorem reaches_mark_lr_0f0_to_174 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (rb0 : MachineRegs) (spF pinBoxPtr sretPtr selfPtr pathPtr1 bufD bufB0 v24 v32 : BitVec 64)
    (capD capB0 p2 s2 : Nat) (dqPath1 dqFs : Dfrac) (entries : FsPath → Option FsEntry) (dirBytes1 : List (BitVec 8))
    (ch1 : List (List (BitVec 8) × List (BitVec 8))) (id signedId : BitVec 32) (pad16_0 : List (BitVec 8))
    (hrb : rb0.x19 = pinBoxPtr ∧ rb0.x20 = sretPtr ∧ rb0.x23 = BitVec.zeroExtend 64 id ∧ rb0.x24 = bufD ∧
      rb0.x25 = bufB0 ∧ rb0.x26 = selfPtr ∧ rb0.x27 = BitVec.ofNat 64 capB0 ∧
      rb0.x28 = BitVec.zeroExtend 64 signedId ∧ rb0.x29 = spF + 144#64 ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 240 ≤ 2 ^ 64) (hp1 : pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64)
    (hvr1 : DirValidRead entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes))
    (hpad0 : pad16_0.length = 16) (h63B0 : capB0 < 2 ^ 63) (hneB0 : bufB0 ≠ 0#64)
    (hcapD_ne : capD ≠ 0) (hleD : (decimalBytes id.toNat).length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hp2 : DECIMAL_PHYS + IO_STEP_PHYS + DIR_GET_PHYS ≤ p2) (hs2 : DECIMAL_SLOTS + IO_STEP_SLOTS + DIR_GET_SLOTS ≤ s2) :
    let stackCap := 8848 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 240
    let nm := decimalBytes id.toNat; let bkFile := nm ++ baseKeysSuffixBytes
    ReachesAt onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x0f0#64)
      (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x174#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 24#64) .full v24 ∗ ptsToU64 (spF + 32#64) .full v32 ∗
        (if capB0 = 0 then emp else ptsTo bufB0 .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB0 + 0#64) capB0 ∗ m.Block bufB0 capB0)) ∗
        ptsToU64 (spF + 64#64) .full resultOkNeg2Word ∗ ptsToU64 (spF + 72#64) .full (BitVec.ofNat 64 capB0) ∗
        ptsToU64 (spF + 80#64) .full bufB0 ∗ ptsToU64 (spF + 88#64) .full 0#64 ∗ ptsTo ((spF + 64#64) + 32#64) .full pad16_0 ∗
        ptsToU64 (spF + 112#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 120#64) .full bufD ∗
        ptsToU64 (spF + 128#64) .full (BitVec.ofNat 64 nm.length) ∗
        ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
        DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2 s2)
      (∃ₛ r : MachineRegs, ∃ₛ bkCap : Nat, ∃ₛ bkBuf : BitVec 64,
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x24 = BitVec.ofNat 64 bkFile.length ∧
          r.x26 = selfPtr ∧ r.x28 = BitVec.zeroExtend 64 signedId ∧ r.x29 = spF + 144#64 ∧ r.sp = spF) ∧ SimdCsEq rb0 r ∧
          bkCap ≠ 0 ∧ bkFile.length ≤ bkCap ∧ bkCap < 2 ^ 63 ∧ bkBuf ≠ 0#64 ∧ bkBuf.toNat + bkCap ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 24#64) .full bkBuf ∗ ptsToU64 (spF + 32#64) .full (BitVec.ofNat 64 bkCap) ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 64#64) .full (dirGetOpt entries dirBytes1 ch1 bkFile) ∗
        ptsToUninit (spF + 112#64) 24 ∗
        ptsTo bkBuf .full bkFile ∗ ptsToUninit (bkBuf + BitVec.ofNat 64 bkFile.length) (bkCap - bkFile.length) ∗ m.Block bkBuf bkCap ∗
        DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
        openatCap ∗ fsEntries dqFs entries ∗
        m.Heap (p2 - DECIMAL_PHYS - IO_STEP_PHYS - DIR_GET_PHYS) (s2 - DECIMAL_SLOTS - IO_STEP_SLOTS - DIR_GET_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hro29 : ctx ⊢ ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_29Atom.id) .discarded 0x656b2d657361622e#64 :=
    hctx.trans (rodata_base_keys_word8 pl)
  have hv100 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x100; have hv114 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x114
  have hv120 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x120; have hv170 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x170
  have hv3ec := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x3ec
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hr0 : rb0 = { rb0 with
      x19 := pinBoxPtr, x20 := sretPtr, x23 := BitVec.zeroExtend 64 id, x24 := bufD,
      x25 := bufB0, x26 := selfPtr, x27 := BitVec.ofNat 64 capB0, x28 := BitVec.zeroExtend 64 signedId, x29 := spF + 144#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0
  sym_bind_regs rbCbz
  refine reaches_bind_framed (nextPc := pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x104#64)
    (A := ctx ∗ regsOwn rbCbz ∗ StackBelow spF _ ∗
      (if capB0 = 0 then emp else ptsTo bufB0 .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB0 + 0#64) capB0 ∗ m.Block bufB0 capB0)) ∗ m.Heap p2 s2)
    (Q := ∃ₛ r1 : MachineRegs, ⌜CalleeSavedPreserved rbCbz r1⌝ ∗ regsOwn r1 ∗ StackBelow spF _ ∗ m.Heap p2 s2)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hcbz
      · have hc0 : capB0 = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz)
        dsimp only [rbCbz]; simp only [hc0, ↓reduceIte]; sym_pack_post []
      · have hc_ne : capB0 ≠ 0 := fun h0 => by subst h0; simp at hcbz
        dsimp only [rbCbz]; simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufB0 capB0 [] (Nat.zero_le capB0) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB0 capB0 p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_pack_post [])
    ?_
  sym_open_inv as ⟨r1, hcs1⟩; rw [eq_restore_gpr_cs hcs1]; dsimp +zetaDelta only [rbCbz] at hcs1 ⊢; clear rbCbz
  sym_steps; sym_branch hbr_cD
  · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_cD))
  refine reaches_forget_vec_data bufD capD (decimalBytes id.toNat) hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
  refine reaches_forget_vecHdr24 (spF + 112#64) _ _ _ (by
    rw [show (spF + 112#64) + 8#64 = spF + 120#64 by bv_omega, show (spF + 112#64) + 16#64 = spF + 128#64 by bv_omega]
    sep_frame; exact Entails.rfl) ?_
  refine reaches_reset_dir_get_slot (spF + 64#64) _ _ _ _ 0 hpad0 (by decide) (by
    rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, show (spF + 64#64) + 16#64 = spF + 80#64 by bv_omega,
      show (spF + 64#64) + 24#64 = spF + 88#64 by bv_omega, ptsToUninit_zero]; sep_frame; exact Entails.rfl) ?_
  have h64_bnd : (spF + 64#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 64 < _; omega)]; change spF.toNat + 64 + 48 ≤ _; omega
  rw [ptsToUninit_add (addr := spF + 64#64) (m := 24) (n := 24) (by decide),
    show (spF + 64#64) + BitVec.ofNat 64 24 = spF + 88#64 by bv_omega]; sym_steps
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  have hdec_pre : (spF + 64#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ p2 ∧ DECIMAL_SLOTS ≤ s2 := ⟨by omega, by omega, by omega⟩
  sym_call (hintra.decimal_ok (spF + 64#64) id p2 s2)
  unfold RustVecU8Own; sym_open_inv as ⟨capN, bufN, _, hleN, h63N, hneN, hbufN⟩
  set nm := decimalBytes id.toNat
  have hnm_pos : 1 ≤ nm.length := decimalBytes_length_pos id.toNat
  have hnm_10 : nm.length ≤ 10 := decimalBytes_u32_length_le_ten id.isLt
  have hcapN_ne : capN ≠ 0 := by omega
  simp only [hcapN_ne, ↓reduceIte]
  rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, show (spF + 64#64) + 16#64 = spF + 80#64 by bv_omega]
  let p3 := p2 - DECIMAL_PHYS - IO_STEP_PHYS; let s3 := s2 - DECIMAL_SLOTS - IO_STEP_SLOTS
  sym_steps
  rw [show BitVec.ofNat 64 capN - BitVec.ofNat 64 nm.length = BitVec.ofNat 64 (capN - nm.length) by exact ParseConcat2.ofNat64_sub hleN (by omega)]
  sym_bind_regs rbRes
  refine reaches_bind_framed (nextPc := pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x13c#64)
    (A := ctx ∗ regsOwn rbRes ∗ StackBelow spF _ ∗ ptsToU64 (spF + 32#64) .full v32 ∗
      ptsToU64 (spF + 64#64) .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (spF + 72#64) .full bufN ∗
      ptsToU64 (spF + 80#64) .full (BitVec.ofNat 64 nm.length) ∗
      ptsTo bufN .full nm ∗ ptsToUninit (bufN + BitVec.ofNat 64 nm.length) (capN - nm.length) ∗ m.Block bufN capN ∗
      m.Heap (p2 - DECIMAL_PHYS) (s2 - DECIMAL_SLOTS))
    (Q := ∃ₛ r2 : MachineRegs, ∃ₛ bkCap : Nat, ∃ₛ bkBuf : BitVec 64,
      ⌜(r2.x1 = BitVec.ofNat 64 nm.length ∧ r2.x19 = pinBoxPtr ∧ r2.x20 = sretPtr ∧
        r2.x26 = selfPtr ∧ r2.x28 = BitVec.zeroExtend 64 signedId ∧ r2.x29 = spF + 144#64 ∧ r2.sp = spF) ∧ SimdCsEq rbRes r2 ∧
        10 ≤ bkCap - nm.length ∧ nm.length + 10 ≤ bkCap ∧ bkCap < 2 ^ 63 ∧ bkBuf ≠ 0#64 ∧ bkBuf.toNat + bkCap ≤ 2 ^ 64⌝ ∗
      regsOwn r2 ∗ StackBelow spF _ ∗ ptsToU64 (spF + 32#64) .full (BitVec.ofNat 64 bkCap) ∗
      ptsToU64 (spF + 64#64) .full (BitVec.ofNat 64 bkCap) ∗ ptsToU64 (spF + 72#64) .full bkBuf ∗
      ptsToU64 (spF + 80#64) .full (BitVec.ofNat 64 nm.length) ∗
      ptsTo bkBuf .full nm ∗ ptsToUninit (bkBuf + BitVec.ofNat 64 nm.length) (bkCap - nm.length) ∗ m.Block bkBuf bkCap ∗
      m.Heap p3 s3)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hbr_ls
      · have hle9 : capN - nm.length ≤ 9 := by
          simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : capN - nm.length < 2 ^ 64), decide_eq_true_eq] at hbr_ls; exact hbr_ls
        sym_steps
        have hx1_nat : (BitVec.ofNat 64 nm.length).toNat = nm.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hx2_nat : (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)).toNat = 10 := rfl
        let r12 := (BitVec.ofNat 64 nm.length).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)).toNat
        have hr12 : r12 = nm.length + 10 := by dsimp [r12]; rw [hx1_nat]
        let newCap := rawVecGrowCapGen 1 capN (nm.length + 10)
        have hnew_le38 : newCap ≤ 38 := rawVecGrowCapGen_le_of_bounds (by omega) (by omega) (by decide)
        have hnew_ge : nm.length + 10 ≤ newCap := rawVecGrowCapGen_ge_req 1 capN (nm.length + 10)
        have hdr_64 : (spF + 64#64).toNat + 16 ≤ 2 ^ 64 := by omega
        have hdr_len : (BitVec.ofNat 64 nm.length).toNat ≤ 1 * capN := by rw [hx1_nat]; omega
        have hdr_max : 1 * rawVecGrowCapGen 1 capN r12 ≤ MAX_MALLOC_REQ := by rw [hr12]; dsimp [MAX_MALLOC_REQ]; omega
        have hdr_phys : reallocPhysCost (1 * rawVecGrowCapGen 1 capN r12) ≤ p2 - DECIMAL_PHYS := by
          rw [hr12, Nat.one_mul]; exact Nat.le_trans (reallocPhysCost_le_io_step (by dsimp [FILE_CAP]; omega)) (by omega)
        have hdr_slots : reallocSlotsCost (1 * rawVecGrowCapGen 1 capN r12) ≤ s2 - DECIMAL_SLOTS := by
          rw [hr12, Nat.one_mul]; exact Nat.le_trans (reallocSlotsCost_le_io_step _) (by omega)
        rw [show m.Block bufN capN = m.Block bufN (1 * capN) by rw [Nat.one_mul]]
        sym_call (stores_do_reserve_grow_ok hpl hctx hext (spF + 64#64) bufN 1 1 capN nm (p2 - DECIMAL_PHYS) (s2 - DECIMAL_SLOTS))
        sym_open_inv as ⟨newPtr, hnew_ne, _, _, hnew_bnd⟩
        simp only [hx1_nat, hx2_nat, Nat.one_mul] at hnew_bnd ⊢
        sym_steps to 0x13c
        have hm3 := m.Heap_mono
          (phys := p2 - DECIMAL_PHYS - reallocPhysCost newCap + VerifiedLibraries.Mallocng.Pure.freePhysRefund capN)
          (slots := s2 - DECIMAL_SLOTS - reallocSlotsCost newCap) (phys' := p3) (slots' := s3)
          (by have := reallocPhysCost_le_io_step (req := newCap) (by dsimp [FILE_CAP]; omega); dsimp [p3]; omega)
          (by have := reallocSlotsCost_le_io_step newCap; dsimp [s3]; omega)
        refine Reaches.mono_pre (by sep_rw [hm3]; exact Entails.rfl) ?_
        have hnew10 : 10 ≤ newCap - nm.length := by omega
        have hnew63 : newCap < 2 ^ 63 := by omega
        sym_bind_regs rbEnd; sym_pack_post [rbEnd, newCap, newPtr]
        unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
        dsimp +zetaDelta only [rbEnd, rbRes]
        constructor <;> dsimp only <;> first | rfl | simp only [*]
      · have hgt9 : 10 ≤ capN - nm.length := by
          simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : capN - nm.length < 2 ^ 64), decide_eq_false_iff_not] at hbr_ls; omega
        sym_steps to 0x13c
        have hm3 := m.Heap_mono (phys := p2 - DECIMAL_PHYS) (slots := s2 - DECIMAL_SLOTS)
          (phys' := p3) (slots' := s3) (by dsimp [p3]; omega) (by dsimp [s3]; omega)
        refine Reaches.mono_pre (by sep_rw [hm3]; exact Entails.rfl) ?_
        have hgeN : nm.length + 10 ≤ capN := by omega
        sym_bind_regs rbEnd; sym_pack_post [rbEnd, capN, bufN]
        unfold SimdCsEq; dsimp +zetaDelta only [rbEnd, rbRes]; rfl)
    ?_
  sym_open_inv as ⟨r2, bkCap, bkBuf, hx1_2, h19_2, h20_2, h26_2, h28_2, h29_2, hsp_2, hsimd2,
    hge10, hbk_le, hbk_63, hbk_ne, hbk_bnd⟩
  dsimp +zetaDelta only [rbRes] at hsimd2; clear rbRes; dsimp only [SimdCsEq] at hsimd2
  have hr2 : r2 = { r2 with
      x1 := BitVec.ofNat 64 nm.length, x19 := pinBoxPtr, x20 := sretPtr, x26 := selfPtr,
      x28 := BitVec.zeroExtend 64 signedId, x29 := spF + 144#64, sp := spF } := by
    cases r2; dsimp only at hx1_2 h19_2 h20_2 h26_2 h28_2 h29_2 hsp_2 ⊢
    rw [hx1_2, h19_2, h20_2, h26_2, h28_2, h29_2, hsp_2]
  rw [hr2]; clear hr2 hx1_2 h19_2 h20_2 h26_2 h28_2 h29_2 hsp_2
  refine Reaches.mono_pre (by
    have hro := Entails.trans (StoresSessionPreKey1.pers_pair Entails.rfl hro29) Entails.rfl
    sep_rw [hro]
    rw [show bkCap - nm.length = 10 + (bkCap - (nm.length + 10)) by omega,
      ptsToUninit_add (addr := bkBuf + BitVec.ofNat 64 nm.length) (m := 10) (n := bkCap - (nm.length + 10)) (by omega),
      ptsToUninit_add (addr := bkBuf + BitVec.ofNat 64 nm.length) (m := 8) (n := 2) (by decide),
      show (bkBuf + BitVec.ofNat 64 nm.length) + BitVec.ofNat 64 8 = bkBuf + BitVec.ofNat 64 (nm.length + 8) by rw [bv_add_ofNat],
      show (bkBuf + BitVec.ofNat 64 nm.length) + BitVec.ofNat 64 10 = bkBuf + BitVec.ofNat 64 (nm.length + 10) by rw [bv_add_ofNat]]
    exact Entails.rfl) ?_
  have hbk8_bnd : (bkBuf + BitVec.ofNat 64 nm.length).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nm.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bkBuf.toNat + nm.length < 2 ^ 64)]; omega
  have hbk2_bnd : (bkBuf + BitVec.ofNat 64 (nm.length + 8)).toNat + 2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nm.length + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bkBuf.toNat + (nm.length + 8) < 2 ^ 64)]; omega
  sym_steps
  refine reaches_forget_vecHdr24 (spF + 64#64) _ _ _ (by
    rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, show (spF + 64#64) + 16#64 = spF + 80#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  let bkFile := nm ++ baseKeysSuffixBytes
  have hbk_len : bkFile.length = nm.length + 10 := by simp [bkFile, baseKeysSuffixBytes]
  have hadd10 : BitVec.ofNat 64 nm.length + 10#64 = BitVec.ofNat 64 bkFile.length := by rw [hbk_len]; exact ParseConcat2.ofNat64_add (by omega)
  refine Reaches.mono_pre (by
    have hm48 := ptsToUninit_add (addr := spF + 64#64) (m := 24) (n := 24) (by decide)
    rw [show (24 : Nat) + 24 = 48 from rfl, show (spF + 64#64) + BitVec.ofNat 64 24 = spF + 88#64 by bv_omega] at hm48
    have hdrop_ro : (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_29Atom.id) .discarded 0x656b2d657361622e#64 ∗ ctx) ⊢ emp := by sep_cancel
    rw [show bkBuf + BitVec.ofNat 64 (nm.length + 8) = (bkBuf + BitVec.ofNat 64 nm.length) + 8#64 by rw [← bv_add_ofNat]]
    sep_rw [hdrop_ro]; sep_rw [merge_base_keys_suffix bkBuf nm (by omega)]; sep_rw [Entails.of_eq hm48.symm]; exact Entails.rfl) ?_
  rw [hadd10, ← hbk_len]
  have hbkF_bnd : bkBuf.toNat + bkFile.length ≤ 2 ^ 64 := by omega
  have hvr1' : DirValidRead entries dirBytes1 ch1 bkFile := hvr1
  have hp3 : DIR_GET_PHYS ≤ p3 := by dsimp [p3]; omega
  have hs3 : DIR_GET_SLOTS ≤ s3 := by dsimp [s3]; omega
  have hbk_ne0 : bkCap ≠ 0 := by omega
  have hbk_le' : bkFile.length ≤ bkCap := by omega
  have hro_ctx : (ctx ∗ ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_29Atom.id) .discarded 0x656b2d657361622e#64 ∗ ctx) ⊢ ctx := by sep_cancel
  have hcode_ro := Entails.trans hro_ctx hcode
  sym_call (AbiCallOk.mono_ctx hro_ctx
    (hintra.dir_get_ok (spF + 64#64) (selfPtr + 40#64) pathPtr1 bkBuf .full dqPath1 .full dqFs entries dirBytes1 ch1 bkFile p3 s3))
  have hbk_len2 : bkFile.length = nm.length + baseKeysSuffixBytes.length := List.length_append
  sym_bind_regs rbEnd; sym_pack_post [rbEnd, bkCap, bkBuf]
  all_goals try rw [hbk_len2]
  unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
  dsimp +zetaDelta only [rbEnd] at *
  constructor <;> first | rfl | simp only [*]

set_option maxHeartbeats 400000 in
theorem reaches_mark_lr_184_to_1dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (rb0 : MachineRegs) (spF pinBoxPtr sretPtr selfPtr baseKeyPtr seenBuf v56 : BitVec 64) (v40 : BitVec 128)
    (seenCap p4 s4 : Nat) (dqBk : Dfrac) (seen : List (BitVec 8))
    (bkLenWord : BitVec 64) (signedId : BitVec 32) (baseKey : PublicKey) (pad16_1 : List (BitVec 8))
    (hrb : rb0.x19 = pinBoxPtr ∧ rb0.x20 = sretPtr ∧ rb0.x24 = bkLenWord ∧ rb0.x25 = seenBuf ∧ rb0.x26 = selfPtr ∧
      rb0.x27 = BitVec.ofNat 64 seenCap ∧ rb0.x22 = BitVec.ofNat 64 seen.length ∧
      rb0.x28 = BitVec.zeroExtend 64 signedId ∧ rb0.x29 = spF + 144#64 ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 240 ≤ 2 ^ 64)
    (hpad1 : pad16_1.length = 16) (hp4 : 2 * IO_STEP_PHYS ≤ p4) (hs4 : 2 * IO_STEP_SLOTS ≤ s4) :
    let stackCap := 8848 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 240
    let used := leBytes32 signedId ++ baseKey.serialize
    ReachesAt onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x184#64)
      (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x1dc#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗
        ptsToU64 (pinBoxPtr + 8#64) .full baseKeyPtr ∗ ptsToU128 (spF + 40#64) .full v40 ∗ ptsToU64 (spF + 56#64) .full v56 ∗
        ptsToU64 (spF + 64#64) .full resultOkNeg2Word ∗ ptsToU64 (spF + 72#64) .full (BitVec.ofNat 64 seenCap) ∗
        ptsToU64 (spF + 80#64) .full seenBuf ∗ ptsToU64 (spF + 88#64) .full (BitVec.ofNat 64 seen.length) ∗
        ptsTo ((spF + 64#64) + 32#64) .full pad16_1 ∗ ptsToUninit (spF + 112#64) 24 ∗ ptsToUninit (spF + 140#64) 4 ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗ m.Heap p4 s4)
      (∃ₛ r : MachineRegs, ∃ₛ usedBuf : BitVec 64,
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x22 = BitVec.ofNat 64 seen.length ∧
          r.x24 = bkLenWord ∧ r.x25 = seenBuf ∧ r.x26 = selfPtr ∧
          r.x27 = BitVec.ofNat 64 seenCap ∧ r.x28 = 37#64 ∧ r.x29 = spF + 144#64 ∧ r.sp = spF) ∧
          SimdCsEq rb0 r ∧ usedBuf ≠ 0#64 ∧ usedBuf.toNat + 37 ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 (pinBoxPtr + 8#64) .full baseKeyPtr ∗
        ptsToU64 (spF + 40#64) .full (BitVec.ofNat 64 seenCap) ∗ ptsToU64 (spF + 48#64) .full seenBuf ∗
        ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 seen.length) ∗ ptsToUninit (spF + 64#64) 48 ∗
        ptsToU64 (spF + 112#64) .full 37#64 ∗ ptsToU64 (spF + 120#64) .full usedBuf ∗ ptsToU64 (spF + 128#64) .full 37#64 ∗
        ptsTo usedBuf .full used ∗ m.Block usedBuf 37 ∗ ptsTo (spF + 140#64) .full (leBytes32 signedId) ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗ m.Heap (p4 - 2 * IO_STEP_PHYS) (s4 - 2 * IO_STEP_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv194 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x194; have hv1bc := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x1bc
  have hv1d0 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x1d0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hr0 : rb0 = { rb0 with
      x19 := pinBoxPtr, x20 := sretPtr, x22 := BitVec.ofNat 64 seen.length, x24 := bkLenWord,
      x25 := seenBuf, x26 := selfPtr, x27 := BitVec.ofNat 64 seenCap, x28 := BitVec.zeroExtend 64 signedId,
      x29 := spF + 144#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0
  refine reaches_reset_dir_get_slot (spF + 64#64) _ _ _ _ 0 hpad1 (by decide) (by
    rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, show (spF + 64#64) + 16#64 = spF + 80#64 by bv_omega,
      show (spF + 64#64) + 24#64 = spF + 88#64 by bv_omega, ptsToUninit_zero]; sep_frame; exact Entails.rfl) ?_
  sym_steps
  have hpk_len : baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hpk_pre : mallocPhysCost 33 ≤ p4 ∧ mallocSlotsCost 33 ≤ s4 :=
    ⟨Nat.le_trans (mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; decide)) (by omega),
     Nat.le_trans (mallocSlotsCost_le_io_step 33) (by omega)⟩
  sym_call (hext.public_key_serialize_ok baseKeyPtr dqBk baseKey p4 s4)
  unfold BoxSliceRegsOwn; sym_open_inv as ⟨_, hpk_ne, hpk_bnd, hpk_x1⟩
  rw [hpk_len] at hpk_x1 hpk_bnd ⊢; simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [hpk_x1]
  sym_bind_regs rbPk; let pkPtr := rbPk.x0
  change pkPtr ≠ 0#64 at hpk_ne; change pkPtr.toNat + 33 ≤ 2 ^ 64 at hpk_bnd
  rw [ptsToUninit_add (addr := spF + 64#64) (m := 32) (n := 16) (by decide),
    show (spF + 64#64) + BitVec.ofNat 64 32 = spF + 96#64 by bv_omega]; sym_steps
  simp only [ptsTo_leBytes64_pair,
    show ∀ a v, ptsTo a .full (leBytes64 v) = ptsToU64 a .full v from fun _ _ => rfl]
  rw [show spF + 144#64 - 32#64 = spF + 112#64 by bv_omega, show spF + 144#64 - 4#64 = spF + 140#64 by bv_omega]
  have hs0_len : (leBytes32 signedId).length = 4 := rfl
  have h112 : (spF + 112#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 112 < _; omega)]; change spF.toNat + 112 + 24 ≤ _; omega
  have h64 : (spF + 64#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 64 < _; omega)]; change spF.toNat + 64 + 32 ≤ _; omega
  have h140 : (spF + 140#64).toNat + (leBytes32 signedId).length ≤ 2 ^ 64 := by rw [hs0_len, BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 140 < _; omega)]; change spF.toNat + 140 + 4 ≤ _; omega
  have hpk_bnd' : pkPtr.toNat + baseKey.serialize.length ≤ 2 ^ 64 := by rw [hpk_len]; exact hpk_bnd
  have hcc_max : (leBytes32 signedId).length + baseKey.serialize.length ≤ MAX_MALLOC_REQ := by rw [hs0_len, hpk_len]; dsimp [MAX_MALLOC_REQ]; decide
  have hcc_max4 : 4 + baseKey.serialize.length ≤ MAX_MALLOC_REQ := hcc_max
  have hcc_phys : optAllocPhysCost (4 + baseKey.serialize.length) ≤ p4 - mallocPhysCost 33 := by
    rw [hpk_len]; simp only [optAllocPhysCost, Nat.reduceAdd, show (37 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hp33 := mallocPhysCost_le_io_step (req := 33) (by dsimp [FILE_CAP]; decide)
    have hp37 := mallocPhysCost_le_io_step (req := 37) (by dsimp [FILE_CAP]; decide); omega
  have hcc_slots : optAllocSlotsCost (4 + baseKey.serialize.length) ≤ s4 - mallocSlotsCost 33 := by
    rw [hpk_len]; simp only [optAllocSlotsCost, Nat.reduceAdd, show (37 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hs33 := mallocSlotsCost_le_io_step 33; have hs37 := mallocSlotsCost_le_io_step 37; omega
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (leBytes32 signedId).length from rfl,
    show (33#64 : BitVec 64) = BitVec.ofNat 64 baseKey.serialize.length by rw [hpk_len],
    show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, show (spF + 80#64) + 8#64 = spF + 88#64 by bv_omega]
  sym_call (stores_slice_concat2_ne_ok hpl hctx hext (spF + 112#64) (spF + 64#64) (spF + 140#64) pkPtr
    .full .full .full (leBytes32 signedId) baseKey.serialize (by simp [leBytes32]) (by rw [hpk_len]; decide)
    (p4 - mallocPhysCost 33) (s4 - mallocSlotsCost 33))
  unfold CliExactByteVecOwn; sym_open_inv as ⟨usedBuf, _, _, hused_ne, hused_bnd⟩
  have hused_len : (leBytes32 signedId ++ baseKey.serialize).length = 37 := by simp [hpk_len, leBytes32]
  rw [hused_len] at hused_bnd ⊢; simp only [show (37 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [show (spF + 112#64) + 8#64 = spF + 120#64 by bv_omega, show (spF + 112#64) + 16#64 = spF + 128#64 by bv_omega]
  refine reaches_forget_ptsTo pkPtr 33 (by sep_frame; exact Entails.rfl) hpk_len ?_
  rw [show BitVec.ofNat 64 baseKey.serialize.length = 33#64 by rw [hpk_len]]
  sym_steps
  sym_call (dealloc_no_refund_in_runtime_ctx m pkPtr 33
    (p4 - mallocPhysCost 33 - optAllocPhysCost ((leBytes32 signedId).length + baseKey.serialize.length))
    (s4 - mallocSlotsCost 33 - optAllocSlotsCost ((leBytes32 signedId).length + baseKey.serialize.length))
    hdropPl hext.runtimeCtx hext.mallocCtx)
  sym_steps to 0x1dc
  refine reaches_forget_ptsTo (spF + 64#64) 8 (by unfold ptsToU64; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_vecHdr24 ((spF + 64#64) + 8#64) _ _ _ (by
    rw [show ((spF + 64#64) + 8#64) + 8#64 = (spF + 64#64) + 16#64 by bv_omega,
      show ((spF + 64#64) + 8#64) + 16#64 = (spF + 64#64) + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by
    have hm1 := ptsToUninit_add (addr := spF + 64#64) (m := 8) (n := 24) (by decide)
    have hm2 := ptsToUninit_add (addr := spF + 64#64) (m := 32) (n := 16) (by decide)
    rw [show (8 : Nat) + 24 = 32 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl] at hm1
    rw [show (32 : Nat) + 16 = 48 from rfl, show (spF + 64#64) + BitVec.ofNat 64 32 = spF + 96#64 by bv_omega] at hm2
    have hp33 := mallocPhysCost_le_io_step (req := 33) (by dsimp [FILE_CAP]; decide)
    have hp37 := mallocPhysCost_le_io_step (req := 37) (by dsimp [FILE_CAP]; decide)
    have hs33 := mallocSlotsCost_le_io_step 33; have hs37 := mallocSlotsCost_le_io_step 37
    have hmH := m.Heap_mono
      (phys := p4 - mallocPhysCost 33 - optAllocPhysCost (4 + baseKey.serialize.length))
      (slots := s4 - mallocSlotsCost 33 - optAllocSlotsCost (4 + baseKey.serialize.length))
      (phys' := p4 - 2 * IO_STEP_PHYS) (slots' := s4 - 2 * IO_STEP_SLOTS)
      (by rw [hpk_len]; dsimp [optAllocPhysCost]; omega)
      (by rw [hpk_len]; dsimp [optAllocSlotsCost]; omega)
    sep_rw [Entails.of_eq hm1.symm]; sep_rw [Entails.of_eq hm2.symm]; sep_rw [hmH]; exact Entails.rfl) ?_
  sym_bind_regs rbEnd; sym_pack_post [rbEnd, usedBuf]
  unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
  constructor <;> (dsimp +zetaDelta only at *; first | rfl | simp only [*])

set_option maxHeartbeats 400000 in
theorem reaches_mark_lr_2e8_to_330 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (rb0 : MachineRegs) (spF pinBoxPtr sretPtr strPtr seenBuf usedBuf bkBuf tagWord strLenWord v23 v28 : BitVec 64)
    (seenCap bkCap pa sa : Nat) (seen used bkFile : List (BitVec 8))
    (hrb : rb0.x19 = pinBoxPtr ∧ rb0.x20 = sretPtr ∧ rb0.x21 = tagWord ∧ rb0.x22 = strLenWord ∧
      rb0.x23 = v23 ∧ rb0.x24 = strPtr ∧ rb0.x25 = seenBuf ∧ rb0.x27 = BitVec.ofNat 64 seenCap ∧
      rb0.x28 = v28 ∧ rb0.x29 = spF + 144#64 ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (hused_len : used.length = 37) (hused_ne : usedBuf ≠ 0#64)
    (hseen_le : seen.length ≤ seenCap) (hseen_63 : seenCap < 2 ^ 63) (hseen_ne : seenBuf ≠ 0#64)
    (hbk_ne0 : bkCap ≠ 0) (hbk_le : bkFile.length ≤ bkCap) (hbk_63 : bkCap < 2 ^ 63) (hbk_ne : bkBuf ≠ 0#64) :
    let stackCap := 8848 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 240
    ReachesAt onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x2e8#64)
      (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x330#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 24#64) .full bkBuf ∗ ptsToU64 (spF + 32#64) .full (BitVec.ofNat 64 bkCap) ∗
        ptsTo bkBuf .full bkFile ∗ ptsToUninit (bkBuf + BitVec.ofNat 64 bkFile.length) (bkCap - bkFile.length) ∗ m.Block bkBuf bkCap ∗
        (if seenCap = 0 then emp else ptsTo seenBuf .full seen ∗
          (ptsToUninit (seenBuf + BitVec.ofNat 64 seen.length) (seenCap - seen.length) ∗ m.Block seenBuf seenCap)) ∗
        ptsToU64 (spF + 112#64) .full 37#64 ∗ ptsToU64 (spF + 120#64) .full usedBuf ∗
        ptsTo usedBuf .full used ∗ m.Block usedBuf 37 ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs,
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x21 = tagWord ∧ r.x22 = strLenWord ∧
          r.x23 = v23 ∧ r.x25 = strPtr ∧ r.x26 = 9#64 ∧ r.x27 = strLenWord ∧ r.x28 = v28 ∧
          r.x29 = spF + 144#64 ∧ r.sp = spF) ∧ SimdCsEq rb0 r⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 24#64) .full bkBuf ∗ ptsToU64 (spF + 32#64) .full (BitVec.ofNat 64 bkCap) ∗
        ptsToU64 (spF + 112#64) .full 37#64 ∗ ptsToU64 (spF + 120#64) .full usedBuf ∗ m.Heap pa sa) := by
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv2f8 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x2f8
  have hv30c := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x30c
  have hv32c := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x32c
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hr0 : rb0 = { rb0 with
      x19 := pinBoxPtr, x20 := sretPtr, x21 := tagWord, x22 := strLenWord,
      x23 := v23, x24 := strPtr, x25 := seenBuf, x27 := BitVec.ofNat 64 seenCap, x28 := v28,
      x29 := spF + 144#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0
  refine reaches_forget_ptsTo usedBuf 37 (by sep_frame; exact Entails.rfl) hused_len ?_
  sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m usedBuf 37 pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  sym_bind_regs rbCbzS
  refine reaches_bind_framed (nextPc := pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x310#64)
    (A := ctx ∗ regsOwn rbCbzS ∗ StackBelow spF _ ∗
      (if seenCap = 0 then emp else ptsTo seenBuf .full seen ∗
        (ptsToUninit (seenBuf + BitVec.ofNat 64 seen.length) (seenCap - seen.length) ∗ m.Block seenBuf seenCap)) ∗ m.Heap pa sa)
    (Q := ∃ₛ r1 : MachineRegs, ⌜CalleeSavedPreserved rbCbzS r1⌝ ∗ regsOwn r1 ∗ StackBelow spF _ ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hcbzS
      · have hc0 : seenCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbzS)
        dsimp only [rbCbzS]; simp only [hc0, ↓reduceIte]; sym_pack_post []
      · have hc_ne : seenCap ≠ 0 := fun h0 => by subst h0; simp at hcbzS
        dsimp only [rbCbzS]; simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data seenBuf seenCap seen hseen_le (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m seenBuf seenCap pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_pack_post [])
    ?_
  sym_open_inv as ⟨r1, hcs1⟩; rw [eq_restore_gpr_cs hcs1]; dsimp +zetaDelta only [rbCbzS] at hcs1 ⊢; clear rbCbzS
  sym_steps; sym_branch hbr_bk0
  · exfalso; exact hbk_ne0 ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_bk0))
  refine reaches_forget_vec_data bkBuf bkCap bkFile hbk_le (by omega) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bkBuf bkCap pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  sym_bind_regs rbEnd; sym_pack_post [rbEnd]
  unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
  constructor <;> (dsimp +zetaDelta only at *; first | rfl | simp only [*])

end LibsignalBinary.Proofs.Cli.StoresKyber3
