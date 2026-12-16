/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.StoresDirPath
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `libsignal_cli::stores::Dir` Contracts (`Cli.StoresDir`)

Proves `0-sorry` `AbiCallOk` contract `dir_get_ok` (`132i` full unified contract across in-memory
hits, missing disk files, bounded disk files, and over-cap disk files), re-exports
`dir_get_hit_ok`, `dir_put_string_ok`, and `dir_put_str_ok`, and packages
`cliStoresIntraDeps_of_parse` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDir

export LibsignalBinary.Proofs.Cli.StoresDir2 (dir_put_string_atom_ok dir_put_string_ok)
export LibsignalBinary.Proofs.Cli.StoresDir3 (dir_put_str_atom_ok dir_put_str_ok dir_get_hit_atom_ok dir_get_hit_ok)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_zero ptsToUninit_add fdCredit fsEntries cStringOfBytes ValidRelFilePath
  sepExists_intro sepExists_elim pure_sepConj_elim_left
  pure_sepConj_intro_left emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_right sepExists_mono pers_dup)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec_frameX16 bcmpSpec_frameX30 openatCap)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf readFileMissingSpec_frameX16 readFileMissingSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  file_cap_le_max_malloc_req mallocPhysCost_le_io_step mallocSlotsCost_le_io_step)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirEntrySliceOwn DirOwn freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirEffectivePath DirValidRead dirGetOpt
  PATH_SLOTS DIR_GET_PHYS DIR_GET_SLOTS
  decimalSpec pathSpec addressTextSpec decodeKyberPreKeySpec
  dirGetHitSpec dirGetHitSpec_frameX16 dirGetHitSpec_frameX30 dirGetSpec)
open LibsignalBinary.Proofs.Cli.StoresDirPath (DIR_PATH_PHYS dirPath4096Spec_frameX16
  dirPath4096Spec_frameX30 mallocPhysCost_small stores_path_4096_ok)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1 CliStoresDataCtxPart1
  CliStoresDirPutCtx CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresDir1 (dropPl_of_stores VecU8Tail rustVecU8Own_open_slice
  reaches_forget_vec_tail mul48_shift_eq)
open LibsignalBinary.Proofs.Cli.StoresDir2 (readSlice_leBytes64_pair leBytes128_word128_pair leBytes128_append64
  mul48_shift_simple reaches_mat_uninit dirGetAtom CsAboveX24 get_scan_miss)
open LibsignalBinary.Proofs.Cli.StoresDir3 (pack_ok_vec_sret)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (rodata_dir_ptsTo)
open LibsignalBinary.Generated.Cli (
  cst16_off0Atom cst16_off10Atom cst4_offcAtom lanon_003f00a79e91920624d59726495b7b90_65Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom)

attribute [local simp] readSlice_leBytes64_pair leBytes128_word128_pair
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 bcmpSpec_frameX16 bcmpSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dirPath4096Spec_frameX16 dirPath4096Spec_frameX30 dirGetHitSpec_frameX16 dirGetHitSpec_frameX30
  readFileMissingSpec_frameX16 readFileMissingSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30

abbrev pathAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
abbrev errReadMsgAtom := lanon_003f00a79e91920624d59726495b7b90_65Atom

private theorem csAboveX24_call {rb0 rG rS r2 r3 : MachineRegs}
    (hg : CsAboveX24 rb0 rG) (hs : CsAboveX24 rb0 rS) (hc : CalleeSavedPreserved r2 r3)
    (hx25 : r2.x25 = rG.x25 := by rfl) (hx26 : r2.x26 = rG.x26 := by rfl) (hx27 : r2.x27 = rG.x27 := by rfl)
    (hx28 : r2.x28 = rG.x28 := by rfl) (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl)
    (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl)
    (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl)
    (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl)
    (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) : CsAboveX24 rb0 r3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc.7.trans (hx25.trans hg.7), hc.8.trans (hx26.trans hg.8),
   hc.9.trans (hx27.trans hg.9), hc.10.trans (hx28.trans hg.10), rfl, rfl,
   hc.13.trans (hd8.trans hs.13), hc.14.trans (hd9.trans hs.14), hc.15.trans (hd10.trans hs.15), hc.16.trans (hd11.trans hs.16),
   hc.17.trans (hd12.trans hs.17), hc.18.trans (hd13.trans hs.18), hc.19.trans (hd14.trans hs.19), hc.20.trans (hd15.trans hs.20)⟩

private theorem csAboveX24_regs {rb0 rG rS : MachineRegs} (r2 : MachineRegs) (hg : CsAboveX24 rb0 rG) (hs : CsAboveX24 rb0 rS)
    (hx25 : r2.x25 = rG.x25 := by rfl) (hx26 : r2.x26 = rG.x26 := by rfl) (hx27 : r2.x27 = rG.x27 := by rfl)
    (hx28 : r2.x28 = rG.x28 := by rfl) (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl)
    (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl)
    (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl)
    (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl)
    (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) : CsAboveX24 rb0 r2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx25.trans hg.7, hx26.trans hg.8, hx27.trans hg.9, hx28.trans hg.10, rfl, rfl,
   hd8.trans hs.13, hd9.trans hs.14, hd10.trans hs.15, hd11.trans hs.16,
   hd12.trans hs.17, hd13.trans hs.18, hd14.trans hs.19, hd15.trans hs.20⟩

local macro "unpack_cs24" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX24] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

private theorem pers_pair {ctx A B : SepProp} [SepPersistent ctx] (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  (Entails.of_eq (pers_dup ctx)).trans (sepConj_mono ha hb)

private theorem roDataAtomLoaded_cst16_off10 {pl : LinkPlacement}
    (hshf : pl.atomAddr cst16_off10Atom.id = pl.atomAddr cst16_off0Atom.id) :
    RODataAtomLoaded cst16_off0Atom pl ⊢ RODataAtomLoaded cst16_off10Atom pl := by
  unfold RODataAtomLoaded; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal' : AtomSep.ObjLink.dataAtomRealizesSlice cst16_off10Atom pl slice = true := by
    unfold AtomSep.ObjLink.dataAtomRealizesSlice at hreal ⊢; rw [hshf]; exact hreal
  rw [← hshf]
  exact Entails.trans (pure_sepConj_intro_left hreal' Entails.rfl)
    (sepExists_intro (fun s => ⌜AtomSep.ObjLink.dataAtomRealizesSlice cst16_off10Atom pl s = true⌝ ∗
      ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded s) slice)

private theorem writeSlice_errReadMsg :
    AtomSep.Pure.writeSlice (Arm64.leBytes128 (Arm64.word128OfBytesLE (List.take 16 errReadMsgAtom.bytes) 0)) 14
      (AtomSep.Pure.readSlice (Arm64.leBytes64 (Arm64.word64OfBytesLE (List.drop 14 errReadMsgAtom.bytes) 0)) 0 2) ++
      AtomSep.Pure.readSlice (Arm64.leBytes64 (Arm64.word64OfBytesLE (List.drop 14 errReadMsgAtom.bytes) 0)) 2 6 =
    errReadMsgAtom.bytes := rfl

private theorem cst16_bytes_eq :
    Arm64.leBytes128 (Arm64.word128OfBytesLE cst16_off10Atom.bytes 0) =
      leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 22#64 := by decide

private theorem rustVecU8Buf_to_tail (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsTo ptr .full bs ∗ VecU8Tail block cap ptr .full bs := by
  unfold RustVecU8Buf VecU8Tail
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]
    apply AtomSep.pure_elim; rintro ⟨hbs, hne⟩; subst hbs
    simp only [ptsTo_nil, emp_sepConj]
    exact pure_sepConj_intro_left ⟨by decide, by decide, hne, by simp [Nat.le_of_lt ptr.isLt]⟩ Entails.rfl
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro ⟨hle, hc63, hne, _, _, hbnd⟩
    exact pure_sepConj_intro_left ⟨hle, hc63, hne, hbnd⟩ (by sep_cancel)

private theorem pack_err_read_sret (block : BitVec 64 → Nat → SepProp)
    {sretPtr msgBuf : BitVec 64} (pl : LinkPlacement)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hmsgNe : msgBuf ≠ 0#64) (hmsgBnd : msgBuf.toNat + 22 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 22#64) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 msgBuf ++ leBytes64 22#64) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64) ∗
      ptsTo msgBuf .full errReadMsgAtom.bytes ∗ block msgBuf 22) ⊢
      ResultNeg2AnyErrOwn block 24 (RustVecU8Own block) sretPtr .full none := by
  have hs8 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have herr_len : errReadMsgAtom.bytes.length = 22 := by decide
  sep_rw [Entails.of_eq (ptsToU64_pair_eq sretPtr (speTagBaseWord + 1#64) 22#64).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (sretPtr + 16#64) msgBuf 22#64).symm]
  have hvec : (ptsToU64 (sretPtr + 8#64) .full 22#64 ∗ ptsToU64 (sretPtr + 16#64) .full msgBuf ∗
      ptsToU64 ((sretPtr + 16#64) + 8#64) .full 22#64 ∗
      ptsTo msgBuf .full errReadMsgAtom.bytes ∗ block msgBuf 22) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full errReadMsgAtom.bytes := by
    rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega,
        show ((sretPtr + 8#64) + 8#64) + 8#64 = (sretPtr + 8#64) + 16#64 by bv_omega,
        show (22#64 : BitVec 64) = BitVec.ofNat 64 22 from rfl]
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 22); refine Entails.trans ?_ (sepExists_intro _ msgBuf)
    rw [herr_len]; refine pure_sepConj_intro_left ⟨hs8, Nat.le_refl 22, by decide, hmsgNe, hmsgBnd⟩ ?_
    simp only [show (22 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel
  sep_rw [hvec]; unfold ResultNeg2AnyErrOwn SignalProtocolErrorAnyOwn
  refine Entails.trans ?_ (sepExists_intro _ (.withString 1 errReadMsgAtom.bytes (leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64)))
  dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_intro_left ⟨hsret48, by decide, by simp⟩ ?_
  rw [show BitVec.ofNat 64 1 = 1#64 from rfl]; sep_cancel

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
  {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
  {sessDeserBounded : List (BitVec 8) → Prop}
  {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
  {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}

set_option maxHeartbeats 400000 in
private theorem get_build_eff_path
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl) (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (spFrame sretPtr dirPtr pathPtr namePtr : BitVec 64) (dqDir dqPath dqName : Dfrac)
    (dirBytes : List (BitVec 8)) (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (pa0 sa0 remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (hsp48 : spFrame.toNat + 48 ≤ 2 ^ 64)
    (hst_path : 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤ remStack)
    (hst_mal : m.mallocStackNeed ≤ remStack)
    (hp_bnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64) (hn_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64)
    (heff4096 : (dirEffectivePath dirBytes nameBytes).length < 4096)
    (hpa0 : DIR_PATH_PHYS ≤ pa0) (hsa0 : PATH_SLOTS ≤ sa0) (rb0 rb : MachineRegs)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 nameBytes.length)
    (hx21 : rb.x21 = dirPtr) (hx22 : rb.x22 = namePtr) (_hcs : CsAboveX24 rb0 rb) :
    let eff := dirEffectivePath dirBytes nameBytes
    ReachesAt onExit (pl.atomAddr dirGetAtom.id + 0xa4#64) (pl.atomAddr dirGetAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ ptsToUninit (spFrame + 24#64) 24 ∗
        DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
        ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗ m.Heap pa0 sa0)
      (∃ₛ rb1 : MachineRegs, ∃ₛ effCap : Nat, ∃ₛ effPtr : BitVec 64,
        ⌜rb1.sp = spFrame ∧ rb1.x19 = sretPtr ∧ rb1.x20 = BitVec.ofNat 64 eff.length ∧
          rb1.x21 = effPtr ∧ CsAboveX24 rb0 rb1 ∧
          eff.length ≤ effCap ∧ effCap < 2 ^ 63 ∧ effPtr ≠ 0#64 ∧ effPtr.toNat + effCap ≤ 2 ^ 64⌝ ∗
        regsOwn rb1 ∗ StackBelow spFrame remStack ∗
        ptsToU64 (spFrame + 24#64) .full (BitVec.ofNat 64 effCap) ∗
        ptsToU64 (spFrame + 32#64) .full effPtr ∗
        ptsToU64 (spFrame + 40#64) .full (BitVec.ofNat 64 eff.length) ∗
        ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff ∗
        DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
        ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
        m.Heap (pa0 - DIR_PATH_PHYS) (sa0 - PATH_SLOTS)) := by
  intro eff; unfold ReachesAt
  have hven_bc := hpl.no_veneers dirGetAtom.id 0xbc; have hven_e0 := hpl.no_veneers dirGetAtom.id 0xe0
  have hven_f0 := hpl.no_veneers dirGetAtom.id 0xf0; have hven_104 := hpl.no_veneers dirGetAtom.id 0x104
  have hr : rb = { rb with
      sp := spFrame, x19 := sretPtr, x20 := BitVec.ofNat 64 nameBytes.length,
      x21 := dirPtr, x22 := namePtr } := by cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
  rw [hr]; clear hr hsp hx19 hx20 hx21 hx22
  have hsp24 : (spFrame + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [Entails.of_eq (by unfold DirOwn; rfl : DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed = _)]
  sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  have hfold_dir : (ptsToU64 dirPtr dqDir (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) dqDir bufPtr ∗
      ptsToU64 (dirPtr + 16#64) dqDir (BitVec.ofNat 64 changed.length) ∗ ptsToU64 (dirPtr + 24#64) dqDir pathPtr ∗
      ptsToU64 (dirPtr + 32#64) dqDir (BitVec.ofNat 64 dirBytes.length) ∗
      (if cap = 0 then emp else DirEntrySliceOwn m.Block bufPtr dqDir changed ∗
        if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗ m.Block bufPtr (48 * cap) else emp)) ⊢
      DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed := by
    unfold DirOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩ (by sep_cancel)
  rcases dirBytes with _ | ⟨db0, dbRest⟩
  · have heff : eff = nameBytes := rfl
    have hn4096 : nameBytes.length < 4096 := heff4096
    rw [heff]; simp only [List.length_nil] at hfold_dir ⊢
    have hsplit24 : ptsToUninit (spFrame + 24#64) 24 = (ptsToUninit (spFrame + 24#64) 16 ∗ ptsToUninit (spFrame + 40#64) 8) := by
      have h0 := ptsToUninit_add (addr := spFrame + 24#64) (m := 16) (n := 8) (by decide)
      change ptsToUninit (spFrame + 24#64) 24 = _
      rw [show (24 : Nat) = 16 + 8 from rfl, h0, show (spFrame + 24#64) + BitVec.ofNat 64 16 = spFrame + 40#64 by bv_omega]
    rw [hsplit24]
    have hbit63 : (BitVec.ofNat 64 nameBytes.length).getLsbD 63 = false := by
      rw [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_lt_two_pow (show nameBytes.length < 2 ^ 63 by omega)]
    by_cases hn0 : nameBytes.length = 0
    · have hnil : nameBytes = [] := List.eq_nil_of_length_eq_zero hn0
      subst hnil; simp only [List.length_nil]; sym_steps to 0x140; sep_rw [hfold_dir]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 24#64) 0#64 1#64).symm]
      rw [show (spFrame + 24#64) + 8#64 = spFrame + 32#64 by bv_omega]
      sep_rw [Entails.of_eq (show VecU8Tail m.Block 0 1#64 .full [] = emp from rfl).symm]
      sep_rw [Entails.of_eq (ptsTo_nil 1#64 .full).symm]
      sep_rw [m.Heap_mono (Nat.sub_le pa0 DIR_PATH_PHYS) (Nat.sub_le sa0 PATH_SLOTS)]
      sym_bind_regs rbCur; sym_pack_post [rbCur, 0, 1#64]
      exact csAboveX24_regs rbCur _hcs _hcs
    · have hn_fc : nameBytes.length ≤ FILE_CAP := by unfold FILE_CAP; omega
      have hn_max := Nat.le_trans hn_fc file_cap_le_max_malloc_req
      have hn_tn : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hn_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hn0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      sym_steps to 0xe0
      sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx)
      have hcs1 := csAboveX24_call _hcs _hcs ‹_›; sym_steps to 0xf0
      have hp_sm := mallocPhysCost_small (by omega : nameBytes.length ≤ 8192)
      have hs_step := mallocSlotsCost_le_io_step nameBytes.length
      have hp_al : 1 ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧ (BitVec.ofNat 64 nameBytes.length).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 nameBytes.length).toNat ≤ pa0 ∧ mallocSlotsCost (BitVec.ofNat 64 nameBytes.length).toNat ≤ sa0 := by
        rw [hn_tn]; change 1 ≤ nameBytes.length ∧ nameBytes.length ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ nameBytes.length ∧ _ ∧ _
        unfold DIR_PATH_PHYS at hpa0; unfold PATH_SLOTS at hsa0
        exact ⟨by omega, hn_max, by decide, by omega, by omega, by omega⟩
      sym_call (rust_alloc_in_runtime_ctx m pa0 sa0 hpl.runtime hext.runtimeCtx hext.mallocCtx)
      have hcs2 := csAboveX24_call _hcs hcs1 ‹_›
      sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩; obtain ⟨effPtr, hep⟩ : ∃ ep, rb_ret.x0 = ep := ⟨_, rfl⟩
      rw [hep] at hout_ne hout_bnd ⊢; rw [hn_tn] at hout_bnd ⊢; sym_branch hoom
      · exfalso; simp at hoom; exact hout_ne hoom
      · sym_steps to 0x104
        have hmc0 : nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat := hn_tn.symm
        have hmc1 : effPtr.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by rwa [hn_tn]
        have hmc2 : namePtr.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by rwa [hn_tn]
        rw [show ptsToUninit effPtr nameBytes.length = ptsToUninit effPtr (BitVec.ofNat 64 nameBytes.length).toNat by rw [hn_tn]]
        sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqName nameBytes hpl.sym_memcpy))
        have hcs3 := csAboveX24_call _hcs hcs2 ‹_›
        sym_steps to 0x140; sep_rw [hfold_dir]
        sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 24#64) (BitVec.ofNat 64 nameBytes.length) effPtr).symm]
        rw [show (spFrame + 24#64) + 8#64 = spFrame + 32#64 by bv_omega]
        have htail : m.Block effPtr nameBytes.length = VecU8Tail m.Block nameBytes.length effPtr .full nameBytes := by
          unfold VecU8Tail; simp [hn0, ptsToUninit_zero, emp_sepConj]
        sep_rw [Entails.of_eq htail]
        have hp_m : pa0 - DIR_PATH_PHYS ≤ pa0 - mallocPhysCost nameBytes.length := by unfold DIR_PATH_PHYS; omega
        have hs_m : sa0 - PATH_SLOTS ≤ sa0 - mallocSlotsCost nameBytes.length := by unfold PATH_SLOTS; omega
        sep_rw [m.Heap_mono hp_m hs_m]; sym_bind_regs rbCur; sym_pack_post [rbCur, nameBytes.length, effPtr]
        exact csAboveX24_regs rbCur _hcs hcs3
  · have heff : eff = pathBytes (db0 :: dbRest) nameBytes := rfl; rw [heff]
    have hplen : (db0 :: dbRest).length + 1 + nameBytes.length < 4096 := by
      change ((db0 :: dbRest) ++ [0x2f#8] ++ nameBytes).length < 4096 at heff4096
      rw [List.length_append, List.length_append] at heff4096; dsimp at heff4096; omega
    have hdb_ne0 : (BitVec.ofNat 64 (dbRest.length + 1) == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz
      have := (ofNat64_eq_zero_iff (by simp only [List.length_cons] at hplen; omega)).mp hz; omega
    sym_steps to 0xbc; sep_rw [hfold_dir]
    have hpath_pre : (spFrame + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
        pathPtr.toNat + (db0 :: dbRest).length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
        (db0 :: dbRest).length + 1 + nameBytes.length < 4096 ∧ DIR_PATH_PHYS ≤ pa0 ∧ PATH_SLOTS ≤ sa0 :=
      ⟨hsp24, hp_bnd, hn_bnd, hplen, hpa0, hsa0⟩
    sym_call (stores_path_4096_ok m (spFrame + 24#64) pathPtr namePtr dqPath dqName (db0 :: dbRest) nameBytes pa0 sa0 hpl hctx hext.runtimeCtx hext.mallocCtx)
    have hcs_p := csAboveX24_call _hcs _hcs ‹_›
    sep_rw [rustVecU8Own_open_slice m.Block (spFrame + 24#64) .full (pathBytes (db0 :: dbRest) nameBytes)]
    sym_open_inv as ⟨effCap, effPtr, _, heffLe, heff63, heffNe, heffBnd, _⟩
    rw [show (spFrame + 24#64) + 8#64 = spFrame + 32#64 by bv_omega,
        show (spFrame + 24#64) + 16#64 = spFrame + 40#64 by bv_omega]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 32#64) effPtr (BitVec.ofNat 64 (pathBytes (db0 :: dbRest) nameBytes).length))]
    sym_steps to 0x140
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 32#64) effPtr (BitVec.ofNat 64 (pathBytes (db0 :: dbRest) nameBytes).length)).symm]
    rw [show (spFrame + 32#64) + 8#64 = spFrame + 40#64 by bv_omega]
    sym_bind_regs rbCur; sym_pack_post [rbCur, effCap, effPtr]
    exact csAboveX24_regs rbCur _hcs hcs_p

private theorem get_free_eff_and_ret {R : SepProp}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (rb0 rb : MachineRegs) (spFrame effPtr : BitVec 64) (eff : List (BitVec 8))
    (effCap pa sa remStack stackTotal : Nat)
    (hsp_eq : spFrame = rb0.sp - 112#64) (hsp_al : spFrame.toNat % 16 = 0)
    (hsp_bnd : 112 ≤ rb0.sp.toNat) (hfree_st : m.freeStackNeed ≤ remStack) (hst_eq : 112 + remStack = stackTotal)
    (heffLe : eff.length ≤ effCap) (heff63 : effCap < 2 ^ 63) (heffNe : effPtr ≠ 0#64)
    (hr_sp : rb.sp = spFrame) (hr_x1 : rb.x1 = BitVec.ofNat 64 effCap) (hr_x21 : rb.x21 = effPtr)
    (_hcs : CsAboveX24 rb0 rb) (hbranchAt174 : Bool) :
    Reaches onExit (pl.atomAddr dirGetAtom.id + if hbranchAt174 then 0x174#64 else 0x1d0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ ptsToUninit spFrame 48 ∗
        ptsTo (spFrame + 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff ∗ m.Heap pa sa ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackTotal ∗ (m.Heap pa sa ∗ R)) := by
  have hven1dc := hpl.no_veneers dirGetAtom.id 0x1dc
  have hsp_bound : 112 ≤ rb0.sp.toNat := hsp_bnd
  have hst_eq' : remStack + 112 = stackTotal := by omega
  have hr : rb = { rb with sp := rb0.sp - 112#64, x1 := BitVec.ofNat 64 effCap, x21 := effPtr } := by
    rw [hsp_eq] at hr_sp; cases rb; subst hr_sp hr_x1 hr_x21; rfl
  subst hsp_eq; rw [hr]; clear hr hr_sp hr_x1 hr_x21
  by_cases hc0 : effCap = 0
  · subst hc0; have he0 : eff = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst he0; simp only [VecU8Tail, ↓reduceIte, ptsTo_nil]
    cases hbranchAt174
    · simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps to 0x130; sym_stack_free
      rw [hst_eq']
      unpack_cs24 _hcs; sym_ret
    · simp only [↓reduceIte]; sym_steps to 0x130; sym_stack_free
      rw [hst_eq']
      unpack_cs24 _hcs; sym_ret
  · have hc_ne0 : (BitVec.ofNat 64 effCap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    have hc_bne : (BitVec.ofNat 64 effCap != 0#64) = true := by simpa [bne] using hc_ne0
    refine reaches_forget_vec_tail hc0 heffLe (by omega) (by sep_frame; exact Entails.rfl) ?_
    cases hbranchAt174
    · simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps to 0x1dc
      sym_call (dealloc_no_refund_in_runtime_ctx m effPtr effCap pa sa (dropPl_of_stores hpl) hext.runtimeCtx hext.mallocCtx)
      have hcs1 := csAboveX24_call _hcs _hcs ‹_›; sym_steps to 0x1f4; sym_stack_free
      rw [hst_eq']
      unpack_cs24 _hcs; unpack_cs24 hcs1; sym_ret
    · simp only [↓reduceIte]; sym_steps to 0x1dc
      sym_call (dealloc_no_refund_in_runtime_ctx m effPtr effCap pa sa (dropPl_of_stores hpl) hext.runtimeCtx hext.mallocCtx)
      have hcs1 := csAboveX24_call _hcs _hcs ‹_›; sym_steps to 0x1f4; sym_stack_free
      rw [hst_eq']
      unpack_cs24 _hcs; unpack_cs24 hcs1; sym_ret

set_option maxHeartbeats 400000 in
private theorem get_finish_read_ok {R : SepProp}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (rb0 rb : MachineRegs) (spFrame sretPtr effPtr rPtr : BitVec 64)
    (eff resBs : List (BitVec 8)) (effCap rCap pa sa remStack stackTotal : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp_eq : spFrame = rb0.sp - 112#64) (hsp_al : spFrame.toNat % 16 = 0)
    (hsp_bnd : 112 ≤ rb0.sp.toNat) (hfree_st : m.freeStackNeed ≤ remStack) (hst_eq : 112 + remStack = stackTotal)
    (hrCap : rCap ≤ FILE_CAP) (heffLe : eff.length ≤ effCap) (heff63 : effCap < 2 ^ 63) (heffNe : effPtr ≠ 0#64)
    (hr_sp : rb.sp = spFrame) (hr_x19 : rb.x19 = sretPtr) (hr_x21 : rb.x21 = effPtr) (_hcs : CsAboveX24 rb0 rb) :
    Reaches onExit (pl.atomAddr dirGetAtom.id + 0x150#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
        ptsToU64 spFrame .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spFrame + 8#64) .full rPtr ∗
        ptsToU64 (spFrame + 16#64) .full (BitVec.ofNat 64 resBs.length) ∗ RustVecU8Buf m.Block rCap rPtr resBs ∗
        ptsToU64 (spFrame + 24#64) .full (BitVec.ofNat 64 effCap) ∗ ptsToU64 (spFrame + 32#64) .full effPtr ∗
        ptsToU64 (spFrame + 40#64) .full (BitVec.ofNat 64 eff.length) ∗
        ptsTo (spFrame + 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit sretPtr 48 ∗ ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff ∗ m.Heap pa sa ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackTotal ∗
        (ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some resBs) ∗ m.Heap pa sa ∗ R)) := by
  have hr : rb = { rb with sp := spFrame, x19 := sretPtr, x21 := effPtr } := by cases rb; subst hr_sp hr_x19 hr_x21; rfl
  rw [hr]; clear hr hr_sp hr_x19 hr_x21
  have hrCap_lt : rCap < 2 ^ 63 := by unfold FILE_CAP at hrCap; omega
  have hcmn_ne : (BitVec.ofNat 64 rCap + 1#64 == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro hz; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hz)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
    change (rCap % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  sep_rw [rustVecU8Buf_to_tail m.Block rCap rPtr resBs]; sym_open_inv as ⟨hresLe, _, hresNe, hresBnd⟩
  have hsret_split : ptsToUninit sretPtr 48 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗ ptsToUninit (sretPtr + 32#64) 16) := by
    have h0 := ptsToUninit_add (addr := sretPtr) (m := 8) (n := 40) (by decide)
    have h1 := ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 24) (by decide)
    have h2 := ptsToUninit_add (addr := sretPtr + 24#64) (m := 8) (n := 16) (by decide)
    change ptsToUninit sretPtr 48 = _
    rw [show (48 : Nat) = 8 + 40 from rfl, h0, show sretPtr + BitVec.ofNat 64 8 = sretPtr + 8#64 from rfl,
        show (40 : Nat) = 16 + 24 from rfl, h1, show (sretPtr + 8#64) + BitVec.ofNat 64 16 = sretPtr + 24#64 by bv_omega,
        show (24 : Nat) = 8 + 16 from rfl, h2, show (sretPtr + 24#64) + BitVec.ofNat 64 8 = sretPtr + 32#64 by bv_omega]
  rw [hsret_split]; sym_steps to 0x158
  sep_rw [Entails.of_eq (ptsToU64_pair_eq spFrame (BitVec.ofNat 64 rCap) rPtr)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 16#64) (BitVec.ofNat 64 resBs.length) (BitVec.ofNat 64 effCap))]
  sym_steps to 0x174; rw [leBytes128_append64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq spFrame (BitVec.ofNat 64 rCap) rPtr).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 16#64) (BitVec.ofNat 64 resBs.length) (BitVec.ofNat 64 effCap)).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (sretPtr + 8#64) (BitVec.ofNat 64 rCap) rPtr).symm]
  rw [show (spFrame + 16#64) + 8#64 = spFrame + 24#64 by bv_omega, show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega]
  refine reaches_mat_uninit (sretPtr + 32#64) 16 (by sep_frame; exact Entails.rfl) fun pad16 hpad16 => ?_
  sep_rw [pack_ok_vec_sret m.Block hsret48 hpad16 hresLe hrCap_lt hresNe hresBnd]
  refine reaches_forget_vecHdr24 spFrame _ _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vecHdr24 (spFrame + 24#64) _ _ _ (by
    rw [show (spFrame + 24#64) + 8#64 = spFrame + 32#64 by bv_omega,
        show (spFrame + 24#64) + 16#64 = spFrame + 40#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hm48 : (ptsToUninit spFrame 24 ∗ ptsToUninit (spFrame + 24#64) 24) = ptsToUninit spFrame 48 := by
    simpa [show BitVec.ofNat 64 24 = 24#64 from rfl] using (ptsToUninit_add (addr := spFrame) (m := 24) (n := 24) (by decide)).symm
  sep_rw [Entails.of_eq hm48]; sym_bind_regs rb174
  refine Reaches.mono_post (fun _ => ?_)
    (Reaches.mono_pre (by sep_frame)
      (get_free_eff_and_ret (R := ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some resBs) ∗ R)
        hpl hcode hext rb0 rb174 spFrame effPtr eff effCap pa sa remStack stackTotal
        hsp_eq hsp_al hsp_bnd hfree_st hst_eq heffLe heff63 heffNe rfl rfl rfl
        (csAboveX24_regs rb174 _hcs _hcs) true))
  refine sepConj_mono_right _ (sepExists_mono fun _ => ?_); sep_perm

private theorem dir_get_pa2_le {physAvail pa2 : Nat} (h : physAvail - DIR_PATH_PHYS - IO_CALL_PHYS ≤ pa2) :
    physAvail - DIR_GET_PHYS ≤ pa2 := by
  rw [show DIR_GET_PHYS = IO_CALL_PHYS + 1250000 from rfl, show DIR_PATH_PHYS = 1100000 from rfl] at *
  generalize IO_CALL_PHYS = c at *; omega
private theorem dir_get_sa2_le {slotsAvail sa2 : Nat} (h : slotsAvail - PATH_SLOTS - IO_CALL_SLOTS ≤ sa2) :
    slotsAvail - DIR_GET_SLOTS ≤ sa2 := by unfold PATH_SLOTS DIR_GET_SLOTS IO_CALL_SLOTS at *; omega
private theorem dir_get_err_pa2 {physAvail pa2 : Nat} (hp : DIR_GET_PHYS ≤ physAvail)
    (h : physAvail - DIR_PATH_PHYS - IO_CALL_PHYS ≤ pa2) :
    mallocPhysCost 22 ≤ pa2 ∧ physAvail - DIR_GET_PHYS ≤ pa2 - mallocPhysCost 22 := by
  have hm : mallocPhysCost 22 = 132128 := by decide
  rw [hm, show DIR_GET_PHYS = IO_CALL_PHYS + 1250000 from rfl, show DIR_PATH_PHYS = 1100000 from rfl] at *
  generalize IO_CALL_PHYS = c at *; omega
private theorem dir_get_err_sa2 {slotsAvail sa2 : Nat} (hs : DIR_GET_SLOTS ≤ slotsAvail)
    (h : slotsAvail - PATH_SLOTS - IO_CALL_SLOTS ≤ sa2) :
    mallocSlotsCost 22 ≤ sa2 ∧ slotsAvail - DIR_GET_SLOTS ≤ sa2 - mallocSlotsCost 22 := by
  have hm : mallocSlotsCost 22 = 32 := by decide
  rw [hm]; unfold PATH_SLOTS DIR_GET_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS at *; omega

set_option maxHeartbeats 400000 in
theorem dir_get_atom_ok
    (sretPtr dirPtr pathPtr namePtr : BitVec 64) (dqDir dqPath dqName dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (_hpath : ∀ sretP dirP nameP dqD dqN d n pa sa,
      AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx (pathSpec m sretP dirP nameP dqD dqN d n pa sa)) :
    AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx
      (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs entries dirBytes changed nameBytes physAvail slotsAvail) := by
  cases hlook : dirLookup changed nameBytes with
  | some valBytes =>
    have hhit := (dir_get_hit_atom_ok sretPtr dirPtr pathPtr namePtr dirBytes.length dqDir dqName changed nameBytes valBytes physAvail slotsAvail hpl hctx hext).frame
      (⌜valBytes.length ≤ FILE_CAP⌝ ∗ ptsTo pathPtr dqPath dirBytes ∗ openatCap ∗ fsEntries dqFs entries)
    refine AbiCallOk.conseq ?_ (fun rb => ?_) (fun _ _ => ?_) hhit
    · dsimp only [AbiSpec.frame, dirGetSpec, dirGetHitSpec]; unfold Nat.max
      have := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))); omega
    · dsimp only [AbiSpec.frame, dirGetSpec, dirGetHitSpec]; apply pure_sepConj_elim_left
      intro ⟨h1, h2, h3, h4, h5, _, h7, hvalid, hp, hs⟩
      unfold DirValidRead at hvalid; rw [hlook] at hvalid
      have hvMax := Nat.le_trans hvalid file_cap_le_max_malloc_req
      have hp' : optAllocPhysCost valBytes.length ≤ physAvail := by
        unfold optAllocPhysCost; split
        · omega
        · have := mallocPhysCost_le_io_step hvalid; unfold DIR_GET_PHYS IO_CALL_PHYS IoDefs.IO_STEP_PHYS at *; omega
      have hs' : optAllocSlotsCost valBytes.length ≤ slotsAvail := by
        unfold optAllocSlotsCost; split
        · omega
        · have := mallocSlotsCost_le_io_step valBytes.length; unfold DIR_GET_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS at *; omega
      simp only [sepConj_assoc]
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h7, hlook, hvMax, hp', hs'⟩ ?_
      refine Entails.trans ?_ (by sep_perm :
        (⌜valBytes.length ≤ FILE_CAP⌝ ∗ (ptsToUninit sretPtr 48 ∗ DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail)) ⊢ _)
      exact pure_sepConj_intro_left hvalid Entails.rfl
    · dsimp only [AbiSpec.frame, dirGetSpec, dirGetHitSpec, dirGetOpt]; rw [hlook]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜valBytes.length ≤ FILE_CAP⌝ ∗
        (ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some valBytes) ∗
          DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsEntries dqFs entries ∗
          m.Heap (physAvail - optAllocPhysCost valBytes.length) (slotsAvail - optAllocSlotsCost valBytes.length))) ?_
      apply pure_sepConj_elim_left; intro hvalid
      have hp_m : physAvail - DIR_GET_PHYS ≤ physAvail - optAllocPhysCost valBytes.length := by
        unfold optAllocPhysCost; split
        · omega
        · have := mallocPhysCost_le_io_step hvalid; unfold DIR_GET_PHYS IO_CALL_PHYS IoDefs.IO_STEP_PHYS at *; omega
      have hs_m : slotsAvail - DIR_GET_SLOTS ≤ slotsAvail - optAllocSlotsCost valBytes.length := by
        unfold optAllocSlotsCost; split <;> (have := mallocSlotsCost_le_io_step valBytes.length; unfold DIR_GET_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS at *; omega)
      sep_rw [m.Heap_mono hp_m hs_m]; sep_cancel
  | none =>
    have hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
    have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
    have herr_ro : ctx ⊢ ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes :=
      Entails.trans hctx (Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
        (Entails.trans (rodata_dir_ptsTo errReadMsgAtom pl errReadMsgAtom.bytes) (by sep_cancel)))
    have hcst16_ro : ctx ⊢ ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes :=
      Entails.trans hctx (Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
        (Entails.trans (roDataAtomLoaded_cst16_off10 hpl.shf_cst16_off10)
          (Entails.trans (rodata_dir_ptsTo cst16_off10Atom pl cst16_off10Atom.bytes) (by sep_cancel))))
    have hven14c := hpl.no_veneers dirGetAtom.id 0x14c
    have hven17c := hpl.no_veneers dirGetAtom.id 0x17c; have hven188 := hpl.no_veneers dirGetAtom.id 0x188
    let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
    let remStack := 8496 + maxSt
    have hm_le : m.mallocStackNeed ≤ remStack := by
      dsimp +zetaDelta only [remStack, maxSt]; unfold Nat.max
      have := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)))
      omega
    have hf_le : m.freeStackNeed ≤ remStack := by
      dsimp +zetaDelta only [remStack, maxSt]; unfold Nat.max
      have := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))))
      omega
    have hpath_st : 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤ remStack := by
      have hm1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)))
      have hm2 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))))
      have : Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤ maxSt := Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨hm1, hm2⟩⟩
      dsimp +zetaDelta only [remStack]; omega
    have hrf_st : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ remStack := by
      have : max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ maxSt := Nat.le_max_right 64 _
      dsimp +zetaDelta only [remStack]; omega
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dirGetSpec]
    refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hsret48, hpBnd, hnBnd, hvalid, hpAvail, hsAvail⟩ => ?_
    subst hx0 hx1 hx2; unfold DirValidRead at hvalid; rw [hlook] at hvalid
    rcases hvalid with ⟨h8192, heff4096, heffNul, heffRel, heffNoDir, heffWalk⟩
    let eff := dirEffectivePath dirBytes nameBytes
    have hname63 : nameBytes.length < 2 ^ 63 := by omega
    apply Reaches.assert_pure (φ := 8608 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp8608
    rw [show 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) = 112 + remStack by
      dsimp +zetaDelta only [remStack, maxSt]; omega]
    sym_stack_alloc 112; let spFrame := rb0.sp - 112#64
    have hsp_sub : spFrame.toNat = rb0.sp.toNat - 112 := by
      dsimp +zetaDelta only [spFrame]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb0.sp.toNat; omega)]; rfl
    have hsp_al : spFrame.toNat % 16 = 0 := by rw [hsp_sub]; omega
    have hsp_al8 : spFrame.toNat % 8 = 0 := by omega
    have hsp_ne0 : spFrame ≠ 0#64 := by intro hz; have ht := congrArg BitVec.toNat hz; rw [hsp_sub] at ht; change rb0.sp.toNat - 112 = 0 at ht; omega
    have hsp48 : spFrame.toNat + 48 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
    have hto_a4 : ReachesAt onExit (pl.atomAddr dirGetAtom.id) (pl.atomAddr dirGetAtom.id + 0xa4#64)
        (ctx ∗ regsOwn rb0 ∗ StackBelow spFrame remStack ∗ ptsToUninit spFrame 112 ∗
          DirOwn m.Block rb0.x1 pathPtr dirBytes.length dqDir changed ∗ ptsTo rb0.x2 dqName nameBytes)
        (∃ₛ rbA4 : MachineRegs,
          ⌜rbA4.sp = spFrame ∧ rbA4.x19 = rb0.x0 ∧ rbA4.x20 = BitVec.ofNat 64 nameBytes.length ∧
            rbA4.x21 = rb0.x1 ∧ rbA4.x22 = rb0.x2 ∧ CsAboveX24 rb0 rbA4⌝ ∗
          regsOwn rbA4 ∗ StackBelow spFrame remStack ∗ ptsToUninit spFrame 48 ∗
          ptsTo (spFrame + 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          DirOwn m.Block rb0.x1 pathPtr dirBytes.length dqDir changed ∗ ptsTo rb0.x2 dqName nameBytes) := by
      unfold ReachesAt
      sep_rw [Entails.of_eq (by unfold DirOwn; rfl : DirOwn m.Block rb0.x1 pathPtr dirBytes.length dqDir changed = _)]
      sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
      have hfold_d : (ptsToU64 rb0.x1 dqDir (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x1 + 8#64) dqDir bufPtr ∗
          ptsToU64 (rb0.x1 + 16#64) dqDir (BitVec.ofNat 64 changed.length) ∗ ptsToU64 (rb0.x1 + 24#64) dqDir pathPtr ∗
          ptsToU64 (rb0.x1 + 32#64) dqDir (BitVec.ofNat 64 dirBytes.length) ∗
          (if cap = 0 then emp else DirEntrySliceOwn m.Block bufPtr dqDir changed ∗
            if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗ m.Block bufPtr (48 * cap) else emp)) ⊢
          DirOwn m.Block rb0.x1 pathPtr dirBytes.length dqDir changed := by
        unfold DirOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        exact pure_sepConj_intro_left ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩ (by sep_cancel)
      dsimp +zetaDelta only [spFrame]
      rcases changed with _ | ⟨kv, rest⟩
      · simp only [List.length_nil] at hfold_d ⊢; sym_steps to 0xa4; rw [hx3]; sep_rw [hfold_d]
        sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_get_cs
      · have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
        have hcapPos : cap ≠ 0 := by simp at hchLe; omega
        simp only [hcapPos, ↓reduceIte] at hfold_d ⊢
        have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; omega
        sym_steps to 0x50; rw [hx3]
        rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
        sym_bind_regs rbLoop
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (get_scan_miss hpl hcode hext (rb0.sp - 112#64) remStack hsp_al dqDir dqName rb0 rb0.x0 rb0.x1 rb0.x2
            nameBytes hname63 hnBnd kv rest bufPtr rbLoop hlook (by omega) h48ch
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbLoop]; rfl, by prove_get_cs⟩) ?_
        sym_open_inv as ⟨rbM, h1, h2, h3, h4, h5, hcsM⟩; sep_rw [hfold_d]; sym_pack_post [rbM]
    refine reaches_bind_framed (by dsimp +zetaDelta only [spFrame]; sep_frame; exact Entails.rfl) hto_a4 ?_
    sym_open_inv as ⟨rbA4, hspA4, hx19A4, hx20A4, hx21A4, hx22A4, hcsA4⟩
    have hm48_split : ptsToUninit spFrame 48 = (ptsToUninit spFrame 24 ∗ ptsToUninit (spFrame + 24#64) 24) := by
      simpa [show BitVec.ofNat 64 24 = 24#64 from rfl] using ptsToUninit_add (addr := spFrame) (m := 24) (n := 24) (by decide)
    rw [hm48_split]
    have hpa0 : DIR_PATH_PHYS ≤ physAvail := by unfold DIR_GET_PHYS DIR_PATH_PHYS at *; omega
    have hsa0 : PATH_SLOTS ≤ slotsAvail := by unfold DIR_GET_SLOTS PATH_SLOTS at *; omega
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (get_build_eff_path hpl hctx hcode hmc_ctx hext spFrame rb0.x0 rb0.x1 pathPtr rb0.x2
        dqDir dqPath dqName dirBytes changed nameBytes physAvail slotsAvail remStack hsp_al hsp48
        hpath_st hm_le hpBnd hnBnd heff4096 hpa0 hsa0 rb0 rbA4 hspA4 hx19A4 hx20A4 hx21A4 hx22A4 hcsA4) ?_
    sym_open_inv as ⟨rb140, effCap, effPtr, hsp140, hx19_140, hx20_140, hx21_140, hcs140, heffLe, heff63, heffNe, heffCapBnd⟩
    have hr140 : rb140 = { rb140 with sp := spFrame, x19 := rb0.x0, x20 := BitVec.ofNat 64 eff.length, x21 := effPtr } := by
      cases rb140; subst hsp140 hx19_140 hx20_140 hx21_140; rfl
    rw [hr140]; sym_steps to 0x14c
    let pa1 := physAvail - DIR_PATH_PHYS; let sa1 := slotsAvail - PATH_SLOTS
    let R_keep := DirOwn m.Block rb0.x1 pathPtr dirBytes.length dqDir changed ∗
      ptsTo pathPtr dqPath dirBytes ∗ ptsTo rb0.x2 dqName nameBytes ∗ openatCap ∗ fsEntries dqFs entries
    have heffBnd : effPtr.toNat + eff.length ≤ 2 ^ 64 := by dsimp +zetaDelta only [eff] at *; omega
    cases hent : entries (normalizePath (cStringOfBytes eff)) with
    | none =>
      have hopt : dirGetOpt entries dirBytes changed nameBytes = some [] := by
        unfold dirGetOpt; rw [hlook]; dsimp +zetaDelta only [eff] at hent; rw [hent]
      rw [hopt, m.heap_eq_errno_sep pa1 sa1]
      have hrf_pre : spFrame ≠ 0#64 ∧ spFrame.toNat % 8 = 0 ∧ spFrame.toNat + 24 ≤ 2 ^ 64 ∧
          eff.length < 4096 ∧ 0#8 ∉ eff ∧ effPtr.toNat + eff.length ≤ 2 ^ 64 ∧
          ValidRelFilePath (cStringOfBytes eff) ∧ entries (normalizePath (cStringOfBytes eff)) = none ∧
          ancestorWalkErrno? { entries := entries } (cStringOfBytes eff) = none :=
        ⟨hsp_ne0, hsp_al8, by omega, heff4096, heffNul, heffBnd, heffRel, hent, heffWalk⟩
      have hrf0_st : 8432 ≤ remStack := by omega
      sym_call (hext.read_file_missing_ok spFrame effPtr dqFs .full entries eff)
      sym_bind_regs rbAfterMiss
      have hcsRf := csAboveX24_regs rbAfterMiss hcs140 (csAboveX24_call hcs140 hcs140 ‹_›)
      have hfold_heap : (VerifiedLibraries.MuslRust.ErrnoOwn ∗ m.HeapCore pa1 sa1) ⊢
          RustVecU8Buf m.Block 0 1#64 [] ∗ m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) := by
        rw [← m.heap_eq_errno_sep pa1 sa1]
        have hp_m : physAvail - DIR_GET_PHYS ≤ pa1 := by dsimp +zetaDelta only [pa1]; unfold DIR_GET_PHYS IO_CALL_PHYS DIR_PATH_PHYS; omega
        have hs_m : slotsAvail - DIR_GET_SLOTS ≤ sa1 := by dsimp +zetaDelta only [sa1]; unfold DIR_GET_SLOTS IO_CALL_SLOTS PATH_SLOTS; omega
        sep_rw [m.Heap_mono hp_m hs_m]; unfold RustVecU8Buf; simp only [↓reduceIte]
        exact pure_sepConj_intro_left ⟨trivial, by decide⟩ Entails.rfl
      sep_rw [hfold_heap]
      refine Reaches.mono_post (fun _ => ?_)
        (Reaches.mono_pre (by dsimp +zetaDelta only [R_keep]; sep_frame)
          (get_finish_read_ok (R := R_keep) hpl hcode hext rb0 rbAfterMiss spFrame rb0.x0 effPtr 1#64
            eff [] effCap 0 (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) remStack (112 + remStack)
            hsret48 rfl hsp_al (by omega) hf_le rfl (by decide) heffLe heff63 heffNe rfl rfl rfl hcsRf))
      refine sepConj_mono_right _ (sepExists_mono fun _ => ?_); dsimp +zetaDelta only [R_keep]; sep_perm
    | some entry =>
      cases entry with
      | dir => exfalso; exact heffNoDir hent
      | file content =>
        have hp_call : IO_CALL_PHYS ≤ pa1 := by dsimp +zetaDelta only [pa1]; unfold DIR_GET_PHYS IO_CALL_PHYS DIR_PATH_PHYS at *; omega
        have hs_call : IO_CALL_SLOTS ≤ sa1 := by dsimp +zetaDelta only [sa1]; unfold DIR_GET_SLOTS IO_CALL_SLOTS PATH_SLOTS at *; omega
        have hrf_pre : spFrame ≠ 0#64 ∧ spFrame.toNat % 8 = 0 ∧ spFrame.toNat + 24 ≤ 2 ^ 64 ∧
            eff.length < 4096 ∧ 0#8 ∉ eff ∧ effPtr.toNat + eff.length ≤ 2 ^ 64 ∧
            ValidRelFilePath (cStringOfBytes eff) ∧ entries (normalizePath (cStringOfBytes eff)) = some (.file content) ∧
            ancestorWalkErrno? { entries := entries } (cStringOfBytes eff) = none ∧
            IO_CALL_PHYS ≤ pa1 ∧ IO_CALL_SLOTS ≤ sa1 :=
          ⟨hsp_ne0, hsp_al8, by omega, heff4096, heffNul, heffBnd, heffRel, hent, heffWalk, hp_call, hs_call⟩
        sym_call (hext.read_file_existing_ok spFrame effPtr dqFs .full entries eff content pa1 sa1)
        sym_bind_regs rbAfterEx
        have hcsRf := csAboveX24_regs rbAfterEx hcs140 (csAboveX24_call hcs140 hcs140 ‹_›)
        by_cases hcap_ok : content.length ≤ FILE_CAP
        · have hopt : dirGetOpt entries dirBytes changed nameBytes = some content := by
            unfold dirGetOpt; rw [hlook]; dsimp +zetaDelta only [eff] at hent; rw [hent]; simp [hcap_ok]
          rw [hopt]; simp only [hcap_ok, ↓reduceIte]; sym_open_inv as ⟨rCap, rPtr, pa2, sa2, hrCap, hpa2, hsa2⟩
          sep_rw [m.Heap_mono (dir_get_pa2_le hpa2) (dir_get_sa2_le hsa2)]
          refine Reaches.mono_post (fun _ => ?_)
            (Reaches.mono_pre (by dsimp +zetaDelta only [R_keep]; sep_frame)
              (get_finish_read_ok (R := R_keep) hpl hcode hext rb0 rbAfterEx spFrame rb0.x0 effPtr rPtr
                eff content effCap rCap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) remStack (112 + remStack)
                hsret48 rfl hsp_al (by omega) hf_le rfl hrCap heffLe heff63 heffNe rfl rfl rfl hcsRf))
          refine sepConj_mono_right _ (sepExists_mono fun _ => ?_); dsimp +zetaDelta only [R_keep]; sep_perm
        · have hopt : dirGetOpt entries dirBytes changed nameBytes = none := by
            unfold dirGetOpt; rw [hlook]; dsimp +zetaDelta only [eff] at hent; rw [hent]; simp [hcap_ok]
          rw [hopt]; simp only [hcap_ok, ↓reduceIte]; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
          dsimp +zetaDelta only [rbAfterEx]; sym_steps to 0x17c
          sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx)
          have hcs_s := csAboveX24_call hcsRf hcsRf ‹_›; sym_steps to 0x188
          obtain ⟨hp22_le, hp_m⟩ := dir_get_err_pa2 hpAvail hpa2
          obtain ⟨hs22_le, hs_m⟩ := dir_get_err_sa2 hsAvail hsa2
          have hp_al : 1 ≤ (22#64 : BitVec 64).toNat ∧ (22#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (22#64 : BitVec 64).toNat ∧
              mallocPhysCost (22#64 : BitVec 64).toNat ≤ pa2 ∧ mallocSlotsCost (22#64 : BitVec 64).toNat ≤ sa2 :=
            ⟨by decide, by decide, by decide, by decide, hp22_le, hs22_le⟩
          sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hext.runtimeCtx hext.mallocCtx)
          have hcs_a := csAboveX24_call hcsRf hcs_s ‹_›
          sym_open_inv as ⟨hmsg_ne, _, _, hmsg_bnd⟩; obtain ⟨msgBuf, hmb⟩ : ∃ mb, rb_ret.x0 = mb := ⟨_, rfl⟩
          rw [hmb] at hmsg_ne hmsg_bnd ⊢; change msgBuf.toNat + 22 ≤ 2 ^ 64 at hmsg_bnd
          rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)).toNat = 22 from rfl]; sym_branch hoom
          · exfalso; simp at hoom; exact hmsg_ne hoom
          · refine Reaches.mono_pre (by
              have hctx_dup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
                  ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes :=
                pers_pair Entails.rfl (pers_pair herr_ro hcst16_ro)
              sep_rw [hctx_dup]; exact Entails.rfl) ?_
            have hsplit22 : ptsToUninit msgBuf 22 = (ptsToUninit msgBuf 16 ∗ ptsToUninit (msgBuf + 16#64) 6) := by
              simpa [show BitVec.ofNat 64 16 = 16#64 from rfl] using ptsToUninit_add (addr := msgBuf) (m := 16) (n := 6) (by decide)
            have hsret_split : ptsToUninit rb0.x0 48 = (ptsToUninit rb0.x0 16 ∗ ptsToUninit (rb0.x0 + 16#64) 16 ∗ ptsToUninit (rb0.x0 + 32#64) 16) := by
              have h0 := ptsToUninit_add (addr := rb0.x0) (m := 16) (n := 32) (by decide)
              have h1 := ptsToUninit_add (addr := rb0.x0 + 16#64) (m := 16) (n := 16) (by decide)
              change ptsToUninit rb0.x0 48 = _; rw [show (48 : Nat) = 16 + 32 from rfl, h0, show rb0.x0 + BitVec.ofNat 64 16 = rb0.x0 + 16#64 from rfl,
                  show (32 : Nat) = 16 + 16 from rfl, h1, show (rb0.x0 + 16#64) + BitVec.ofNat 64 16 = rb0.x0 + 32#64 by bv_omega]
            rw [hsplit22, hsret_split]
            refine reaches_mat_uninit (msgBuf + 16#64) 6 (by sep_frame; exact Entails.rfl) fun pad6 hpad6 => ?_
            sym_steps to 0x1b0
            have hm_app : (ptsTo msgBuf .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (AtomSep.Pure.readSlice errReadMsgAtom.bytes 0 16) 0)) ∗
                ptsTo (msgBuf + 16#64) .full pad6) =
                ptsTo msgBuf .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (errReadMsgAtom.bytes.take 16) 0) ++ pad6) := by
              have htake : AtomSep.Pure.readSlice errReadMsgAtom.bytes 0 16 = errReadMsgAtom.bytes.take 16 := rfl; rw [htake]
              simpa [show BitVec.ofNat 64 (Arm64.leBytes128 (Arm64.word128OfBytesLE (errReadMsgAtom.bytes.take 16) 0)).length = 16#64 from rfl] using
                (ptsTo_append (addr := msgBuf) (dq := .full)
                  (bs1 := Arm64.leBytes128 (Arm64.word128OfBytesLE (errReadMsgAtom.bytes.take 16) 0))
                  (bs2 := pad6) (by simp [hpad6])).symm
            sep_rw [Entails.of_eq hm_app]; sym_steps to 0x1d0
            have hdrop14 : AtomSep.Pure.readSlice errReadMsgAtom.bytes 14 8 = errReadMsgAtom.bytes.drop 14 := rfl
            rw [hdrop14, writeSlice_errReadMsg, cst16_bytes_eq]
            sep_rw [pack_err_read_sret m.Block pl hsret48 hmsg_ne hmsg_bnd]
            sep_rw [m.Heap_mono hp_m hs_m]
            refine reaches_forget_ptsTo spFrame 8 (by unfold ptsToU64; sep_frame; exact Entails.rfl) rfl ?_
            refine reaches_forget_vecHdr24 (spFrame + 24#64) _ _ _ (by
              rw [show (spFrame + 24#64) + 8#64 = spFrame + 32#64 by bv_omega,
                  show (spFrame + 24#64) + 16#64 = spFrame + 40#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
            have hm48_f : (ptsToUninit spFrame 8 ∗ ptsToUninit (spFrame + 8#64) 16 ∗ ptsToUninit (spFrame + 24#64) 24) =
                ptsToUninit spFrame 48 := by
              have h1 := ptsToUninit_add (addr := spFrame) (m := 8) (n := 16) (by decide)
              have h2 := ptsToUninit_add (addr := spFrame) (m := 24) (n := 24) (by decide)
              rw [show (8 : Nat) + 16 = 24 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl] at h1
              rw [show (24 : Nat) + 24 = 48 from rfl, show BitVec.ofNat 64 24 = 24#64 from rfl] at h2
              rw [← sepConj_assoc, ← h1, ← h2]
            sep_rw [Entails.of_eq hm48_f]
            have hdrop_ro : (ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
                ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes) ⊢ emp := by sep_cancel
            sep_rw [hdrop_ro]; sym_bind_regs rb1d0
            refine Reaches.mono_post (fun _ => ?_)
              (Reaches.mono_pre (by dsimp +zetaDelta only [R_keep]; sep_frame)
                (get_free_eff_and_ret (R := ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) rb0.x0 .full none ∗ R_keep)
                  hpl hcode hext rb0 rb1d0 spFrame effPtr eff effCap
                  (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) remStack (112 + remStack)
                  rfl hsp_al (by omega) hf_le rfl heffLe heff63 heffNe rfl rfl rfl
                  (csAboveX24_regs rb1d0 hcsRf hcs_a) false))
            refine sepConj_mono_right _ (sepExists_mono fun _ => ?_); dsimp +zetaDelta only [R_keep]; sep_perm

theorem dir_get_ok
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hpath : ∀ sretP dirP nameP dqD dqN d n pa sa,
      AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx (pathSpec m sretP dirP nameP dqD dqN d n pa sa)) :
    ∀ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa,
      AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx
        (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa) :=
  fun sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa =>
    dir_get_atom_ok sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa hpl hctx hext hpath

/-- Assemble `CliStoresIntraDeps` from the four `Parse` contracts (`decimal_ok`, `path_ok`,
`address_text_ok`, `decode_kyber_pre_key_ok`) plus `dir_get_ok`, `dir_put_string_ok`, `dir_put_str_ok`. -/
theorem cliStoresIntraDeps_of_parse (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hdec : ∀ s id pa sa, AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id) ctx (decimalSpec m s id pa sa))
    (hpath : ∀ s dP nP dqD dqN d n pa sa, AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx (pathSpec m s dP nP dqD dqN d n pa sa))
    (haddr : ∀ s aP dq nm dev pa sa, AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id) ctx (addressTextSpec m s aP dq nm dev pa sa))
    (hkpk : ∀ s sP dq bs pa sa, bs ≠ [] → AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id) ctx (decodeKyberPreKeySpec m s sP dq bs pa sa)) :
    CliStoresIntraDeps onExit pl ctx m :=
  ⟨hdec, hpath, haddr, hkpk, dir_get_ok hpl hctx hext hpath,
    fun _ => dir_put_string_ok hpl hctx hdirPut hext,
    fun _ => dir_put_str_ok hpl hctx hdirPut hext⟩

end
end LibsignalBinary.Proofs.Cli.StoresDir
