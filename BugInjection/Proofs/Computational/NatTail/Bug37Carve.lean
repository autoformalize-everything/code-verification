/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public meta import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantPlacement -- proof-setup: allow-public-import
public import ProofLib.Process.StaticCarve
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantCarveBase
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Common.CarveKit
public import BugInjection.Proofs.Computational.NatTail.RxToRoTrap
public import BugInjection.Proofs.Computational.NatTail.AnyBannerAbort
public import BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk
import GeneratedLean.RuntimeAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.CliAtoms
import GeneratedLean.WireAtoms
import GeneratedLean.PanicHookAtoms
import GeneratedLean.SpqrAtoms
import BugInjection.Proofs.Computational.NatTail.InitiateHelpers

/-!
# RO-Masked Static ELF64 Carving & Placement Projection for `Natural/Bug37` (`NatTail.Bug37Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes`
(`natural-37-consume-message-key-unsigned-jump-underflow`) on the `Perm.rx → Perm.ro` masked
image `maskElfRo 0x29f000 0x2d7000 img` across the 6 unmasked static ranges (`2,438` entries,
omitting the 21 `libcrux_ml_kem`/`libcrux_sha3` entries overlapping `[0x29f000, 0x2d7000)`),
aliases the 5 `Runtime → RustStd` code atoms plus the 30 moved `libsignal_cli_ratchet` /
`libsignal_cli_handshake` / `libsignal_protocol` atoms to their canonical `MutantAtoms` IDs,
proves `bug37_rx_region_covers` and `bug37_thunk_bytes` (for the 3 `SampleNTT` thunks at
`0x2d95ac`..`0x2d95e0`), and projects every non-`Crypto` context needed by
`BugInjection/Mutants/Natural/Bug37/DisproofComputational.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug37Carve

open Arm64
open Arm64.Process (
  ElfImage ProcessInputs STACK_BASE_MIN
  listGetByte listReadU16LE listReadU32LE listReadU64LE
  insertRegionSorted parseProgramHeader parseProgramHeaders
)
open AtomSep (
  SepProp SepPersistent Entails memPool pers_dup sepConj_mono ptsTo
  sepConj_elim_left sepConj_elim_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_sepConj
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom StaticElfConfig
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableAdrpAddAt_some
  relaxableGotPairAt relaxableGotPairAt_some
  relaxableTlsIePairAt relaxableTlsIePairAt_some
  phdrMapsFileSlice phdrMapsFileSlice_ro_strict_sound phdrMapsFileSlice_rx_sound
  phdrMapsFileSlice_rw_sound checkPhdrBssDataAtom checkPhdrBssDataAtom_sound
)
open AtomSep.Process (
  SliceTree AllSlicesMatch checkSliceTree checkSliceTree_sound
  staticRangeDom memPool_split_staticRange staticRangeDom_zero_eq
)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memcpyAtom memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinHdrBytes mutantCliBinPhdrBytes
  mutantCliBinPtTlsInitBytes mutantCliBinEmptyConfig mutantCliBinCarveConfig
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookPlacement PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WirePlacement WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttPlacement CryptoWritableInit)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx ProtocolAllocDropCtx
  ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPlacement2 ProtocolFmtAndErrRoCtx ProtocolPrimaryMergedRoCtx
  protocolAddressFmtAtom deviceIdFmtAtom nonZeroU8FmtAtom coreStringFmtAtom
  invalidSessionErrorFmtAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolRatchetCoreCtx ProtocolFindRecvChainCtx ProtocolFindRecvChainCst8Ctx
  roDataAtomLoaded_to_findRecvChainCst8
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliHrmFmtHelpersCtx CliRatchetDecryptLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionSym storeSessionSym getIdentityKeyPairSym getLocalRegistrationIdSym
  saveIdentitySym isTrustedIdentitySym getIdentitySym getSignedPreKeySym
  getPreKeySym removePreKeySym getKyberPreKeySym markKyberPreKeyUsedSym
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraPlacement PanicHookExtraCtx
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx CliStoresTraitSymPlacement
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.NatTail.RxToRoTrap (
  MemRxToRo rangeMask maskElfRo
  memPool_staticRange_eq_ro memPool_staticRange_eq_rx memPool_staticRange_eq_rw
)
open BugInjection.Proofs.Computational.NatTail.AnyBannerAbort (AnyBannerCoreLoaded)
open BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk (Bug37ConsumeMkCtx)

#guard CryptoVerification.BugInjection.mutant == "natural-37-consume-message-key-unsigned-jump-underflow"

/-! ## 1. ELF64 Header Verification, RX-Region Coverage, and `SampleNTT` Thunk Bytes -/

set_option linter.style.nameCheck false in
elab_static_carve bug37Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug37Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug37Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug37Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Natural/Bug37` `mutantCliElfBytes`. -/
theorem bug37_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241af0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug37Hdr_parse_ok

private theorem listReadU16LE_drop (bs : List (BitVec 8)) (off : Nat) :
    listReadU16LE bs off = listReadU16LE (bs.drop off) 0 := by
  simp [listReadU16LE]

private theorem listReadU32LE_drop (bs : List (BitVec 8)) (off : Nat) :
    listReadU32LE bs off = listReadU32LE (bs.drop off) 0 := by
  simp [listReadU32LE, listReadU16LE, List.drop_drop]

private theorem listReadU64LE_drop (bs : List (BitVec 8)) (off : Nat) :
    listReadU64LE bs off = listReadU64LE (bs.drop off) 0 := by
  simp [listReadU64LE, listReadU32LE, listReadU16LE,
    List.drop_drop, Nat.add_comm, Nat.add_left_comm]

private theorem listReadU16LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 2 ≤ k) :
    listReadU16LE (xs.take k) 0 = listReadU16LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp [listReadU16LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp [listReadU16LE]

private theorem listReadU32LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 4 ≤ k) :
    listReadU32LE (xs.take k) 0 = listReadU32LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [listReadU32LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    simp [listReadU32LE]

private theorem listReadU64LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 8 ≤ k) :
    listReadU64LE (xs.take k) 0 = listReadU64LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [listReadU64LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 8 := ⟨k - 8, by omega⟩
    simp [listReadU64LE]

private theorem listReadU16LE_take_eq {bs : List (BitVec 8)} {n off : Nat}
    (h : off + 2 ≤ n) :
    listReadU16LE (bs.take n) off = listReadU16LE bs off := by
  rw [listReadU16LE_drop, List.drop_take, listReadU16LE_take_zero (bs.drop off) (by omega),
    ← listReadU16LE_drop]

private theorem listReadU32LE_drop_take_eq {bs : List (BitVec 8)} {n d off : Nat}
    (h : d + off + 4 ≤ n) :
    listReadU32LE ((bs.take n).drop d) off = listReadU32LE (bs.drop d) off := by
  rw [listReadU32LE_drop, List.drop_drop, List.drop_take]
  rw [listReadU32LE_take_zero (bs.drop (d + off)) (k := n - (d + off)) (by omega)]
  rw [← List.drop_drop, ← listReadU32LE_drop]

private theorem listReadU64LE_take_eq {bs : List (BitVec 8)} {n off : Nat}
    (h : off + 8 ≤ n) :
    listReadU64LE (bs.take n) off = listReadU64LE bs off := by
  rw [listReadU64LE_drop, List.drop_take, listReadU64LE_take_zero (bs.drop off) (by omega),
    ← listReadU64LE_drop]

private theorem listReadU64LE_drop_take_eq {bs : List (BitVec 8)} {n d off : Nat}
    (h : d + off + 8 ≤ n) :
    listReadU64LE ((bs.take n).drop d) off = listReadU64LE (bs.drop d) off := by
  rw [listReadU64LE_drop, List.drop_drop, List.drop_take]
  rw [listReadU64LE_take_zero (bs.drop (d + off)) (k := n - (d + off)) (by omega)]
  rw [← List.drop_drop, ← listReadU64LE_drop]

private theorem mem_insertRegionSorted_self (r : Arm64.Snapshot.Region)
    (rs : List Arm64.Snapshot.Region) :
    r ∈ insertRegionSorted r rs := by
  induction rs with
  | nil => simp [insertRegionSorted]
  | cons x xs ih =>
    unfold insertRegionSorted
    split
    · simp
    · exact List.mem_cons_of_mem x ih

private theorem mem_insertRegionSorted_of_mem {r x : Arm64.Snapshot.Region}
    {rs : List Arm64.Snapshot.Region} (h : r ∈ rs) :
    r ∈ insertRegionSorted x rs := by
  induction rs with
  | nil => cases h
  | cons a xs ih =>
    unfold insertRegionSorted
    split
    · exact List.mem_cons_of_mem x h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h')

private theorem except_ite_err_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) :
    k = Except.ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact h

private theorem except_do_guard_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {jp : Unit → Except String α} {x : α}
    (h : (if c then Except.error e >>= jp else jp ()) = Except.ok x) :
    jp () = Except.ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact h

private theorem except_bind_ok {α β : Type} {m : Except String α} {k : α → Except String β} {y : β}
    (h : (m >>= k) = Except.ok y) :
    ∃ x, m = Except.ok x ∧ k x = Except.ok y := by
  cases m with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem except_ite_pure_ok {α : Type} {c : Prop} [Decidable c] {v : α}
    {k : Except String α} {x : α}
    (h : (if c then Pure.pure v else k) = Except.ok x) :
    x = v ∨ k = Except.ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; injection h with h'; exact Or.inl h'.symm
  · rw [ite_eq_right hc] at h; exact Or.inr h

private theorem parseProgramHeader_mono {bytes : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat} {ph : List (BitVec 8)}
    {regs regs' : List Arm64.Snapshot.Region} {phdr phdr' : BitVec 64} {mx mx' : Nat}
    (h : parseProgramHeader bytes fileSize ph ePhoff ePhBytes regs phdr mx =
      .ok (regs', phdr', mx')) :
    ∀ r ∈ regs, r ∈ regs' := by
  unfold parseProgramHeader Arm64.Process.parseProgramHeaderFor at h
  rcases except_ite_pure_ok h with h' | h
  · cases h'; exact fun _ hr => hr
  replace h := except_ite_err_ok h
  replace h := except_ite_err_ok h
  rcases except_ite_pure_ok h with h' | h
  · cases h'; exact fun _ hr => hr
  by_cases hgs : (listReadU32LE ph 0 == 0x6474e551) = true
  · rw [ite_eq_left hgs] at h
    replace h := except_ite_err_ok h
    injection h with h'; cases h'; exact fun _ hr => hr
  · rw [ite_eq_right hgs] at h
    rcases except_ite_pure_ok h with h' | h
    · cases h'; exact fun _ hr => hr
    by_cases h1 : (listReadU32LE ph 0 == 1) = true
    · rw [ite_eq_left h1] at h
      rcases except_ite_pure_ok h with h' | h
      · cases h'; exact fun _ hr => hr
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      injection h with h'; cases h'
      exact fun _ hr => mem_insertRegionSorted_of_mem hr
    · rw [ite_eq_right h1] at h; cases h

private theorem parseProgramHeaders_mono {bytes : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat} :
    ∀ {n : Nat} {phTable : List (BitVec 8)}
      {regs regs' : List Arm64.Snapshot.Region} {phdr phdr' : BitVec 64} {mx mx' : Nat},
      parseProgramHeaders bytes fileSize ePhoff ePhBytes n phTable regs phdr mx =
        .ok (regs', phdr', mx') →
      ∀ r ∈ regs, r ∈ regs'
  | 0, _, _, _, _, _, _, _, h => by
    unfold parseProgramHeaders Arm64.Process.parseProgramHeadersFor at h
    injection h with h'; cases h'; exact fun _ hr => hr
  | n + 1, phTable, regs, regs', phdr, phdr', mx, mx', h => by
    unfold parseProgramHeaders Arm64.Process.parseProgramHeadersFor at h
    dsimp only [Bind.bind, Except.bind] at h
    cases h1 : Arm64.Process.parseProgramHeaderFor Arm64.Process.arm64ElfCfg bytes fileSize phTable ePhoff ePhBytes regs phdr mx with
    | error e => rw [h1] at h; cases h
    | ok res =>
      rcases res with ⟨regs1, phdr1, mx1⟩
      rw [h1] at h
      exact fun r hr => parseProgramHeaders_mono h r (parseProgramHeader_mono h1 r hr)

private theorem parse_extract_ph {bs : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse bs = Except.ok img)
    (hphoff : listReadU64LE bs 32 = 64)
    (hphnum : listReadU16LE bs 56 = 9) :
    ∃ (regs : List Arm64.Snapshot.Region) (phdr : BitVec 64) (mx : Nat),
      parseProgramHeaders bs bs.length 64 (9 * 56) 9 (bs.drop 64) [] 0#64 0 =
        .ok (regs, phdr, mx) ∧
      img.segments = regs := by
  unfold ElfImage.parse ElfImage.parseFor at hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  obtain ⟨⟨regs, phdr, mx⟩, hph, hparse⟩ := except_bind_ok hparse
  obtain ⟨syms, _, hparse⟩ := except_bind_ok hparse
  replace hparse := except_do_guard_ok hparse
  injection hparse with himg; subst himg
  rw [hphoff, hphnum] at hph
  exact ⟨regs, phdr, mx, hph, rfl⟩

private theorem rx_region_covers_of_ph {bs : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse bs = Except.ok img)
    (hphoff : listReadU64LE bs 32 = 64)
    (hphnum : listReadU16LE bs 56 = 9)
    (ht2 : listReadU32LE (bs.drop 176) 0 = 1)
    (hf2 : listReadU32LE (bs.drop 176) 4 = 5)
    (ho2 : listReadU64LE (bs.drop 176) 8 = 0x31af0)
    (hv2 : listReadU64LE (bs.drop 176) 16 = 0x241af0)
    (hfs2 : listReadU64LE (bs.drop 176) 32 = 0xf0668)
    (hms2 : listReadU64LE (bs.drop 176) 40 = 0xf0668) :
    ∃ r ∈ img.segments, r.perm = Perm.rx ∧
      r.start.toNat < 0x29f000 ∧ 0x29f000 < 0x2d7000 ∧
      0x2d7000 < r.start.toNat + r.bytes.length := by
  obtain ⟨regs, phdr, mx, hph, hseg_eq⟩ := parse_extract_ph hparse hphoff hphnum
  unfold parseProgramHeaders Arm64.Process.parseProgramHeadersFor at hph
  dsimp only [Bind.bind, Except.bind] at hph
  cases h0 : Arm64.Process.parseProgramHeaderFor Arm64.Process.arm64ElfCfg bs bs.length (bs.drop 64) 64 (9 * 56) [] 0#64 0 with
  | error e => rw [h0] at hph; cases hph
  | ok r0 =>
    rcases r0 with ⟨regs0, phdr0, mx0⟩; rw [h0] at hph
    unfold Arm64.Process.parseProgramHeadersFor at hph; dsimp only [Bind.bind, Except.bind] at hph
    cases h1 : Arm64.Process.parseProgramHeaderFor Arm64.Process.arm64ElfCfg bs bs.length ((bs.drop 64).drop 56) 64 (9 * 56)
        regs0 phdr0 mx0 with
    | error e => rw [h1] at hph; cases hph
    | ok r1 =>
      rcases r1 with ⟨regs1, phdr1, mx1⟩; rw [h1] at hph
      unfold Arm64.Process.parseProgramHeadersFor at hph; dsimp only [Bind.bind, Except.bind] at hph
      rw [List.drop_drop, List.drop_drop] at hph
      have hd2 : ((64 : Nat) + 56 + 56) = 176 := rfl
      rw [hd2] at hph
      cases h2 : Arm64.Process.parseProgramHeaderFor Arm64.Process.arm64ElfCfg bs bs.length (bs.drop 176) 64 (9 * 56)
          regs1 phdr1 mx1 with
      | error e => rw [h2] at hph; cases hph
      | ok r2 =>
        rcases r2 with ⟨regs2, phdr2, mx2⟩; rw [h2] at hph
        unfold Arm64.Process.parseProgramHeaderFor Arm64.Process.arm64ElfCfg at h2
        dsimp only [Pure.pure, Except.pure] at h2
        rw [ht2, hf2, ho2, hv2, hfs2, hms2] at h2
        have hlen_ok : ¬ (0x31af0 + 0xf0668 > bs.length) := by
          intro hgt
          have hcond : (0x31af0 + 0xf0668 > bs.length) := hgt
          simp only [show ((1 : Nat) == 0) = false from rfl,
            show ((1 : Nat) == 2) = false from rfl,
            show ((1 : Nat) == 3) = false from rfl,
            show ((1 : Nat) == 6) = false from rfl,
            show ((1 : Nat) == 0x6474e551) = false from rfl,
            show ((1 : Nat) == 4 || (1 : Nat) == 7 || (1 : Nat) == 0x6474e550 ||
              (1 : Nat) == 0x6474e552 || (1 : Nat) == 0x6474e553 || (true && (1 : Nat) == 0x70000002)) =
              false from rfl,
            show ((1 : Nat) == 1) = true from rfl,
            show ((0xf0668 : Nat) == 0) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, hcond] at h2
          cases h2
        simp only [show ((1 : Nat) == 0) = false from rfl,
          show ((1 : Nat) == 2) = false from rfl,
          show ((1 : Nat) == 3) = false from rfl,
          show ((1 : Nat) == 6) = false from rfl,
          show ((1 : Nat) == 0x6474e551) = false from rfl,
          show ((1 : Nat) == 4 || (1 : Nat) == 7 || (1 : Nat) == 0x6474e550 ||
            (1 : Nat) == 0x6474e552 || (1 : Nat) == 0x6474e553 || (true && (1 : Nat) == 0x70000002)) =
            false from rfl,
          show ((1 : Nat) == 1) = true from rfl,
          show ((0xf0668 : Nat) == 0) = false from rfl,
          hlen_ok,
          show ¬ ((0xf0668 : Nat) > 0xf0668) from by decide,
          show ¬ ((0x241af0 : Nat) < Arm64.Obj.pageSize) from by decide,
          show ((0x241af0 % Arm64.Obj.pageSize != 0x31af0 % Arm64.Obj.pageSize)) = false from by decide,
          show ((((5 : Nat) &&& 2) != 0) && (((5 : Nat) &&& 1) != 0)) = false from rfl,
          show (!((((5 : Nat) &&& 4) != 0) || (((5 : Nat) &&& 2) != 0) || (((5 : Nat) &&& 1) != 0))) =
            false from rfl,
          show Arm64.Process.pageAlignDown 0x241af0 = 0x241000 from by decide,
          show Arm64.Process.pageAlignUp (0x241af0 + 0xf0668) = 0x333000 from by decide,
          show ¬ ((0x333000 : Nat) > (BitVec.ofNat 64 (2 ^ 48)).toNat) from by decide,
          show (0x241af0 : Nat) - 0x241000 = 0xaf0 from rfl,
          show (0x333000 : Nat) - 0x241000 = 0xf2000 from rfl,
          show (0x31af0 : Nat) - 0xaf0 = 0x31000 from rfl,
          show ((0xf0668 : Nat) == 0xf0668) = true from rfl,
          show (0xf0668 : Nat) > 0 from by decide,
          Bool.false_eq_true, ↓reduceIte] at h2
        injection h2 with h2'
        have hregs2 : regs2 = insertRegionSorted
            { start := 0x241000#64
              perm := Perm.rx
              bytes :=
                let avail := Nat.min 0xf2000 (bs.length - 0x31000)
                let fileBytes := (bs.drop 0x31000).take avail
                let padLen := 0xf2000 - avail
                if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
              nonAnonLen := 0xf2000 } regs1 :=
          congrArg Prod.fst h2'.symm
        let rRx : Arm64.Snapshot.Region :=
          { start := 0x241000#64
            perm := Perm.rx
            bytes :=
              let avail := Nat.min 0xf2000 (bs.length - 0x31000)
              let fileBytes := (bs.drop 0x31000).take avail
              let padLen := 0xf2000 - avail
              if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
            nonAnonLen := 0xf2000 }
        have hr_in2 : rRx ∈ regs2 := hregs2 ▸ mem_insertRegionSorted_self rRx regs1
        have hr_in : rRx ∈ img.segments := hseg_eq ▸ parseProgramHeaders_mono hph rRx hr_in2
        have hr_len : rRx.bytes.length = 0xf2000 := by
          dsimp only [rRx]
          set avail := Nat.min 0xf2000 (bs.length - 0x31000)
          have hav_le : avail ≤ bs.length - 0x31000 := Nat.min_le_right _ _
          have hav_le2 : avail ≤ 0xf2000 := Nat.min_le_left _ _
          have hfb : ((bs.drop 0x31000).take avail).length = avail := by
            rw [List.length_take, List.length_drop]; omega
          split
          · rename_i hp; simp only [beq_iff_eq] at hp; omega
          · rw [List.length_append, hfb, List.length_replicate]; omega
        refine ⟨rRx, hr_in, rfl, ?_, by decide, ?_⟩
        · dsimp only [rRx]; decide
        · rw [hr_len]; dsimp only [rRx]; decide

/-- `PHDR[2]` (`PT_LOAD`, `PF_R | PF_X`, `[0x241000, 0x333000)`) strictly covers the masked
`[0x29f000, 0x2d7000)` `.text` window inside `img.segments`. -/
theorem bug37_rx_region_covers {img : ElfImage}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img) :
    ∃ r ∈ img.segments, r.perm = Perm.rx ∧
      r.start.toNat < 0x29f000 ∧ 0x29f000 < 0x2d7000 ∧
      0x2d7000 < r.start.toNat + r.bytes.length := by
  have hhdr : mutantCliBinHdrBytes = mutantCliElfBytes.take 568 := bug37Hdr_hdr_eq
  exact rx_region_covers_of_ph hparse
    (by rw [← listReadU64LE_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU16LE_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU32LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU32LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU64LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU64LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU64LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU64LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)

/-- Exact 52-byte machine code slice of the 3 `SampleNTT` thunks at `0x2d95ac`..`0x2d95e0`
(`mlkem_decaps`, `kyber_decaps`, `kyber_encaps`) in `Natural/Bug37` `mutantCliElfBytes`. -/
@[expose] def bug37ThunkBytes : List (BitVec 8) :=
  [ 0xe3#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0xde#8, 0x16#8, 0xff#8, 0x17#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0x63#8, 0x6c#8, 0xff#8, 0x17#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0x2b#8, 0xa6#8, 0xff#8, 0x17#8 ]

private theorem bug37_thunk_slice_ok :
    checkSliceTree mutantCliElfBytes (SliceTree.leaf 0xc95ac 52 bug37ThunkBytes) = true := by
  exact_refl_true

/-- Every byte in `[0x2d95ac, 0x2d95e0)` is mapped `Perm.rx` with exact bytes `bug37ThunkBytes`. -/
theorem bug37_thunk_bytes {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0) :
    ∀ (i : Nat) (hi : i < 52),
      s0.mem.perm (0x2d95ac#64 + BitVec.ofNat 64 i) = some Perm.rx ∧
      s0.mem.read8 (0x2d95ac#64 + BitVec.ofNat 64 i) = bug37ThunkBytes[i]'(by
        have : bug37ThunkBytes.length = 52 := rfl; omega) := by
  have hmatch : bug37ThunkBytes = (mutantCliElfBytes.drop 0xc95ac).take 52 :=
    (checkSliceTree_sound bug37_thunk_slice_ok).2
  have hphdr : phdrMapsFileSlice mutantCliBinHdrBytes 9 0xc95ac 0x2d95ac#64 52 5 2 = true := by
    decide
  obtain ⟨_, _, _, hpt⟩ := phdrMapsFileSlice_rx_sound hparse hload bug37Hdr_hdr_eq hmatch hphdr
  intro i hi
  obtain ⟨hp, _, hb⟩ := hpt i hi
  exact ⟨hp, hb⟩

/-! ## 2. Six Unmasked Segment-Range `memPool` Equalities Across `MemRxToRo` -/

private theorem rangeMask_false_outside {lo hi : Nat} {a : BitVec 64}
    (h : a.toNat < lo ∨ hi ≤ a.toNat) :
    rangeMask lo hi a = false := by
  unfold rangeMask; simp only [decide_eq_false_iff_not]; omega

private theorem rangeMask_false_seg {vaddr : BitVec 64} {len i : Nat}
    (hdisj : vaddr.toNat + len ≤ 0x29f000 ∨ 0x2d7000 ≤ vaddr.toNat)
    (hwrap : vaddr.toNat + len < 2 ^ 64) (hi : i < len) :
    rangeMask 0x29f000 0x2d7000 (vaddr + BitVec.ofNat 64 i) = false :=
  rangeMask_false_outside (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : vaddr.toNat + i < 2 ^ 64)]; omega)

private theorem memPool_eq_R0 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x200000 0x231ae8) =
      memPool s0.mem (staticRangeDom 0x200000 0x231ae8) := by
  let bs := (mutantCliElfBytes.drop 0x0).take 0x31ae8
  have hchk : phdrMapsFileSlice mutantCliBinHdrBytes 9 0x0 0x200000#64 0x31ae8 4 3 = true := by
    decide
  obtain ⟨_, hlen, _, hpt⟩ := phdrMapsFileSlice_ro_strict_sound hparse hload bug37Hdr_hdr_eq
    (slice := bs) rfl hchk
  have heq := memPool_staticRange_eq_ro hm 0x200000#64 bs (by rw [hlen]; decide)
    (fun _ hi => rangeMask_false_seg (Or.inl (by decide)) (by decide) (hlen ▸ hi))
    (fun i hi => hpt i (hlen ▸ hi))
  rw [hlen] at heq; exact heq

private theorem memPool_eq_rx_seg {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (foff len : Nat) (va : BitVec 64)
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem)
    (hchk : phdrMapsFileSlice mutantCliBinHdrBytes 9 foff va len 5 2 = true := by decide)
    (hdisj : va.toNat + len ≤ 0x29f000 ∨ 0x2d7000 ≤ va.toNat := by decide)
    (hwrap : va.toNat + len < 2 ^ 64 := by decide) :
    memPool s0_ro.mem (staticRangeDom va.toNat (va.toNat + len)) =
      memPool s0.mem (staticRangeDom va.toNat (va.toNat + len)) := by
  obtain ⟨_, hlen, _, hpt⟩ := phdrMapsFileSlice_rx_sound hparse hload bug37Hdr_hdr_eq
    (slice := (mutantCliElfBytes.drop foff).take len) rfl hchk
  simpa [hlen] using memPool_staticRange_eq_rx hm va _ (by omega)
    (fun _ hi => rangeMask_false_seg hdisj hwrap (hlen ▸ hi))
    (fun i hi => hpt i (hlen ▸ hi))

private theorem memPool_eq_rw_seg {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (foff len : Nat) (va : BitVec 64)
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem)
    (hchk : phdrMapsFileSlice mutantCliBinHdrBytes 9 foff va len 6 1 = true := by decide)
    (hdisj : va.toNat + len ≤ 0x29f000 ∨ 0x2d7000 ≤ va.toNat := by decide)
    (hwrap : va.toNat + len < 2 ^ 64 := by decide) :
    memPool s0_ro.mem (staticRangeDom va.toNat (va.toNat + len)) =
      memPool s0.mem (staticRangeDom va.toNat (va.toNat + len)) := by
  obtain ⟨_, hlen, _, hpt⟩ := phdrMapsFileSlice_rw_sound hparse hload bug37Hdr_hdr_eq
    (slice := (mutantCliElfBytes.drop foff).take len) rfl hchk
  simpa [hlen] using memPool_staticRange_eq_rw hm va _ (by omega)
    (fun _ hi => rangeMask_false_seg hdisj hwrap (hlen ▸ hi))
    (fun i hi => hpt i (hlen ▸ hi))

private theorem memPool_eq_R1 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hp : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hl : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x241af0 0x29f000) =
      memPool s0.mem (staticRangeDom 0x241af0 0x29f000) :=
  memPool_eq_rx_seg 0x31af0 0x5d510 0x241af0#64 hp hl hm

private theorem memPool_eq_R2 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hp : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hl : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x2d7000 0x332158) =
      memPool s0.mem (staticRangeDom 0x2d7000 0x332158) :=
  memPool_eq_rx_seg 0xc7000 0x5b158 0x2d7000#64 hp hl hm

private theorem memPool_eq_R3 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hp : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hl : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x342158 0x343a30) =
      memPool s0.mem (staticRangeDom 0x342158 0x343a30) :=
  memPool_eq_rw_seg 0x122158 0x18d8 0x342158#64 hp hl hm

private theorem memPool_eq_R4 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hp : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hl : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x353a30 0x354510) =
      memPool s0.mem (staticRangeDom 0x353a30 0x354510) :=
  memPool_eq_rw_seg 0x123a30 0xae0 0x353a30#64 hp hl hm

private def bug37BssRangeAtom : ObjDataAtom :=
  { id := ⟨"__bug37_bss_range", 0⟩
    debugName := ".bss.range"
    kind := .bss
    align := 1
    size := 0x17b1
    bytes := []
    relocs := [] }

private def bug37BssRangePl : LinkPlacement where
  atomAddr _ := 0x354510#64
  symAddr _ := 0#64
  undefWeak _ := false
  gotSlot _ := 0#64
  veneerAt _ _ := none

private theorem memPool_eq_R5 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x354510 0x355cc1) =
      memPool s0.mem (staticRangeDom 0x354510 0x355cc1) := by
  have hchk : checkPhdrBssDataAtom mutantCliBinHdrBytes bug37BssRangeAtom bug37BssRangePl = true := by
    decide
  obtain ⟨_, _, _, hpt⟩ :=
    checkPhdrBssDataAtom_sound hparse hload bug37Hdr_hdr_eq hchk
  have heq := memPool_staticRange_eq_rw hm 0x354510#64 (List.replicate 0x17b1 0#8)
    (by simp)
    (fun i hi => rangeMask_false_outside (Or.inr (by
      rw [List.length_replicate] at hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega)))
    (fun i hi => by
      have hi' : i < 0x17b1 := by simpa using hi
      obtain ⟨hp, hlf, hr⟩ := hpt i hi'
      dsimp only [bug37BssRangePl, bug37BssRangeAtom] at hp hlf hr
      exact ⟨hp, hlf, by rw [hr, List.getElem_replicate]⟩)
  simpa [List.length_replicate] using heq

/-! ## 3. Six-Bucket RO-Masked Static Carve Elaborator (`bug37RoLoadedCtx`, `bug37RoWritableInit`) -/

private meta def bug37BucketBounds : Array (Nat × Nat) :=
  #[ (0x200000, 0x231ae8),
     (0x241af0, 0x29f000),
     (0x2d7000, 0x332158),
     (0x342158, 0x343a30),
     (0x353a30, 0x354510),
     (0x354510, 0x355cc1) ]

private meta def decodeNatM (e : Lean.Expr) : Lean.MetaM Nat := do
  if let some n := e.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat e then return n
  let ew ← Lean.Meta.whnf e
  if let some n := ew.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat ew then return n
  throwError "bug37_ro_carve: expected concrete Nat, got {e}"

private meta def decodeBv64M (e : Lean.Expr) : Lean.MetaM Nat :=
  decodeNatM (Lean.mkApp2 (Lean.mkConst ``BitVec.toNat) (Lean.mkNatLit 64) e)

private meta partial def decodeNameM (e : Lean.Expr) : Lean.MetaM Lean.Name := do
  let ew ← Lean.Meta.whnf e
  if ew.isConstOf ``Lean.Name.anonymous then
    return .anonymous
  else if ew.isAppOfArity ``Lean.Name.str 2 then
    let p ← decodeNameM ew.appFn!.appArg!
    let sw ← Lean.Meta.whnf ew.appArg!
    match sw with
    | .lit (.strVal s) => return .str p s
    | _ => throwError "bug37_ro_carve: bad Name.str {sw}"
  else if ew.isAppOfArity ``Lean.Name.num 2 then
    let p ← decodeNameM ew.appFn!.appArg!
    let n ← decodeNatM ew.appArg!
    return .num p n
  else
    throwError "bug37_ro_carve: bad Name {ew}"

private meta structure Bug37EntrySpec where
  vaddr : Nat
  size : Nat
  prop : Lean.Expr
  inst? : Option Lean.Expr
  deriving Inhabited

private meta def decodeBug37Buckets : Lean.MetaM (Array (Array Bug37EntrySpec)) := do
  let plE := Lean.mkConst ``CryptoVerification.BugInjection.mutantCliBinPl
  let arrW ← Lean.Meta.whnf (Lean.mkConst ``CryptoVerification.BugInjection.mutantCliBinStaticEntries)
  let mut cur :=
    if arrW.isAppOfArity ``Array.mk 2 then arrW.appArg!
    else arrW
  let mut buckets : Array (Array Bug37EntrySpec) := Array.replicate 6 #[]
  while true do
    let cw ← Lean.Meta.whnf cur
    if cw.isAppOfArity ``List.nil 1 then
      break
    else if !cw.isAppOfArity ``List.cons 3 then
      throwError "bug37_ro_carve: expected List.cons, got {cw}"
    let elem ← Lean.Meta.whnf cw.appFn!.appArg!
    cur := cw.appArg!
    let args := elem.getAppArgs
    if args.size < 3 then
      throwError "bug37_ro_carve: unexpected StaticAtomEntry {elem}"
    let vaddr ← decodeBv64M args[0]!
    let vaddrE := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit vaddr)
    let size ← decodeNatM args[1]!
    let kindE ← Lean.Meta.whnf args[2]!
    if vaddr < 0x2d7000 && vaddr + size > 0x29f000 then
      continue
    let kFn := kindE.getAppFn.constName!
    let kArgs := kindE.getAppArgs
    let kShort := kFn.getString!
    let (prop, inst?) ←
      if kShort == "rawRoSlice" || kShort == "rawRelroSlice" then
        let sn ← decodeNameM kArgs[1]!
        let sliceE := Lean.mkConst sn
        pure (Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) vaddrE
                (Lean.mkConst ``AtomSep.Dfrac.discarded) sliceE,
              some (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepPersistent_ptsTo_discarded)
                vaddrE sliceE))
      else if kShort == "codeSlice" || kShort == "codePhdrAndRealizes" then
        let an ← decodeNameM kArgs[1]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE plE,
              some (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.instSepPersistentCodeAtomLoaded)
                atomE plE))
      else if kShort == "roDataSlice" || kShort == "relroDataAtom" then
        let an ← decodeNameM kArgs[1]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE plE,
              some (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.instSepPersistentRODataAtomLoaded)
                atomE plE))
      else if kShort == "gotSlot" then
        let tgtE := kArgs[2]!
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) plE tgtE,
              some (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.instSepPersistentGotSlotFrozen)
                plE tgtE))
      else if kShort == "rwDataAtom" then
        let an ← decodeNameM kArgs[1]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE plE, none)
      else if kShort == "bssDataAtom" then
        let an ← decodeNameM kArgs[0]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE plE, none)
      else if kShort == "bssInFileSlice" then
        let an ← decodeNameM kArgs[1]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE plE, none)
      else
        throwError "bug37_ro_carve: unsupported StaticAtomKind {kFn}"
    let mut placed := false
    for bi in [0:6] do
      let (blo, bhi) := bug37BucketBounds[bi]!
      if blo ≤ vaddr && vaddr + size ≤ bhi then
        buckets := buckets.set! bi (buckets[bi]!.push { vaddr, size, prop, inst? })
        placed := true
        break
    if !placed then
      throwError "bug37_ro_carve: entry at 0x{Nat.toDigits 16 vaddr |> String.ofList} outside R0..R5"
  return buckets

private meta partial def buildBucketProp (entries : Array Bug37EntrySpec) (l r : Nat) :
    Lean.Expr × Option Lean.Expr :=
  if r - l ≤ 1 then
    let e := entries[l]!
    (e.prop, e.inst?)
  else
    let mid := l + (r - l) / 2
    let (p1, i1?) := buildBucketProp entries l mid
    let (p2, i2?) := buildBucketProp entries mid r
    let prop := Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) p1 p2
    let inst? := match i1?, i2? with
      | some i1, some i2 =>
        some (Lean.mkApp4 (Lean.mkConst ``AtomSep.sepPersistent_sepConj) p1 p2 i1 i2)
      | _, _ => none
    (prop, inst?)

local elab "__bug37_ro_prop% " which:num : term => do
  let buckets ← decodeBug37Buckets
  let (p0, i0?) := buildBucketProp buckets[0]! 0 buckets[0]!.size
  let (p1, i1?) := buildBucketProp buckets[1]! 0 buckets[1]!.size
  let (p2, i2?) := buildBucketProp buckets[2]! 0 buckets[2]!.size
  let (p3, i3?) := buildBucketProp buckets[3]! 0 buckets[3]!.size
  let (w4, _) := buildBucketProp buckets[4]! 0 buckets[4]!.size
  let (w5, _) := buildBucketProp buckets[5]! 0 buckets[5]!.size
  let mkSep a b := Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a b
  let mkPers a b ia ib := Lean.mkApp4 (Lean.mkConst ``AtomSep.sepPersistent_sepConj) a b ia ib
  let p01 := mkSep p0 p1
  let p23 := mkSep p2 p3
  match which.getNat with
  | 0 => return mkSep p01 p23
  | 1 =>
    let (some i0, some i1, some i2, some i3) := (i0?, i1?, i2?, i3?)
      | throwError "__bug37_ro_prop%: non-persistent entry in R0..R3"
    return mkPers p01 p23 (mkPers p0 p1 i0 i1) (mkPers p2 p3 i2 i3)
  | 2 => return mkSep w4 w5
  | 10 => return p0
  | 11 => return p1
  | 12 => return p2
  | 13 => return p3
  | 14 => return w4
  | 15 => return w5
  | _ => throwError "__bug37_ro_prop%: unknown selector"

private def bug37P0 : SepProp := __bug37_ro_prop% 10
private def bug37P1 : SepProp := __bug37_ro_prop% 11
private def bug37P2 : SepProp := __bug37_ro_prop% 12
private def bug37P3 : SepProp := __bug37_ro_prop% 13
private def bug37W4 : SepProp := __bug37_ro_prop% 14
private def bug37W5 : SepProp := __bug37_ro_prop% 15

/-- Balanced persistent `LoadedCtx` tree across the 4 unmasked persistent ranges (`R0..R3`). -/
@[expose] def bug37RoLoadedCtx : SepProp := __bug37_ro_prop% 0

instance instSepPersistentBug37RoLoadedCtx : SepPersistent bug37RoLoadedCtx :=
  __bug37_ro_prop% 1

/-- Balanced writable `WritableInit` tree across the 2 writable ranges (`R4..R5`). -/
@[expose] def bug37RoWritableInit : SepProp := __bug37_ro_prop% 2

private meta partial def collectCarveLeafMap (e : Lean.Expr)
    (acc : Std.HashMap Nat (Nat × Nat × Lean.Expr)) :
    Lean.MetaM (Std.HashMap Nat (Nat × Nat × Lean.Expr)) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let short := fn.constName!.getString!
  if short == "carve_root_both" || short == "carve_root_pers" || short == "carve_root_rw" then
    collectCarveLeafMap args.back! acc
  else if short.startsWith "carve_merge_" then
    let acc1 ← collectCarveLeafMap args[args.size - 2]! acc
    collectCarveLeafMap args[args.size - 1]! acc1
  else if short == "carve_leaf_bssDataAtom" then
    let va ← decodeBv64M args[9]!
    return acc.insert va (6, 7, e)
  else if short == "carve_leaf_gotSlot_ro" || short == "carve_leaf_gotSlot_rw" then
    let va ← decodeBv64M args[10]!
    return acc.insert va (7, 8, e)
  else if short.startsWith "carve_leaf_" then
    let va ← decodeBv64M args[11]!
    return acc.insert va (7, 8, e)
  else
    throwError "collectCarveLeafMap: unexpected node {fn.constName!}"

private meta partial def buildBucketProof (s0MemE : Lean.Expr)
    (leafMap : Std.HashMap Nat (Nat × Nat × Lean.Expr))
    (entries : Array Bug37EntrySpec) (l r lo hi : Nat) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  if r - l ≤ 1 then
    let e := entries[l]!
    let some (loIdx, hiIdx, leafE) := leafMap[e.vaddr]?
      | throwError "buildBucketProof: missing leaf for 0x{Nat.toDigits 16 e.vaddr |> String.ofList}"
    let fn := leafE.getAppFn
    let args := leafE.getAppArgs
    let args' := (args.set! loIdx (Lean.mkNatLit lo)).set! hiIdx (Lean.mkNatLit hi)
    return (e.prop, Lean.mkAppN fn args')
  else
    let mid := l + (r - l) / 2
    let cut := entries[mid]!.vaddr
    let (pL, prfL) ← buildBucketProof s0MemE leafMap entries l mid lo cut
    let (pR, prfR) ← buildBucketProof s0MemE leafMap entries mid r cut hi
    let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
      (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
    let prf := Lean.mkAppN (Lean.mkConst ``AtomSep.Process.carve_merge_adj) #[
      s0MemE, Lean.mkNatLit lo, Lean.mkNatLit cut, Lean.mkNatLit hi,
      pL, pR, eqTrue, eqTrue, prfL, prfR
    ]
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) pL pR, prf)

local elab "__bug37_ro_bucket_proof% "
    biNum:num stemId:ident imgId:ident inpId:ident s0Id:ident hpId:ident hlId:ident : term => do
  let bi := biNum.getNat
  let s0MemTerm ← `(($s0Id : Arm64.State).mem)
  let fullPrf ← Lean.Elab.Term.elabTerm
    (← `(__static_carve_proof% $stemId CryptoVerification.BugInjection.mutantCliBinCarveConfig
      CryptoVerification.BugInjection.mutantCliElfBytes bug37Hdr_hdr_eq
      $imgId $inpId $s0Id $s0MemTerm $hpId $hlId)) none
  let leafMap ← collectCarveLeafMap fullPrf {}
  let buckets ← decodeBug37Buckets
  let s0MemE ← Lean.Elab.Term.elabTerm s0MemTerm none
  let (blo, bhi) := bug37BucketBounds[bi]!
  let b := buckets[bi]!
  let (_, prf) ← buildBucketProof s0MemE leafMap b 0 b.size blo bhi
  return prf

private theorem bug37_carve_R0 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x200000 0x231ae8) ⊢ |==> bug37P0 :=
  __bug37_ro_bucket_proof% 0 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R1 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x241af0 0x29f000) ⊢ |==> bug37P1 :=
  __bug37_ro_bucket_proof% 1 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R2 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x2d7000 0x332158) ⊢ |==> bug37P2 :=
  __bug37_ro_bucket_proof% 2 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R3 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x342158 0x343a30) ⊢ |==> bug37P3 :=
  __bug37_ro_bucket_proof% 3 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R4 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x353a30 0x354510) ⊢ |==> bug37W4 :=
  __bug37_ro_bucket_proof% 4 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R5 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x354510 0x355cc1) ⊢ |==> bug37W5 :=
  __bug37_ro_bucket_proof% 5 bug37Hdr img inputs s0 hparse hload

private theorem memPool_range_drop_left (m : Memory) {lo mid hi : Nat}
    (h1 : decide (lo ≤ mid) = true := by decide)
    (h2 : decide (mid ≤ hi) = true := by decide) :
    memPool m (staticRangeDom lo hi) ⊢ memPool m (staticRangeDom mid hi) := by
  rw [memPool_split_staticRange m h1 h2]
  exact sepConj_elim_right _ _

private theorem memPool_range_drop_right (m : Memory) {lo mid hi : Nat}
    (h1 : decide (lo ≤ mid) = true := by decide)
    (h2 : decide (mid ≤ hi) = true := by decide) :
    memPool m (staticRangeDom lo hi) ⊢ memPool m (staticRangeDom lo mid) := by
  rw [memPool_split_staticRange m h1 h2]
  exact sepConj_elim_left _ _

private theorem memPool_split6 (m : Memory) :
    memPool m (staticRangeDom 0 STACK_BASE_MIN) ⊢
      ((memPool m (staticRangeDom 0x200000 0x231ae8) ∗
        memPool m (staticRangeDom 0x241af0 0x29f000)) ∗
       (memPool m (staticRangeDom 0x2d7000 0x332158) ∗
        memPool m (staticRangeDom 0x342158 0x343a30))) ∗
      (memPool m (staticRangeDom 0x353a30 0x354510) ∗
       memPool m (staticRangeDom 0x354510 0x355cc1)) := by
  have hcut1 : memPool m (staticRangeDom 0 STACK_BASE_MIN) ⊢
      memPool m (staticRangeDom 0x200000 0x353a30) ∗
      memPool m (staticRangeDom 0x353a30 0x355cc1) := by
    refine Entails.trans (memPool_range_drop_left m (mid := 0x200000)) ?_
    refine Entails.trans (memPool_range_drop_right m (mid := 0x355cc1)) ?_
    rw [memPool_split_staticRange m (cut := 0x353a30) (by decide) (by decide)]
    exact Entails.rfl
  have hleft : memPool m (staticRangeDom 0x200000 0x353a30) ⊢
      (memPool m (staticRangeDom 0x200000 0x231ae8) ∗
       memPool m (staticRangeDom 0x241af0 0x29f000)) ∗
      (memPool m (staticRangeDom 0x2d7000 0x332158) ∗
       memPool m (staticRangeDom 0x342158 0x343a30)) := by
    rw [memPool_split_staticRange m (cut := 0x2d7000) (by decide) (by decide)]
    refine sepConj_mono ?_ ?_
    · rw [memPool_split_staticRange m (cut := 0x231ae8) (by decide) (by decide)]
      exact sepConj_mono Entails.rfl
        (Entails.trans (memPool_range_drop_left m (lo := 0x231ae8) (mid := 0x241af0) (hi := 0x2d7000))
          (memPool_range_drop_right m (lo := 0x241af0) (mid := 0x29f000) (hi := 0x2d7000)))
    · refine Entails.trans (memPool_range_drop_right m (lo := 0x2d7000) (mid := 0x343a30) (hi := 0x353a30)) ?_
      rw [memPool_split_staticRange m (cut := 0x332158) (by decide) (by decide)]
      exact sepConj_mono Entails.rfl
        (memPool_range_drop_left m (lo := 0x332158) (mid := 0x342158) (hi := 0x343a30))
  have hright : memPool m (staticRangeDom 0x353a30 0x355cc1) ⊢
      memPool m (staticRangeDom 0x353a30 0x354510) ∗
      memPool m (staticRangeDom 0x354510 0x355cc1) := by
    rw [memPool_split_staticRange m (cut := 0x354510) (by decide) (by decide)]
    exact Entails.rfl
  exact Entails.trans hcut1 (sepConj_mono hleft hright)

private theorem bupd_pair {A B P Q : SepProp}
    (h1 : A ⊢ |==> P) (h2 : B ⊢ |==> Q) : (A ∗ B) ⊢ |==> (P ∗ Q) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj P Q)

/-- RO-masked static carving theorem on `s0_ro` (loaded from `maskElfRo 0x29f000 0x2d7000 img`)
for `Natural/Bug37` `mutantCliElfBytes`. -/
theorem bug37_carve_static_ro {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug37RoLoadedCtx ∗ bug37RoWritableInit) := by
  rw [staticRangeDom_zero_eq STACK_BASE_MIN]
  have h0 := bug37_carve_R0 hparse hload
  have h1 := bug37_carve_R1 hparse hload
  have h2 := bug37_carve_R2 hparse hload
  have h3 := bug37_carve_R3 hparse hload
  have h4 := bug37_carve_R4 hparse hload
  have h5 := bug37_carve_R5 hparse hload
  rw [← memPool_eq_R0 hparse hload hm] at h0
  rw [← memPool_eq_R1 hparse hload hm] at h1
  rw [← memPool_eq_R2 hparse hload hm] at h2
  rw [← memPool_eq_R3 hparse hload hm] at h3
  rw [← memPool_eq_R4 hparse hload hm] at h4
  rw [← memPool_eq_R5 hparse hload hm] at h5
  exact Entails.trans (memPool_split6 s0_ro.mem)
    (bupd_pair (bupd_pair (bupd_pair h0 h1) (bupd_pair h2 h3)) (bupd_pair h4 h5))

/-! ## 4. Placement Aliasing (`bug37Pl`) and Rebinding -/

open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus rebindPlWith dup_entails cliParseLoaded_of_primary cliAllLoaded_of_parts
)
open BugInjection.Proofs.Computational.Common.CarveKit (aliasByUnits roData_xfer)
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  storesTraitVtablesLoaded_of_ctx
)

@[expose] def bug37AliasCanonId (id : AtomId) : Option AtomId :=
  aliasByUnits
    [ ("libsignal_cli_ratchet",
        (alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
          [ rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
            rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom,
            rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom,
            rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom,
            lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom ]) ++
        [ (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id,
           CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id) ]),
      ("libsignal_cli_handshake",
        alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
          [ rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
            rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
            rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom ]),
      ("libsignal_protocol",
        (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
          [ rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom,
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom,
            rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom,
            cst16_off1a0Atom, cst16_off1b0Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_178Atom,
            lanon_c518ed943afc4d1f65a73b0e5cb56628_179Atom,
            str1_1_off4dAtom ]) ++
        [ (LibsignalBinary.Generated.Protocol.cst16_off150Atom.id,
           LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off40Atom.id),
          (LibsignalBinary.Generated.Protocol.cst16_off170Atom.id,
           LibsignalBinary.Generated.Protocol.cst16_off1c0Atom.id),
          (LibsignalBinary.Generated.Protocol.cst16_off180Atom.id,
           LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off50Atom.id),
          (LibsignalBinary.Generated.Protocol.cst8_off38Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom.id),
          (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_296Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id),
          (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id,
           CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_298Atom.id) ]) ]
    id

@[expose] def bug37Pl : LinkPlacement :=
  rebindPlWith bug37AliasCanonId mutantCliBinPl

private def bug37RoReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug37AliasCanonId bug37Pl bug37RoLoadedCtx

private theorem bug37RoLoadedCtx_eq : bug37RoLoadedCtx = bug37RoReboundLoadedCtx :=
  rebind_sep_eq% bug37AliasCanonId bug37Pl bug37RoLoadedCtx

private instance instSepPersistentBug37RoReboundLoadedCtx :
    SepPersistent bug37RoReboundLoadedCtx :=
  bug37RoLoadedCtx_eq ▸ instSepPersistentBug37RoLoadedCtx

private def bug37RoReboundWritableInit : SepProp :=
  rebind_sep_prop% bug37AliasCanonId bug37Pl bug37RoWritableInit

private theorem bug37RoWritableInit_eq : bug37RoWritableInit = bug37RoReboundWritableInit :=
  rebind_sep_eq% bug37AliasCanonId bug37Pl bug37RoWritableInit

/-! ## 5. Concrete Placement Bundles & Loaded Context Projections -/

private theorem bug37_pl_mallocng : VerifiedLibraries.Mallocng.MallocngPlacement bug37Pl := by
  constructor <;> decide

private theorem bug37_pl_cliAll : LibsignalBinary.Proofs.LinkBase.CliAllPlacement bug37Pl := {}

theorem bug37StartupPlacement : MutantCliStartupPlacement bug37Pl 0x241af0#64 :=
  { mallocng := bug37_pl_mallocng, cliAll := bug37_pl_cliAll }

theorem bug37TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

theorem bug37StoresSyms : CliStoresTraitSymPlacement bug37Pl := {}
theorem bug37PanicHookPlacement : PanicHookPlacement bug37Pl := {}
theorem bug37PanicHookExtraPlacement : PanicHookExtraPlacement bug37Pl := {}
theorem bug37WirePlacement : WirePlacement bug37Pl := {}
theorem bug37ProtocolCorePlacement : ProtocolPlacementCore bug37Pl := {}
theorem bug37ProtocolPlacement2 : ProtocolPlacement2 bug37Pl := {}
theorem bug37SampleNttPlacement : CryptoSampleNttPlacement bug37Pl := {}

theorem bug37RuntimeFmtPlacement :
    LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtPlacement bug37Pl := {}

declare_xfer_bundle bug37ExtraXfers bug37ExtraXfers_ok bug37RoReboundLoadedCtx bug37Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom,
      rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom,
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom ]
  code_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ (libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
       libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom) ]
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom,
      rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ cst16_off1b0Atom ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol
    [ (cst16_off170Atom, cst16_off1c0Atom) ]
  ro_pairs LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ (lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom, lanon_c518ed943afc4d1f65a73b0e5cb56628_298Atom) ]
  ro_pairs CryptoVerification.BugInjection.MutantAtoms CryptoVerification.BugInjection.MutantAtoms
    [ (str1_1_off4dAtom, str1_1_off0Atom) ]

private def bug37RoLoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug37Pl bug37RoReboundLoadedCtx ∗ bug37ExtraXfers

private instance instSepPersistentBug37RoLoadedCtxPlus :
    SepPersistent bug37RoLoadedCtxPlus := by
  unfold bug37RoLoadedCtxPlus; infer_instance

private theorem bug37RoLoadedCtx_to_plus :
    bug37RoReboundLoadedCtx ⊢ bug37RoLoadedCtxPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug37ExtraXfers_ok

theorem bug37_core_loaded_ok :
    bug37RoLoadedCtx ⊢
      AnyBannerCoreLoaded bug37Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus
    (by dsimp only [AnyBannerCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx, CliLoadedCtx]
        extract_loaded_ctx)

theorem bug37_panicHook_loaded_ok : bug37RoLoadedCtx ⊢ PanicHookLoadedCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_panicHookExtra_loaded_ok : bug37RoLoadedCtx ⊢ PanicHookExtraCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_wire_loaded_ok : bug37RoLoadedCtx ⊢ WireLoadedCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_decodeVarintSlow_ok :
    bug37RoLoadedCtx ⊢ CodeAtomLoaded decodeVarintSlowAtom bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_cliAll_loaded_ok : bug37RoLoadedCtx ⊢ CliAllLoadedCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus
    (cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx)
      (cliParseLoaded_of_primary (by extract_loaded_ctx)
        (roData_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom))
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx))

theorem bug37_cliStoresDirPut_ok : bug37RoLoadedCtx ⊢ CliStoresDirPutCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_cliRatchetDecrypt_loaded_ok :
    bug37RoLoadedCtx ⊢ CliRatchetDecryptLoadedCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_cliRuntimeFmt_loaded_ok : bug37RoLoadedCtx ⊢ CliRuntimeFmtCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_tryDecryptAtom_ok :
    bug37RoLoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Proofs.Cli.RatchetDefs.tryDecryptWithStateAtom bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_protocolCore_ok : bug37RoLoadedCtx ⊢ ProtocolCoreCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_protocolCodecsCore_ok : bug37RoLoadedCtx ⊢ ProtocolCodecsCoreCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_protocolSession_ok : bug37RoLoadedCtx ⊢ ProtocolSessionCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_protocolAllocDrop_ok : bug37RoLoadedCtx ⊢ ProtocolAllocDropCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_protocolRatchetCore_ok : bug37RoLoadedCtx ⊢ ProtocolRatchetCoreCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

private theorem bug37_protocolExtRo_plus_ok :
    bug37RoLoadedCtxPlus ⊢ ProtocolExtRoCtx bug37Pl :=
  protocolExtRoCtx_of_siblings bug37ProtocolPlacement2
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

theorem bug37_protocolMergedRo_ok : bug37RoLoadedCtx ⊢ ProtocolMergedRoCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus
    (Entails.trans bug37_protocolExtRo_plus_ok (by unfold ProtocolExtRoCtx; sep_cancel))

private theorem bug37_protocolFindRecvChain_plus_ok :
    bug37RoLoadedCtxPlus ⊢ ProtocolFindRecvChainCtx bug37Pl := by
  have hmain : bug37RoLoadedCtxPlus ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug37Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom bug37Pl := by
    extract_loaded_ctx
  have h38 : bug37RoLoadedCtxPlus ⊢ ProtocolFindRecvChainCst8Ctx bug37Pl :=
    Entails.trans (by extract_loaded_ctx : bug37RoLoadedCtxPlus ⊢ RODataAtomLoaded
      CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom
      bug37Pl)
      (roDataAtomLoaded_to_findRecvChainCst8 (by decide) (by decide) (by decide) (by decide))
  refine Entails.trans (dup_entails hmain h38) ?_
  unfold ProtocolFindRecvChainCtx; sep_perm

theorem bug37_protocolFindRecvChain_ok : bug37RoLoadedCtx ⊢ ProtocolFindRecvChainCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus bug37_protocolFindRecvChain_plus_ok

private theorem bug37_protocolFmtAndErrRo_plus_ok :
    bug37RoLoadedCtxPlus ⊢ ProtocolFmtAndErrRoCtx bug37Pl := by
  have hmain : bug37RoLoadedCtxPlus ⊢
      CodeAtomLoaded protocolAddressFmtAtom bug37Pl ∗
      CodeAtomLoaded deviceIdFmtAtom bug37Pl ∗
      CodeAtomLoaded nonZeroU8FmtAtom bug37Pl ∗
      CodeAtomLoaded coreStringFmtAtom bug37Pl ∗
      CodeAtomLoaded invalidSessionErrorFmtAtom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_273Atom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off10eAtom bug37Pl := by
    extract_loaded_ctx
  have h62 : bug37RoLoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62Atom bug37Pl :=
    Entails.trans bug37_protocolExtRo_plus_ok (by unfold ProtocolExtRoCtx; sep_cancel)
  refine Entails.trans (dup_entails hmain h62) ?_
  unfold ProtocolFmtAndErrRoCtx; sep_perm

theorem bug37_protocolFmtAndErrRo_ok : bug37RoLoadedCtx ⊢ ProtocolFmtAndErrRoCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus bug37_protocolFmtAndErrRo_plus_ok

theorem bug37_consumeMkCtx_ok : bug37RoLoadedCtx ⊢ Bug37ConsumeMkCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_subtleBlackBoxDalek_ok :
    bug37RoLoadedCtx ⊢
      CodeAtomLoaded
        LibsignalBinary.Generated.Crypto.rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
        bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug37_storesVt_ok : bug37RoLoadedCtx ⊢ StoresTraitVtablesLoaded bug37Pl :=
  bug37RoLoadedCtx_eq ▸ storesTraitVtablesLoaded_of_ctx
    (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
    (by extract_loaded_ctx) (by extract_loaded_ctx)

theorem bug37_writable_ok : bug37RoWritableInit ⊢ LibsignalCliStaticWritable bug37Pl := by
  rw [bug37RoWritableInit_eq]; prove_cli_writable

end BugInjection.Proofs.Computational.NatTail.Bug37Carve
