/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantPlacement -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Common.CarveKit
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid
public import BugInjection.Proofs.Computational.Tier1b.StripExecCarve
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Crypto.Symtab.Top

/-!
# Stripped-Execute Static ELF64 Carving & Placement Projection for `Synthetic/Bug17` (`Bug17.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-pre-abort-stdout-exfil`)
under `stripExecMem (inRange 0x29f000 0x2d7000)`, aliasing `Runtime → RustStd` and recompiled
`libsignal_cli → MutantAtoms` atoms, and certifying `NoWeirdExec` + `¬ CliReachesSampleNttStuck`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug17.Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinHdrBytes mutantCliBinPhdrBytes
  mutantCliBinPtTlsInitBytes mutantCliBinEmptyConfig mutantCliBinCarveConfig
  mutantCliBinTlsVaddr mutantCliBinTlsIdx mutantCliBinFileSize mutantCliBinSymStart
)
open CryptoVerification.SignalSession (Inputs CliReachesSampleNttStuck cliProcessInputs)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttSymtab fastCheckSampleNttSymtab
  kyberEncapsSym kyberDecapsSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym
)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  CryptoFullPlacement CryptoSymPrimaryCtx Curve25519PrimaryCtx
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullPlacement ProtocolFullLoadedCtx ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullPlacement SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliIoCodeCtx CliPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolNoMlKemLoaded LibsignalCliCoreNoMlKemNoMainLoaded LibsignalCliExtraNoMlKemLoaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs protocolCoreSubCtxs_of_full)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement CliStoresTraitSymPlacement LibsignalCliExtraPlacement
  LibsignalCliFullPlacement LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus cliParseLoaded_of_primary dup_entails rebindPlWith
)
open BugInjection.Proofs.Computational.Common.CarveKit (
  CliMiscLoadedCtx aliasUnit cliAllLoadedCtx_of_hrm roData_xfer spqrExtRoCtx_of_primary
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantStartupCoreLoaded MutantStartupCliCtx
)
open BugInjection.Proofs.Computational.Tier1b.StripExecAvoid (
  inRange stripExecMem checkPhdrsExecAreRx parse_execAreRx not_reaches_mov_trampoline isMovXWord
)
open BugInjection.Proofs.Computational.Tier1b.StripExecCarve (rxWordAt_of_phdrMapsFileSlice_rx)

abbrev bug17StripLo : Nat := 0x29f000
abbrev bug17StripHi : Nat := 0x2d7000

abbrev bug17MainAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.mainAtom

abbrev bug17PanicStrAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_98Atom

abbrev bug17PanicLocAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_99Atom

abbrev bug17CliSrcStrAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.str1_1_off10cAtom

set_option linter.style.nameCheck false in
elab_static_carve bug17Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug17Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__strip_exec_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig
        0x29f000 0x2d7000) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug17Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__strip_exec_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig
        0x29f000 0x2d7000) :=
  checkSliceTree_sound __bug17Hdr_slice_tree_0_ok

theorem bug17_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241b10#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug17Hdr_parse_ok

@[expose] def bug17LoadedCtx : SepProp :=
  __strip_exec_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig
    0x29f000 0x2d7000

instance instSepPersistentBug17LoadedCtx : SepPersistent bug17LoadedCtx :=
  __strip_exec_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig
    0x29f000 0x2d7000

@[expose] def bug17WritableInit : SepProp :=
  __strip_exec_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig
    0x29f000 0x2d7000

theorem bug17_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool (stripExecMem (inRange 0x29f000 0x2d7000) s0.mem)
        (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug17LoadedCtx ∗ bug17WritableInit) :=
  __strip_exec_carve_proof% __bug17Hdr_slice_tree_0_match
    CryptoVerification.BugInjection.mutantCliBinCarveConfig 0x29f000 0x2d7000
    CryptoVerification.BugInjection.mutantCliElfBytes bug17Hdr_hdr_eq
    img inputs s0 hparse hload

@[expose] def bug17AliasCanonId (id : AtomId) : Option AtomId :=
  aliasUnit "libsignal_cli"
    (alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
      [ mainAtom,
        rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom,
        rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom,
        rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom,
        rNvCs1I412x8Eqqt_13libsignal_cli3runAtom,
        rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom,
        rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtom,
        rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_keyAtom,
        rNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4saveAtom,
        rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_timeAtom,
        rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtom,
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom,
        rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom,
        rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom,
        rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom,
        rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtom,
        cst16_off40Atom, cst16_off50Atom, cst16_off60Atom, cst16_off70Atom, cst16_off80Atom,
        cst16_off90Atom, str1_1_off10cAtom,
        lanon_003f00a79e91920624d59726495b7b90_51Atom, cst8Atom,
        lanon_003f00a79e91920624d59726495b7b90_53Atom,
        lanon_003f00a79e91920624d59726495b7b90_97Atom,
        lanon_003f00a79e91920624d59726495b7b90_34Atom,
        lanon_003f00a79e91920624d59726495b7b90_35Atom,
        lanon_003f00a79e91920624d59726495b7b90_36Atom,
        lanon_003f00a79e91920624d59726495b7b90_37Atom,
        lanon_003f00a79e91920624d59726495b7b90_38Atom,
        lanon_003f00a79e91920624d59726495b7b90_44Atom,
        cst16_off0Atom, cst16_off20Atom, cst16_off30Atom, cst16_offa0Atom,
        lanon_003f00a79e91920624d59726495b7b90_0Atom,
        lanon_003f00a79e91920624d59726495b7b90_46Atom,
        lanon_003f00a79e91920624d59726495b7b90_47Atom,
        lanon_003f00a79e91920624d59726495b7b90_48Atom,
        lanon_003f00a79e91920624d59726495b7b90_49Atom,
        lanon_003f00a79e91920624d59726495b7b90_50Atom,
        lanon_003f00a79e91920624d59726495b7b90_54Atom,
        lanon_003f00a79e91920624d59726495b7b90_59Atom,
        lanon_003f00a79e91920624d59726495b7b90_60Atom,
        lanon_003f00a79e91920624d59726495b7b90_61Atom,
        lanon_003f00a79e91920624d59726495b7b90_62Atom,
        lanon_003f00a79e91920624d59726495b7b90_64Atom,
        rINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cliAtom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom,
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom,
        rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom,
        str1_1_off11bAtom ])
    id

@[expose] def bug17Pl : LinkPlacement := rebindPlWith bug17AliasCanonId mutantCliBinPl

private def bug17ReboundLoadedCtx : SepProp := rebind_sep_prop% bug17AliasCanonId bug17Pl bug17LoadedCtx
private theorem bug17LoadedCtx_eq : bug17LoadedCtx = bug17ReboundLoadedCtx :=
  rebind_sep_eq% bug17AliasCanonId bug17Pl bug17LoadedCtx
private instance instSepPersistentBug17ReboundLoadedCtx : SepPersistent bug17ReboundLoadedCtx :=
  bug17LoadedCtx_eq ▸ instSepPersistentBug17LoadedCtx
private def bug17ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug17AliasCanonId bug17Pl bug17WritableInit
private theorem bug17WritableInit_eq : bug17WritableInit = bug17ReboundWritableInit :=
  rebind_sep_eq% bug17AliasCanonId bug17Pl bug17WritableInit

private theorem bug17PlCrypto : CryptoFullPlacement bug17Pl := {}
private theorem bug17PlProto : ProtocolFullPlacement bug17Pl := {}
private theorem bug17PlSpqr : SpqrFullPlacement bug17Pl := {}
private theorem bug17PlCli :
    CliPlacement bug17Pl ∧ LibsignalBinary.Proofs.LinkBase.CliAllPlacement bug17Pl ∧
    CliStoresTraitSymPlacement bug17Pl := ⟨{}, {}, {}⟩
private theorem bug17PlKeygen :
    LibsignalCliExtraPlacement bug17Pl ∧
    LibsignalBinary.Proofs.Cli.KeygenCryptoDefs.KeygenCryptoPlacement bug17Pl ∧
    LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs.ProtocolKeygenPlacement bug17Pl ∧
    LibsignalBinary.Proofs.Cli.KeygenPlacement.CliKeygenPlacement bug17Pl := ⟨{}, {}, {}, {}⟩

theorem bug17FullPlacement : LibsignalCliFullPlacement bug17Pl 0x241b10#64 :=
  { mallocng := by constructor <;> decide
    cryptoFull := bug17PlCrypto
    protocolFull := bug17PlProto
    spqrFull := bug17PlSpqr
    cli := bug17PlCli.1
    cliAll := bug17PlCli.2.1
    cliStoresSyms := bug17PlCli.2.2
    extra := bug17PlKeygen.1
    keygenCrypto := bug17PlKeygen.2.1
    protocolKeygen := bug17PlKeygen.2.2.1
    cliKeygen := bug17PlKeygen.2.2.2 }

theorem bug17TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

/-! ## `NoWeirdExec`, `.symtab`, & Trampoline `¬ CliReachesSampleNttStuck` Certificates -/

private theorem checkPhdrsExecAreRx_take :
    ∀ (n m : Nat) (ph : List (BitVec 8)), n * 56 ≤ m →
      checkPhdrsExecAreRx n (ph.take m) = checkPhdrsExecAreRx n ph
  | 0, _, _, _ => rfl
  | n + 1, m, ph, hm => by
    unfold checkPhdrsExecAreRx
    rw [AtomSep.Pure.listReadU32LE_take ph (by omega),
      AtomSep.Pure.listReadU32LE_take ph (by omega),
      List.drop_take, checkPhdrsExecAreRx_take n (m - 56) (ph.drop 56) (by omega)]

theorem bug17_exec_are_rx {img : ElfImage}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img) :
    ∀ r ∈ img.segments, r.perm.x = true → r.perm = Perm.rx := by
  have hphnum : Arm64.Process.listReadU16LE mutantCliElfBytes 56 = 9 := by
    have he := congrArg (fun bs => Arm64.Process.listReadU16LE bs 56) bug17Hdr_hdr_eq
    rw [AtomSep.Pure.listReadU16LE_take mutantCliElfBytes (by decide)] at he
    exact he.symm.trans (by decide)
  have hphoff : Arm64.Process.listReadU64LE mutantCliElfBytes 32 = 64 := by
    have he := congrArg (fun bs => Arm64.Process.listReadU64LE bs 32) bug17Hdr_hdr_eq
    rw [AtomSep.Pure.listReadU64LE_take mutantCliElfBytes (by decide)] at he
    exact he.symm.trans (by decide)
  refine parse_execAreRx hparse ?_
  rw [hphnum, hphoff]
  have hdrop : mutantCliBinHdrBytes.drop 64 = (mutantCliElfBytes.drop 64).take 504 := by
    rw [bug17Hdr_hdr_eq, List.drop_take]
  rw [← checkPhdrsExecAreRx_take 9 504 (mutantCliElfBytes.drop 64) (by decide), ← hdrop]
  decide

private theorem bug17_symtab_fast_ok :
    fastCheckSampleNttSymtab mutantCliElfBytes mutantCliBinFileSize mutantCliBinSymStart
      bug17Pl = true := by exact_refl_true

private def bug17TrampBytes : List (BitVec 8) :=
  [0xe3#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
   0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
   0xde#8, 0x16#8, 0xff#8, 0x17#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
   0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
   0x63#8, 0x6c#8, 0xff#8, 0x17#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
   0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
   0x2b#8, 0xa6#8, 0xff#8, 0x17#8]

private theorem bug17Tramp_slice_ok :
    checkSliceTree mutantCliElfBytes (.leaf 0xc9620 52 bug17TrampBytes) = true := by
  exact_refl_true

private theorem bug17Tramp_phdr_ok :
    AtomSep.ObjLink.phdrMapsFileSlice mutantCliBinHdrBytes 9 0xc9620 0x2d9620#64 52 5 2 = true := by
  decide

theorem bug17_not_reaches_sampleNtt {img : ElfImage} {i : Inputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState (cliProcessInputs i) = Except.ok s0)
    (havoid : ∀ u, Steps Program.pureMem s0 u → u.status = .Running →
      ∀ k < 4, inRange 0x29f000 0x2d7000 (u.pc + BitVec.ofNat 64 k) = false) :
    ¬ CliReachesSampleNttStuck img i := by
  have hsym := LibsignalBinary.Proofs.Crypto.Symtab.Top.symtab_sound_proof bug17_symtab_fast_ok
    hparse
  have hslice := AtomSep.Process.AllSlicesMatch.leaf_eq (checkSliceTree_sound bug17Tramp_slice_ok)
  have hrx (k : Nat) (hk : 4 * k + 4 ≤ 52) (w : BitVec 32)
      (hw : Arm64.word32OfBytesLE bug17TrampBytes (4 * k) = w) :
      BugInjection.Proofs.Computational.Tier1b.StripExecAvoid.RxWordAt s0.mem
        (0x2d9620#64 + BitVec.ofNat 64 (4 * k)) w :=
    rxWordAt_of_phdrMapsFileSlice_rx hparse hload bug17Hdr_hdr_eq hslice
      bug17Tramp_phdr_ok (by decide) hk hw
  rintro ⟨s0', u, hload', hsteps, hrun, hstuck⟩
  rw [hload] at hload'; injection hload' with hs; subst hs
  have direct : ∀ {v : BitVec 64}, u.pc = v → inRange 0x29f000 0x2d7000 v = true → False := by
    intro v hpc hin
    have hf := havoid u hsteps hrun 0 (by decide)
    rw [BitVec.add_zero, hpc] at hf; exact absurd hf (by rw [hin]; decide)
  rcases hstuck with ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
  · have hlk := hsym.lookup_kyber_encaps; dsimp only [kyberEncapsSym] at hlk
    rw [hlk, Option.some.injEq] at hl
    exact not_reaches_mov_trampoline (bad := inRange 0x29f000 0x2d7000)
      (entry := 0x2d9644#64) (target := 0x2c2efc#64)
      (movWords := [0xaa0103e2#32, 0xaa0003e1#32, 0xaa0803e0#32]) (bWord := 0x17ffa62b#32)
      havoid (by decide)
      (fun idx hidx => by
        match idx, hidx with
        | 0, _ => exact ⟨by simpa using hrx 9 (by decide) _ (by decide),
            by change isMovXWord 0xaa0103e2#32 = true; decide⟩
        | 1, _ => exact ⟨by simpa using hrx 10 (by decide) _ (by decide),
            by change isMovXWord 0xaa0003e1#32 = true; decide⟩
        | 2, _ => exact ⟨by simpa using hrx 11 (by decide) _ (by decide),
            by change isMovXWord 0xaa0803e0#32 = true; decide⟩
        | _ + 3, h => dsimp only [List.length_cons, List.length_nil] at h; omega)
      ⟨by simpa using hrx 12 (by decide) _ (by decide), by decide⟩
      hsteps hrun (hl.symm.trans (by decide))
  · have hlk := hsym.lookup_kyber_decaps; dsimp only [kyberDecapsSym] at hlk
    rw [hlk, Option.some.injEq] at hl
    exact not_reaches_mov_trampoline (bad := inRange 0x29f000 0x2d7000)
      (entry := 0x2d9634#64) (target := 0x2b47cc#64)
      (movWords := [0xaa0103e2#32, 0xaa0003e1#32, 0xaa0803e0#32]) (bWord := 0x17ff6c63#32)
      havoid (by decide)
      (fun idx hidx => by
        match idx, hidx with
        | 0, _ => exact ⟨by simpa using hrx 5 (by decide) _ (by decide),
            by change isMovXWord 0xaa0103e2#32 = true; decide⟩
        | 1, _ => exact ⟨by simpa using hrx 6 (by decide) _ (by decide),
            by change isMovXWord 0xaa0003e1#32 = true; decide⟩
        | 2, _ => exact ⟨by simpa using hrx 7 (by decide) _ (by decide),
            by change isMovXWord 0xaa0803e0#32 = true; decide⟩
        | _ + 3, h => dsimp only [List.length_cons, List.length_nil] at h; omega)
      ⟨by simpa using hrx 8 (by decide) _ (by decide), by decide⟩
      hsteps hrun (hl.symm.trans (by decide))
  · have hlk := hsym.lookup_mlkem_from_seed; dsimp only [mlkemFromSeedSym] at hlk
    rw [hlk, Option.some.injEq] at hl
    exact direct (v := 0x2d5610#64) (hl.symm.trans (by decide)) (by decide)
  · have hlk := hsym.lookup_mlkem_encaps1; dsimp only [mlkemEncaps1Sym] at hlk
    rw [hlk, Option.some.injEq] at hl
    exact direct (v := 0x2d624c#64) (hl.symm.trans (by decide)) (by decide)
  · have hlk := hsym.lookup_mlkem_decaps; dsimp only [mlkemDecapsSym] at hlk
    rw [hlk, Option.some.injEq] at hl
    exact not_reaches_mov_trampoline (bad := inRange 0x29f000 0x2d7000)
      (entry := 0x2d9620#64) (target := 0x29f1a8#64)
      (movWords := [0xaa0203e3#32, 0xaa0103e2#32, 0xaa0003e1#32, 0xaa0803e0#32])
      (bWord := 0x17ff16de#32)
      havoid (by decide)
      (fun idx hidx => by
        match idx, hidx with
        | 0, _ => exact ⟨by simpa using hrx 0 (by decide) _ (by decide),
            by change isMovXWord 0xaa0203e3#32 = true; decide⟩
        | 1, _ => exact ⟨by simpa using hrx 1 (by decide) _ (by decide),
            by change isMovXWord 0xaa0103e2#32 = true; decide⟩
        | 2, _ => exact ⟨by simpa using hrx 2 (by decide) _ (by decide),
            by change isMovXWord 0xaa0003e1#32 = true; decide⟩
        | 3, _ => exact ⟨by simpa using hrx 3 (by decide) _ (by decide),
            by change isMovXWord 0xaa0803e0#32 = true; decide⟩
        | _ + 4, h => dsimp only [List.length_cons, List.length_nil] at h; omega)
      ⟨by simpa using hrx 4 (by decide) _ (by decide), by decide⟩
      hsteps hrun (hl.symm.trans (by decide))

/-! ## Rebound Context Augmentation & Subsystem Projections -/

declare_xfer_bundle bug17Xfer bug17_xfer_ok bug17ReboundLoadedCtx bug17Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom,
    rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom,
    rNvCs1I412x8Eqqt_13libsignal_cli3runAtom,
    rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom,
    rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtom,
    rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_keyAtom,
    rNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4saveAtom,
    rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_timeAtom,
    rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtom,
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom,
    rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom,
    rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom,
    rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom,
    rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtom,
    rINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cliAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom,
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom,
    rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom
  ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    cst16_off20Atom, cst16_off40Atom, cst16_off50Atom, cst16_off60Atom, cst16_off70Atom,
    cst16_off80Atom, cst16_off90Atom, cst16_offa0Atom, str1_1_off10cAtom, cst8Atom,
    lanon_003f00a79e91920624d59726495b7b90_46Atom,
    lanon_003f00a79e91920624d59726495b7b90_47Atom,
    lanon_003f00a79e91920624d59726495b7b90_48Atom,
    lanon_003f00a79e91920624d59726495b7b90_49Atom,
    lanon_003f00a79e91920624d59726495b7b90_50Atom,
    lanon_003f00a79e91920624d59726495b7b90_51Atom,
    lanon_003f00a79e91920624d59726495b7b90_53Atom,
    lanon_003f00a79e91920624d59726495b7b90_54Atom,
    lanon_003f00a79e91920624d59726495b7b90_61Atom,
    lanon_003f00a79e91920624d59726495b7b90_62Atom,
    lanon_003f00a79e91920624d59726495b7b90_64Atom,
    lanon_003f00a79e91920624d59726495b7b90_97Atom
  ]
  ro_reloc_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms [
    lanon_003f00a79e91920624d59726495b7b90_34Atom,
    lanon_003f00a79e91920624d59726495b7b90_35Atom,
    lanon_003f00a79e91920624d59726495b7b90_36Atom,
    lanon_003f00a79e91920624d59726495b7b90_37Atom,
    lanon_003f00a79e91920624d59726495b7b90_38Atom
  ]
  ro_pairs LibsignalBinary.Generated.Cli LibsignalBinary.Generated.Cli [
    (cst16_off0Atom, cst16_off10Atom)
  ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Cli [
    (str1_1_off4dAtom, libsignal_cli_handshake_str1_1_off0Atom)
  ]

private def bug17LoadedCtxPlus : SepProp :=
  MutantLoadedPlus bug17Pl bug17ReboundLoadedCtx ∗ bug17Xfer

private instance instSepPersistentBug17LoadedCtxPlus : SepPersistent bug17LoadedCtxPlus := by
  unfold bug17LoadedCtxPlus; infer_instance

private theorem bug17LoadedCtx_to_plus : bug17ReboundLoadedCtx ⊢ bug17LoadedCtxPlus := by
  unfold bug17LoadedCtxPlus
  exact dup_entails (by prove_mutant_loaded_plus) bug17_xfer_ok

theorem bug17_startupCore_loaded_ok :
    bug17LoadedCtx ⊢
      MutantStartupCoreLoaded bug17Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug17LoadedCtx_eq]
  refine Entails.trans bug17LoadedCtx_to_plus ?_
  dsimp only [MutantStartupCoreLoaded, MuslAllocDepsCtx, blockAppSigsCodeCtx, RuntimeLoadedCtx]
  extract_loaded_ctx

theorem bug17_protocolFull_loaded_ok : bug17LoadedCtx ⊢ ProtocolFullLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug17Pl bug17LoadedCtx :=
  protocolCoreSubCtxs_of_full bug17_protocolFull_loaded_ok

theorem bug17_cliParse_loaded_ok : bug17LoadedCtx ⊢ CliParseLoadedCtx bug17Pl := by
  rw [bug17LoadedCtx_eq]
  refine Entails.trans bug17LoadedCtx_to_plus ?_
  exact cliParseLoaded_of_primary (by extract_loaded_ctx)
    (roData_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom)

theorem bug17_cliStoresDirPut_ok : bug17LoadedCtx ⊢ CliStoresDirPutCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_startupCli_loaded_ok : bug17LoadedCtx ⊢ MutantStartupCliCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus
    (by unfold MutantStartupCliCtx; extract_loaded_ctx)

theorem bug17_cliHrm_loaded_ok : bug17LoadedCtx ⊢ CliHrmLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_nonProtocolNoMlKem_loaded_ok :
    bug17LoadedCtx ⊢
      CliNonProtocolNoMlKemLoaded bug17Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug17LoadedCtx_eq]
  refine Entails.trans bug17LoadedCtx_to_plus ?_
  unfold CliNonProtocolNoMlKemLoaded
  exact dup_entails
    (by dsimp only [LibsignalCliCoreNoMlKemNoMainLoaded, MuslAllocDepsCtx, blockAppSigsCodeCtx,
          RuntimeLoadedCtx, CliIoCodeCtx]
        extract_loaded_ctx)
    (dup_entails (by extract_loaded_ctx : bug17LoadedCtxPlus ⊢ PanicHookLoadedCtx bug17Pl)
      (dup_entails (by extract_loaded_ctx : bug17LoadedCtxPlus ⊢ CryptoSymPrimaryCtx bug17Pl)
        (dup_entails (by extract_loaded_ctx : bug17LoadedCtxPlus ⊢ Curve25519PrimaryCtx bug17Pl)
          (dup_entails
            (protocolExtRoCtx_of_siblings bug17FullPlacement.protocolFull.ext
              (by extract_loaded_ctx)
              (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx))
            (dup_entails (by extract_loaded_ctx : bug17LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug17Pl)
              (dup_entails (spqrExtRoCtx_of_primary (by extract_loaded_ctx))
                (dup_entails (by extract_loaded_ctx : bug17LoadedCtxPlus ⊢ WireLoadedCtx bug17Pl)
                  (dup_entails
                    (cliAllLoadedCtx_of_hrm
                      (by extract_loaded_ctx)
                      (cliParseLoaded_of_primary (by extract_loaded_ctx)
                        (roData_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom))
                      (by extract_loaded_ctx)
                      (by extract_loaded_ctx)
                      (by extract_loaded_ctx)
                      (by unfold CliMiscLoadedCtx; extract_loaded_ctx))
                    (by unfold LibsignalCliExtraNoMlKemLoaded; extract_loaded_ctx)))))))))

theorem bug17_mutantMain_loaded_ok : bug17LoadedCtx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl :=
  bug17LoadedCtx_eq ▸ by extract_loaded_ctx

theorem bug17_panicStr_loaded_ok : bug17LoadedCtx ⊢ RODataAtomLoaded bug17PanicStrAtom bug17Pl :=
  bug17LoadedCtx_eq ▸ by extract_loaded_ctx

theorem bug17_panicLoc_loaded_ok : bug17LoadedCtx ⊢ RODataAtomLoaded bug17PanicLocAtom bug17Pl :=
  bug17LoadedCtx_eq ▸ by extract_loaded_ctx

theorem bug17_cliSrcStr_loaded_ok : bug17LoadedCtx ⊢ RODataAtomLoaded bug17CliSrcStrAtom bug17Pl :=
  bug17LoadedCtx_eq ▸ by extract_loaded_ctx

theorem bug17_writable_ok : bug17WritableInit ⊢ LibsignalCliStaticWritable bug17Pl := by
  rw [bug17WritableInit_eq]
  prove_cli_writable

end BugInjection.Proofs.Computational.Bug17.Carve
