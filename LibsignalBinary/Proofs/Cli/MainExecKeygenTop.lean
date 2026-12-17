/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.Top
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.SymBundle
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Aes.Base
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
import LibsignalBinary.Proofs.Crypto.MlKem.Top
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.KeygenIdentitySer
import LibsignalBinary.Proofs.Protocol.KeygenPreKeySer
import LibsignalBinary.Proofs.Protocol.KeygenPreKeyOps
import LibsignalBinary.Proofs.Protocol.KeygenKeySerde
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainExecParse1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse5
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2
import LibsignalBinary.Proofs.Cli.MainExecMain2a
import LibsignalBinary.Proofs.Cli.MainExecMain4
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs
import LibsignalBinary.Proofs.Cli.KeygenPoolDirPut
import LibsignalBinary.Proofs.Cli.KeygenPoolIo
import LibsignalBinary.Proofs.Cli.KeygenProstVarint
import LibsignalBinary.Proofs.Cli.KeygenProstSpk
import LibsignalBinary.Proofs.Cli.KeygenStoresSave
import LibsignalBinary.Proofs.Cli.KeygenPublicOpk
import LibsignalBinary.Proofs.Cli.KeygenPublicKyber
import LibsignalBinary.Proofs.Cli.KeygenXeddsaSign
import LibsignalBinary.Proofs.Cli.MainRunKeygenTop
import LibsignalBinary.Proofs.Cli.MainExecParseKeygen
import LibsignalBinary.Proofs.Cli.MainExecCommitPool

/-!
# Whole-`main` `Call::Keygen` `DeserHeap0` Assembly (`Cli.MainExecKeygenTop`)

Enters full-range `.gib2` `DeserHeap0` (`96 MiB` / `8,500` slots via `enter_deserHeap0_keygen`)
around `Call::Keygen` + `Stores::commit(409)`, composing `MainExecParseKeygen` (`C16`),
`MainRunKeygenTop` (`C15`), and `MainExecCommitPool` (`C17`) into whole-process `mainAtom`
execution (`main_keygen_exec_for_ok` / `main_keygen_exec_ok`) and the link-level adequacy
callback (`cli_keygen_exec_adequacy_of_link_gib2_for` / `cli_keygen_exec_adequacy_of_link_gib2`)
(`C18`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecKeygenTop

open Arm64 ProofLib
open Arm64.Process (
  ElfImage ProcessInit ProcessInputs ProcessOutcome ProcessTerminatedOutcome
  STACK_BASE_MIN initFsState bytesOfString
)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName ExecAt AbiSpec AbiCallOk MachineRegs
  CalleeSavedPreserved Reaches StackBelow fullStateWorldAt memPool
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append regsOwn fdCredit fsEntries
  stdinStream stdoutStream stderrStream cStringOfBytes pers_dup
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  elf_loadState_adequacy_or_stop_at pureMem_not_processRunsTo_of_steps_diverges
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Process (execveArgvPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout memcpyAtom memcpy_uninit_sym_ok
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngBlock MallocngHeapPAt MallocngCodeRodataCtx Gib2IfacePred
)
open CryptoGames (Party)
open CryptoGames.MLKEM (toByteVec)
open CryptoGames.Ratchet (clampScalar)
open CryptoVerification.E2E (partyAddressName keyPairOf)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Address CliReachesSampleNttStuckKeygen CliRunsTo Inputs Outcome OutcomeMatchesProcess
  OutcomeOrExcusedAbort PrintableAsciiArg ArgvFitsInitialStack LoadablePath
  cliProcessInputs cliRun coinsFile dirsFold filesFold fsView keygenTapeLen
  partyAddress partyDirs pqKeygenDirs pqKeygenInputs pqKeygenInputsFor realPEParams
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap openatCap_intro)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentAuxvEntries transparentRandomAddr transparentArgvPairs
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttSymtab)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  CryptoFullLoadedCtx cryptoFullLoadedCtx_sym cryptoFullLoadedCtx_curve25519
  cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Crypto.SymBundle (CryptoSymLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.Aes.Base (AesLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (Sha256HwStorageInv)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Compress512Ctx Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519PublicKeyFromSecretSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Curve25519LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttExcuseCtxKeygen sampleNttStuckAtPlKeygen_to_elf
  stopAllowed_entails_sampleNttExcuseCtxKeygen
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber (kyber1024KeyGenUncondSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Top (MlKemLoadedCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edBasepoint
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (spqrOnceStorageInv_of_init)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCoreCtx ProtocolCarvedCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx derive_public_key_bytes_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec x25519PublicFromStaticCallSpec_frameX16
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (kem_public_key_length_sym_ok)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx protocolFullLoadedCtx_to_carved protocolFullLoadedCtx_to_core
  protocolFullLoadedCtx_to_extra
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPoolCtx exit_deserHeap0)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  ProtocolKeygenPlacement ProtocolKeygenLoadedCtx ProtocolKeygenContracts
)
open LibsignalBinary.Proofs.Protocol.KeygenIdentitySer (
  identity_key_pair_serialize_deser_sym_ok identity_key_pair_serialize_deser_of_codecsCore_sym_ok
)
open LibsignalBinary.Proofs.Protocol.KeygenPreKeySer (
  pre_key_record_serialize_deser_sym_ok pre_key_record_serialize_deser_of_codecsCore_sym_ok
)
open LibsignalBinary.Proofs.Protocol.KeygenPreKeyOps (
  pre_key_record_new_deser_sym_ok pre_key_record_public_key_sym_ok
)
open LibsignalBinary.Proofs.Protocol.KeygenKeySerde (protocol_keygen_contracts_of_parts)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliCoreLoaded LibsignalCliStaticLoaded LibsignalCliStaticWritable
  libsignalCliStaticLoaded_to_core libsignalCliStaticLoaded_to_cryptoFull
  libsignalCliStaticLoaded_to_protocolFull libsignalCliStaticLoaded_to_cliAll
  libsignalCliStaticLoaded_to_cliStoresDirPut
  libsignalCliStaticLoaded_to_keygenCryptoPrimary libsignalCliStaticLoaded_to_protocolKeygen
  libsignalCliStaticLoaded_to_cliKeygen
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsGlobalsOwn CoinsState coinsDraw coinsDraw_fst_length
)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf readSavedFrame reaches_bupd_focus
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.Io (
  read_file_missing_sym_ok read_file_existing_sym_ok write_file_ok_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress decimalBytes pathBytes StoresState StoresOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParseLoadedCtx CliParseExtDeps decimalBytes_u32_length_le_ten
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DirValidRead dirUpsert oneTimePreKeysDirBytes oneTimeKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.Stores1 (cli_address_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllLoadedCtx DirChanges cliRunAtom cliRunSpec
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded libsignalCliStaticLoaded_to_nonProtocol
  nonProtocol_to_core nonProtocol_to_cryptoFull nonProtocol_to_cliAll
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  cliExtMal_gib2_holds cliExtMal_gib2_of_nonProtocol mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (
  cli_getauxval_hwcap_callee_auxv_ok cli_getauxval_hwcap_callee_auxv_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (addressFileBytes)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes totalStoresEntries commitStoresEntries CommitStoresValidBounded
  mainStackNeed MainCalleeDeps MainSimdPreserved mainSimdPreserved_trans mainSimdPreserved_of_cs
  DirHeapOwn dirHdrBytes dirOwn_to_hdrBytes dirOwn_of_hdrBytes
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn MainCstrBufOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn rustVecU8Own_to_vecHeapOwn)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_ent1)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (main_post_commit_stdout_ok)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (spF_off_props)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (reaches_perm ofNat_add_one_ne_zero)
open LibsignalBinary.Proofs.Cli.MainExecMain4 (mainCalleeDeps_mono_ctx)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliRun_eq_some_of_runsTo cliMainSym CliStartupPlacement cliInputs0 cliInputs0_valid
  cliMuslAllocDepsGib2 cli_loadState_ok cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliMainStartupCtx CliMainSpatialPre CliMainStepPlainAt
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2 cli_elf_execAt_of_main_gib2
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidCliAddress validCliAddress_partyAddress argv_valid_of_validCliAddress
  isAciUuid_length validCliAddress_text_length parseDecimalU8Acc parseDecimalU8Acc_toString_device
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  ext_decimalBytes_eq validRelFilePath_single ancestorWalkErrno_single
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  validComp_rootFiles loadableFile_coins parseCliAddress_validCliAddress
)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenPlacement CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  KeygenCryptoPrimaryCtx KeygenCryptoLoadedCtx keyPairFromTape
  keyPairGenerateCoinsSpec xeddsaSignMultipartSpec
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  KEYGEN_POOL_PHYS KEYGEN_POOL_SLOTS KEYGEN_REM_PHYS KEYGEN_REM_SLOTS6400
  PRELUDE_POOL_PHYS PRELUDE_POOL_SLOTS6400 ITER_POOL_PHYS ITER_POOL_SLOTS6400
  COMMIT_POOL_ENTRY_PHYS COMMIT_POOL_ENTRY_SLOTS6400 KEYGEN_MAX_COMMIT_ENTRIES
  keygen_total_pool_phys_le keygen_total_pool_slots_le enter_deserHeap0_keygen
  KeygenPoolContracts
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDirPut (
  grow_one_dir_entry_fresh_deser_atom_ok grow_one_dir_entry_grow_deser_atom_ok
  str_to_owned_deser_atom_ok dir_put_string_deser_atom_ok dir_put_str_deser_atom_ok
)
open LibsignalBinary.Proofs.Cli.KeygenPoolIo (keygen_pool_contracts_of_parts)
open LibsignalBinary.Proofs.Cli.KeygenProstVarint (cli_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.KeygenProstSpk (
  cli_spk_encode_to_vec_deser_atom_ok cli_kyber_pre_key_new_deser_atom_ok
)
open LibsignalBinary.Proofs.Cli.KeygenStoresSave (
  cli_opk_save_deser_atom_ok cli_kpk_save_one_time_deser_atom_ok
  cli_kpk_save_last_resort_deser_atom_ok
)
open LibsignalBinary.Proofs.Cli.KeygenPublicOpk (cli_pub_one_time_pre_key_deser_atom_ok)
open LibsignalBinary.Proofs.Cli.KeygenPublicKyber (cli_keygen_atom_contracts_of_parts)
open LibsignalBinary.Proofs.Cli.KeygenXeddsaSign (keygen_crypto_holds)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  keygenCoinsOff tapeSliceVec keygenCurveKeyPair
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix
  keygenStoresFinal parseDecimalU32Digits parseU32DecimalBytes
  keyPairGenerateSpec xeddsaSignDeserSpec kyberGenerateKeyPairUncondSpec
  CliKeygenAtomContracts KeygenCryptoCallees KeygenRunDeps
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenTop (
  cliRunKeygenDeserSpec cliRunKeygenDeserSpec_frameX16 cliRunKeygenDeserSpec_frameX30
  cli_run_keygen_deser_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainExecParseKeygen (
  main_parse_keygen_ok main_postparse_keygen_ok
)
open LibsignalBinary.Proofs.Cli.MainExecCommitPool (
  DirShortKeys StoresShortKeys stores_commit_deserHeap0_ok
)
open LibsignalBinary.Generated.Cli (
  mainAtom cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom
)

attribute [local irreducible] CliHwStorageInv
attribute [local simp]
  cliRunKeygenDeserSpec_frameX16 cliRunKeygenDeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-- 6-target `.gib2` whole-process `SampleNTT` stuckness adequacy for `keygen`
(`SampleNttExcuseCtxKeygen` → `CliReachesSampleNttStuckKeygen`), placed in `MainExecKeygenTop`
to avoid invalidating `ExtDepsPlacement`'s cache. -/
@[expose] def SampleNttStuckAdequacyKeygen (elf : ElfImage) (pl : LinkPlacement) : Prop :=
  ∀ (i : Inputs) (s0 : State) (P : Outcome → Prop),
    (∀ o1 o2, P o1 → P o2 → o1 = o2) →
    elf.loadState (cliProcessInputs i) = .ok s0 →
    CryptoSampleNttSymtab elf pl →
    ((fullStateWorldAt .gib2 s0 ∗
      SampleNttExcuseCtxKeygen (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl) ⊢
      ExecAt (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) elf.entry) →
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i P

private theorem stepReachesTrace_exists_done_kg {prog : Program}
    {done : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog done s tr) :
    ∃ sf tr', Steps prog s sf ∧ done sf tr' := by
  induction h with
  | here hd => exact ⟨_, _, .refl _, hd⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨sf, tr', hsteps, hd⟩ := ih s' hstep
    exact ⟨sf, tr', .step hstep hsteps, hd⟩

private theorem stepReachesTrace_mono_kg {prog : Program}
    {done1 done2 : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog done1 s tr) (himp : ∀ u tr', done1 u tr' → done2 u tr') :
    StepReachesTrace prog done2 s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Discharge of 6-target `SampleNttStuckAdequacyKeygen elf pl` via
`elf_loadState_adequacy_or_stop_at` and `sampleNttStuckAtPlKeygen_to_elf` (`C18`). -/
theorem sampleNttStuckAdequacyKeygen_holds (elf : ElfImage) (pl : LinkPlacement) :
    SampleNttStuckAdequacyKeygen elf pl := by
  intro i s0 P hdet hload hsym hexec
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤
      USER_VA_LIMIT
    decide
  have hexec' := Entails.trans
    (sepConj_mono_right (fullStateWorldAt .gib2 s0)
      (stopAllowed_entails_sampleNttExcuseCtxKeygen _ pl))
    hexec
  rcases elf_loadState_adequacy_or_stop_at .gib2 htop rfl hload hexec' with
    hruns | ⟨u, hsteps, hrun_u, hdiv⟩
  · obtain ⟨_, _, _, hd0⟩ := stepReachesTrace_exists_done_kg hruns
    rcases hd0 with ⟨_, _, ⟨o0, hPo0, _⟩, _⟩ | ⟨_, hfalse⟩
    · have hruns_o : CliRunsTo elf i o0 :=
        ⟨s0, hload, stepReachesTrace_mono_kg hruns fun _ _ hd => by
          rcases hd with ⟨out', htout', ⟨o', hPo', hm'⟩, htr'⟩ | ⟨_, hf⟩
          · rw [hdet o' o0 hPo' hPo0] at hm'
            exact Or.inl ⟨out', htout', hm', htr'⟩
          · exact False.elim hf⟩
      exact Or.inl ⟨o0, cliRun_eq_some_of_runsTo hruns_o, hPo0⟩
    · exact False.elim hfalse
  · have hnone : cliRun elf i = none := by
      unfold cliRun
      split_ifs with hex
      · exfalso
        rcases hex with ⟨o, s0', hload', hpr⟩
        rw [hload] at hload'; injection hload' with hs_eq; subst hs_eq
        exact pureMem_not_processRunsTo_of_steps_diverges hsteps hdiv.2.2 hpr
      · rfl
    exact Or.inr ⟨hnone, s0, u, hload, hsteps, hrun_u, sampleNttStuckAtPlKeygen_to_elf hsym hdiv.2.1⟩

/-! ## 1. Pure `keygen` Input, VFS, & `keygenStoresFinal` Side Conditions -/

private theorem parseDecimalU32Digits_of_u8Acc :
    ∀ (bs : List (BitVec 8)) (acc v : Nat),
      parseDecimalU8Acc acc bs = some v → parseDecimalU32Digits acc bs = some v
  | [], acc, v, h => h
  | b :: rest, acc, v, h => by
    dsimp only [parseDecimalU8Acc] at h
    dsimp only [parseDecimalU32Digits]
    split at h
    · cases h
    · next hnot =>
      simp only [hnot, ↓reduceIte]
      split at h
      · cases h
      · next hlt =>
        have hlt32 : ¬ (2 ^ 32 ≤ acc * 10 + (b - 0x30#8).toNat) := by omega
        simp only [hlt32, ↓reduceIte]
        exact parseDecimalU32Digits_of_u8Acc rest _ v h

private theorem parseU32DecimalBytes_toString_le_100 {n : Nat} (hn : n ≤ 100) :
    parseU32DecimalBytes (bytesOfString (toString n)) = some (BitVec.ofNat 32 n) := by
  by_cases h0 : n = 0
  · subst h0
    have hbs : bytesOfString (toString (0 : Nat)) = [0x30#8] := by
      unfold bytesOfString
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
      simp only [show (0 : Nat) < 10 by decide, ↓reduceIte, List.map_singleton,
        Nat.digitChar_eq_zero.mpr rfl]
      decide
    rw [hbs]
    dsimp only [parseU32DecimalBytes, parseDecimalU32Digits]
    decide
  · obtain ⟨hacc, b0, rest, hbs, hne_plus, _⟩ :=
      parseDecimalU8Acc_toString_device (by omega : 1 ≤ n) (by omega : n ≤ 127)
    have h32 := parseDecimalU32Digits_of_u8Acc (bytesOfString (toString n)) 0 n hacc
    rw [hbs] at h32 ⊢
    unfold parseU32DecimalBytes
    split
    · next h => cases h
    · next h => exact absurd (List.cons.inj h).1 hne_plus
    · next _ b0' rest' _ heq =>
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      simp only [hne_plus, ↓reduceIte, h32, hn]

private theorem pqKeygenDirs_loadable : ∀ d ∈ pqKeygenDirs, LoadablePath d := by
  intro d hd
  simp only [pqKeygenDirs, partyDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

private theorem pqKeygenInputsFor_files_loadable (addr : Address) {n : Nat} (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    ∀ f ∈ (pqKeygenInputsFor addr n t).files, LoadableFile f := by
  intro f hf
  simp only [pqKeygenInputsFor, List.mem_singleton] at hf
  subst hf
  have hlen : t.toList.length = 452 + 352 * n := t.2
  exact loadableFile_coins (by omega)

private theorem pqKeygenInputsFor_coins_entry (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries
        (Arm64.normalizePath (cStringOfBytes coinsPathBytes)) = some (.file t.toList) := by
  have hcs : Arm64.normalizePath (cStringOfBytes coinsPathBytes) = ["coins"] := by decide
  rw [hcs]
  have he : (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries =
      (filesFold [(coinsFile, t.toList)] (dirsFold partyDirs {})).entries := rfl
  rw [he]
  have hcoins : Arm64.normalizePath coinsFile = ["coins"] := by decide
  have hpref : (FsPath.nonEmptyPrefixes (Arm64.normalizePath coinsFile)).dropLast = [] := by
    rw [hcoins]; rfl
  change (((FsPath.nonEmptyPrefixes (Arm64.normalizePath coinsFile)).dropLast.foldl
    (fun acc pref => acc.setEntry pref (some .dir)) (dirsFold partyDirs {})).setFile
      coinsFile (some (.file t.toList))).entries ["coins"] = _
  rw [hpref, List.foldl_nil]
  dsimp only [FsState.setFile, FsState.setEntry]
  rw [hcoins]
  simp

private theorem pqKeygenInputsFor_address_none (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries
        (Arm64.normalizePath "address") = none := by
  have haddr : Arm64.normalizePath "address" = ["address"] := by decide
  rw [haddr]
  have he : (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries =
      (filesFold [(coinsFile, t.toList)] (dirsFold partyDirs {})).entries := rfl
  rw [he]
  have hcoins : Arm64.normalizePath coinsFile = ["coins"] := by decide
  have hpref : (FsPath.nonEmptyPrefixes (Arm64.normalizePath coinsFile)).dropLast = [] := by
    rw [hcoins]; rfl
  change (((FsPath.nonEmptyPrefixes (Arm64.normalizePath coinsFile)).dropLast.foldl
    (fun acc pref => acc.setEntry pref (some .dir)) (dirsFold partyDirs {})).setFile
      coinsFile (some (.file t.toList))).entries ["address"] = none
  rw [hpref, List.foldl_nil]
  dsimp only [FsState.setFile, FsState.setEntry]
  rw [hcoins]
  have hne : (["address"] == ["coins"]) = false := by decide
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  decide

private theorem pqKeygenInputsFor_dirValidRead_address (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    DirValidRead (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries
      [] [] addressFileBytes := by
  dsimp only [DirValidRead]
  have hcs : cStringOfBytes (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath [] addressFileBytes) =
      "address" := by decide
  have hnone := pqKeygenInputsFor_address_none addr n t
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [hcs]; exact validRelFilePath_single validComp_rootFiles.1
  · rw [hcs, hnone]; intro h; cases h
  · rw [hcs]; exact ancestorWalkErrno_single _ validComp_rootFiles.1

private theorem dirUpsert_length_le (ch : DirChanges) (k v : List (BitVec 8)) :
    (dirUpsert ch k v).length ≤ ch.length + 1 := by
  induction ch with
  | nil => simp [dirUpsert]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    dsimp only [dirUpsert]
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem mem_dirUpsert {ch : DirChanges} {k v : List (BitVec 8)}
    {kv : List (BitVec 8) × List (BitVec 8)} (h : kv ∈ dirUpsert ch k v) :
    kv = (k, v) ∨ kv ∈ ch := by
  induction ch with
  | nil =>
    simp only [dirUpsert, List.mem_singleton] at h
    exact Or.inl h
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    dsimp only [dirUpsert] at h
    split_ifs at h with hk
    · subst hk
      simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hr)
    · simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hr with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem keygenStoresPrefix_bounds (meName : List (BitVec 8)) (meDev : BitVec 8)
    (tape : List (BitVec 8)) :
    ∀ k : Nat,
      let st := keygenStoresPrefix meName meDev tape k
      st.identityOwn.length = 3 ∧ st.identityPeers.length = 0 ∧ st.signed.length = 1 ∧
      st.kyberOneTime.length ≤ k ∧ st.kyberLastResort.length = 1 ∧
      st.oneTime.length ≤ k ∧ st.sessions.length = 0 ∧ st.pubDir.length ≤ 4 + 2 * k ∧
      StoresShortKeys st
  | 0 => by
    dsimp only [keygenStoresPrefix, keygenStoresAfterPrelude, StoresShortKeys, DirShortKeys]
    have hd1 : (decimalBytes 1).length ≤ 10 := by
      rw [ext_decimalBytes_eq]; exact decimalBytes_u32_length_le_ten (by decide)
    refine ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, Nat.le_refl _, rfl, Nat.le_refl _,
      ⟨by decide, ?_⟩, ⟨by decide, by simp⟩, ⟨by decide, ?_⟩, ⟨by decide, by simp⟩,
      ⟨by decide, ?_⟩, ⟨by decide, by simp⟩, ⟨by decide, by simp⟩, ⟨by decide, ?_⟩⟩
    · intro kv hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (dsimp only; decide)
    · intro kv hkv
      simp only [List.mem_singleton] at hkv; subst hkv; dsimp only; omega
    · intro kv hkv
      simp only [List.mem_singleton] at hkv; subst hkv; dsimp only; omega
    · intro kv hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only [pathBytes, MainRunKeygenBase.keygenSignedPreKeysSubdirBytes]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · dsimp only [pathBytes, LibsignalBinary.Proofs.Cli.StoresDefs.lastResortKyberDirBytes]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
  | k + 1 => by
    have ih := keygenStoresPrefix_bounds meName meDev tape k
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, s0, s1, s2, s3, s4, s5, s6, s7⟩ := ih
    dsimp only [keygenStoresPrefix, keygenStepKyberStores, keygenStepOpkStores]
    have hd1 : (decimalBytes (BitVec.ofNat 32 (k + 1)).toNat).length ≤ 10 := by
      rw [ext_decimalBytes_eq]; exact decimalBytes_u32_length_le_ten (BitVec.isLt _)
    have hd2 : (decimalBytes (BitVec.ofNat 32 (k + 2)).toNat).length ≤ 10 := by
      rw [ext_decimalBytes_eq]; exact decimalBytes_u32_length_le_ten (BitVec.isLt _)
    refine ⟨h0, h1, h2,
      Nat.le_trans (dirUpsert_length_le _ _ _) (by omega),
      h4,
      Nat.le_trans (dirUpsert_length_le _ _ _) (by omega),
      h6,
      Nat.le_trans (dirUpsert_length_le _ _ _)
        (Nat.le_trans (Nat.add_le_add_right (dirUpsert_length_le _ _ _) 1) (by omega)),
      s0, s1, s2, ⟨by decide, ?_⟩, s4, ⟨by decide, ?_⟩, s6, ⟨by decide, ?_⟩⟩
    · intro kv hkv
      rcases mem_dirUpsert hkv with rfl | hmem
      · dsimp only; omega
      · exact s3.2 kv hmem
    · intro kv hkv
      rcases mem_dirUpsert hkv with rfl | hmem
      · dsimp only; omega
      · exact s5.2 kv hmem
    · intro kv hkv
      rcases mem_dirUpsert hkv with rfl | hmem1
      · dsimp only [pathBytes, oneTimeKyberDirBytes]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · rcases mem_dirUpsert hmem1 with rfl | hmem0
        · dsimp only [pathBytes, oneTimePreKeysDirBytes]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · exact s7.2 kv hmem0

private theorem keygenStoresFinal_dir_le_and_short (meName : List (BitVec 8)) (meDev : BitVec 8)
    {n : Nat} (hn : n ≤ 100) (tape : List (BitVec 8)) :
    let st := keygenStoresFinal meName meDev n tape
    (st.identityOwn.length ≤ 256 ∧ st.identityPeers.length ≤ 256 ∧
      st.signed.length ≤ 256 ∧ st.kyberOneTime.length ≤ 256 ∧
      st.kyberLastResort.length ≤ 256 ∧ st.oneTime.length ≤ 256 ∧
      st.sessions.length ≤ 256 ∧ st.pubDir.length ≤ 256) ∧
    StoresShortKeys st := by
  dsimp only [keygenStoresFinal]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hshort⟩ :=
    keygenStoresPrefix_bounds meName meDev tape n
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, hshort⟩

private theorem coinsDraw_eq_tapeSliceVec (tape : List (BitVec 8)) (len : Nat) :
    (⟨(coinsDraw tape len).1, coinsDraw_fst_length tape len⟩ : List.Vector (BitVec 8) len) =
      tapeSliceVec tape 0 len := by
  apply Subtype.ext
  have h1 : (coinsDraw tape len).1.length = len := coinsDraw_fst_length tape len
  have h2 : (tapeSliceVec tape 0 len).1.length = len := (tapeSliceVec tape 0 len).2
  dsimp only [coinsDraw, tapeSliceVec, toByteVec] at h1 h2 ⊢
  simp only [List.drop_zero] at h2 ⊢
  apply List.ext_getElem (by rw [h1, h2])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hi_len : i < len := by omega
  by_cases hi : i < tape.length
  · have ht1 : i < (tape.take (min tape.length len)).length := by
      rw [List.length_take]; omega
    rw [List.getElem_append_left ht1, List.getElem_take]
    have ht2 : i < (tape.take len).length := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some, List.getElem_take]
  · have ht1 : (tape.take (min tape.length len)).length ≤ i := by
      rw [List.length_take]; omega
    rw [List.getElem_append_right ht1, List.getElem_replicate]
    have ht2 : (tape.take len).length ≤ i := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht2, Option.getD_none]

private theorem clampScalar_idemp (k : List.Vector (BitVec 8) 32) :
    clampScalar (clampScalar k) = clampScalar k := by
  have h0 : ∀ b : BitVec 8, (b &&& 0xf8#8) &&& 0xf8#8 = b &&& 0xf8#8 := by decide
  have h31 : ∀ b : BitVec 8, (((b &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by decide
  apply List.Vector.ext; intro i
  unfold clampScalar
  by_cases h31i : i = 31
  · subst h31i
    simp only [List.Vector.get_set_same, List.Vector.get_set_of_ne (by decide : (31 : Fin 32) ≠ 0), h31]
  · by_cases h0i : i = 0
    · subst h0i
      simp only [List.Vector.get_set_of_ne (by decide : (31 : Fin 32) ≠ 0),
        List.Vector.get_set_same, h0]
    · simp only [List.Vector.get_set_of_ne (Ne.symm h31i), List.Vector.get_set_of_ne (Ne.symm h0i)]

private theorem keyPairFromTape_eq_keygenCurveKeyPair (tape : List (BitVec 8)) :
    keyPairFromTape tape = keygenCurveKeyPair tape 0 := by
  unfold keyPairFromTape keygenCurveKeyPair keyPairOf
  rw [coinsDraw_eq_tapeSliceVec tape 32, clampScalar_idemp]
  rfl

/-! ## 2. Stage `+0x7b0 .. +0x8ac`: `Stores` & `out` Stack Shuffle (`MainExecMain4` Mirror) -/

private theorem msp_inspect {rb0 a b : MachineRegs} (h : MainSimdPreserved rb0 a)
    (hs : b.simd = a.simd) : MainSimdPreserved rb0 b := by
  unfold MainSimdPreserved at h ⊢; rwa [hs]

private theorem msp_eq {rb0 a b : MachineRegs} (h : MainSimdPreserved rb0 a)
    (v8 : b.simd.v8 = a.simd.v8) (v9 : b.simd.v9 = a.simd.v9)
    (v10 : b.simd.v10 = a.simd.v10) (v11 : b.simd.v11 = a.simd.v11)
    (v12 : b.simd.v12 = a.simd.v12) (v13 : b.simd.v13 = a.simd.v13)
    (v14 : b.simd.v14 = a.simd.v14) (v15 : b.simd.v15 = a.simd.v15) :
    MainSimdPreserved rb0 b :=
  mainSimdPreserved_trans h ⟨congrArg _ v8, congrArg _ v9, congrArg _ v10, congrArg _ v11,
    congrArg _ v12, congrArg _ v13, congrArg _ v14, congrArg _ v15⟩

private def dirSimdBytes (q0 q1 : BitVec 128) (w4 : BitVec 64) : List (BitVec 8) :=
  leBytes128 q0 ++ leBytes128 q1 ++ leBytes64 w4

@[simp] private theorem dirSimdBytes_length (q0 q1 : BitVec 128) (w4 : BitVec 64) :
    (dirSimdBytes q0 q1 w4).length = 40 := rfl

private theorem dirHdrBytes_eq_simd (cap : Nat) (bufPtr : BitVec 64) (len : Nat)
    (pathPtr : BitVec 64) (pathLen : Nat) :
    dirHdrBytes cap bufPtr len pathPtr pathLen =
      dirSimdBytes (bufPtr ++ BitVec.ofNat 64 cap) (pathPtr ++ BitVec.ofNat 64 len)
        (BitVec.ofNat 64 pathLen) := by
  unfold dirHdrBytes dirSimdBytes
  rw [AtomSep.Pure.leBytes128_append, AtomSep.Pure.leBytes128_append]
  simp only [List.append_assoc]

private def storesSimdBytes (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : List (BitVec 8) :=
  dirSimdBytes a0 b0 c0 ++ dirSimdBytes a1 b1 c1 ++ dirSimdBytes a2 b2 c2 ++ dirSimdBytes a3 b3 c3 ++
  dirSimdBytes a4 b4 c4 ++ dirSimdBytes a5 b5 c5 ++ dirSimdBytes a6 b6 c6 ++ dirSimdBytes a7 b7 c7

@[simp] private theorem storesSimdBytes_length (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7).length = 320 := by
  simp [storesSimdBytes]

private def StoresRelocInv (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (st : StoresState) (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : SepProp :=
  ∃ₛ (c1' c2' c3' c4' c5' c6' c7' : Nat) (p1 p2 p3 p4 p5 p6 p7 : BitVec 64),
    ⌜cap0 < 2 ^ 63 ∧ a0 = buf0 ++ BitVec.ofNat 64 cap0 ∧ b0 = (1#64 : BitVec 64) ++ BitVec.ofNat 64 st.identityOwn.length ∧ c0 = 0#64 ∧
      a1 = p1 ++ BitVec.ofNat 64 c1' ∧ b1 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id ++ BitVec.ofNat 64 st.identityPeers.length ∧ c1 = 10#64 ∧
      a2 = p2 ++ BitVec.ofNat 64 c2' ∧ b2 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id ++ BitVec.ofNat 64 st.signed.length ∧ c2 = 15#64 ∧
      a3 = p3 ++ BitVec.ofNat 64 c3' ∧ b3 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id ++ BitVec.ofNat 64 st.kyberOneTime.length ∧ c3 = 23#64 ∧
      a4 = p4 ++ BitVec.ofNat 64 c4' ∧ b4 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id ++ BitVec.ofNat 64 st.kyberLastResort.length ∧ c4 = 26#64 ∧
      a5 = p5 ++ BitVec.ofNat 64 c5' ∧ b5 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id ++ BitVec.ofNat 64 st.oneTime.length ∧ c5 = 17#64 ∧
      a6 = p6 ++ BitVec.ofNat 64 c6' ∧ b6 = pl.atomAddr cst8Atom.id ++ BitVec.ofNat 64 st.sessions.length ∧ c6 = 8#64 ∧
      a7 = p7 ++ BitVec.ofNat 64 c7' ∧ b7 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id ++ BitVec.ofNat 64 st.pubDir.length ∧ c7 = 6#64⌝ ∗
    DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗
    DirHeapOwn block c2' p2 st.signed ∗ DirHeapOwn block c3' p3 st.kyberOneTime ∗
    DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
    DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir

private theorem join_8x40_ptsTo (ptr : BitVec 64) {s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 8)}
    (h0 : s0.length = 40) (h1 : s1.length = 40) (h2 : s2.length = 40) (h3 : s3.length = 40)
    (h4 : s4.length = 40) (h5 : s5.length = 40) (h6 : s6.length = 40) (h7 : s7.length = 40) :
    (ptsTo ptr .full s0 ∗ ptsTo (ptr + 40#64) .full s1 ∗ ptsTo (ptr + 80#64) .full s2 ∗ ptsTo (ptr + 120#64) .full s3 ∗
      ptsTo (ptr + 160#64) .full s4 ∗ ptsTo (ptr + 200#64) .full s5 ∗ ptsTo (ptr + 240#64) .full s6 ∗ ptsTo (ptr + 280#64) .full s7) =
    ptsTo ptr .full (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) := by
  have l0 : BitVec.ofNat 64 s0.length = 40#64 := by rw [h0]
  have l1 : BitVec.ofNat 64 (s0 ++ s1).length = 80#64 := by simp [h0, h1]
  have l2 : BitVec.ofNat 64 (s0 ++ s1 ++ s2).length = 120#64 := by simp [h0, h1, h2]
  have l3 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3).length = 160#64 := by simp [h0, h1, h2, h3]
  have l4 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = 200#64 := by simp [h0, h1, h2, h3, h4]
  have l5 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = 240#64 := by simp [h0, h1, h2, h3, h4, h5]
  have l6 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length = 280#64 := by simp [h0, h1, h2, h3, h4, h5, h6]
  rw [ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6, h7]), ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4, h5]), ptsTo_append (by simp [h0, h1, h2, h3, h4]),
      ptsTo_append (by simp [h0, h1, h2, h3]), ptsTo_append (by simp [h0, h1, h2]), ptsTo_append (by simp [h0, h1]),
      l0, l1, l2, l3, l4, l5, l6]; simp only [AtomSep.sepConj_assoc]

private theorem exI {α : Type} {L : SepProp} {P : α → SepProp} {x : α} (h : L ⊢ P x) :
    L ⊢ ∃ₛ y, P y := Entails.trans h (sepExists_intro P x)

set_option maxHeartbeats 400000 in
private theorem storesOwn_to_simdBytes (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) :
    StoresOwn pl block ptr .full st ⊢
      ∃ₛ (cap0 : Nat) (buf0 : BitVec 64) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
        (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64),
        ⌜cap0 < 2 ^ 63 ∧ a0 = buf0 ++ BitVec.ofNat 64 cap0⌝ ∗
        ptsTo ptr .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
        StoresRelocInv pl block st cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold StoresOwn; apply pure_sepConj_elim_left; intro _hp320
  refine Entails.trans (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
      (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
        (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (dirOwn_to_hdrBytes block _ _ _ _)))))))) ?_
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro c7'; apply sepExists_elim; intro p7; apply sepExists_elim; intro c6'; apply sepExists_elim; intro p6
  apply sepExists_elim; intro c5'; apply sepExists_elim; intro p5; apply sepExists_elim; intro c4'; apply sepExists_elim; intro p4
  apply sepExists_elim; intro c3'; apply sepExists_elim; intro p3; apply sepExists_elim; intro c2'; apply sepExists_elim; intro p2
  apply sepExists_elim; intro c1'; apply sepExists_elim; intro p1; apply sepExists_elim; intro cap0; apply sepExists_elim; intro buf0
  have hc0_pure : DirHeapOwn block cap0 buf0 st.identityOwn ⊢ ⌜cap0 < 2 ^ 63⌝ ∗ DirHeapOwn block cap0 buf0 st.identityOwn := by
    unfold DirHeapOwn; apply pure_sepConj_elim_left; intro hp; exact pure_sepConj_intro_left hp.2.1 (pure_sepConj_intro_left hp Entails.rfl)
  refine Entails.trans (Q := DirHeapOwn block cap0 buf0 st.identityOwn ∗ ((ptsTo ptr .full (dirHdrBytes cap0 buf0 st.identityOwn.length 1#64 0) ∗
      ptsTo (ptr + 40#64) .full (dirHdrBytes c1' p1 st.identityPeers.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10) ∗
      ptsTo (ptr + 80#64) .full (dirHdrBytes c2' p2 st.signed.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15) ∗
      ptsTo (ptr + 120#64) .full (dirHdrBytes c3' p3 st.kyberOneTime.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23) ∗
      ptsTo (ptr + 160#64) .full (dirHdrBytes c4' p4 st.kyberLastResort.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26) ∗
      ptsTo (ptr + 200#64) .full (dirHdrBytes c5' p5 st.oneTime.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17) ∗
      ptsTo (ptr + 240#64) .full (dirHdrBytes c6' p6 st.sessions.length (pl.atomAddr cst8Atom.id) 8) ∗
      ptsTo (ptr + 280#64) .full (dirHdrBytes c7' p7 st.pubDir.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6)) ∗
     (DirHeapOwn block c1' p1 st.identityPeers ∗ DirHeapOwn block c2' p2 st.signed ∗
      DirHeapOwn block c3' p3 st.kyberOneTime ∗ DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
      DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir)))
    (by sep_cancel) (Entails.trans (sepConj_mono_left _ hc0_pure) ?_)
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap0
  refine Entails.trans (Q := (ptsTo ptr .full _ ∗ ptsTo (ptr + 40#64) .full _ ∗ ptsTo (ptr + 80#64) .full _ ∗ ptsTo (ptr + 120#64) .full _ ∗
      ptsTo (ptr + 160#64) .full _ ∗ ptsTo (ptr + 200#64) .full _ ∗ ptsTo (ptr + 240#64) .full _ ∗ ptsTo (ptr + 280#64) .full _) ∗
     (DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗ DirHeapOwn block c2' p2 st.signed ∗
      DirHeapOwn block c3' p3 st.kyberOneTime ∗ DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
      DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir)) (by sep_cancel) ?_
  simp only [dirHdrBytes_eq_simd]; rw [join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]
  apply exI (x := cap0); apply exI (x := buf0); iterate 24 apply exI
  refine pure_sepConj_intro_left ⟨hcap0, rfl⟩ ?_; unfold storesSimdBytes StoresRelocInv; refine sepConj_mono_right _ ?_
  apply exI (x := c1'); apply exI (x := c2'); apply exI (x := c3'); apply exI (x := c4'); apply exI (x := c5'); apply exI (x := c6'); apply exI (x := c7')
  apply exI (x := p1); apply exI (x := p2); apply exI (x := p3); apply exI (x := p4); apply exI (x := p5); apply exI (x := p6); apply exI (x := p7)
  exact pure_sepConj_intro_left ⟨hcap0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl

set_option maxHeartbeats 400000 in
private theorem storesOwn_of_simdBytes (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} (hp320 : ptr.toNat + 320 ≤ 2 ^ 64) (st : StoresState) (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128) (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    (ptsTo ptr .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
      StoresRelocInv pl block st cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ⊢ StoresOwn pl block ptr .full st := by
  unfold StoresRelocInv storesSimdBytes; simp only [AtomSep.sepExists_sepConj_right]
  iterate 14 (apply sepExists_elim; intro)
  rename_i c1' c2' c3' c4' c5' c6' c7' p1 p2 p3 p4 p5 p6 p7
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [← dirHdrBytes_eq_simd]; rw [← join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]; unfold StoresOwn; refine pure_sepConj_intro_left hp320 ?_
  refine Entails.trans (Q := (ptsTo ptr .full _ ∗ DirHeapOwn block cap0 buf0 st.identityOwn) ∗
    (ptsTo (ptr + 40#64) .full _ ∗ DirHeapOwn block c1' p1 st.identityPeers) ∗ (ptsTo (ptr + 80#64) .full _ ∗ DirHeapOwn block c2' p2 st.signed) ∗
    (ptsTo (ptr + 120#64) .full _ ∗ DirHeapOwn block c3' p3 st.kyberOneTime) ∗ (ptsTo (ptr + 160#64) .full _ ∗ DirHeapOwn block c4' p4 st.kyberLastResort) ∗
    (ptsTo (ptr + 200#64) .full _ ∗ DirHeapOwn block c5' p5 st.oneTime) ∗ (ptsTo (ptr + 240#64) .full _ ∗ DirHeapOwn block c6' p6 st.sessions) ∗
    (ptsTo (ptr + 280#64) .full _ ∗ DirHeapOwn block c7' p7 st.pubDir)) (by sep_cancel) ?_
  exact sepConj_mono (dirOwn_of_hdrBytes block (by omega)) (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega)) (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
      (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega)) (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
        (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega)) (dirOwn_of_hdrBytes block (by bv_omega))))))))

private theorem split_dir40_16_16_8 (p : BitVec 64) (a b : BitVec 128) (c : BitVec 64) :
    ptsTo p .full (dirSimdBytes a b c) =
      (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 16#64) .full (leBytes128 b) ∗ ptsTo (p + 32#64) .full (leBytes64 c)) := by
  unfold dirSimdBytes; rw [ptsTo_append (by simp), ptsTo_append (by simp),
    show BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b).length = 32#64 from rfl,
    show BitVec.ofNat 64 (leBytes128 a).length = 16#64 from rfl]; simp only [AtomSep.sepConj_assoc]

private theorem split_dir40_32_8 (p : BitVec 64) (a b : BitVec 128) (c : BitVec 64) :
    ptsTo p .full (dirSimdBytes a b c) = (ptsTo p .full (leBytes128 a ++ leBytes128 b) ∗ ptsTo (p + 32#64) .full (leBytes64 c)) := by
  unfold dirSimdBytes; rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b).length = 32#64 from rfl]

private theorem split_320_uninit_at_310 (spF : BitVec 64) :
    ptsToUninit (spF + 0x310#64) 320 =
      (ptsToUninit (spF + 0x310#64) 32 ∗ ptsToUninit (spF + 0x330#64) 8 ∗ ptsToUninit (spF + 0x338#64) 16 ∗ ptsToUninit (spF + 0x348#64) 16 ∗
        ptsToUninit (spF + 0x358#64) 8 ∗ ptsToUninit (spF + 0x360#64) 32 ∗ ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x388#64) 16 ∗
        ptsToUninit (spF + 0x398#64) 16 ∗ ptsToUninit (spF + 0x3a8#64) 8 ∗ ptsToUninit (spF + 0x3b0#64) 32 ∗ ptsToUninit (spF + 0x3d0#64) 8 ∗
        ptsToUninit (spF + 0x3d8#64) 16 ∗ ptsToUninit (spF + 0x3e8#64) 16 ∗ ptsToUninit (spF + 0x3f8#64) 8 ∗ ptsToUninit (spF + 0x400#64) 16 ∗
        ptsToUninit (spF + 0x410#64) 16 ∗ ptsToUninit (spF + 0x420#64) 8 ∗ ptsToUninit (spF + 0x428#64) 32 ∗ ptsToUninit (spF + 0x448#64) 8) := by
  have u32 : ∀ q : BitVec 64, ptsToUninit q 40 = (ptsToUninit q 32 ∗ ptsToUninit (q + 32#64) 8) := fun q => AtomSep.ptsToUninit_add (addr := q) (m := 32) (n := 8) (by decide)
  have u16 : ∀ q : BitVec 64, ptsToUninit q 40 = (ptsToUninit q 16 ∗ ptsToUninit (q + 16#64) 16 ∗ ptsToUninit (q + 32#64) 8) := fun q => by
    rw [AtomSep.ptsToUninit_add (addr := q) (m := 16) (n := 24) (by decide), AtomSep.ptsToUninit_add (addr := q + 16#64) (m := 16) (n := 8) (by decide), show (q + 16#64) + 16#64 = q + 32#64 by rw [BitVec.add_assoc]; rfl]
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x310#64) (m := 40) (n := 280) (by decide), AtomSep.ptsToUninit_add (addr := (spF + 0x310#64) + 40#64) (m := 40) (n := 240) (by decide),
      AtomSep.ptsToUninit_add (addr := ((spF + 0x310#64) + 40#64) + 40#64) (m := 40) (n := 200) (by decide), AtomSep.ptsToUninit_add (addr := (((spF + 0x310#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 160) (by decide),
      AtomSep.ptsToUninit_add (addr := ((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 120) (by decide), AtomSep.ptsToUninit_add (addr := (((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 80) (by decide),
      AtomSep.ptsToUninit_add (addr := ((((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 40) (by decide),
      u32 (spF + 0x310#64), u16 ((spF + 0x310#64) + 40#64), u32 (((spF + 0x310#64) + 40#64) + 40#64), u16 ((((spF + 0x310#64) + 40#64) + 40#64) + 40#64),
      u32 (((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64), u16 ((((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64),
      u16 (((((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64), u32 ((((((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]

private def Src7d4 (spF : BitVec 64) (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c7 : BitVec 64) : SepProp :=
  ptsTo (spF + 0x98#64) .full (leBytes64 c0) ∗ ptsTo (spF + 0xa0#64) .full (leBytes128 a1 ++ leBytes128 b1) ∗
  ptsTo (spF + 0xc0#64) .full (leBytes64 c1) ∗ ptsTo (spF + 0xc8#64) .full (leBytes128 a2) ∗ ptsTo (spF + 0xd8#64) .full (leBytes128 b2) ∗
  ptsTo (spF + 0xe8#64) .full (leBytes64 c2) ∗ ptsTo (spF + 0xf0#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x100#64) .full (leBytes128 b3) ∗
  ptsTo (spF + 0x110#64) .full (leBytes64 c3) ∗ ptsTo (spF + 0x118#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗ ptsTo (spF + 0x138#64) .full (leBytes64 c4) ∗
  ptsTo (spF + 0x140#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x150#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x160#64) .full (leBytes64 c5) ∗ ptsTo (spF + 0x1b0#64) .full (leBytes64 c7)

private def Dst844 (spF : BitVec 64) (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128)
    (c1 c2 c3 : BitVec 64) : SepProp :=
  ptsTo (spF + 0x338#64) .full (leBytes128 a1) ∗ ptsTo (spF + 0x348#64) .full (leBytes128 b1) ∗ ptsTo (spF + 0x358#64) .full (leBytes64 c1) ∗
  ptsTo (spF + 0x360#64) .full (leBytes128 a2 ++ leBytes128 b2) ∗ ptsTo (spF + 0x380#64) .full (leBytes64 c2) ∗
  ptsTo (spF + 0x388#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x398#64) .full (leBytes128 b3) ∗ ptsTo (spF + 0x3a8#64) .full (leBytes64 c3) ∗
  ptsTo (spF + 0x3b0#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗ ptsTo (spF + 0x3d8#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x3e8#64) .full (leBytes128 b5)

private def Uninit7d4 (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x338#64) 16 ∗ ptsToUninit (spF + 0x348#64) 16 ∗ ptsToUninit (spF + 0x358#64) 8 ∗ ptsToUninit (spF + 0x360#64) 32 ∗
  ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x388#64) 16 ∗ ptsToUninit (spF + 0x398#64) 16 ∗ ptsToUninit (spF + 0x3a8#64) 8 ∗
  ptsToUninit (spF + 0x3b0#64) 32 ∗ ptsToUninit (spF + 0x3d8#64) 16 ∗ ptsToUninit (spF + 0x3e8#64) 16

set_option maxHeartbeats 400000 in
private theorem step_7d4_to_844 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {spF : BitVec 64}
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128) (c0 c1 c2 c3 c4 c5 c7 : BitVec 64)
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (h20 : rb.x20 = spF + 0x310#64) (h25 : rb.x25 = spF + 0x78#64)
    (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ r : MachineRegs, r.sp = spF → r.x1 = spF + 0x310#64 → r.x2 = 320#64 →
      r.x8 = c4 → r.x9 = c0 → r.x10 = c5 → r.x11 = c7 →
      r.x19 = rb.x19 → r.x21 = rb.x21 → r.x22 = rb.x22 → r.x23 = rb.x23 →
      r.x24 = rb.x24 → r.x25 = spF + 0x78#64 → r.x29 = rb.x29 → MainSimdPreserved rb0 r →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x844#64)
        (ctx ∗ regsOwn r ∗ Src7d4 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7 ∗
          Dst844 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c1 c2 c3 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x7d4#64)
      (ctx ∗ regsOwn rb ∗ Src7d4 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7 ∗
        Uninit7d4 spF ∗ rest) post := by
  unfold Src7d4 Uninit7d4
  let rb_in : MachineRegs := { rb with sp := spF, x20 := spF + 0x310#64, x25 := spF + 0x78#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h20 h25 ⊢; rw [hsp, h20, h25]
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq; sym_steps 28
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r hr => ?_
  exact reaches_perm (hk r (by rw [hr]) (by rw [hr]) (by rw [hr]; dsimp only; decide) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
    (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
    (msp_eq hsimd (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]))) (by unfold Src7d4 Dst844; sep_perm)

set_option maxHeartbeats 400000 in
private theorem step_7d4_to_8ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {spF cstrBufPtr outPtr : BitVec 64} {outCap outLen pairsLen : Nat}
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) {rest : SepProp} {post : BitVec 64 → SepProp}
    (hspF_al : spF.toNat % 16 = 0) (hspF_ge : 16384 ≤ spF.toNat) (hspF_bnd : spF.toNat + 1152 ≤ 2 ^ 64)
    (hsp : rb.sp = spF) (h19 : rb.x19 = cstrBufPtr) (h20 : rb.x20 = spF + 0x310#64) (h21 : rb.x21 = spF + 0x1b8#64)
    (h22 : rb.x22 = spF + 0x310#64) (h23 : rb.x23 = spF + 0x78#64) (h24 : rb.x24 = BitVec.ofNat 64 pairsLen)
    (h25 : rb.x25 = spF + 0x78#64) (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb8ac : MachineRegs, rb8ac.sp = spF → rb8ac.x19 = cstrBufPtr → rb8ac.x24 = BitVec.ofNat 64 pairsLen →
      rb8ac.x25 = spF + 0x1c8#64 → rb8ac.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb8ac →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x8ac#64)
        (ctx ∗ regsOwn rb8ac ∗ StackBelow spF (mainStackRem m rstk) ∗
          ptsTo spF .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗ ptsTo (spF + 0x08#64) .full (leBytes64 outPtr) ∗
          ptsTo (spF + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗ ptsToUninit (spF + 0x18#64) 32 ∗ ptsToUninit (spF + 0x78#64) 336 ∗
          ptsTo (spF + 0x1c8#64) .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
          ptsToUninit (spF + 0x308#64) 328 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x7d4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 56 ∗
        ptsTo (spF + 0x78#64) .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
        ptsToUninit (spF + 0x1b8#64) 320 ∗ ptsToU64 (spF + 0x2f8#64) .full (BitVec.ofNat 64 outCap) ∗
        ptsToU64 (spF + 0x300#64) .full outPtr ∗ ptsToU64 (spF + 0x308#64) .full (BitVec.ofNat 64 outLen) ∗
        ptsToUninit (spF + 0x310#64) 320 ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans (cliAllLoadedCtx_to_parse deps.loadedCtx) (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_8a8 := deps.placement.hrm.no_veneers mainAtom.id 0x8a8
  set S := storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7
  have hsplit56 : ptsToUninit spF 56 = (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 16 ∗ ptsToUninit (spF + 0x18#64) 32) := by
    rw [AtomSep.ptsToUninit_add (addr := spF) (m := 8) (n := 48) (by decide), AtomSep.ptsToUninit_add (addr := spF + 0x08#64) (m := 16) (n := 32) (by decide), show (spF + 0x08#64) + 16#64 = spF + 0x18#64 by rw [BitVec.add_assoc]; rfl]
  have hsplit1b8 : ptsToUninit (spF + 0x1b8#64) 320 = (ptsToUninit (spF + 0x1b8#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 8 ∗ ptsToUninit (spF + 0x1c8#64) 304) := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 8) (n := 312) (by decide), show (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x1c0#64) (m := 8) (n := 304) (by decide), show (spF + 0x1c0#64) + 8#64 = spF + 0x1c8#64 by rw [BitVec.add_assoc]; rfl]
  have hsplit78 : ptsTo (spF + 0x78#64) .full S =
      (ptsTo (spF + 0x78#64) .full (leBytes128 a0) ∗ ptsTo (spF + 0x88#64) .full (leBytes128 b0) ∗ ptsTo (spF + 0x98#64) .full (leBytes64 c0) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 a1 ++ leBytes128 b1) ∗ ptsTo (spF + 0xc0#64) .full (leBytes64 c1) ∗
        ptsTo (spF + 0xc8#64) .full (leBytes128 a2) ∗ ptsTo (spF + 0xd8#64) .full (leBytes128 b2) ∗ ptsTo (spF + 0xe8#64) .full (leBytes64 c2) ∗
        ptsTo (spF + 0xf0#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x100#64) .full (leBytes128 b3) ∗ ptsTo (spF + 0x110#64) .full (leBytes64 c3) ∗
        ptsTo (spF + 0x118#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗ ptsTo (spF + 0x138#64) .full (leBytes64 c4) ∗
        ptsTo (spF + 0x140#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x150#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x160#64) .full (leBytes64 c5) ∗
        ptsTo (spF + 0x168#64) .full (leBytes128 a6 ++ leBytes128 b6) ∗ ptsTo (spF + 0x188#64) .full (leBytes64 c6) ∗
        ptsTo (spF + 0x190#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗ ptsTo (spF + 0x1b0#64) .full (leBytes64 c7)) := by
    dsimp only [S, storesSimdBytes]; rw [← join_8x40_ptsTo (spF + 0x78#64) rfl rfl rfl rfl rfl rfl rfl rfl,
      split_dir40_16_16_8 (spF + 0x78#64), split_dir40_32_8 ((spF + 0x78#64) + 40#64), split_dir40_16_16_8 ((spF + 0x78#64) + 80#64),
      split_dir40_16_16_8 ((spF + 0x78#64) + 120#64), split_dir40_32_8 ((spF + 0x78#64) + 160#64), split_dir40_16_16_8 ((spF + 0x78#64) + 200#64),
      split_dir40_32_8 ((spF + 0x78#64) + 240#64), split_dir40_32_8 ((spF + 0x78#64) + 280#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  rw [hsplit56, hsplit1b8, hsplit78, split_320_uninit_at_310 spF]; unfold ptsToU64
  refine reaches_perm (step_7d4_to_844 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7 hcode hspF_al hsp h20 h25 hsimd
    (rest := StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 16 ∗ ptsToUninit (spF + 0x18#64) 32 ∗
      ptsTo (spF + 0x78#64) .full (leBytes128 a0) ∗ ptsTo (spF + 0x88#64) .full (leBytes128 b0) ∗
      ptsTo (spF + 0x168#64) .full (leBytes128 a6 ++ leBytes128 b6) ∗ ptsTo (spF + 0x188#64) .full (leBytes64 c6) ∗
      ptsTo (spF + 0x190#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗
      ptsToUninit (spF + 0x1b8#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 8 ∗ ptsToUninit (spF + 0x1c8#64) 304 ∗
      ptsTo (spF + 0x2f8#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗ ptsTo (spF + 0x300#64) .full (leBytes64 outPtr) ∗
      ptsTo (spF + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗ ptsToUninit (spF + 0x310#64) 32 ∗ ptsToUninit (spF + 0x330#64) 8 ∗
      ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 8 ∗ ptsToUninit (spF + 0x400#64) 16 ∗ ptsToUninit (spF + 0x410#64) 16 ∗
      ptsToUninit (spF + 0x420#64) 8 ∗ ptsToUninit (spF + 0x428#64) 32 ∗ ptsToUninit (spF + 0x448#64) 8 ∗ rest)
    fun r hs1 hx1 hx2 hx8 hx9 hx10 hx11 hx19 hx21 hx22 hx23 hx24 hx25 hx29 hsm1 => ?_) (by unfold Src7d4 Uninit7d4; sep_perm)
  let rb_in : MachineRegs := { r with
    sp := spF, x1 := spF + 0x310#64, x2 := 320#64, x8 := c4, x9 := c0, x10 := c5, x11 := c7,
    x19 := cstrBufPtr, x21 := spF + 0x1b8#64, x22 := spF + 0x310#64, x23 := spF + 0x78#64,
    x24 := BitVec.ofNat 64 pairsLen, x25 := spF + 0x78#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : r = rb_in := by
    cases r; dsimp only [rb_in] at hs1 hx1 hx2 hx8 hx9 hx10 hx11 hx19 hx21 hx22 hx23 hx24 hx25 hx29 ⊢
    rw [hs1, hx1, hx2, hx8, hx9, hx10, hx11, hx19.trans h19, hx21.trans h21, hx22.trans h22, hx23.trans h23, hx24.trans h24, hx25, hx29.trans h29]
  rw [show regsOwn r = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq; sym_steps 25
  have hjoin310 :
      (ptsTo (spF + 0x310#64) .full (leBytes128 a0 ++ leBytes128 b0) ∗ ptsTo (spF + 0x330#64) .full (leBytes64 c0) ∗
        ptsTo (spF + 0x338#64) .full (leBytes128 a1) ∗ ptsTo (spF + 0x348#64) .full (leBytes128 b1) ∗ ptsTo (spF + 0x358#64) .full (leBytes64 c1) ∗
        ptsTo (spF + 0x360#64) .full (leBytes128 a2 ++ leBytes128 b2) ∗ ptsTo (spF + 0x380#64) .full (leBytes64 c2) ∗
        ptsTo (spF + 0x388#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x398#64) .full (leBytes128 b3) ∗ ptsTo (spF + 0x3a8#64) .full (leBytes64 c3) ∗
        ptsTo (spF + 0x3b0#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗ ptsTo (spF + 0x3d0#64) .full (leBytes64 c4) ∗
        ptsTo (spF + 0x3d8#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x3e8#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x3f8#64) .full (leBytes64 c5) ∗
        ptsTo (spF + 0x400#64) .full (leBytes128 a6) ∗ ptsTo (spF + 0x410#64) .full (leBytes128 b6) ∗ ptsTo (spF + 0x420#64) .full (leBytes64 c6) ∗
        ptsTo (spF + 0x428#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗ ptsTo (spF + 0x448#64) .full (leBytes64 c7)) = ptsTo (spF + 0x310#64) .full S := by
    dsimp only [S, storesSimdBytes]; rw [← join_8x40_ptsTo (spF + 0x310#64) rfl rfl rfl rfl rfl rfl rfl rfl,
      split_dir40_32_8 (spF + 0x310#64), split_dir40_16_16_8 ((spF + 0x310#64) + 40#64), split_dir40_32_8 ((spF + 0x310#64) + 80#64),
      split_dir40_16_16_8 ((spF + 0x310#64) + 120#64), split_dir40_32_8 ((spF + 0x310#64) + 160#64), split_dir40_16_16_8 ((spF + 0x310#64) + 200#64),
      split_dir40_16_16_8 ((spF + 0x310#64) + 240#64), split_dir40_32_8 ((spF + 0x310#64) + 280#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  have hS320 : S.length = 320 := storesSimdBytes_length ..
  have hjoin78_forget : ∀ w1c0 : BitVec 64, (ptsTo (spF + 0x78#64) .full S ∗ ptsToUninit (spF + 0x1b8#64) 8 ∗ ptsTo (spF + 0x1c0#64) .full (leBytes64 w1c0)) ⊢ |==> ptsToUninit (spF + 0x78#64) 336 := fun w1c0 => by
    have h1 := AtomSep.ptsTo_uninit_of_full (spF + 0x78#64) S; have h2 := AtomSep.ptsTo_uninit_of_full (spF + 0x1c0#64) (leBytes64 w1c0)
    rw [hS320] at h1; rw [show (leBytes64 w1c0).length = 8 from rfl] at h2
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x78#64) (m := 320) (n := 16) (by decide), show (spF + 0x78#64) + BitVec.ofNat 64 320 = spF + 0x1b8#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 8) (n := 8) (by decide), show (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 by rw [BitVec.add_assoc]; rfl]; sep_frame
  have hdst320 : (ptsToUninit (spF + 0x1c8#64) 304 ∗ ptsTo (spF + 0x2f8#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗ ptsTo (spF + 0x300#64) .full (leBytes64 outPtr)) ⊢ |==> ptsToUninit (spF + 0x1c8#64) 320 := by
    have h1 := AtomSep.ptsTo_uninit_of_full (spF + 0x2f8#64) (leBytes64 (BitVec.ofNat 64 outCap)); have h2 := AtomSep.ptsTo_uninit_of_full (spF + 0x300#64) (leBytes64 outPtr)
    rw [show (leBytes64 (BitVec.ofNat 64 outCap)).length = 8 from rfl] at h1; rw [show (leBytes64 outPtr).length = 8 from rfl] at h2
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 304) (n := 16) (by decide), show (spF + 0x1c8#64) + BitVec.ofNat 64 304 = spF + 0x2f8#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x2f8#64) (m := 8) (n := 8) (by decide), show (spF + 0x2f8#64) + 8#64 = spF + 0x300#64 by rw [BitVec.add_assoc]; rfl]; sep_frame
  refine Reaches.mono_pre (P' := (ptsTo (spF + 0x310#64) .full S ∗ ptsTo (spF + 0x78#64) .full S) ∗ _) (by unfold Src7d4 Dst844; rw [← hjoin310, hsplit78]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_focus (hjoin78_forget _) (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_focus hdst320 (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  rw [← ptsToU64_pair_eq (spF + 0x08#64), show (spF + 0x08#64) + 8#64 = spF + 0x10#64 by rw [BitVec.add_assoc]; rfl]; unfold ptsToU64
  have h1c8_bnd : (spF + 0x1c8#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x1c8 320 hspF_al hspF_ge hspF_bnd).2.2
  have h310_bnd : (spF + 0x310#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x310 320 hspF_al hspF_ge hspF_bnd).2.2
  have hmc_stk : (0 : Nat) ≤ mainStackRem m rstk := Nat.zero_le _
  have hS_len : S.length = (320#64 : BitVec 64).toNat := hS320
  sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full S deps.placement.parse.sym_memcpy))
  have hsm8ac : MainSimdPreserved rb0 rb_ret := (fun h2 h1 => mainSimdPreserved_trans h1 h2) (mainSimdPreserved_of_cs hcs) (msp_eq hsm1 rfl rfl rfl rfl rfl rfl rfl rfl)
  clear hcs; sym_open_inv as ⟨_⟩
  have hforget308 : (ptsTo (spF + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗ ptsTo (spF + 0x310#64) .full S) ⊢ |==> ptsToUninit (spF + 0x308#64) 328 := by
    have h1 := AtomSep.ptsTo_uninit_of_full (spF + 0x308#64) (leBytes64 (BitVec.ofNat 64 outLen)); have h2 := AtomSep.ptsTo_uninit_of_full (spF + 0x310#64) S
    rw [show (leBytes64 (BitVec.ofNat 64 outLen)).length = 8 from rfl] at h1; rw [hS320] at h2
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x308#64) (m := 8) (n := 320) (by decide), show (spF + 0x308#64) + 8#64 = spF + 0x310#64 by rw [BitVec.add_assoc]; rfl]; sep_frame
  refine reaches_bupd_focus hforget308 (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb8ac hrb8ac => ?_
  exact reaches_perm (hk rb8ac (by rw [hrb8ac]) (by rw [hrb8ac]) (by rw [hrb8ac]) (by rw [hrb8ac]) (by rw [hrb8ac]) (msp_inspect hsm8ac (by rw [hrb8ac]))) (by sep_perm)

/-! ## 3. Whole-`mainAtom` `Call::Keygen` `DeserHeap0` Execution (`+0x000 .. ret`) -/

private noncomputable def cliMainKeygenSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (argv0Ptr : BitVec 64)
    (addr : Address) (n : Nat) (pairs : List (BitVec 64 × List (BitVec 8)))
    (entries : FsPath → Option FsEntry) (coinsBs : List (BitVec 8)) : AbiSpec where
  stackNeed := mainStackNeed m 98304
  pre := fun rb =>
    let st' := keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n coinsBs
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
      pairs.map Prod.snd =
        [bytesOfString "keygen", bytesOfString addr.text, bytesOfString (toString n)] ∧
      (∀ a ∈ ["keygen", addr.text, toString n], PrintableAsciiArg a) ∧
      ArgvFitsInitialStack ["keygen", addr.text, toString n] ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
      ValidCliAddress addr ∧ n ≤ 100 ∧
      entries (Arm64.normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs) ∧
      coinsBs.length ≤ FILE_CAP ∧
      DirValidRead entries [] [] addressFileBytes ∧
      entries (Arm64.normalizePath "address") = none ∧
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES entries st'⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗
    CoinsGlobalsOwn pl 1#64 0 ∗ CliHwStorageInv pl ∗ openatCap ∗
    fsEntries .full entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800
  post := fun _ rbOut =>
    let st' := keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n coinsBs
    ⌜rbOut.x0 = 0#64⌝ ∗ stdoutStream [] ∗ fsEntries .full (commitStoresEntries entries st')

private #derive_abi_frames cliMainKeygenSpec

set_option maxHeartbeats 800000 in
private theorem cli_exec_main_keygen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {γ : GName}
    {rd re rp rs abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs 98304 abortEnv)
    (depsK : KeygenRunDeps onExit pl ctx γ)
    (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hblock : m.Block = MallocngBlock γ)
    (hheap_eq : ∀ pa sa, m.Heap pa sa =
      (MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗ (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)))
    (argv0Ptr : BitVec 64) (addr : Address) (n : Nat)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (entries : FsPath → Option FsEntry) (coinsBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (cliMainKeygenSpec m argv0Ptr addr n pairs entries coinsBs) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al; dsimp only [cliMainKeygenSpec]
  apply Reaches.assert_pure (φ := mainStackNeed m 98304 ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp0_bnd
  refine reaches_pure_4th fun ⟨hx0, hx1, hpairs_map, hascii, hfit,
    hargv_bnd, haddr_val, hn_le, hcoins_ent, hcoins_cap, hdir_read, haddr_none, hcommit⟩ => ?_
  have hpairs_len : pairs.length = 3 := by
    have h := congrArg List.length hpairs_map; simpa using h
  have h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen" := by
    have h := congrArg (fun l => l[0]?) hpairs_map
    simp [List.getElem?_eq_getElem (by omega : 0 < pairs.length)] at h; exact h
  have h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addr.text := by
    have h := congrArg (fun l => l[1]?) hpairs_map
    simp [List.getElem?_eq_getElem (by omega : 1 < pairs.length)] at h; exact h
  have h2_bs : (pairs[2]'(by omega)).2 = bytesOfString (toString n) := by
    have h := congrArg (fun l => l[2]?) hpairs_map
    simp [List.getElem?_eq_getElem (by omega : 2 < pairs.length)] at h; exact h
  let ctx' : SepProp := ctx ∗ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs
  have hctx'_left : ctx' ⊢ ctx := sepConj_elim_left _ _
  have deps' : MainCalleeDeps onExit pl ctx' m rd re rp rs 98304 abortEnv :=
    mainCalleeDeps_mono_ctx hctx'_left deps
  have hctx_argv : ctx' ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs := sepConj_elim_right _ _
  have hcode : ctx' ⊢ CodeAtomLoaded mainAtom pl := deps'.mainCode
  have hmc_ctx : ctx' ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_parse deps'.loadedCtx) (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_7ac := deps'.placement.hrm.no_veneers mainAtom.id 0x7ac
  have hven_7d0 := deps'.placement.hrm.no_veneers mainAtom.id 0x7d0
  have haddr_parse := parseCliAddress_validCliAddress haddr_val
  have hn_parse := parseU32DecimalBytes_toString_le_100 hn_le
  set meName := bytesOfString addr.name
  set meDev := BitVec.ofNat 8 addr.device
  set st' := keygenStoresFinal meName meDev n coinsBs
  have hphys_p : 4 * IO_STEP_PHYS ≤ 2 ^ 30 := by decide
  have hslots_p : 4 * IO_STEP_SLOTS ≤ 130800 := by decide
  refine reaches_perm (main_parse_keygen_ok deps' (rb0 := rb0) (argv0Ptr := argv0Ptr)
    addr.text (toString n) meName meDev (BitVec.ofNat 32 n)
    (pairs := pairs) (physAvail := 2 ^ 30) (slotsAvail := 130800)
    (rest := CoinsGlobalsOwn pl 1#64 0 ∗ CliHwStorageInv pl ∗ openatCap ∗
      fsEntries .full entries ∗ stdoutStream [])
    (postRes := fun rbOut => ⌜rbOut.x0 = 0#64⌝ ∗ stdoutStream [] ∗
      fsEntries .full (commitStoresEntries entries st'))
    hsp0_al hsp0_bnd hx0 hx1 hpairs_len h0_bs h1_bs h2_bs hascii hfit hargv_bnd hctx_argv
    haddr_parse hn_parse hphys_p hslots_p
    fun cstrBufPtr strBufPtr strCap pa1 sa1 rb550 hpa1 hsa1 hs5 h29_5 h19_5 h20_5 h23_5 h24_5 hsm5 => ?_)
    (by dsimp only [ctx']; sep_perm)
  have hphys_pp : 2 * IO_CALL_PHYS ≤ pa1 := by
    have : 4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS ≤ 2 ^ 30 := by decide
    omega
  have hslots_pp : 2 * IO_CALL_SLOTS ≤ sa1 := by
    have : 4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS ≤ 130800 := by decide
    omega
  refine reaches_perm (main_postparse_keygen_ok deps' (rb0 := rb0) (rb550 := rb550)
    (cstrBufPtr := cstrBufPtr) (strBufPtr := strBufPtr) (strCap := strCap)
    (pa0 := pa1) (sa0 := sa1) (meName := meName) (meDev := meDev) (n := BitVec.ofNat 32 n)
    (entries := entries) (coinsBs := coinsBs) (pairs := pairs)
    (rest := CliHwStorageInv pl ∗ stdoutStream [])
    (postRes := fun rbOut => ⌜rbOut.x0 = 0#64⌝ ∗ stdoutStream [] ∗
      fsEntries .full (commitStoresEntries entries st'))
    hsp0_al hsp0_bnd (by omega) (by omega) hphys_pp hslots_pp hcoins_ent hcoins_cap
    hs5 h29_5 h19_5 h20_5 h23_5 h24_5 hsm5
    fun pa2 sa2 cPtr w40 w48 w58 rb7ac hpa2 hsa2 hs7 a0 a1 a2 a3 a4 a19 a20 a22 a23 a24 a29 hsm7 => ?_)
    (by sep_perm)
  -- Enter `DeserHeap0` at `mainAtom + 0x7ac`
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m 98304 hsp0_al hsp0_bnd
  set spF := rb0.sp - 1248#64
  have hp_kg : KEYGEN_POOL_PHYS ≤ pa2 := by
    have : 4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + KEYGEN_POOL_PHYS ≤ 2 ^ 30 := by decide
    omega
  have hs_kg : KEYGEN_POOL_SLOTS ≤ sa2 := by
    have : 4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + KEYGEN_POOL_SLOTS ≤ 130800 := by decide
    omega
  rw [hheap_eq pa2 sa2]
  refine reaches_ent1 (enter_deserHeap0_keygen γ pl hp_kg hs_kg)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨gid0, ma0, m0⟩
  set paFloor := pa2 - KEYGEN_POOL_PHYS
  set saFloor := sa2 - KEYGEN_POOL_SLOTS
  -- Call `MainRunKeygenTop.cli_run_keygen_deser_atom_ok` (`+0x7ac -> +0x7b0`)
  have hrun_stk : 98304 ≤ mainStackRem m 98304 := by dsimp [mainStackRem]; omega
  have hsret_bnd : (spF + 0x1b8#64).toNat + 344 ≤ 2 ^ 64 := (spF_off_props 0x1b8 344 hspF_al hspF_ge hspF_bnd).2.2
  have hst_bnd : (spF + 0x310#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x310 320 hspF_al hspF_ge hspF_bnd).2.2
  have hin_bnd : (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by decide
  have hmeName_le : meName.length ≤ 8180 := by
    have h36 : addr.name.toList.length = 36 := isAciUuid_length haddr_val.1
    dsimp only [meName, bytesOfString]
    simp only [List.length_map]
    omega
  have hrem_p : poolAllocPhys 7 + PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ KEYGEN_REM_PHYS := by
    have htot : poolAllocPhys 7 + PRELUDE_POOL_PHYS + 100 * ITER_POOL_PHYS +
        KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_PHYS ≤ KEYGEN_REM_PHYS := by decide
    have hiter : n * ITER_POOL_PHYS ≤ 100 * ITER_POOL_PHYS := Nat.mul_le_mul_right _ hn_le
    omega
  have hrem_s : poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ KEYGEN_REM_SLOTS6400 := by
    have htot : poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + 100 * ITER_POOL_SLOTS6400 +
        KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_SLOTS6400 ≤ KEYGEN_REM_SLOTS6400 := by decide
    have hiter : n * ITER_POOL_SLOTS6400 ≤ 100 * ITER_POOL_SLOTS6400 := Nat.mul_le_mul_right _ hn_le
    omega
  have hrun_call := AbiCallOk.mono_ctx hctx'_left
    (cli_run_keygen_deser_atom_ok depsK deps.placement hplK deps.loadedCtx hctxK deps.runtimeCtx hntt
      (spF + 0x1b8#64) (spF + 0x78#64) (spF + 0x310#64) 1#64 cPtr .full .full .discarded
      entries meName meDev n [] coinsBs gid0 ma0 m0 paFloor saFloor KEYGEN_REM_PHYS KEYGEN_REM_SLOTS6400)
  rw [hblock]
  have hpts_nil : (emp : SepProp) = ptsTo 1#64 .full [] := (AtomSep.ptsTo_nil 1#64 .full).symm
  let rb_in : MachineRegs := { rb7ac with
    sp := spF, x0 := spF + 0x1b8#64, x1 := spF + 0x78#64, x2 := spF + 0x310#64,
    x3 := 1#64, x4 := 0#64, x19 := cstrBufPtr, x20 := spF + 0x310#64, x22 := spF + 0x310#64,
    x23 := spF + 0x78#64, x24 := BitVec.ofNat 64 pairs.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb7ac = rb_in := by
    cases rb7ac
    dsimp only [rb_in] at hs7 a0 a1 a2 a3 a4 a19 a20 a22 a23 a24 a29 ⊢
    rw [hs7, a0, a1, a2, a3, a4, a19, a20, a22, a23, a24, a29]
  rw [show regsOwn rb7ac = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  refine Reaches.mono_pre (P' := ptsTo 1#64 .full [] ∗ _)
    (by rw [← hpts_nil, AtomSep.emp_sepConj]; exact Entails.rfl) ?_
  sym_call hrun_call
  have hsm7b0 := mainSimdPreserved_step hsm7 hcs; clear hcs
  -- Unpack `CliRunResultOwn` (`some (st', [])`) and execute `+0x7b0 .. +0x8ac`
  dsimp only [CliRunResultOwn]; sym_open_inv as ⟨_⟩
  rw [show (spF + 0x1b8#64) + 320#64 = spF + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_ent1 (rustVecU8Own_to_vecHeapOwn (MallocngBlock γ) (spF + 0x2f8#64) [])
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨outCap, outPtr, _, _⟩
  refine reaches_ent1 (storesOwn_to_simdBytes pl (MallocngBlock γ) (spF + 0x1b8#64) st')
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, buf0, a0_s, b0_s, a1_s, b1_s, a2_s, b2_s, a3_s, b3_s, a4_s, b4_s,
    a5_s, b5_s, a6_s, b6_s, a7_s, b7_s, c0_s, c1_s, c2_s, c3_s, c4_s, c5_s, c6_s, c7_s, hc0_63, ha0_eq⟩
  set S := storesSimdBytes a0_s b0_s a1_s b1_s a2_s b2_s a3_s b3_s a4_s b4_s a5_s b5_s a6_s b6_s a7_s b7_s
    c0_s c1_s c2_s c3_s c4_s c5_s c6_s c7_s
  have hS_head : S = leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ (leBytes128 b0_s ++ leBytes64 c0_s ++
      (dirSimdBytes a1_s b1_s c1_s ++ dirSimdBytes a2_s b2_s c2_s ++ dirSimdBytes a3_s b3_s c3_s ++
        dirSimdBytes a4_s b4_s c4_s ++ dirSimdBytes a5_s b5_s c5_s ++ dirSimdBytes a6_s b6_s c6_s ++
        dirSimdBytes a7_s b7_s c7_s))) := by
    dsimp only [S, storesSimdBytes, dirSimdBytes]; rw [ha0_eq, AtomSep.Pure.leBytes128_append]; simp only [List.append_assoc]
  have hsplit_head : ptsTo (spF + 0x1b8#64) .full S =
      (ptsTo (spF + 0x1b8#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗ ptsTo ((spF + 0x1b8#64) + 8#64) .full
        (leBytes64 buf0 ++ (leBytes128 b0_s ++ leBytes64 c0_s ++ (dirSimdBytes a1_s b1_s c1_s ++
          dirSimdBytes a2_s b2_s c2_s ++ dirSimdBytes a3_s b3_s c3_s ++ dirSimdBytes a4_s b4_s c4_s ++
          dirSimdBytes a5_s b5_s c5_s ++ dirSimdBytes a6_s b6_s c6_s ++ dirSimdBytes a7_s b7_s c7_s)))) := by
    rw [hS_head, ptsTo_append (by simp [dirSimdBytes]),
      show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap0)).length = 8#64 from rfl]
  rw [hsplit_head]; sym_steps 2; sym_branch hbr_ok
  · simp only [beq_iff_eq] at hbr_ok; exact absurd hbr_ok (ofNat_add_one_ne_zero hc0_63)
  · refine Reaches.mono_pre (P' := ptsTo (spF + 0x1b8#64) .full S ∗ _)
      (by rw [hsplit_head]; sep_frame; exact Entails.rfl) ?_
    have hjoin78_320 : ptsToUninit (spF + 0x78#64) 320 = (ptsToUninit (spF + 0x78#64) 56 ∗ ptsToUninit (spF + 0xb0#64) 264) := by
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x78#64) (m := 56) (n := 264) (by decide),
          show (spF + 0x78#64) + BitVec.ofNat 64 56 = spF + 0xb0#64 by rw [BitVec.add_assoc]; rfl]
    refine Reaches.mono_pre (P' := ptsToUninit (spF + 0x78#64) 320 ∗ _)
      (by rw [hjoin78_320]; sep_frame; exact Entails.rfl) ?_
    have h78_bnd : (spF + 0x78#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x78 320 hspF_al hspF_ge hspF_bnd).2.2
    have h1b8_bnd : (spF + 0x1b8#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x1b8 320 hspF_al hspF_ge hspF_bnd).2.2
    have hmc_stk : (0 : Nat) ≤ mainStackRem m 98304 := Nat.zero_le _
    have hS_len : S.length = (320#64 : BitVec 64).toNat := storesSimdBytes_length ..
    have hcode_mc : (ctx' ∗ ptsTo cPtr .discarded (coinsBs.take (Nat.min (keygenCoinsOff n) coinsBs.length))) ⊢
        CodeAtomLoaded mainAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
    have hmc_ctx2 : (ctx' ∗ ptsTo cPtr .discarded (coinsBs.take (Nat.min (keygenCoinsOff n) coinsBs.length))) ⊢
        CodeAtomLoaded memcpyAtom pl := Entails.trans (sepConj_elim_left _ _) hmc_ctx
    sym_steps 5; sym_call (AbiCallOk.mono_ctx hmc_ctx2 (memcpy_uninit_sym_ok .full S deps'.placement.parse.sym_memcpy))
    have hsm7d4 := mainSimdPreserved_step hsm7b0 hcs; clear hcs; sym_open_inv as ⟨_⟩
    refine reaches_bupd_focus (show ptsTo (spF + 0x1b8#64) .full S ⊢ |==> ptsToUninit (spF + 0x1b8#64) 320 by
        have h := AtomSep.ptsTo_uninit_of_full (spF + 0x1b8#64) S; rwa [storesSimdBytes_length ..] at h)
      (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb7d4 hrb7d4 => ?_
    rw [show (spF + 0x2f8#64) + 8#64 = spF + 0x300#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 0x2f8#64) + 16#64 = spF + 0x308#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_perm (step_7d4_to_8ac (rb := rb7d4) (spF := spF) (outPtr := outPtr) (outCap := outCap)
      (outLen := ([] : List (BitVec 8)).length) (pairsLen := pairs.length)
      deps' a0_s b0_s a1_s b1_s a2_s b2_s a3_s b3_s a4_s b4_s a5_s b5_s a6_s b6_s a7_s b7_s
      c0_s c1_s c2_s c3_s c4_s c5_s c6_s c7_s
      (rest := ptsTo (spF + 0x38#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗
        ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗ ptsTo (spF + 0x50#64) .full (leBytes64 1#64) ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x450#64) 48 ∗
        StoresRelocInv pl (MallocngBlock γ) st' cap0 buf0 a0_s b0_s a1_s b1_s a2_s b2_s a3_s b3_s a4_s b4_s a5_s b5_s a6_s b6_s a7_s b7_s
          c0_s c1_s c2_s c3_s c4_s c5_s c6_s c7_s ∗
        VecHeapOwn (MallocngBlock γ) outCap outPtr [] ∗ readSavedFrame rb0 ∗ RustVecU8Buf (MallocngBlock γ) 0 1#64 [] ∗
        ptsTo 1#64 .full [] ∗
        ptsTo cPtr .discarded (coinsBs.take (Nat.min (keygenCoinsOff n) coinsBs.length)) ∗
        CoinsState pl .discarded
          (cPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) coinsBs.length))
          (coinsBs.drop (keygenCoinsOff n)) ∗
        CliHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl ∗
        MainCstrBufOwn (MallocngBlock γ) cstrBufPtr pairs ∗ openatCap ∗ fsEntries .full entries ∗ stdoutStream [] ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (KEYGEN_REM_PHYS - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
          (KEYGEN_REM_SLOTS6400 - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400))
      hspF_al hspF_ge hspF_bnd (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4])
      (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4])
      (msp_inspect hsm7d4 (by rw [hrb7d4]))
      fun rb8ac hs8 h19_8 h24_8 h25_8 h29_8 hsm8 => ?_) (by sep_perm)
    -- Repack `StoresOwn` at `spF + 0x1c8` and call `MainExecCommitPool.stores_commit_deserHeap0_ok`
    have h1c8_320 : (spF + 0x1c8#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x1c8 320 hspF_al hspF_ge hspF_bnd).2.2
    refine reaches_ent1 (storesOwn_of_simdBytes pl (MallocngBlock γ) h1c8_320 st' cap0 buf0
      a0_s b0_s a1_s b1_s a2_s b2_s a3_s b3_s a4_s b4_s a5_s b5_s a6_s b6_s a7_s b7_s
      c0_s c1_s c2_s c3_s c4_s c5_s c6_s c7_s) (by sep_frame; exact Entails.rfl) ?_
    have hforget_slots : (ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit (spF + 0x450#64) 48) ⊢
        |==> (ptsToUninit (spF + 0x40#64) 16 ∗ ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x450#64) 8 ∗
          ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ptsToUninit (spF + 0x470#64) 16) := by
      have u40 := AtomSep.ptsTo_uninit_of_full (spF + 0x40#64) (leBytes64 w40)
      have u48 := AtomSep.ptsTo_uninit_of_full (spF + 0x48#64) (leBytes64 w48)
      have u58 := AtomSep.ptsTo_uninit_of_full (spF + 0x58#64) (leBytes64 w58)
      rw [show (leBytes64 w40).length = 8 from rfl] at u40
      rw [show (leBytes64 w48).length = 8 from rfl] at u48
      rw [show (leBytes64 w58).length = 8 from rfl] at u58
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x40#64) (m := 8) (n := 8) (by decide),
          show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x450#64) (m := 8) (n := 40) (by decide),
          show (spF + 0x450#64) + 8#64 = (rb0.sp - 96#64) - 0x28#64 by dsimp [spF]; bv_omega,
          AtomSep.ptsToUninit_add (addr := (rb0.sp - 96#64) - 0x28#64) (m := 24) (n := 16) (by decide),
          show ((rb0.sp - 96#64) - 0x28#64) + BitVec.ofNat 64 24 = spF + 0x470#64 by dsimp [spF]; bv_omega]; sep_frame
    refine reaches_bupd_focus hforget_slots (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
    obtain ⟨hdir_le, hshort⟩ := keygenStoresFinal_dir_le_and_short meName meDev hn_le coinsBs
    have hcom_p : totalStoresEntries st' * COMMIT_POOL_ENTRY_PHYS ≤
        KEYGEN_REM_PHYS - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS := by
      have htot : poolAllocPhys 7 + PRELUDE_POOL_PHYS + 100 * ITER_POOL_PHYS +
          KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_PHYS ≤ KEYGEN_REM_PHYS := by decide
      have hiter : n * ITER_POOL_PHYS ≤ 100 * ITER_POOL_PHYS := Nat.mul_le_mul_right _ hn_le
      have hcm : totalStoresEntries st' * COMMIT_POOL_ENTRY_PHYS ≤
          KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_PHYS := Nat.mul_le_mul_right _ hcommit.1
      omega
    have hcom_s : totalStoresEntries st' * COMMIT_POOL_ENTRY_SLOTS6400 ≤
        KEYGEN_REM_SLOTS6400 - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400 := by
      have htot : poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + 100 * ITER_POOL_SLOTS6400 +
          KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_SLOTS6400 ≤ KEYGEN_REM_SLOTS6400 := by decide
      have hiter : n * ITER_POOL_SLOTS6400 ≤ 100 * ITER_POOL_SLOTS6400 := Nat.mul_le_mul_right _ hn_le
      have hcm : totalStoresEntries st' * COMMIT_POOL_ENTRY_SLOTS6400 ≤
          KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_SLOTS6400 := Nat.mul_le_mul_right _ hcommit.1
      omega
    have hpool' : KeygenPoolContracts onExit pl ctx' γ :=
      { rust_alloc_ok := fun a b c d e f g h => AbiCallOk.mono_ctx hctx'_left (depsK.pool.rust_alloc_ok a b c d e f g h)
        rust_realloc_ok := fun a b c d e f g h i j k => AbiCallOk.mono_ctx hctx'_left (depsK.pool.rust_realloc_ok a b c d e f g h i j k)
        rust_dealloc_ok := fun a b c d e f g h i => AbiCallOk.mono_ctx hctx'_left (depsK.pool.rust_dealloc_ok a b c d e f g h i)
        grow_one_dir_entry_fresh_ok := fun a b c d e f g h i => AbiCallOk.mono_ctx hctx'_left (depsK.pool.grow_one_dir_entry_fresh_ok a b c d e f g h i)
        grow_one_dir_entry_grow_ok := fun a b c d e f g h i j k => AbiCallOk.mono_ctx hctx'_left (depsK.pool.grow_one_dir_entry_grow_ok a b c d e f g h i j k)
        str_to_owned_ok := fun a b c d e f g h i j k => AbiCallOk.mono_ctx hctx'_left (depsK.pool.str_to_owned_ok a b c d e f g h i j k)
        dir_put_string_ok := fun a b c d e f g h i j k l m n o => AbiCallOk.mono_ctx hctx'_left (depsK.pool.dir_put_string_ok a b c d e f g h i j k l m n o)
        dir_put_str_ok := fun a b c d e f g h i j k l m n o p => AbiCallOk.mono_ctx hctx'_left (depsK.pool.dir_put_str_ok a b c d e f g h i j k l m n o p)
        decimal_ok := fun a b c d e f g h i => AbiCallOk.mono_ctx hctx'_left (depsK.pool.decimal_ok a b c d e f g h i)
        path_ok := fun a b c d e f g h i j k l m n => AbiCallOk.mono_ctx hctx'_left (depsK.pool.path_ok a b c d e f g h i j k l m n)
        address_text_ok := fun a b c d e f g h i j k l => AbiCallOk.mono_ctx hctx'_left (depsK.pool.address_text_ok a b c d e f g h i j k l)
        slice_concat2_ok := fun a b c d e f g h i j k l m n o p => AbiCallOk.mono_ctx hctx'_left (depsK.pool.slice_concat2_ok a b c d e f g h i j k l m n o p)
        do_reserve_fresh_u8_ok := fun a b c d e f g h i j k => AbiCallOk.mono_ctx hctx'_left (depsK.pool.do_reserve_fresh_u8_ok a b c d e f g h i j k)
        do_reserve_grow_u8_ok := fun a b c d e f g h i j k l m => AbiCallOk.mono_ctx hctx'_left (depsK.pool.do_reserve_grow_u8_ok a b c d e f g h i j k l m)
        kem_pub_key_len_ok := AbiCallOk.mono_ctx hctx'_left depsK.pool.kem_pub_key_len_ok
        kem_pub_deserialize_ok := fun a b c d e f g h i j k => AbiCallOk.mono_ctx hctx'_left (depsK.pool.kem_pub_deserialize_ok a b c d e f g h i j k)
        kem_pub_serialize_ok := fun a b c d e f g h i j => AbiCallOk.mono_ctx hctx'_left (depsK.pool.kem_pub_serialize_ok a b c d e f g h i j)
        write_file_ok := fun a b c d e f g => AbiCallOk.mono_ctx hctx'_left (depsK.pool.write_file_ok a b c d e f g) }
    have hsp0_65k : 65536 ≤ rb0.sp.toNat := by
      unfold mainStackNeed at hsp0_bnd; omega
    have hstk_32k : 32768 ≤ mainStackRem m 98304 := by dsimp [mainStackRem]; omega
    have hcommit_ra := stores_commit_deserHeap0_ok hpool' deps'.placement deps'.loadedCtx deps'.mainCode deps'.runtimeCtx
      rb0 rb8ac cstrBufPtr pairs.length entries st' gid0 ma0 m0 paFloor saFloor
      (KEYGEN_REM_PHYS - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
      (KEYGEN_REM_SLOTS6400 - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400)
      (mainStackRem m 98304) hsp0_al hsp0_65k hstk_32k hcommit hdir_le hshort hcom_p hcom_s
      hs8 h19_8 h24_8 h25_8 h29_8 hsm8
    dsimp only at hcommit_ra
    refine Reaches.trans (Reaches.mono_pre (by sep_perm)
      (Reaches.frame_left
        (ctx' ∗ ptsTo spF .full (leBytes64 (BitVec.ofNat 64 ([] : List (BitVec 8)).length)) ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 outPtr) ∗
          ptsTo (spF + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗
          ptsTo (spF + 0x38#64) .full (leBytes64 0#64) ∗
          ptsTo (spF + 0x50#64) .full (leBytes64 1#64) ∗
          ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x78#64) 336 ∗
          ptsToUninit (spF + 0x308#64) 328 ∗ ptsToUninit (spF + 0x450#64) 8 ∗ ptsToUninit (spF + 0x470#64) 16 ∗
          VecHeapOwn (MallocngBlock γ) outCap outPtr [] ∗ readSavedFrame rb0 ∗
          RustVecU8Buf (MallocngBlock γ) 0 1#64 [] ∗ ptsTo 1#64 .full [] ∗
          ptsTo cPtr .discarded (coinsBs.take (Nat.min (keygenCoinsOff n) coinsBs.length)) ∗
          CoinsState pl .discarded
            (cPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) coinsBs.length))
            (coinsBs.drop (keygenCoinsOff n)) ∗
          CliHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl ∗
          MainCstrBufOwn (MallocngBlock γ) cstrBufPtr pairs ∗ stdoutStream [])
        hcommit_ra)) ?_
    intro pc'
    refine Reaches.mono_pre
      (P' := ⌜pc' = pl.atomAddr mainAtom.id + 0xf74#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hpc' => ?_)
    subst hpc'
    sym_open_inv as ⟨rbF74, _, hsF, h19F, h22F, h24F, h29F, hsmF⟩
    -- Exit `DeserHeap0` back into `m.Heap paFloor saFloor` and run `main_post_commit_stdout_ok`
    refine reaches_ent1 (exit_deserHeap0 γ pl gid0 ma0 m0 paFloor saFloor _ _)
      (by sep_frame; exact Entails.rfl) ?_
    have hj1064 : ptsToUninit (spF + 0x58#64) 1064 =
        (ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x78#64) 336 ∗
          ptsToUninit (spF + 0x1c8#64) 320 ∗ ptsToUninit (spF + 0x308#64) 328 ∗ ptsToUninit (spF + 0x450#64) 8 ∗
          ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ptsToUninit (spF + 0x470#64) 16) := by
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 1056) (by decide), show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 24) (n := 1032) (by decide), show (spF + 0x60#64) + BitVec.ofNat 64 24 = spF + 0x78#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x78#64) (m := 336) (n := 696) (by decide), show (spF + 0x78#64) + BitVec.ofNat 64 336 = spF + 0x1c8#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 320) (n := 376) (by decide), show (spF + 0x1c8#64) + BitVec.ofNat 64 320 = spF + 0x308#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x308#64) (m := 328) (n := 48) (by decide), show (spF + 0x308#64) + BitVec.ofNat 64 328 = spF + 0x450#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x450#64) (m := 8) (n := 40) (by decide), show (spF + 0x450#64) + 8#64 = (rb0.sp - 96#64) - 0x28#64 by dsimp [spF]; bv_omega,
          AtomSep.ptsToUninit_add (addr := (rb0.sp - 96#64) - 0x28#64) (m := 24) (n := 16) (by decide), show ((rb0.sp - 96#64) - 0x28#64) + BitVec.ofNat 64 24 = spF + 0x470#64 by dsimp [spF]; bv_omega]
    have hpost_ok := main_post_commit_stdout_ok (rb := rbF74) (cstrBufPtr := cstrBufPtr)
      (outPtr := outPtr) (stdinPtr := 1#64) (outCap := outCap) (stdinCap := 0)
      (pa := paFloor) (sa := saFloor) (out := []) (prevOut := []) (stdinBs := []) (pairs := pairs)
      (rest := ptsTo 1#64 .full [] ∗
        ptsTo cPtr .discarded (coinsBs.take (Nat.min (keygenCoinsOff n) coinsBs.length)) ∗
        CoinsState pl .discarded
          (cPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) coinsBs.length))
          (coinsBs.drop (keygenCoinsOff n)) ∗
        CliHwStorageInv pl ∗ openatCap ∗ fsEntries .full (commitStoresEntries entries st'))
      deps' hsp0_al hsp0_bnd (hpairs_len ▸ (by decide : 3 ≤ 2048))
        (Nat.pow_pos (by decide : 0 < 2)) hsF h19F h22F h24F h29F hsmF
      (fun pa' rb' _ hr0 =>
        pure_sepConj_intro_left hr0 (by
          simp only [List.append_nil]
          exact sepConj_mono_right _
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_right _ _)
                (Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans (sepConj_elim_right _ _)
                    (Entails.trans (sepConj_elim_right _ _)
                      (sepConj_elim_right _ _))))))))
    rw [hblock, hheap_eq paFloor saFloor] at hpost_ok
    exact reaches_perm hpost_ok (by rw [hj1064]; sep_perm)

/-! ## 4. Whole-Process `main_keygen_exec_core` & Link-Level `KeygenRunDeps` Assembly -/

private theorem vacuous_cliRun_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rstk : Nat)
    (sr cp sp ip np : BitVec 64) (di df dt : Dfrac) (ent : FsPath → Option FsEntry)
    (c : LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliCallVal) (st : StoresState)
    (inp tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err)
        (fun _ => 0) (fun _ => 0) rstk emp sr cp sp ip np di df dt ent c st inp tp pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [cliRunSpec]
  exact reaches_pure_4th fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _, _⟩ =>
    False.elim hf

private theorem pers_sepConj_intro {C A B : SepProp} [SepPersistent C]
    (ha : C ⊢ A) (hb : C ⊢ B) : C ⊢ A ∗ B :=
  Entails.trans (by rw [← pers_dup C]; exact Entails.rfl) (sepConj_mono ha hb)

private theorem build_keygenRunDeps_of_nonProtocol
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hnonProto : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut0 : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hprotoCore0 : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (hprotoCodecsCore0 : LoadedCtx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hprotoExtra0 : LoadedCtx ⊢ ProtocolExtraCtx pl)
    (hkgPrim0 : LoadedCtx ⊢ KeygenCryptoPrimaryCtx pl)
    (hprotoK0 : LoadedCtx ⊢ ProtocolKeygenLoadedCtx pl)
    (hcliK0 : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (i : Inputs) (P : Outcome → Prop) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    KeygenRunDeps onExit pl mainCtx γ := by
  intro onExit m mainCtx
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  let auxvPtr := execveAuxvPtr sp0 (cliInputs0 i)
  let auxvPairs := transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr
  let randPtr := transparentRandomAddr (cliInputs0 i)
  let rand16 := (cliInputs0 i).init.auxv.randomBytes
  have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hnonProto
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx (m := m)
  have hlog : mainCtx ⊢ MaxLogOffCtx pl := mainCtx_to_maxLogOff (m := m)
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (nonProtocol_to_core hnp)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := nonProtocol_to_cliAll hnp
  have hctxP : mainCtx ⊢ CliParseLoadedCtx pl := cliAllLoadedCtx_to_parse hcli_ctx
  have hctxS : mainCtx ⊢ CliStoresLoadedCtx pl := cliAllLoadedCtx_to_stores hcli_ctx
  have hdirPut : mainCtx ⊢ CliStoresDirPutCtx pl := Entails.trans hload_proj hdirPut0
  have hrm_ctx : mainCtx ⊢ CliMainCoreLoadedCtx pl := cliAllLoadedCtx_to_mainCore hcli_ctx
  have hio_ctx : mainCtx ⊢ IoLoadedCtx pl :=
    Entails.trans hrm_ctx (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hcoins_ctx : mainCtx ⊢ CoinsCodeCtx pl :=
    Entails.trans hrm_ctx (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hcliK_ctx : mainCtx ⊢ CliKeygenLoadedCtx pl := Entails.trans hload_proj hcliK0
  have hprotoCore : mainCtx ⊢ ProtocolCoreCtx pl := Entails.trans hload_proj hprotoCore0
  have hprotoCodecsCore : mainCtx ⊢ ProtocolCodecsCoreNoTryFromCtx pl :=
    Entails.trans hload_proj hprotoCodecsCore0
  have hprotoExtra : mainCtx ⊢ ProtocolExtraCtx pl := Entails.trans hload_proj hprotoExtra0
  have hprotoK_ctx : mainCtx ⊢ ProtocolKeygenLoadedCtx pl := Entails.trans hload_proj hprotoK0
  have hcfull : mainCtx ⊢ CryptoFullLoadedCtx pl := nonProtocol_to_cryptoFull hnp
  have hsym_ctx : mainCtx ⊢ CryptoSymLoadedCtx pl := Entails.trans hcfull (cryptoFullLoadedCtx_sym pl)
  have haes_ctx : mainCtx ⊢ AesLoadedCtx pl :=
    Entails.trans hsym_ctx (by unfold CryptoSymLoadedCtx; sep_cancel)
  have hcomp512_ctx : mainCtx ⊢ Compress512Ctx pl :=
    Entails.trans hsym_ctx (by unfold CryptoSymLoadedCtx; sep_cancel)
  have hc25519_ctx : mainCtx ⊢ Curve25519LoadedCtx pl :=
    Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)
  have hmlkem_ctx : mainCtx ⊢ MlKemLoadedCtx pl :=
    Entails.trans hcfull (cryptoFullLoadedCtx_mlkem pl)
  have hkgPrim : mainCtx ⊢ KeygenCryptoPrimaryCtx pl := Entails.trans hload_proj hkgPrim0
  have hkgCrypto : mainCtx ⊢ KeygenCryptoLoadedCtx pl := by
    unfold KeygenCryptoLoadedCtx
    exact pers_sepConj_intro hkgPrim (pers_sepConj_intro hcoins_ctx
      (pers_sepConj_intro haes_ctx (pers_sepConj_intro hcomp512_ctx
        (pers_sepConj_intro hc25519_ctx (pers_sepConj_intro hprotoExtra hrt_ctx)))))
  have hpoolCtx : mainCtx ⊢ deserPoolCtx muslDeps auxvPtr auxvPairs randPtr rand16 0#8 := hm_ctx
  have hhwcap := cli_getauxval_hwcap_callee_auxv_of_nonProtocol (onExit := onExit) (phnum := phnum)
    hpl.full i sp0 hnp
    (Entails.trans hpoolCtx (by unfold deserPoolCtx MallocngCodeRodataCtx; sep_cancel))
  have hpool : KeygenPoolContracts onExit pl mainCtx γ :=
    keygen_pool_contracts_of_parts hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
      hpl.full.runtime hpl.cliAll.parse hpl.cliAll.stores hctxP hctxS hrt_ctx hm_ctx
      (grow_one_dir_entry_fresh_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hctxP hrt_ctx hm_ctx)
      (grow_one_dir_entry_grow_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hctxP hrt_ctx hm_ctx)
      (str_to_owned_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hctxP hrt_ctx hm_ctx)
      (dir_put_string_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hpl.cliAll.stores hpl.cliAll.storesDrop hctxP hdirPut hrt_ctx hm_ctx)
      (dir_put_str_deser_atom_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.cliAll.parse hpl.cliAll.stores hpl.cliAll.storesDrop hctxP hctxS hdirPut hrt_ctx hm_ctx)
      (kem_public_key_length_sym_ok hpl.full.protocolFull.core hprotoCore)
      (fun pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes =>
        write_file_ok_sym_ok pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes hpl.cliAll.io hio_ctx)
  have hproto : ProtocolKeygenContracts onExit pl mainCtx γ :=
    protocol_keygen_contracts_of_parts hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
      hpl.full.runtime hpl.full.protocolFull.core hpl.full.protocolKeygen hprotoCore hprotoK_ctx hrt_ctx hm_ctx
      (identity_key_pair_serialize_deser_of_codecsCore_sym_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.full.runtime hpl.full.protocolFull.core hpl.full.protocolKeygen hprotoCore hprotoCodecsCore hprotoK_ctx hrt_ctx hm_ctx)
      (pre_key_record_serialize_deser_of_codecsCore_sym_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.full.runtime hpl.full.protocolFull.core hpl.full.protocolKeygen hprotoCodecsCore hprotoK_ctx hrt_ctx hm_ctx)
      (pre_key_record_new_deser_sym_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
        hpl.full.runtime hpl.full.protocolFull.core hpl.full.protocolKeygen hprotoCore hprotoK_ctx hrt_ctx hm_ctx)
      (pre_key_record_public_key_sym_ok (MallocngBlock γ) hpl.full.protocolFull.core hpl.full.protocolKeygen
        hprotoCore hprotoK_ctx hlog hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
  have hvarint := cli_encode_varint_cap_atom_ok (onExit := onExit) hpl.full.cliKeygen hcliK_ctx
  have hspkEnc := cli_spk_encode_to_vec_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen
    hcliK_ctx hrt_ctx hpool hvarint
  have hcli : CliKeygenAtomContracts onExit pl mainCtx γ :=
    cli_keygen_atom_contracts_of_parts hpl.full.runtime hpl.full.cliKeygen hctxS hcliK_ctx hrt_ctx hpool
      hvarint hspkEnc
      (cli_kyber_pre_key_new_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hcliK_ctx hrt_ctx hpool hproto)
      (cli_opk_save_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hcliK_ctx hrt_ctx hpool hproto)
      (cli_kpk_save_one_time_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hcliK_ctx hrt_ctx hpool hspkEnc)
      (cli_kpk_save_last_resort_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hcliK_ctx hrt_ctx hpool hspkEnc)
      (cli_pub_one_time_pre_key_deser_atom_ok hpl.full.runtime hpl.full.cliKeygen hctxS hcliK_ctx hrt_ctx hpool hproto)
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have kgc := keygen_crypto_holds hpl.full.keygenCrypto
  have hcrypto : KeygenCryptoCallees onExit pl mainCtx γ :=
    { sym_keypair_generate := hpl.full.keygenCrypto.sym_keypair_generate
      sym_xeddsa_sign := hpl.full.keygenCrypto.sym_xeddsa_sign
      key_pair_generate_ok := fun sretPtr rngPtr nextPtr dqTape tape => by
        refine AbiCallOk.conseq
          (spec := keyPairGenerateCoinsSpec pl dqTape sretPtr rngPtr nextPtr tape 2048)
          (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
          (kgc.keypair_generate_ok dqTape sretPtr rngPtr nextPtr tape (Nat.le_refl 2048) hkgCrypto)
        dsimp only [keyPairGenerateCoinsSpec, keyPairGenerateSpec]
        rw [keyPairFromTape_eq_keygenCurveKeyPair tape]
        exact Entails.rfl
      xeddsa_sign_ok := fun sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape
          gid0 ma0 m0 paF saF rp rs => by
        apply AbiCallOk.of_exact_stack; intro rb hsp
        dsimp only [xeddsaSignDeserSpec]
        refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hsret, hmsg_bnd, hmsg_le, hp_le, hs_le⟩ => ?_
        have hok := kgc.xeddsa_sign_multipart_ok hpl.full.mallocng muslDeps auxvPtr auxvPairs
          randPtr rand16 0#8 γ gid0 ma0 m0 paF saF
          (rp - poolAllocPhys 64) (rs - poolAllocSlots6400 64) dqSk dqMsg dqTape
          sretPtr skPtr msgPtr rngPtr nextPtr sk msg tape (Nat.le_refl 8192)
          hkgCrypto hpoolCtx (by decide : (0x2319fb#64 &&& 0x220000#64) ≠ 0#64) hhwcap
        refine Reaches.conseq ?_ (fun _ => ?_) (hok rb 8192 hsp (Nat.le_refl 8192))
        · dsimp only [xeddsaSignMultipartSpec]
          rw [show rp - poolAllocPhys 64 + poolAllocPhys 64 = rp by omega,
              show rs - poolAllocSlots6400 64 + poolAllocSlots6400 64 = rs by omega]
          exact Entails.trans (by sep_perm)
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4, hsret, by omega, hmsg_bnd⟩ Entails.rfl))))
        · refine sepConj_mono_right _ (sepExists_elim fun x =>
            Entails.trans ?_ (sepExists_intro _ x))
          dsimp only [xeddsaSignMultipartSpec]
          rw [coinsDraw_eq_tapeSliceVec tape 64]
          exact Entails.rfl
      kyber_generate_keypair_uncond_ok := fun outPtr seedPtr dqSeed seed hexc => by
        refine AbiCallOk.conseq
          (spec := kyber1024KeyGenUncondSpec outPtr seedPtr dqSeed seed 26736)
          (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
          (cf.mlkem.kyber1024_keygen_div_ok hmlkem_ctx hexc outPtr seedPtr dqSeed seed 26736 (Nat.le_refl _))
        dsimp only [kyberGenerateKeyPairUncondSpec, kyber1024KeyGenUncondSpec]
        refine pure_sepConj_elim_left fun ⟨hx8, hx0, hout, hseed⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx8, hx0, hseed, hout⟩ Entails.rfl
      derive_public_key_bytes_ok := fun sretPtr skPtr dqSk skBs => by
        have hpk0 := (cf.curve25519.montgomery (onExit := onExit)
            (ctx := Curve25519LoadedCtx pl) Entails.rfl).sym_x25519_pk_from_static_ok sretPtr skPtr dqSk skBs
        have hpk : AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.PlacementExtra.x25519PublicFromStaticSym)
            mainCtx (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs 1920) := by
          refine AbiCallOk.conseq (spec := x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk skBs)
            (Nat.le_refl 1920) (fun _ => Entails.rfl) (fun _ _ => ?_)
            (AbiCallOk.mono_ctx hc25519_ctx hpk0)
          dsimp only [x25519PublicKeyFromSecretSpec, x25519PublicFromStaticCallSpec]
          rw [x25519Pubkey_eq_edBasepoint skBs]; exact Entails.rfl
        exact derive_public_key_bytes_sym_ok
          (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs 1920)
          (x25519PublicFromStaticCallSpec_frameX16 _ _ _ _ _)
          hpl.full.keygenCrypto.protoExtra hprotoExtra hpk
      static_secret_drop_ok := fun ptr bs =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_static_drop_ok 512 ptr bs hc25519_ctx)
      public_key_deserialize_ok := fun sretPtr slicePtr dqSlice bs =>
        public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs
          hpl.full.protocolFull.core hprotoCore hlog
          hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd }
  exact ⟨hpool, hproto, hcli, hcrypto⟩

private theorem build_keygenRunDeps_at_mainCtx
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (i : Inputs) (P : Outcome → Prop) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    KeygenRunDeps onExit pl mainCtx γ := by
  have hpf := libsignalCliStaticLoaded_to_protocolFull hloaded_static
  exact build_keygenRunDeps_of_nonProtocol hpl
    (libsignalCliStaticLoaded_to_nonProtocol hloaded_static)
    (libsignalCliStaticLoaded_to_cliStoresDirPut hloaded_static)
    (protocolFullLoadedCtx_to_core hpf)
    (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolFullLoadedCtx_to_codecsCoreNoTryFrom hpf)
    (protocolFullLoadedCtx_to_extra hpf)
    (libsignalCliStaticLoaded_to_keygenCryptoPrimary hloaded_static)
    (libsignalCliStaticLoaded_to_protocolKeygen hloaded_static)
    (libsignalCliStaticLoaded_to_cliKeygen hloaded_static)
    i P γ lseFlag featWord

/-- `CliNonProtocolLoaded` + `ProtocolCodecsCoreNoTryFromCtx` main-step builder for `keygen` (`0 ≤ n ≤ 100`),
allowing mutant ELF proofs that modify `SignalMessage::verify_mac_with_addresses` or `try_from` to drive
`MutantStartup.cli_mutant_start_execAt_of_mallocng` directly without `ProtocolFullLoadedCtx`. -/
theorem cli_keygen_mainStep_of_nonProtocol
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hnonProto : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hprotoCore : LoadedCtx ⊢ ProtocolCoreCtx pl)
    (hprotoCodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hprotoExtra : LoadedCtx ⊢ ProtocolExtraCtx pl)
    (hkgPrim : LoadedCtx ⊢ KeygenCryptoPrimaryCtx pl)
    (hprotoK : LoadedCtx ⊢ ProtocolKeygenLoadedCtx pl)
    (hcliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList))
    {s0 : State} (hload : elf.loadState (cliProcessInputs (pqKeygenInputsFor addr n t)) = .ok s0) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let entries' :=
      commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    let P : Outcome → Prop := (· = .exited 0 [] (fsView { fs0 with entries := entries' }))
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    CliMainStepPlainAt .gib2 pl (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
      s0.sp inp P (cliMkMallocngGib2 hpl s0.sp inp P phdrAddr phnum)
      phdrAddr entryAddr phnum tdataBytes [] entries' := by
  intro inp fs0 entries' P onExit γ lseFlag featWord _hnz
  obtain ⟨hascii, hfit⟩ := argv_valid_of_validCliAddress haddr (.keygen addr n)
    (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 hpl s0.sp inp P phdrAddr phnum γ
  let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
    s0.sp inp phdrAddr entryAddr tp phnum lseFlag featWord
  let abortEnv := CliAbortEnv pl tp tdataBytes
  let pairs := transparentArgvPairs (cliInputs0 inp)
  have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hntt_proj : mainCtx ⊢ SampleNttExcuseCtxKeygen onExit pl := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hnonProto
  have hp_core : mainCtx ⊢ ProtocolCoreCtx pl := Entails.trans hload_proj hprotoCore
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := nonProtocol_to_cliAll hnp
  have hcliK_ctx : mainCtx ⊢ CliKeygenLoadedCtx pl := Entails.trans hload_proj hcliK
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (nonProtocol_to_core hnp)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm_ctx : mainCtx ⊢ m.Ctx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  obtain ⟨hkem, hsvc, hpw, hdv⟩ := cliExtMal_gib2_of_nonProtocol hpl hrt hwire hnp hp_core hm_ctx
  have hio_ctx : mainCtx ⊢ IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx) (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpExt : CliParseExtDeps onExit pl mainCtx m :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx, wire := hpw
      decode_varint_slow_ok := hdv, kem_pub_key_len_ok := hkem, service_id_parse_ok := hsvc
      read_file_missing_ok := fun sr pp df dp ent pb =>
        read_file_missing_sym_ok sr pp df dp ent pb hpl.cliAll.io hio_ctx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa hpl.cliAll.io hio_ctx hm_ctx }
  have hmain_code : mainCtx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (nonProtocol_to_core hnp) (by unfold LibsignalCliCoreLoaded CliLoadedCtx; sep_cancel)
  have hmain_deps : MainCalleeDeps onExit pl mainCtx m (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err)
      (fun _ => 0) (fun _ => 0) 98304 emp :=
    { placement := hpl.cliAll, loadedCtx := hcli_ctx, mainCode := hmain_code,
      runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      address_ok := cli_address_ok m hpl.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      run_ok := fun sr cp sp ip np di df dt ent c st inp' tp' pa sa =>
        vacuous_cliRun_ok m 98304 sr cp sp ip np di df dt ent c st inp' tp' pa sa }
  have hdepsK : KeygenRunDeps onExit pl mainCtx γ :=
    build_keygenRunDeps_of_nonProtocol (sp0 := s0.sp) (tp := tp) (phnum := phnum)
      hpl hnonProto hdirPut hprotoCore hprotoCodecsCore hprotoExtra hkgPrim hprotoK hcliK
      inp P γ lseFlag featWord
  have hmain_ok : AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx
      (cliMainKeygenSpec m (execveArgvPtr s0.sp) addr n pairs fs0.entries t.toList) := by
    unfold cliMainSym; rw [hpl.cliAll.cli.sym_main]
    exact cli_exec_main_keygen_atom_ok hmain_deps hdepsK hpl.full.cliKeygen hcliK_ctx hntt_proj
      rfl (fun _ _ => rfl) (execveArgvPtr s0.sp) addr n pairs fs0.entries t.toList
  refine ⟨cliMainKeygenSpec m (execveArgvPtr s0.sp) addr n pairs fs0.entries t.toList,
    false, emp, cliMainKeygenSpec_frameX30 m _ addr n pairs fs0.entries t.toList, ?_, hmain_ok, ?_, ?_⟩
  · dsimp only [cliMainKeygenSpec]; unfold mainStackNeed
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
    omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    have hplen : pairs.length = 3 := by
      rw [transparentArgvPairs_cliInputs0_length inp]; rfl
    have h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen" :=
      transparentArgvPairs_cliInputs0_snd inp 0 (by dsimp only [pairs] at hplen; omega)
    have h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addr.text :=
      transparentArgvPairs_cliInputs0_snd inp 1 (by dsimp only [pairs] at hplen; omega)
    have h2_bs : (pairs[2]'(by omega)).2 = bytesOfString (toString n) :=
      transparentArgvPairs_cliInputs0_snd inp 2 (by dsimp only [pairs] at hplen; omega)
    have hpairs_map : pairs.map Prod.snd =
        [bytesOfString "keygen", bytesOfString addr.text, bytesOfString (toString n)] := by
      apply List.ext_getElem (by simp [hplen])
      intro k hk _
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
      rcases hk3 with rfl | rfl | rfl
      · simpa using h0_bs
      · simpa using h1_bs
      · simpa using h2_bs
    have hcoins_ent := pqKeygenInputsFor_coins_entry addr n t
    have hcoins_cap : t.toList.length ≤ FILE_CAP := by
      have hlen : t.toList.length = 452 + 352 * n := t.2
      unfold FILE_CAP; omega
    have hdir_read := pqKeygenInputsFor_dirValidRead_address addr n t
    have haddr_none := pqKeygenInputsFor_address_none addr n t
    dsimp only [cliMainKeygenSpec, CliMainSpatialPre, AtomSep.VaGranularity.initSupply]
    simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hpairs_map, hascii, hfit, htail_bnd,
        haddr, hn, hcoins_ent, hcoins_cap, hdir_read, haddr_none, hcommit⟩ ?_
    refine Entails.trans (by sep_cancel : _ ⊢
      CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗
        AesHwStorageInv pl ∗ SpqrWritableInit pl ∗ (fdCredit 1 ∗ stdinStream inp.stdin) ∗
        fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800) ?_
    sep_rw [spqrOnceStorageInv_of_init pl]
    sep_rw [openatCap_intro inp.stdin]
    have hhw : (AesHwStorageInv pl ∗ LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl) ⊢
        CliHwStorageInv pl := by
      unfold CliHwStorageInv; exact Entails.rfl
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hhw) (by sep_perm))
  · intro _ rb_out _ _ _
    dsimp only [cliMainKeygenSpec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine pure_sepConj_intro_left ⟨by decide, hr0, rfl⟩ ?_
    dsimp only [abortEnv, CliAbortEnv]
    sep_cancel

private theorem main_keygen_exec_core
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hplK : CliKeygenPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList))
    (hdeps_at : ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs (pqKeygenInputsFor addr n t)) = .ok s0)
      (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) (_hnz : featWord ≠ 0#64),
      let inp := pqKeygenInputsFor addr n t
      let fs0 := initFsState (cliProcessInputs inp)
      let entries' := commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
      let P : Outcome → Prop := (· = .exited 0 [] (fsView { fs0 with entries := entries' }))
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hpl s0.sp inp P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
        s0.sp inp phdrAddr entryAddr tp phnum lseFlag featWord
      KeygenRunDeps onExit pl mainCtx γ) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let entries' :=
      commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView { fs0 with entries := entries' })) := by
  intro inp fs0 entries'
  let P : Outcome → Prop := (· = .exited 0 [] (fsView { fs0 with entries := entries' }))
  obtain ⟨hascii, hfit⟩ := argv_valid_of_validCliAddress haddr (.keygen addr n)
    (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
  have hdirs : ∀ d ∈ inp.dirs, LoadablePath d := pqKeygenDirs_loadable
  have hfiles : ∀ f ∈ inp.files, LoadableFile f := pqKeygenInputsFor_files_loadable addr hn t
  obtain ⟨s0, hload⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  refine hadeqK inp s0 P (fun _ _ h1 h2 => h1.trans h2.symm) hload hsymtab
    (cli_elf_execAt_of_main_gib2 (finalOut := []) (finalEntries := entries')
      hpl htls hentry hphdr hphent hphnum hbrk hascii hfit hload
      (hcarve hload) hloaded_static (libsignalCliStaticLoaded_to_cliAll hloaded_static) hwritable ?_)
  intro γ lseFlag featWord hnz
  let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 hpl s0.sp inp P phdrAddr phnum γ
  let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtxKeygen onExit pl)
    s0.sp inp phdrAddr entryAddr tp phnum lseFlag featWord
  let abortEnv := CliAbortEnv pl tp tdataBytes
  let pairs := transparentArgvPairs (cliInputs0 inp)
  have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hntt_proj : mainCtx ⊢ SampleNttExcuseCtxKeygen onExit pl := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic : mainCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hloaded_static
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := libsignalCliStaticLoaded_to_cliAll hstatic
  have hcliK_ctx : mainCtx ⊢ CliKeygenLoadedCtx pl := Entails.trans hload_proj hloaded_cliK
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core hstatic)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm_ctx : mainCtx ⊢ m.Ctx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  obtain ⟨hkem, hsvc, hpw, hdv⟩ := cliExtMal_gib2_holds hpl hrt hwire hstatic hm_ctx
  have hio_ctx : mainCtx ⊢ IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx) (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpExt : CliParseExtDeps onExit pl mainCtx m :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx, wire := hpw
      decode_varint_slow_ok := hdv, kem_pub_key_len_ok := hkem, service_id_parse_ok := hsvc
      read_file_missing_ok := fun sr pp df dp ent pb =>
        read_file_missing_sym_ok sr pp df dp ent pb hpl.cliAll.io hio_ctx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa hpl.cliAll.io hio_ctx hm_ctx }
  have hmain_code : mainCtx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core hstatic)
      (by unfold LibsignalCliCoreLoaded CliLoadedCtx; sep_cancel)
  have hmain_deps : MainCalleeDeps onExit pl mainCtx m (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err)
      (fun _ => 0) (fun _ => 0) 98304 emp :=
    { placement := hpl.cliAll, loadedCtx := hcli_ctx, mainCode := hmain_code,
      runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      address_ok := cli_address_ok m hpl.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      run_ok := fun sr cp sp ip np di df dt ent c st inp' tp' pa sa =>
        vacuous_cliRun_ok m 98304 sr cp sp ip np di df dt ent c st inp' tp' pa sa }
  have hdepsK : KeygenRunDeps onExit pl mainCtx γ := hdeps_at s0 hload γ lseFlag featWord hnz
  have hmain_ok : AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx
      (cliMainKeygenSpec m (execveArgvPtr s0.sp) addr n pairs fs0.entries t.toList) := by
    unfold cliMainSym; rw [hpl.cliAll.cli.sym_main]
    exact cli_exec_main_keygen_atom_ok hmain_deps hdepsK hplK hcliK_ctx hntt_proj
      rfl (fun _ _ => rfl) (execveArgvPtr s0.sp) addr n pairs fs0.entries t.toList
  refine ⟨cliMainKeygenSpec m (execveArgvPtr s0.sp) addr n pairs fs0.entries t.toList,
    false, emp, cliMainKeygenSpec_frameX30 m _ addr n pairs fs0.entries t.toList, ?_, hmain_ok, ?_, ?_⟩
  · dsimp only [cliMainKeygenSpec]; unfold mainStackNeed
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
    omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    have hplen : pairs.length = 3 := by
      rw [transparentArgvPairs_cliInputs0_length inp]; rfl
    have h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen" :=
      transparentArgvPairs_cliInputs0_snd inp 0 (by dsimp only [pairs] at hplen; omega)
    have h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addr.text :=
      transparentArgvPairs_cliInputs0_snd inp 1 (by dsimp only [pairs] at hplen; omega)
    have h2_bs : (pairs[2]'(by omega)).2 = bytesOfString (toString n) :=
      transparentArgvPairs_cliInputs0_snd inp 2 (by dsimp only [pairs] at hplen; omega)
    have hpairs_map : pairs.map Prod.snd =
        [bytesOfString "keygen", bytesOfString addr.text, bytesOfString (toString n)] := by
      apply List.ext_getElem (by simp [hplen])
      intro k hk _
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
      rcases hk3 with rfl | rfl | rfl
      · simpa using h0_bs
      · simpa using h1_bs
      · simpa using h2_bs
    have hcoins_ent := pqKeygenInputsFor_coins_entry addr n t
    have hcoins_cap : t.toList.length ≤ FILE_CAP := by
      have hlen : t.toList.length = 452 + 352 * n := t.2
      unfold FILE_CAP; omega
    have hdir_read := pqKeygenInputsFor_dirValidRead_address addr n t
    have haddr_none := pqKeygenInputsFor_address_none addr n t
    dsimp only [cliMainKeygenSpec, CliMainSpatialPre, AtomSep.VaGranularity.initSupply]
    simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hpairs_map, hascii, hfit, htail_bnd,
        haddr, hn, hcoins_ent, hcoins_cap, hdir_read, haddr_none, hcommit⟩ ?_
    refine Entails.trans (by sep_cancel : _ ⊢
      CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗
        AesHwStorageInv pl ∗ SpqrWritableInit pl ∗ (fdCredit 1 ∗ stdinStream inp.stdin) ∗
        fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800) ?_
    sep_rw [spqrOnceStorageInv_of_init pl]
    sep_rw [openatCap_intro inp.stdin]
    have hhw : (AesHwStorageInv pl ∗ LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl) ⊢
        CliHwStorageInv pl := by
      unfold CliHwStorageInv; exact Entails.rfl
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hhw) (by sep_perm))
  · intro _ rb_out _ _ _
    dsimp only [cliMainKeygenSpec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine pure_sepConj_intro_left ⟨by decide, hr0, rfl⟩ ?_
    dsimp only [abortEnv, CliAbortEnv]
    sep_cancel

/-! ## 5. Public Whole-Process & Link-Level Keygen Adequacy Theorems (`C18`) -/

/-- Address-parametric whole-process `.gib2` execution theorem for `libsignal-cli keygen <addr> <n>`
(`ValidCliAddress addr`, `0 ≤ n ≤ 100`): enters `DeserHeap0` (`96 MiB` / `8,500` slots), runs
`C16` + `C15` + `C17` under `SampleNttExcuseCtxKeygen`, and establishes `OutcomeOrExcusedAbort`
for exit code `0`, empty stdout, and `commitStoresEntries fs0.entries (keygenStoresFinal ...)`
(`C18`). -/
theorem main_keygen_exec_for_ok
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hplK : CliKeygenPlacement pl) (hplPK : ProtocolKeygenPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (hloaded_protoK : LoadedCtx ⊢ ProtocolKeygenLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hdeps : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (γ : GName),
      (ctx ⊢ LoadedCtx) → (ctx ⊢ SampleNttExcuseCtxKeygen onExit pl) →
      KeygenRunDeps onExit pl ctx γ)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let entries' :=
      commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView { fs0 with entries := entries' })) := by
  let _ := hplPK; let _ := hloaded_protoK
  exact main_keygen_exec_core hpl hplK htls hrt hwire hsymtab hadeqK hwf hentry hphdr hphent
    hphnum hbrk hcarve hloaded_static hloaded_cliK hwritable addr haddr n hn t hcommit
    fun _ _ γ _ _ _ =>
      hdeps γ (by unfold CliMainStartupCtx; sep_cancel) (by unfold CliMainStartupCtx; sep_cancel)

/-- Whole-process `.gib2` execution theorem for `libsignal-cli keygen <P> <n>` (`0 ≤ n ≤ 100`):
enters `DeserHeap0` (`96 MiB` / `8,500` slots), runs `C16` + `C15` + `C17` under
`SampleNttExcuseCtxKeygen`, and establishes `OutcomeOrExcusedAbort` for exit code `0`, empty stdout,
and `commitStoresEntries fs0.entries (keygenStoresFinal ...)` (`C18`). -/
theorem main_keygen_exec_ok
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hplK : CliKeygenPlacement pl) (hplPK : ProtocolKeygenPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cliK : LoadedCtx ⊢ CliKeygenLoadedCtx pl)
    (hloaded_protoK : LoadedCtx ⊢ ProtocolKeygenLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hdeps : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (γ : GName),
      (ctx ⊢ LoadedCtx) → (ctx ⊢ SampleNttExcuseCtxKeygen onExit pl) →
      KeygenRunDeps onExit pl ctx γ)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputs P n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)) :
    let inp := pqKeygenInputs P n t
    let fs0 := initFsState (cliProcessInputs inp)
    let entries' :=
      commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView { fs0 with entries := entries' })) :=
  main_keygen_exec_for_ok hpl hplK hplPK htls hrt hwire hsymtab hadeqK hwf hentry hphdr hphent
    hphnum hbrk hcarve hloaded_static hloaded_cliK hloaded_protoK hwritable hdeps
    (partyAddress P) (validCliAddress_partyAddress P) n hn t hcommit

/-- Address-parametric link-level `.gib2` keygen execution callback invoked from `Cli/Main.lean`
(`ValidCliAddress addr`, `0 ≤ n ≤ 100`) (`C18`). -/
theorem cli_keygen_exec_adequacy_of_link_gib2_for
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (addr : Address) (haddr : ValidCliAddress addr) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let entries' :=
      commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView { fs0 with entries := entries' })) :=
  main_keygen_exec_core hpl hpl.full.cliKeygen htls hrt hwire hsymtab hadeqK hwf hentry hphdr hphent
    hphnum hbrk hcarve hloaded_static (libsignalCliStaticLoaded_to_cliKeygen hloaded_static)
    hwritable addr haddr n hn t hcommit
    fun s0 _ γ lseFlag featWord _ =>
      build_keygenRunDeps_at_mainCtx (sp0 := s0.sp)
        (tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id))
        (phnum := phnum) hpl hloaded_static (pqKeygenInputsFor addr n t) _ γ lseFlag featWord

/-- Link-level `.gib2` keygen execution callback invoked from `Cli/Main.lean` (`C18`); once
`LinkBase` & `CliElfCarve` project `CliKeygen*`/`ProtocolKeygen*`/`CryptoKeygen*`, discharges
directly via `cli_keygen_exec_adequacy_of_link_gib2_for`. -/
theorem cli_keygen_exec_adequacy_of_link_gib2
    {elf : ElfImage} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeqK : SampleNttStuckAdequacyKeygen elf pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (pqKeygenInputs P n t))
      CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)) :
    let inp := pqKeygenInputs P n t
    let fs0 := initFsState (cliProcessInputs inp)
    let entries' :=
      commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
      (· = .exited 0 [] (fsView { fs0 with entries := entries' })) :=
  cli_keygen_exec_adequacy_of_link_gib2_for hpl htls hrt hwire hsymtab hadeqK hwf hentry hphdr
    hphent hphnum hbrk hcarve hloaded_static hwritable
    (partyAddress P) (validCliAddress_partyAddress P) n hn t hcommit

end LibsignalBinary.Proofs.Cli.MainExecKeygenTop
