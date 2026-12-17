/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import VerifiedLibraries.RustStd
import GeneratedLean.BugInjectionMutantPlacement
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Runtime.PanicHookSpec
import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.Top
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Symtab.Top
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.SessionBuild2
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.TripleRatchet11
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc4f4
import LibsignalBinary.Proofs.Protocol.PoolAlloc4g
import LibsignalBinary.Proofs.Protocol.PoolAlloc4h
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.RatchetDecrypt1
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
import LibsignalBinary.Proofs.Cli.LinkPanicHookSync
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.NatTail.RxToRoTrap
import BugInjection.Proofs.Computational.NatTail.AnyBannerAbort
import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
import BugInjection.Proofs.Computational.NatTail.Bug37Witness
import BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk
import BugInjection.Proofs.Computational.NatTail.Bug37Symtab
import BugInjection.Proofs.Computational.NatTail.Bug37TryDecrypt
import BugInjection.Proofs.Computational.NatTail.Bug37Decrypt
import BugInjection.Proofs.Computational.NatTail.Bug37RunRecv
import BugInjection.Proofs.Computational.NatTail.Bug37ProtoAddrFmt
import BugInjection.Proofs.Computational.NatTail.Bug37Carve

/-!
# Computational Disproof Carrier of `Natural/Bug37` (`natural-37-consume-message-key-unsigned-jump-underflow`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) on the stock-linked
AArch64 `libsignal-cli` mutant ELF for `natural-37-consume-message-key-unsigned-jump-underflow`
(`RatchetState::consume_message_key` computes `counter - chain_index` before checking
`chain_index > counter`).

## Proof Structure
1. **RO-masked static carving (`NatTail.Bug37Carve`):** masks `[0x29f000, 0x2d7000)` (`libcrux_ml_kem`)
   from `Perm.rx` to `Perm.ro` (`maskElfRo`), carving all remaining segments of `mutantCliElfBytes`
   against `bug37Pl` without loading `CryptoFullLoadedCtx` or `SpqrFullLoadedCtx`.
2. **Panic-only whisper `recv` stack (`Bug37{ConsumeMk,ProtoAddrFmt,TryDecrypt,Decrypt,RunRecv}`):**
   proves that replaying `2 || nat37MsgBytes` (`counter = 0#32`) against Alice's reachable state
   `nat37StA2` (`chain_index = 1#32`) enters `consume_message_key`, triggers `panic_const_sub_overflow`
   at `double_ratchet.rs:213:20`, and exits with `SIGABRT` and stderr `nat37PanicBanner`.
3. **Whole-process RO-trap transfer (`NatTail.RxToRoTrap` + `NatTail.AnyBannerAbort`):** transfers the
   `ProcessRunsTo` proof back to the unmodified ELF `elf`, yielding both:
   - `cliRun elf nat37RecvInp = none` (since `nat37PanicBanner ∉ cliAbortStderrBanners`), and
   - `∀ u, Steps Program.pureMem s0 u → u.status = .Running → rangeMask 0x29f000 0x2d7000 u.pc = false`,
     which together with `Bug37Symtab` and the 3 frozen `SampleNTT` thunks (`bug37_thunk_bytes`)
     excludes all 5 `MlKemSampleNttStuckAt` entry points (`¬ CliReachesSampleNttStuck elf nat37RecvInp`).
4. **Refutation (`NatTail.Bug37Witness`):** `binaryRefinementRefuted_of_recv_whisper_unmatched` refutes
   `CliPqxdhBinaryCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug37

open Arm64
open Arm64.Process (
  ElfImage ProcessOutcome ProcessRunsTo bytesOfString initFsState
)
open AtomSep (
  AbiCallOk Dfrac Entails SepPersistent SepProp VaGranularity assert_pure_left emp
  fsEntries pers_dup ptsTo ptsToU8 ptsToU32 ptsToU64 ptsTo_va_bound pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_elim_left
  sepConj_elim_right sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left stderrStream
  stdoutStream tpidrOwn
)
open AtomSep.Process (execveArgvPtr execveAuxvPtr execveEnvpPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (aarch64_have_lse_atomicsAtom)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (IdentityKey PublicKey currentVersion)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinFileSize mutantCliBinSymStart
  mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (
  CliReachesSampleNttStuck Cmd Outcome cliProcessInputs cliRun
  partyAddress realCrypto realPEParams
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK panicBannerBytes)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  TransparentExecveStackLayout transparentArgvPairs transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackProj (envp_null_ptsTo valid_and_sp)
open LibsignalBinary.Proofs.Crypto.Symtab.Top (symtab_sound_proof)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Protocol.Placement (subtleBlackBoxDalekSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (
  identity_key_decode_sym_ok identity_key_is_same_account_sym_ok
  kem_public_key_length_sym_ok service_id_parse_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  public_key_eq_sym_ok public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild2 (session_state_local_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11 (tr_from_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1 (ratchet_find_recv_chain_key_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq decodeVarintSlowOk_of_atom)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4f4 (identity_key_pair_try_from_pool_32k_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4g (pre_key_record_deserialize_pool_32k_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h (signal_message_try_from_full_cap_pool_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b (DeserExtDeps)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5 (session_record_deserialize_pool_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliHwStorageInv addressTextBytes parseCliAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  ratchetSmallPool_of_ratchetDecrypt ratchetSmallPool_withFrame
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MainCalleeDeps coinsPathBytes mainStackNeed mainValidPhys mainValidSlots
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cliMuslAllocDepsGib2 cliMuslAllocDepsGib2_ctx
  cli_loadState_ok cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliMainSpatialPre CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainDeps (storesPollStack_le)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_session_clone_bounds
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  evalLoadSession_pqInputsFor ext_dirValidRead_nil storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable
  pqInputsFor_coins_entry reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqInputsFor pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff reachablePqxdhSessionFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliKeyCodecPhys cliKeyCodecSlots cliProtocolOps cliSessCodecPhys cliSessCodecSlots
  cliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (is_zero_slow_path_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink (rdlReallocShrinkOk_mkMallocngIfaceGib2)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  cliAllLoadedCtx_to_mutantStartupCli
)
open BugInjection.Proofs.Computational.NatTail.RxToRoTrap (
  aligned4Pred_rangeMask maskElfRo maskElfRo_loadState maskElfRo_wellFormed
  processRunsTo_ro_transfer rangeMask steps_of_frozen_branch steps_of_frozen_mov
)
open BugInjection.Proofs.Computational.NatTail.AnyBannerAbort (
  anyBannerAbortPre_of_cliAbortPre anyBanner_panic_const_sub_ok
  cliRun_eq_none_of_processRunsTo_unmatched cli_mutant_abort_runsTo_gib2
  mutantMkMallocngGib2OnExit
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  natBundleB natGA natXA nat_init_spec
)
open BugInjection.Proofs.Computational.NatTail.Bug37Witness (
  binaryRefinementRefuted_of_recv_whisper_unmatched nat37GA2 nat37InnerSm nat37MsgBytes
  nat37MsgBytes_len nat37MsgBytes_lt_pow32 nat37PanicBanner nat37RecvInp nat37Sess2
  nat37Sess2_spec nat37StA2 nat37_reach nat37_stA2_in_domain nat37_tryFrom_ok
  nat37_unmatched_outcome
)
open BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk (
  bug37FileBytes bug37_consume_message_key_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug37Symtab (bug37_symtab_ok)
open BugInjection.Proofs.Computational.NatTail.Bug37TryDecrypt (
  Bug37TryDecryptCallees Bug37TryDecryptDom bug37TdMcs bug37TdPhys bug37TdSlots bug37TdStack
  bug37_ratchet_try_decrypt_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug37Decrypt (
  Bug37DecryptDom Bug37DecryptStoreDeps bug37DecPhys bug37DecSlots bug37DecStack
  bug37_decrypt_signal_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug37RunRecv (
  Bug37RunDeps Bug37RunDom bug37RunEval bug37RunPhys bug37RunSlots bug37RunStack
  bug37_cli_run_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug37ProtoAddrFmt (
  anyExit_protocol_addr_fmt_bounded_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug37Carve (
  bug37PanicHookExtraPlacement bug37PanicHookPlacement bug37Pl bug37ProtocolCorePlacement
  bug37ProtocolPlacement2 bug37RoLoadedCtx bug37RoWritableInit bug37RuntimeFmtPlacement
  bug37StartupPlacement bug37StoresSyms bug37ThunkBytes bug37TlsLayout bug37WirePlacement
  bug37_carve_static_ro bug37_cliAll_loaded_ok bug37_cliRatchetDecrypt_loaded_ok
  bug37_cliRuntimeFmt_loaded_ok bug37_cliStoresDirPut_ok bug37_consumeMkCtx_ok bug37_core_loaded_ok
  bug37_decodeVarintSlow_ok bug37_panicHookExtra_loaded_ok bug37_panicHook_loaded_ok
  bug37_parse_ok bug37_protocolAllocDrop_ok bug37_protocolCodecsCore_ok
  bug37_protocolCore_ok bug37_protocolFindRecvChain_ok bug37_protocolFmtAndErrRo_ok
  bug37_protocolMergedRo_ok bug37_protocolRatchetCore_ok bug37_protocolSession_ok
  bug37_rx_region_covers bug37_storesVt_ok bug37_subtleBlackBoxDalek_ok bug37_thunk_bytes
  bug37_tryDecryptAtom_ok bug37_wire_loaded_ok bug37_writable_ok
)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

/-! ## 1. Pure Store Ops & `Bug37RunDom` Verification for `nat37RecvInp` -/

private noncomputable def nat37Sops : CliStoresSpqrOps :=
  { cliStoresSpqrOps with sessSerBounded := fun _ _ => False }

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (h1 : k < l1.length) (h2 : k < l2.length) : l1[k]'h1 = l2[k]'h2 := by
  subst h; rfl

private theorem nat37_run_dom_ok :
    let fs0 := initFsState (cliProcessInputs nat37RecvInp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    Bug37RunDom cliProtocolOps nat37Sops fs0.entries (.recv rName rDev) {}
      (wireWhisper :: nat37MsgBytes) (keyToBytes32 0#256) := by
  let cmd : Cmd := .recv (partyAddress .B)
  let fs0 := initFsState (cliProcessInputs nat37RecvInp)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let lName := bytesOfString (partyAddress .A).name
  let lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat37_stA2_in_domain
  have hEqInp : pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) nat37StA2
      (wireWhisper :: nat37MsgBytes) 0#256 = nat37RecvInp :=
    pqRecvInputsFor_partyAddress realPEParams nat37StA2 (wireWhisper :: nat37MsgBytes) 0#256
  have hfs_eq : fs0 = initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
        nat37StA2 cmd [] (keyToBytes32 0#256) (wireWhisper :: nat37MsgBytes))) := by
    dsimp only [fs0]; rw [← hEqInp]; rfl
  have hst_ev := storesEval_pqInputsFor hpair hdomFor (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wireWhisper :: nat37MsgBytes)
    (by simp [cmd]) (by intro _ h; cases h)
  have hdvr := dirValidRead_pqInputsFor hpair (W := realPEParams) (st := nat37StA2)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
    (stdin := wireWhisper :: nat37MsgBytes) (by simp [cmd]) (by intro _ h; cases h)
  have hload_s0 := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
    (stdin := wireWhisper :: nat37MsgBytes) (by simp [cmd]) (by intro _ h; cases h)
  dsimp only at hst_ev hdvr hload_s0
  rw [← hfs_eq] at hst_ev hdvr hload_s0
  dsimp only [nat37StA2, Option.map] at hload_s0
  have hload_s : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      nat37Sops.sessDec fs0.entries [] rName rDev =
      some (some ([], some (ProtoSessionData.ofSession (pqSessionOf natXA nat37GA2)))) := by
    simpa [nat37Sops, BugInjection.Proofs.Computational.NatTail.SharedInitWitness.natStA1,
      LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty, rName, rDev] using hload_s0
  have hdeser : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt fs0.entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → nat37Sops.sessDeserBounded bs := fun bs hget hne => by
    rw [hfs_eq] at hget
    exact sessDeserBounded_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
      (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
      (stdin := wireWhisper :: nat37MsgBytes) (by simp [cmd]) (by intro _ h; cases h) hget hne
  have hown_parts : ∃ addrBs,
      LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt fs0.entries [] []
        LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes = some addrBs ∧
      LibsignalBinary.Proofs.Runtime.Defs.utf8Validate addrBs = none ∧
      parseCliAddress uuidTryParse addrBs = some (lName, lDev) := by
    have hown := hst_ev.1
    unfold LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? at hown
    cases hdg : LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt fs0.entries [] []
        LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes with
    | none => rw [hdg] at hown; cases hown
    | some addrBs =>
      rw [hdg] at hown; dsimp only at hown
      cases hu : LibsignalBinary.Proofs.Runtime.Defs.utf8Validate addrBs with
      | some e => rw [hu] at hown; cases hown
      | none => rw [hu] at hown; exact ⟨addrBs, rfl, hu, hown⟩
  obtain ⟨addrBs, haddr_dg, haddr_utf8, haddr_parse⟩ := hown_parts
  have hR := reachablePqxdhSessionFor_partyAddress_iff.mpr nat37_reach
  let sd := ProtoSessionData.ofSession (pqSessionOf natXA nat37GA2)
  have hcb := reachPqFor_session_clone_bounds hR rfl
  have hloc33 : sd.localIdentityPublic.length = 33 := hcb.2.2.2.2.1
  have hrem33 : sd.remoteIdentityPublic.length = 33 := hcb.2.2.2.2.2.1
  obtain ⟨ck1, _, hvers2, hrcs2⟩ := nat37Sess2_spec
  have hcl := reachPqFor_senderChainClamped hR
  have hsd_ver : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      nat37InnerSm.messageVersion.zeroExtend 32 := by
    have h1 : sd.sessionVersion = nat37Sess2.sessionVersion := rfl
    have h2 : nat37InnerSm.messageVersion = currentVersion := rfl
    rw [h1, h2]
    dsimp only [CryptoGames.LibsignalSession.SessionState.version] at hvers2
    simp only [beq_iff_eq]
    exact hvers2
  have hloc_ok : decodeIdentityKey sd.localIdentityPublic =
      .ok nat37GA2.session.localIdentity := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize _
  have hrem_ne : sd.remoteIdentityPublic.isEmpty = false := by
    cases h : sd.remoteIdentityPublic.isEmpty
    · rfl
    · exfalso; exact hcb.2.2.2.2.2.2.1 h
  have hrem_some : ∃ rik, nat37GA2.session.remoteIdentity = some rik := by
    cases hrem : nat37GA2.session.remoteIdentity with
    | none =>
      exfalso
      have : sd.remoteIdentityPublic = [] := by
        dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; rfl
      rw [this] at hrem_ne; cases hrem_ne
    | some rik => exact ⟨rik, rfl⟩
  obtain ⟨rik, hrik⟩ := hrem_some
  have htr_false := cliProtocolFullLawsFor_holds.trExtract_false natXA nat37GA2 hcl
  cases htr_eq : cliProtocolOps.trExtract sd false with
  | error e =>
    dsimp only [sd] at htr_eq; rw [htr_eq] at htr_false
    dsimp only [CryptoGames.LibsignalSession.TripleRatchet.fromSessionState,
      CryptoGames.LibsignalSession.SessionState.takeRatchetState,
      CryptoGames.LibsignalSession.SessionState.takePqRatchetState,
      CryptoGames.LibsignalSession.Mut.exec, ExceptT.run, StateT.run, Id.run,
      Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      Pure.pure, ExceptT.pure, StateT.bind, StateT.pure,
      get, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM, ExceptT.lift,
      Functor.map, StateT.map] at htr_false
    rw [hrik] at htr_false
    cases htr_false
  | ok tr =>
    have htr_ok := cliProtocolFullLawsFor_holds.trExtract_ok natXA nat37GA2 false tr htr_eq
    have hrem_ok : decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey := by
      dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]
      rw [htr_ok.1]
      exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize tr.remoteIdentityKey
    have hsame : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
        nat37GA2.session.localIdentity lName tr.remoteIdentityKey rName = false := by
      have h := isSameAccountBool_validPair hpair .A nat37GA2.session.localIdentity tr.remoteIdentityKey
      simpa [lName, rName, LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty] using h
    have hfind_ck : (tr.ratchet.findReceiverChainKey nat37InnerSm.senderRatchetKey).toOption =
        some (some { key := ck1, index := 1#32 }) := by
      unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainKey
      unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex
      rw [htr_ok.2.2.1]
      dsimp only [nat37GA2]
      rw [hrcs2]
      simp [nat37InnerSm, BugInjection.Proofs.Computational.NatTail.Bug35Witness.nat35InnerSm,
        BugInjection.Proofs.Computational.NatTail.Bug35Witness.natWhisperInnerSm,
        List.findIdx?, List.findIdx?.go]
      rfl
    have hchains_ok : CryptoVerification.SessionModel.ChainsOk tr.ratchet := by
      intro rc hrc
      rw [htr_ok.2.2.1] at hrc
      dsimp only [nat37GA2] at hrc
      rw [hrcs2] at hrc
      simp only [List.mem_singleton] at hrc
      subst hrc
      exact ⟨by simp, fun _ h => nomatch h⟩
    have htd_dom : Bug37TryDecryptDom cliProtocolOps sd nat37InnerSm rName lName :=
      ⟨by omega, by omega, by dsimp [rName]; decide,
       nat37GA2.session.localIdentity, tr.remoteIdentityKey,
       tr, { key := ck1, index := 1#32 },
       hloc_ok, hrem_ne, hrem_ok,
       ⟨nat37GA2.session.receiverChains, rfl⟩,
       by rw [hsame]; exact htr_eq,
       hfind_ck, hchains_ok, htr_ok.2.2.2 rfl,
       by dsimp [nat37InnerSm]; decide⟩
    have hdec_dom : Bug37DecryptDom cliProtocolOps nat37Sops fs0.entries nat37InnerSm
        rName rDev lName [] :=
      ⟨by dsimp [rName]; decide,
       ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .B) hvB [] nofun,
       hdeser, sd, hload_s, hcb.1, hcb.2.1, hcb.2.2.1, hsd_ver, htd_dom⟩
    refine ⟨hdvr.1 [] nofun, rName, rDev, lName, lDev,
      addrBs, nat37MsgBytes, nat37InnerSm,
      rfl, rfl, Nat.le_trans nat37MsgBytes_len.2 (by decide),
      haddr_dg, haddr_utf8, haddr_parse, nat37_tryFrom_ok, hdec_dom⟩

/-! ## 2. Frozen Thunk Stepping & `SampleNTT` Exclusion (`¬ CliReachesSampleNttStuck`) -/

private theorem bug37_thunk_word {img : ElfImage} {inputs : Arm64.Process.ProcessInputs}
    {s0 : State} (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0) (off : Nat) (w : BitVec 32)
    (hoff : off + 4 ≤ 52)
    (hw : ∀ k : Fin 4, bug37ThunkBytes[off + k.val]'(by
        have : bug37ThunkBytes.length = 52 := rfl; omega) = (leBytes32 w)[k.val]!) :
    ∀ k < 4,
      s0.mem.perm ((0x2d95ac#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) = some Perm.rx ∧
      s0.mem.read8 ((0x2d95ac#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) =
        (leBytes32 w)[k]! := by
  intro k hk
  have hadd : (0x2d95ac#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k =
      0x2d95ac#64 + BitVec.ofNat 64 (off + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hadd]
  obtain ⟨hp, hr⟩ := bug37_thunk_bytes hparse hload (off + k) (by omega)
  exact ⟨hp, hr.trans (hw ⟨k, hk⟩)⟩

private theorem nat37_not_sample_ntt_stuck {elf : ElfImage} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok elf)
    (hload : elf.loadState (cliProcessInputs nat37RecvInp) = Except.ok s0)
    (hno_enter : ∀ u, Steps Program.pureMem s0 u → u.status = .Running →
      rangeMask 0x29f000 0x2d7000 u.pc = false) :
    ¬ CliReachesSampleNttStuck elf nat37RecvInp := by
  intro ⟨s0', u, hload', hsteps, hrun, hstuck⟩
  rw [hload] at hload'; injection hload' with hs0_eq; subst hs0_eq
  have hsym := symtab_sound_proof bug37_symtab_ok hparse
  have h_kenc : mutantCliBinPl.symAddr
      LibsignalBinary.Proofs.Crypto.Spec.kyberEncapsSym = 0x2d95d0#64 := by decide
  have h_kdec : mutantCliBinPl.symAddr
      LibsignalBinary.Proofs.Crypto.Spec.kyberDecapsSym = 0x2d95c0#64 := by decide
  have h_mfs : mutantCliBinPl.symAddr
      LibsignalBinary.Proofs.Crypto.Spec.mlkemFromSeedSym = 0x2d559c#64 := by decide
  have h_me1 : mutantCliBinPl.symAddr
      LibsignalBinary.Proofs.Crypto.Spec.mlkemEncaps1Sym = 0x2d61d8#64 := by decide
  have h_mdec : mutantCliBinPl.symAddr
      LibsignalBinary.Proofs.Crypto.Spec.mlkemDecapsSym = 0x2d95ac#64 := by decide
  rcases hstuck with ⟨hlu, _⟩ | ⟨hlu, _⟩ | ⟨hlu, _⟩ | ⟨hlu, _⟩ | ⟨hlu, _⟩
  · -- kyber1024::encapsulate thunk @ 0x2d95d0 -> b 0x2c2e88 ∈ [0x29f000, 0x2d7000)
    have hpc : u.pc = 0x2d95d0#64 := by
      have h1 := hsym.lookup_kyber_encaps; rw [h_kenc] at h1
      dsimp only [LibsignalBinary.Proofs.Crypto.Spec.kyberEncapsSym] at h1
      rw [h1] at hlu; exact (Option.some.inj hlu).symm
    obtain ⟨u1, hs1, hr1, hp1⟩ := steps_of_frozen_mov (rd := .x2) (rm := .x1) hsteps hrun hpc (by decide)
      (bug37_thunk_word hparse hload 36 0xaa0103e2#32 (by decide) (by decide)) (by decide)
    obtain ⟨u2, hs2, hr2, hp2⟩ := steps_of_frozen_mov (rd := .x1) (rm := .x0) hs1 hr1
      (hp1.trans (by decide : 0x2d95d0#64 + 4#64 = 0x2d95d4#64)) (by decide)
      (bug37_thunk_word hparse hload 40 0xaa0003e1#32 (by decide) (by decide)) (by decide)
    obtain ⟨u3, hs3, hr3, hp3⟩ := steps_of_frozen_mov (rd := .x0) (rm := .x8) hs2 hr2
      (hp2.trans (by decide : 0x2d95d4#64 + 4#64 = 0x2d95d8#64)) (by decide)
      (bug37_thunk_word hparse hload 44 0xaa0803e0#32 (by decide) (by decide)) (by decide)
    obtain ⟨u4, hs4, hr4, hp4⟩ := steps_of_frozen_branch (off := 0xfffffffffffe98ac#64) hs3 hr3
      (hp3.trans (by decide : 0x2d95d8#64 + 4#64 = 0x2d95dc#64)) (by decide)
      (bug37_thunk_word hparse hload 48 0x17ffa62b#32 (by decide) (by decide)) (by decide)
    have hbad := hno_enter u4 hs4 hr4
    rw [hp4] at hbad; exact absurd hbad (by decide)
  · -- kyber1024::decapsulate thunk @ 0x2d95c0 -> b 0x2b4758 ∈ [0x29f000, 0x2d7000)
    have hpc : u.pc = 0x2d95c0#64 := by
      have h1 := hsym.lookup_kyber_decaps; rw [h_kdec] at h1
      dsimp only [LibsignalBinary.Proofs.Crypto.Spec.kyberDecapsSym] at h1
      rw [h1] at hlu; exact (Option.some.inj hlu).symm
    obtain ⟨u1, hs1, hr1, hp1⟩ := steps_of_frozen_mov (rd := .x2) (rm := .x1) hsteps hrun hpc (by decide)
      (bug37_thunk_word hparse hload 20 0xaa0103e2#32 (by decide) (by decide)) (by decide)
    obtain ⟨u2, hs2, hr2, hp2⟩ := steps_of_frozen_mov (rd := .x1) (rm := .x0) hs1 hr1
      (hp1.trans (by decide : 0x2d95c0#64 + 4#64 = 0x2d95c4#64)) (by decide)
      (bug37_thunk_word hparse hload 24 0xaa0003e1#32 (by decide) (by decide)) (by decide)
    obtain ⟨u3, hs3, hr3, hp3⟩ := steps_of_frozen_mov (rd := .x0) (rm := .x8) hs2 hr2
      (hp2.trans (by decide : 0x2d95c4#64 + 4#64 = 0x2d95c8#64)) (by decide)
      (bug37_thunk_word hparse hload 28 0xaa0803e0#32 (by decide) (by decide)) (by decide)
    obtain ⟨u4, hs4, hr4, hp4⟩ := steps_of_frozen_branch (off := 0xfffffffffffdb18c#64) hs3 hr3
      (hp3.trans (by decide : 0x2d95c8#64 + 4#64 = 0x2d95cc#64)) (by decide)
      (bug37_thunk_word hparse hload 32 0x17ff6c63#32 (by decide) (by decide)) (by decide)
    have hbad := hno_enter u4 hs4 hr4
    rw [hp4] at hbad; exact absurd hbad (by decide)
  · -- mlkem768::from_seed @ 0x2d559c ∈ [0x29f000, 0x2d7000)
    have hpc : u.pc = 0x2d559c#64 := by
      have h1 := hsym.lookup_mlkem_from_seed; rw [h_mfs] at h1
      dsimp only [LibsignalBinary.Proofs.Crypto.Spec.mlkemFromSeedSym] at h1
      rw [h1] at hlu; exact (Option.some.inj hlu).symm
    have hbad := hno_enter u hsteps hrun
    rw [hpc] at hbad; exact absurd hbad (by decide)
  · -- mlkem768::encapsulate1 @ 0x2d61d8 ∈ [0x29f000, 0x2d7000)
    have hpc : u.pc = 0x2d61d8#64 := by
      have h1 := hsym.lookup_mlkem_encaps1; rw [h_me1] at h1
      dsimp only [LibsignalBinary.Proofs.Crypto.Spec.mlkemEncaps1Sym] at h1
      rw [h1] at hlu; exact (Option.some.inj hlu).symm
    have hbad := hno_enter u hsteps hrun
    rw [hpc] at hbad; exact absurd hbad (by decide)
  · -- mlkem768::decapsulate thunk @ 0x2d95ac -> b 0x29f134 ∈ [0x29f000, 0x2d7000)
    have hpc : u.pc = 0x2d95ac#64 := by
      have h1 := hsym.lookup_mlkem_decaps; rw [h_mdec] at h1
      dsimp only [LibsignalBinary.Proofs.Crypto.Spec.mlkemDecapsSym] at h1
      rw [h1] at hlu; exact (Option.some.inj hlu).symm
    obtain ⟨u1, hs1, hr1, hp1⟩ := steps_of_frozen_mov (rd := .x3) (rm := .x2) hsteps hrun hpc (by decide)
      (bug37_thunk_word hparse hload 0 0xaa0203e3#32 (by decide) (by decide)) (by decide)
    obtain ⟨u2, hs2, hr2, hp2⟩ := steps_of_frozen_mov (rd := .x2) (rm := .x1) hs1 hr1
      (hp1.trans (by decide : 0x2d95ac#64 + 4#64 = 0x2d95b0#64)) (by decide)
      (bug37_thunk_word hparse hload 4 0xaa0103e2#32 (by decide) (by decide)) (by decide)
    obtain ⟨u3, hs3, hr3, hp3⟩ := steps_of_frozen_mov (rd := .x1) (rm := .x0) hs2 hr2
      (hp2.trans (by decide : 0x2d95b0#64 + 4#64 = 0x2d95b4#64)) (by decide)
      (bug37_thunk_word hparse hload 8 0xaa0003e1#32 (by decide) (by decide)) (by decide)
    obtain ⟨u4, hs4, hr4, hp4⟩ := steps_of_frozen_mov (rd := .x0) (rm := .x8) hs3 hr3
      (hp3.trans (by decide : 0x2d95b4#64 + 4#64 = 0x2d95b8#64)) (by decide)
      (bug37_thunk_word hparse hload 12 0xaa0803e0#32 (by decide) (by decide)) (by decide)
    obtain ⟨u5, hs5, hr5, hp5⟩ := steps_of_frozen_branch (off := 0xfffffffffffc5b78#64) hs4 hr4
      (hp4.trans (by decide : 0x2d95b8#64 + 4#64 = 0x2d95bc#64)) (by decide)
      (bug37_thunk_word hparse hload 16 0x17ff16de#32 (by decide) (by decide)) (by decide)
    have hbad := hno_enter u5 hs5 hr5
    rw [hp5] at hbad; exact absurd hbad (by decide)

/-! ## 3. Small Context & Framing Helpers -/

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private theorem pre4_frame {A B C H R : SepProp} :
    A ∗ B ∗ C ∗ (H ∗ R) ⊢ (A ∗ B ∗ C ∗ H) ∗ R :=
  Entails.of_eq (by sep_perm)

private theorem post3_frame {B C H R : SepProp} :
    (B ∗ C ∗ H) ∗ R ⊢ B ∗ C ∗ (H ∗ R) :=
  Entails.of_eq (by sep_perm)

private theorem sepExists2_frame4 {A : Nat → Nat → SepProp} {B C : SepProp}
    {H : Nat → Nat → SepProp} (R : SepProp) :
    (∃ₛ pa sa : Nat, A pa sa ∗ B ∗ C ∗ H pa sa) ∗ R ⊢
      ∃ₛ pa sa : Nat, A pa sa ∗ B ∗ C ∗ (H pa sa ∗ R) :=
  Entails.trans (Entails.of_eq (sepExists_sepConj_left _ R))
    (sepExists_mono fun _ =>
      Entails.trans (Entails.of_eq (sepExists_sepConj_left _ R))
        (sepExists_mono fun _ => Entails.of_eq (by sep_perm)))

private theorem intro_two_exists {P : SepProp} {Q : Nat → Nat → SepProp} (h : P ⊢ Q 0 0) :
    P ⊢ ∃ₛ a b : Nat, Q a b :=
  Entails.trans h
    (Entails.trans (sepExists_intro (Q 0) 0) (sepExists_intro (fun a => ∃ₛ b : Nat, Q a b) 0))

private theorem execveEnvpPtr_align8 {sp0 : BitVec 64} (hsp : sp0.toNat % 16 = 0)
    (inputs : Arm64.Process.ProcessInputs) :
    (execveEnvpPtr sp0 inputs).toNat % 8 = 0 := by
  dsimp only [execveEnvpPtr]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bug37_mainCtx_to_emptyEnviron {onExit : ProcessOutcome → Prop}
    {m : VerifiedLibraries.Mallocng.MallocngIface onExit bug37Pl}
    {ExtraLoaded : SepProp} [SepPersistent ExtraLoaded]
    {sp0 tp : BitVec 64} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m ExtraLoaded sp0 nat37RecvInp 0x200040#64 0x241af0#64 tp 9
      lseFlag featWord ⊢
      EmptyEnviron bug37Pl .discarded .discarded (execveEnvpPtr sp0 (cliInputs0 nat37RecvInp)) := by
  let ctx := CliMainStartupCtx m ExtraLoaded sp0 nat37RecvInp 0x200040#64 0x241af0#64 tp 9
    lseFlag featWord
  have henvPtr : ctx ⊢ ptsToU64 (bug37Pl.symAddr "__environ") .discarded
      (execveEnvpPtr sp0 (cliInputs0 nat37RecvInp)) := by
    dsimp only [ctx, CliMainStartupCtx]; sep_frame
  have hstk : ctx ⊢ TransparentExecveStackLayout sp0 (cliInputs0 nat37RecvInp)
      0x200040#64 56 9 0x241af0#64 := by
    dsimp only [ctx, CliMainStartupCtx]; sep_frame
  have hnull : ctx ⊢ ptsToU64 (execveEnvpPtr sp0 (cliInputs0 nat37RecvInp)) .discarded 0#64 := by
    refine Entails.trans hstk ?_
    have h := envp_null_ptsTo (sp := sp0) (inputs := cliInputs0 nat37RecvInp)
      (phdrAddr := 0x200040#64) (phent := 56) (phnum := 9) (entryAddr := 0x241af0#64)
    have henvp_nil : (cliInputs0 nat37RecvInp).envp = [] := rfl
    simpa [henvp_nil] using h
  have hvsp : ctx ⊢ ⌜(cliInputs0 nat37RecvInp).Valid ∧ sp0 = _ ∧ sp0.toNat % 16 = 0⌝ :=
    Entails.trans hstk valid_and_sp
  have hbnd : ctx ⊢ ⌜(execveEnvpPtr sp0 (cliInputs0 nat37RecvInp)).toNat + 8 ≤ USER_VA_LIMIT⌝ := by
    refine Entails.trans hnull ?_
    simpa [AtomSep.ptsToU64, leBytes64] using
      ptsTo_va_bound (addr := execveEnvpPtr sp0 (cliInputs0 nat37RecvInp)) (dq := .discarded)
        (bs := leBytes64 0#64) (by decide)
  refine Entails.trans (dup_ctx hvsp (dup_ctx hbnd (dup_ctx henvPtr hnull))) ?_
  apply pure_sepConj_elim_left; rintro ⟨_, _, hsp16⟩
  apply pure_sepConj_elim_left; intro hbnd_va
  have hbnd8 : (execveEnvpPtr sp0 (cliInputs0 nat37RecvInp)).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [USER_VA_LIMIT] at hbnd_va; omega
  have hpure_env : (execveEnvpPtr sp0 (cliInputs0 nat37RecvInp)).toNat % 8 = 0 ∧
      (execveEnvpPtr sp0 (cliInputs0 nat37RecvInp)).toNat + 8 ≤ 2 ^ 64 ∧
      (bug37Pl.symAddr "__environ").toNat % 8 = 0 ∧
      (bug37Pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64 :=
    ⟨execveEnvpPtr_align8 hsp16 (cliInputs0 nat37RecvInp), hbnd8, by decide, by decide⟩
  dsimp only [EmptyEnviron]
  refine Entails.trans (assert_pure_left (pure_intro hpure_env)) ?_
  sep_perm

private theorem bug37_banner_eq :
    panicBannerBytes bug37FileBytes 213#32 20#32
      (bytesOfString "attempt to subtract with overflow") = nat37PanicBanner := by
  have hloc : (((bug37FileBytes ++ [0x3a#8]) ++ Arm64.formatDecimalNat (213#32 : BitVec 32).toNat) ++
      [0x3a#8]) ++ Arm64.formatDecimalNat (20#32 : BitVec 32).toNat =
      bytesOfString "vendor/libsignal/rust/protocol/src/double_ratchet.rs:213:20" := by decide
  unfold panicBannerBytes nat37PanicBanner CryptoVerification.SignalSession.rustPanicBanner
  simp only [bytesOfString, String.toList_append, List.map_append] at hloc ⊢
  rw [show (((((List.map (fun c => BitVec.ofNat 8 c.toNat)
      "\nthread '<unnamed>' (1) panicked at ".toList ++ bug37FileBytes) ++ [0x3a#8]) ++
      Arm64.formatDecimalNat (213#32 : BitVec 32).toNat) ++ [0x3a#8]) ++
      Arm64.formatDecimalNat (20#32 : BitVec 32).toNat) =
      List.map (fun c => BitVec.ofNat 8 c.toNat) "\nthread '<unnamed>' (1) panicked at ".toList ++
      ((((bug37FileBytes ++ [0x3a#8]) ++ Arm64.formatDecimalNat (213#32 : BitVec 32).toNat) ++
      [0x3a#8]) ++ Arm64.formatDecimalNat (20#32 : BitVec 32).toNat) by
    simp only [List.append_assoc]]
  rw [hloc]

/-! ## 4. Main Computational Disproof (`theorem disproof`) -/

/-- **The computational disproof**: unconditionally refutes `CliPqxdhBinaryCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug37`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug37_parse_ok
  let cmd : Cmd := .recv (partyAddress .B)
  let fs0 := initFsState (cliProcessInputs nat37RecvInp)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inr rfl))
  have hEqInp : pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) nat37StA2
      (wireWhisper :: nat37MsgBytes) 0#256 = nat37RecvInp :=
    pqRecvInputsFor_partyAddress realPEParams nat37StA2 (wireWhisper :: nat37MsgBytes) 0#256
  have hargv_eq : nat37RecvInp.argv = cmd.argv := rfl
  have hascii_inp : ∀ a ∈ nat37RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hargv_eq]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack nat37RecvInp.argv := by
    rw [hargv_eq]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat37_stA2_in_domain
  have hdirs : ∀ d ∈ nat37RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    rw [← hEqInp]
    exact pqInputs_dirs_loadable realPEParams nat37StA2 cmd [] (keyToBytes32 0#256)
      (wireWhisper :: nat37MsgBytes) (by simp [cmd])
  have hfiles : ∀ f ∈ nat37RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    rw [← hEqInp]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (extra := []) (by intro _ h; cases h)
      (coins := keyToBytes32 0#256) (by rw [show (keyToBytes32 0#256).length = 32 from rfl]; decide)
      (wireWhisper :: nat37MsgBytes)
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file (keyToBytes32 0#256)) := by
    dsimp only [fs0]; rw [← hEqInp]
    exact pqInputsFor_coins_entry realPEParams hpair nat37StA2 cmd (extra := [])
      (by intro _ h; cases h) (keyToBytes32 0#256) (wireWhisper :: nat37MsgBytes)
  obtain ⟨s0, hload⟩ := cli_loadState_ok hwf hbrk hascii_inp hfit_inp hdirs hfiles
  let elf_ro := maskElfRo 0x29f000 0x2d7000 elf
  have hwf_ro : elf_ro.WellFormed = true :=
    maskElfRo_wellFormed hwf (by decide) (by decide) (Or.inl (by rw [hentry]; decide))
  obtain ⟨s0_ro, hload_ro, hrel⟩ :=
    maskElfRo_loadState hload hwf_ro (bug37_rx_region_covers hparse)
  have hm_ro : BugInjection.Proofs.Computational.NatTail.RxToRoTrap.MemRxToRo
      (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem := by
    rcases hrel with ⟨m, hs0_eq, hm⟩
    rw [hs0_eq]; exact hm
  let onExit : ProcessOutcome → Prop :=
    fun out => out.signal = some 6 ∧ out.stderr = nat37PanicBanner
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug37StartupPlacement.cliAll.hrm.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug37WirePlacement
  have hro_run : ∃ s0', elf_ro.loadState (cliProcessInputs nat37RecvInp) = .ok s0' ∧
      ProcessRunsTo Program.pureMem s0' onExit := by
    refine cli_mutant_abort_runsTo_gib2 (elf := elf_ro) (i := nat37RecvInp) (onExit := onExit)
      bug37StartupPlacement bug37TlsLayout hwf_ro hentry hphdr hphent hphnum hbrk
      hascii_inp hfit_inp hdirs hfiles
      (fun s0' hl' => by
        rw [hload_ro] at hl'; injection hl' with heq; subst heq
        exact bug37_carve_static_ro hparse hload hm_ro)
      bug37_core_loaded_ok
      (Entails.trans bug37_cliAll_loaded_ok cliAllLoadedCtx_to_mutantStartupCli)
      bug37_writable_ok
      fun s0' hl' γ lseFlag featWord _hnz => ?_
    let inputs := cliInputs0 nat37RecvInp
    let auxvPtr := execveAuxvPtr s0'.sp inputs
    let auxvPairs := transparentAuxvEntries inputs 0x200040#64 56 9 0x241af0#64
    let randPtr := transparentRandomAddr inputs
    let rand16 := inputs.init.auxv.randomBytes
    let muslDeps := cliMuslAllocDepsGib2 onExit bug37StartupPlacement.cliAll
      bug37StartupPlacement.sym_errno
    let shaFrame := cliShaHwStorageInv bug37Pl
    let mRaw := mkMallocngIfaceGib2 bug37StartupPlacement.mallocng muslDeps
      auxvPtr auxvPairs randPtr rand16 0#8 γ
    let m := mallocngWithFrame mRaw shaFrame
    let tp := copyTlsTp8 (bug37Pl.atomAddr builtin_tlsAtom.id)
    let mainCtx := CliMainStartupCtx m (bug37RoLoadedCtx ∗ emp) s0'.sp nat37RecvInp
      0x200040#64 0x241af0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug37Pl tp mutantCliBinPtTlsInitBytes
    let abortRunEnv := abortEnv ∗ stdoutStream []
    let abortPre := CliAbortPre abortEnv
    have hload_proj : mainCtx ⊢ bug37RoLoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hmRaw_ctx : mainCtx ⊢ mRaw.Ctx := hm_ctx
    have hlog_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx bug37Pl :=
      mainCtx_to_maxLogOff
    have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx bug37Pl :=
      Entails.trans (Entails.trans hload_proj bug37_core_loaded_ok)
        (by
          unfold BugInjection.Proofs.Computational.NatTail.AnyBannerAbort.AnyBannerCoreLoaded
            BugInjection.Proofs.Computational.Tier1b.MutantStartup.MutantStartupCoreLoaded
          sep_cancel)
    have hwire_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Wire.Spec.WireLoadedCtx bug37Pl :=
      Entails.trans hload_proj bug37_wire_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug37Pl :=
      Entails.trans hload_proj bug37_cliAll_loaded_ok
    have hratDec_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliRatchetDecryptLoadedCtx bug37Pl :=
      Entails.trans hload_proj bug37_cliRatchetDecrypt_loaded_ok
    have hfmt_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug37Pl :=
      Entails.trans hload_proj bug37_cliRuntimeFmt_loaded_ok
    have hph_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Runtime.PanicHookSpec.PanicHookLoadedCtx bug37Pl :=
      Entails.trans hload_proj bug37_panicHook_loaded_ok
    have hex_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkPanicHookBase.PanicHookExtraCtx bug37Pl :=
      Entails.trans hload_proj bug37_panicHookExtra_loaded_ok
    have hcore_ctx := Entails.trans hload_proj bug37_protocolCore_ok
    have hcodecs_ctx := Entails.trans hload_proj bug37_protocolCodecsCore_ok
    have hcodecs_ntf := hcodecs_ctx.trans
      LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.protocolCodecsCoreCtx_to_noTryFrom
    have hsess_ctx := Entails.trans hload_proj bug37_protocolSession_ok
    have hsess_core := hsess_ctx.trans
      LibsignalBinary.Proofs.Protocol.Placement.protocolSessionCtx_to_core
    have halloc_ctx := Entails.trans hload_proj bug37_protocolAllocDrop_ok
    have hratCore_ctx := Entails.trans hload_proj bug37_protocolRatchetCore_ok
    have hmro_ctx := Entails.trans hload_proj bug37_protocolMergedRo_ok
    have hfind_ctx := Entails.trans hload_proj bug37_protocolFindRecvChain_ok
    have hpfmt_ctx := Entails.trans hload_proj bug37_protocolFmtAndErrRo_ok
    have hvarint_code := Entails.trans hload_proj bug37_decodeVarintSlow_ok
    have hio_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx bug37Pl :=
      Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
        (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
    have hbb_dalek : AbiCallOk onExit (bug37Pl.symAddr subtleBlackBoxDalekSym) mainCtx
        LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base.subtleBlackBoxU8Spec := by
      rw [show bug37Pl.symAddr subtleBlackBoxDalekSym =
        bug37Pl.atomAddr
          LibsignalBinary.Generated.Crypto.rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id
        by decide]
      exact AbiCallOk.mono_ctx (Entails.trans hload_proj bug37_subtleBlackBoxDalek_ok)
        (subtle_black_box_u8_atom_ok onExit bug37Pl)
    have hm1 : mRaw.mallocStackNeed = 4880 := rfl
    have hm2 : mRaw.reallocStackNeed = 4960 := rfl
    have hm3 : mRaw.freeStackNeed = 1680 := rfl
    have hms1 : m.mallocStackNeed = 4880 := rfl
    have hms2 : m.reallocStackNeed = 4960 := rfl
    have hms3 : m.freeStackNeed = 1680 := rfl
    have hpwire_raw := protocolExtWire_of_loaded hrt hrt_ctx hwire hwire_ctx mRaw hmRaw_ctx
      (by rw [hm2]; decide)
    have hpwire := protocolExtWire_of_loaded hrt hrt_ctx hwire hwire_ctx m hm_ctx
      (by rw [hms2]; decide)
    have hslow_raw := decodeVarintSlowOk_of_atom hpwire_raw hvarint_code (by decide) (by decide)
    have hslow := decodeVarintSlowOk_of_atom hpwire hvarint_code (by decide) (by decide)
    have hrealloc_raw := rdlReallocShrinkOk_mkMallocngIfaceGib2 bug37StartupPlacement.mallocng
      bug37StartupPlacement.cliAll.hrm.runtime muslDeps auxvPtr auxvPairs randPtr rand16 0#8 γ
      hrt_ctx hmRaw_ctx (by rw [cliMuslAllocDepsGib2_ctx]; exact Entails.rfl)
      bug37StartupPlacement.cliAll.sym_mremap bug37StartupPlacement.cliAll.sym_ret
      bug37StartupPlacement.cliAll.sym_errno_alias
      bug37StartupPlacement.cliAll.ven_mremap_ret bug37StartupPlacement.cliAll.ven_syscall_ret_errno
    have hprost_raw := protocolProstPrimitives_ok mRaw bug37ProtocolCorePlacement hcodecs_ntf
      halloc_ctx hrt_ctx hmRaw_ctx hpwire_raw hslow_raw
    have hd_raw : DeserExtDeps onExit bug37Pl mainCtx :=
      ⟨hcodecs_ntf, hwire, hwire_ctx, ⟨mRaw, hpwire_raw⟩, hvarint_code, by decide, by decide⟩
    have hext_raw : ProtocolMergeExtDeps onExit bug37Pl mainCtx mRaw :=
      ⟨hprost_raw, hpwire_raw.prost_err_from_ok, hpwire_raw.prost_err_push_ok, hslow_raw⟩
    have hsm_try_from : ∀ sretPtr slicePtr dqSlice bs pa sa,
        AbiCallOk onExit (bug37Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.signalMessageTryFromSym)
          mainCtx (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageTryFromSpec m.Heap m.Block
            sretPtr slicePtr dqSlice bs pa sa cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots
            cliProtocolOps.callStack) := fun sretPtr slicePtr dqSlice bs pa sa => by
      rw [show LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.signalMessageTryFromSym =
        LibsignalBinary.Proofs.Protocol.CodecsWireMsg7.signalMessageTryFromSym from rfl]
      exact abiCallOk_frame_conseq shaFrame
        (signal_message_try_from_full_cap_pool_sym_ok bug37StartupPlacement.mallocng muslDeps
          auxvPtr auxvPairs randPtr rand16 0#8 γ sretPtr slicePtr dqSlice bs pa sa
          cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
          (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.PoolAlloc4h1.SM_POOL_PHYS,
            LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_PHYS]; decide)
          (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.PoolAlloc4h1.SM_POOL_SLOTS,
            LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_SLOTS]; decide)
          (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smTryFromStackNeed,
            LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smSubStackNeed]; rw [hm1, hm2, hm3]; decide)
          bug37ProtocolCorePlacement hcore_ctx hcodecs_ctx halloc_ctx hratCore_ctx hmro_ctx
          hlog_ctx hrt_ctx hmRaw_ctx hpwire_raw hwire hwire_ctx hvarint_code
          hrealloc_raw (by decide) (by decide) (by decide) (by decide))
        (Nat.le_refl _) (fun _ => pre4_frame) (fun _ _ => sepExists2_frame4 shaFrame)
    have hikp_ok : ∀ sretPtr slicePtr dq bs pa sa,
        AbiCallOk onExit (bug37Pl.symAddr LibsignalBinary.Proofs.Cli.StoresSpecs.identityKeyPairTryFromSym)
          mainCtx (LibsignalBinary.Proofs.Cli.StoresSpecs.identityKeyPairTryFromSpec m
            sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots) :=
      fun sretPtr slicePtr dq bs pa sa => by
        rw [show LibsignalBinary.Proofs.Cli.StoresSpecs.identityKeyPairTryFromSym =
          LibsignalBinary.Proofs.Protocol.CoreVerify3a.identityKeyPairTryFromSym from rfl]
        exact abiCallOk_frame_conseq shaFrame
          (identity_key_pair_try_from_pool_32k_sym_ok bug37StartupPlacement.mallocng muslDeps
            auxvPtr auxvPairs randPtr rand16 0#8 γ sretPtr slicePtr dq bs pa sa
            cliKeyCodecPhys cliKeyCodecSlots (Nat.le_refl _) (Nat.le_refl _)
            bug37ProtocolCorePlacement halloc_ctx hcore_ctx hcodecs_ntf hrt_ctx hmRaw_ctx
            hlog_ctx (by decide) (by decide) hpwire_raw hwire hwire_ctx
            hvarint_code (by decide) (by decide))
          (Nat.le_refl _) (fun _ => pre4_frame) (fun _ _ =>
            Entails.trans post3_frame (by
              refine Entails.trans ?_ (sepExists_intro _ (pa - cliKeyCodecPhys))
              refine Entails.trans ?_ (sepExists_intro _ (sa - cliKeyCodecSlots))
              exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl))
    have hpk_deser_ok : ∀ sretPtr slicePtr dq bs pa sa,
        AbiCallOk onExit (bug37Pl.symAddr LibsignalBinary.Proofs.Cli.StoresSpecs.preKeyRecordDeserializeSym)
          mainCtx (LibsignalBinary.Proofs.Cli.StoresSpecs.preKeyRecordDeserializeSpec m
            sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots) :=
      fun sretPtr slicePtr dq bs pa sa => by
        rw [show LibsignalBinary.Proofs.Cli.StoresSpecs.preKeyRecordDeserializeSym =
          LibsignalBinary.Proofs.Protocol.CodecsPreKey1.preKeyRecordDeserializeSym from rfl]
        exact abiCallOk_frame_conseq shaFrame
          (pre_key_record_deserialize_pool_32k_sym_ok bug37StartupPlacement.mallocng muslDeps
            auxvPtr auxvPairs randPtr rand16 0#8 γ sretPtr slicePtr dq bs pa sa
            cliKeyCodecPhys cliKeyCodecSlots (Nat.le_refl _) (Nat.le_refl _)
            bug37ProtocolCorePlacement halloc_ctx hcodecs_ntf hrt_ctx hmRaw_ctx hpwire_raw
            hwire hwire_ctx hvarint_code (by decide) (by decide))
          (Nat.le_refl _) (fun _ => pre4_frame) (fun _ _ =>
            Entails.trans post3_frame (by
              refine Entails.trans ?_ (sepExists_intro _ (pa - cliKeyCodecPhys))
              refine Entails.trans ?_ (sepExists_intro _ (sa - cliKeyCodecSlots))
              exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl))
    have hsess_deser_ok : ∀ sretPtr slicePtr dq bs pa sa,
        AbiCallOk onExit (bug37Pl.symAddr LibsignalBinary.Proofs.Cli.StoresSpecs.sessionRecordDeserializeSym)
          mainCtx (LibsignalBinary.Proofs.Cli.StoresSpecs.sessionRecordDeserializeSpec m
            nat37Sops.sessDec nat37Sops.sessDeserBounded sretPtr slicePtr dq bs pa sa
            cliSessCodecPhys cliSessCodecSlots) := fun sretPtr slicePtr dq bs pa sa => by
      rw [show LibsignalBinary.Proofs.Cli.StoresSpecs.sessionRecordDeserializeSym =
        LibsignalBinary.Proofs.Protocol.SessionRecord1.sessionRecordDeserializeSym from rfl]
      by_cases hbnd : PoolDeserializeBounded bs
      · exact abiCallOk_frame_conseq shaFrame
          (session_record_deserialize_pool_sym_ok hd_raw bug37StartupPlacement.mallocng muslDeps
            auxvPtr auxvPairs randPtr rand16 0#8 γ hext_raw sretPtr slicePtr dq bs pa sa
            cliSessCodecPhys cliSessCodecSlots hbnd (Nat.le_refl _) (Nat.le_refl _)
            bug37ProtocolCorePlacement halloc_ctx hsess_core hmro_ctx hrt_ctx hmRaw_ctx)
          (Nat.le_refl _)
          (fun _ => Entails.trans
            (sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, _, h7, h8⟩ =>
              pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩))
            pre4_frame)
          (fun _ _ => sepExists2_frame4 shaFrame)
      · exact LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
          (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, hb, _, _⟩ => pure_intro (hbnd hb))
    have hpExt : LibsignalBinary.Proofs.Cli.ParseDefs.CliParseExtDeps onExit bug37Pl mainCtx m :=
      { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx, wire := hpwire
        decode_varint_slow_ok := hslow
        kem_pub_key_len_ok := kem_public_key_length_sym_ok bug37ProtocolCorePlacement hcore_ctx
        service_id_parse_ok := fun sr sp dq str =>
          service_id_parse_sym_ok sr sp dq str bug37ProtocolCorePlacement hpwire hcore_ctx
        read_file_missing_ok := fun sr pp df dp ent pb =>
          LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
            bug37StartupPlacement.cliAll.io hio_ctx
        read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
          LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
            bug37StartupPlacement.cliAll.io hio_ctx hm_ctx }
    have hsExt : LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresExtDeps onExit bug37Pl mainCtx m
        nat37Sops.sessDec nat37Sops.sessEnc nat37Sops.sessDeserBounded nat37Sops.sessSerBounded
        cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots :=
      { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
        read_file_missing_ok := hpExt.read_file_missing_ok
        read_file_existing_ok := hpExt.read_file_existing_ok
        identity_key_decode_ok := fun sr sp dq bs =>
          identity_key_decode_sym_ok m.Block sr sp dq bs bug37ProtocolCorePlacement hcore_ctx
            hlog_ctx (by decide) (by decide)
        public_key_eq_ok := fun pA pB dqA dqB pkA pkB =>
          public_key_eq_sym_ok pA pB dqA dqB pkA pkB bug37ProtocolCorePlacement hcore_ctx hbb_dalek
        public_key_serialize_ok := fun pkP dqPk pk pa sa =>
          public_key_serialize_sym_ok m pkP dqPk pk pa sa bug37ProtocolCorePlacement hrt hcore_ctx
            hrt_ctx hm_ctx
        identity_key_pair_try_from_ok := hikp_ok
        session_record_deserialize_ok := hsess_deser_ok
        session_record_serialize_ok := fun _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, hfalse, _, _⟩ =>
              pure_intro hfalse)
        pre_key_record_deserialize_ok := hpk_deser_ok }
    have hpath_ok : ∀ s dP nP dqD dqN d n pa sa,
        AbiCallOk onExit
          (bug37Pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id)
          mainCtx (LibsignalBinary.Proofs.Cli.StoresDefs.pathSpec m s dP nP dqD dqN d n pa sa) :=
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          bug37StartupPlacement.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx
    have hintra := LibsignalBinary.Proofs.Cli.Stores1.cliStoresIntraDeps_mk
      bug37StartupPlacement.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
      (Entails.trans hload_proj bug37_cliStoresDirPut_ok) hsExt hpath_ok
      (fun s sP dq bs pa sa hne =>
        LibsignalBinary.Proofs.Cli.Stores1.decode_kyber_pre_key_ok m
          bug37StartupPlacement.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
          s sP dq bs pa sa hne)
    have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
      bug37StartupPlacement.cliAll.stores bug37StoresSyms (cliAllLoadedCtx_to_stores hcli_ctx)
      hsExt hintra (storesPollStack_le m) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _)
    have hstore_deps : Bug37DecryptStoreDeps onExit bug37Pl mainCtx m nat37Sops :=
      { load_session_ok := hstores.load_session_ok
        vt_load_session := hstores.vt_load_session
        poll_load_session_ok := hstores.poll_load_session_ok
        fut_drop_noop_ok := hstores.fut_drop_noop_ok }
    have htp_ctx : mainCtx ⊢ tpidrOwn .discarded tp := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have htid_ctx : mainCtx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32 := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hlse_ctx : mainCtx ⊢ ptsToU8 (bug37Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      rw [show bug37Pl.symAddr "__aarch64_have_lse_atomics" =
        bug37Pl.atomAddr aarch64_have_lse_atomicsAtom.id by decide]
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have his_zero := is_zero_slow_path_sym_ok (onExit := onExit) tp .full 1#64
      bug37PanicHookPlacement bug37PanicHookExtraPlacement hph_ctx
    have htp_bnd : (copyTlsTp8 (bug37Pl.atomAddr builtin_tlsAtom.id) + 0x10#64).toNat + 80 ≤ 2 ^ 64 := by
      decide
    have honExit_37 : ∀ fs : Arm64.FsState,
        onExit { exitCode := 134#64, signal := some 6, stdout := [],
                 stderr := nat37PanicBanner, fs := fs } := fun _ => by
      dsimp only [onExit]
      exact ⟨rfl, rfl⟩
    have habort_37 : abortPre ⊢
        BugInjection.Proofs.Computational.NatTail.AnyBannerAbort.AnyBannerAbortPre
          onExit bug37Pl tp nat37PanicBanner :=
      anyBannerAbortPre_of_cliAbortPre (onExit := onExit) (pl := bug37Pl)
        (banner := nat37PanicBanner) htp_bnd bug37TlsLayout honExit_37
    have hsub_ovf := anyBanner_panic_const_sub_ok (onExit := onExit) tp (execveEnvpPtr s0'.sp inputs)
      lseFlag PANIC_HOOK_STACK
      (bug37Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom.id)
      bug37FileBytes nat37PanicBanner 213#32 20#32 abortPre bug37_banner_eq (by decide)
      bug37PanicHookPlacement bug37StartupPlacement.cliAll.hrm.runtime bug37PanicHookExtraPlacement
      hph_ctx hrt_ctx hex_ctx htp_ctx htid_ctx hlse_ctx bug37_mainCtx_to_emptyEnviron
      habort_37 his_zero
    have hcal : Bug37TryDecryptCallees onExit bug37Pl mainCtx m realCrypto.F cliProtocolOps
        abortPre :=
      { local_ik_ok := fun sretPtr selfPtr dq sd => by
          refine abiCallOk_conseq
            (session_state_local_ik_exact_sym_ok m.Block sretPtr selfPtr dq sd
              cliProtocolOps.callStack bug37ProtocolCorePlacement hcore_ctx hsess_core halloc_ctx
              hlog_ctx (by dsimp only [cliProtocolOps]; decide) (by decide) (by decide))
            (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => sepConj_mono_left _ ?_)
          dsimp only [decodeIdentityKey, LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey]
          cases (PublicKey.deserialize sd.localIdentityPublic).map IdentityKey.mk with
          | ok _ => exact Entails.rfl
          | error _ => exact sepExists_mono fun _ => sepExists_mono fun _ => (by
              refine Entails.trans ?_ (sepExists_intro _ (bug37Pl.atomAddr
                LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id))
              refine Entails.trans ?_ (sepExists_intro _ (26#64))
              sep_perm)
        remote_ik_ok := fun sretPtr selfPtr dq sd => by
          refine abiCallOk_conseq
            (session_state_remote_ik_exact_sym_ok m.Block sretPtr selfPtr dq sd
              cliProtocolOps.callStack bug37ProtocolCorePlacement hcore_ctx hsess_core halloc_ctx
              hlog_ctx (by dsimp only [cliProtocolOps]; decide) (by decide) (by decide))
            (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => sepConj_mono_left _ ?_)
          cases h_emp : sd.remoteIdentityPublic.isEmpty
          · simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [decodeIdentityKey, LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey,
              Except.map]
            cases PublicKey.deserialize sd.remoteIdentityPublic with
            | ok _ => exact Entails.rfl
            | error _ => exact sepExists_mono fun _ => sepExists_mono fun _ => (by
                refine Entails.trans ?_ (sepExists_intro _ (bug37Pl.atomAddr
                  LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id))
                refine Entails.trans ?_ (sepExists_intro _ (27#64))
                sep_perm)
          · simp only [↓reduceIte]; exact Entails.rfl
        same_account_ok := fun ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB =>
          identity_key_is_same_account_sym_ok ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
            ikA nmA devA ikB nmB devB bug37ProtocolCorePlacement hpwire hcore_ctx hbb_dalek
        tr_from_session_ok := fun sretPtr stPtr sd selfS pa sa hrcs =>
          tr_from_session_state_sym_ok m sretPtr stPtr sd selfS pa sa
            cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
            bug37ProtocolCorePlacement hcore_ctx hsess_core hratCore_ctx halloc_ctx hmro_ctx
            hlog_ctx hrt_ctx hm_ctx hrcs (by decide) (by decide)
            (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
            (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.TripleRatchet11.trFromStackNeed]
                rw [hms3]; decide)
        find_recv_ck_ok := fun sretPtr rsPtr ekPtr dqRs dqEk rs ek =>
          ratchet_find_recv_chain_key_sym_ok m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek
            cliProtocolOps.callStack (by dsimp only [cliProtocolOps]; decide)
            bug37ProtocolCorePlacement hcore_ctx hfind_ctx hmro_ctx hpfmt_ctx hlog_ctx
            hbb_dalek (by decide) (by decide) (by decide)
        addr_fmt_ok := fun addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa => by
          by_cases hlen : nameBytes.length ≤ 1048576
          · exact anyExit_protocol_addr_fmt_bounded_ok m bug37ProtocolCorePlacement
              bug37ProtocolPlacement2 bug37PanicHookPlacement bug37PanicHookExtraPlacement
              bug37RuntimeFmtPlacement hrt (by decide) hrt_ctx hm_ctx hcli_ctx hfmt_ctx hph_ctx
              hex_ctx hpfmt_ctx (by rw [hms2]; decide) ⟨by rw [hms1]; decide, by rw [hms2]; decide⟩
              addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa hlen
          · exact LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
              (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, _, _, _, hbad, _, _⟩ =>
                pure_intro (hlen hbad))
        consume_mk_ok := fun sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa =>
          bug37_consume_message_key_ok realCrypto.F m.Heap m.Block abortPre
            sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
            cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots cliProtocolOps.callStack
            (by dsimp only [cliProtocolOps, PANIC_HOOK_STACK]; decide)
            (by decide) (by decide) (by decide) (by decide)
            (Entails.trans hload_proj bug37_consumeMkCtx_ok) hsub_ovf }
    have hpool := ratchetSmallPool_withFrame
      (ratchetSmallPool_of_ratchetDecrypt bug37StartupPlacement.mallocng muslDeps
        auxvPtr auxvPairs randPtr rand16 0#8 γ bug37StartupPlacement.cliAll.hrm
        hratDec_ctx hrt_ctx hmRaw_ctx)
      shaFrame
    have hrun_deps : Bug37RunDeps onExit bug37Pl mainCtx m cliProtocolOps nat37Sops abortRunEnv :=
      { dir_get_ok := LibsignalBinary.Proofs.Cli.Stores1.dir_get_ok
          bug37StartupPlacement.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hpath_ok
        cli_address_ok := LibsignalBinary.Proofs.Cli.Stores1.cli_address_ok m
          bug37StartupPlacement.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
        signal_msg_try_from_ok := hsm_try_from
        decrypt_signal_ok := fun sretPtr smPtr remotePtr localPtr sessPtr idPtr dqSm dqR dqL
            entries sm smAddrs rName0 rDev0 lName0 lDev0 chSess pa sa =>
          bug37_decrypt_signal_ok m hpool cliProtocolOps nat37Sops abortRunEnv abortPre
            bug37StartupPlacement.cliAll.hrm hratDec_ctx hrt_ctx hm_ctx hstore_deps
            (fun curEntries => Entails.trans (by dsimp only [abortRunEnv]; sep_perm)
              (sepExists_intro _ curEntries))
            (fun sretP stateP senderP receiverP smP dS dR dSm sd0 sm0 smA mT sT sNm sDv rNm rDv pA sA =>
              bug37_ratchet_try_decrypt_ok m realCrypto.F cliProtocolOps abortPre
                bug37StartupPlacement.cliAll.hrm.no_veneers
                (Entails.trans hload_proj bug37_tryDecryptAtom_ok) hcal
                sretP stateP senderP receiverP smP dS dR dSm sd0 sm0 smA mT sT sNm sDv rNm rDv pA sA)
            sretPtr smPtr remotePtr localPtr sessPtr idPtr dqSm dqR dqL entries sm smAddrs
            rName0 rDev0 lName0 lDev0 chSess pa sa }
    have hmain_deps : MainCalleeDeps onExit bug37Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (Bug37RunDom cliProtocolOps nat37Sops))
        bug37RunEval (bug37RunPhys cliProtocolOps nat37Sops)
        (bug37RunSlots cliProtocolOps nat37Sops) (bug37RunStack m cliProtocolOps nat37Sops)
        abortRunEnv :=
      { placement := bug37StartupPlacement.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans hload_proj
          (Entails.trans bug37_core_loaded_ok
            (by unfold BugInjection.Proofs.Computational.NatTail.AnyBannerAbort.AnyBannerCoreLoaded
                  LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel))
        runtime := hrt
        runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
        address_ok := hrun_deps.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          bug37_cli_run_ok m cliProtocolOps nat37Sops hrun_deps bug37StartupPlacement.cliAll
            hcli_ctx hrt_ctx hm_ctx sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let origStdin : List (BitVec 8) := wireWhisper :: nat37MsgBytes
    let pairs := transparentArgvPairs inputs
    have hcap : (keyToBytes32 0#256).length ≤ FILE_CAP := by
      rw [show (keyToBytes32 0#256).length = 32 from rfl]; decide
    have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true := by
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v, origStdin]
      have h1 := nat37MsgBytes_len.2
      have h2 : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = 1048576 := by decide
      exact decide_eq_true (by simp only [List.length_cons]; omega)
    have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
        LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := by
      simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (Bug37RunDom cliProtocolOps nat37Sops) bug37RunEval
        (bug37RunPhys cliProtocolOps nat37Sops) (bug37RunSlots cliProtocolOps nat37Sops)
        (bug37RunStack m cliProtocolOps nat37Sops) abortEnv (execveArgvPtr s0'.sp) v pairs
        fs0.entries (some (keyToBytes32 0#256)) origStdin [] (2 ^ 30) 130800,
      emp, ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0'.sp) v pairs
        fs0.entries (some (keyToBytes32 0#256)) origStdin [] Entails.rfl (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      have hpoll : nat37Sops.pollStack = 50000 := rfl
      unfold mainStackNeed bug37RunStack bug37DecStack bug37TdStack bug37TdMcs cliProtocolOps
      rw [hpoll, hms1, hms2, hms3]
      decide
    · intro rb_in hx0 hx1
      have hbrk_ro : elf_ro.brkStart.toNat ≤ Arm64.Process.STACK_BASE_MIN := hbrk
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk_ro hascii_inp hfit_inp hl'
      have htail_bnd : (execveArgvPtr s0'.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs, inputs]
        rw [transparentArgvPairs_cliInputs0_length nat37RecvInp, hargv_eq]; rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs, inputs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd nat37RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr hargv_eq k
            (transparentArgvPairs_cliInputs0_length nat37RecvInp ▸ hk) hk'))
      have hpa_ok : mainValidPhys (bug37RunPhys cliProtocolOps nat37Sops) origStdin.length ≤ 2 ^ 30 := by
        unfold mainValidPhys bug37RunPhys bug37DecPhys bug37TdPhys
          cliProtocolOps nat37Sops cliStoresSpqrOps
          LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps
        decide
      have hsa_ok : mainValidSlots (bug37RunSlots cliProtocolOps nat37Sops) origStdin.length ≤ 130800 := by
        unfold mainValidSlots bug37RunSlots bug37DecSlots bug37TdSlots
          cliProtocolOps nat37Sops cliStoresSpqrOps
          LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps
        decide
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          (keyToBytes32 0#256).length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) →
          Bug37RunDom cliProtocolOps nat37Sops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin) (keyToBytes32 0#256) ∧
          (∀ st'' out, bug37RunEval fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin) (keyToBytes32 0#256) =
              .ok (st'', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st'') := by
        intro pn pd had _ _ _
        have heq := Option.some.inj (hparse_v.symm.trans had)
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨nat37_run_dom_ok, fun _ _ hok => nomatch hok⟩
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      rw [hparse_v]
      simp only [hcap, hwin, hnover, true_and, bug37RunEval,
        LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0'.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug37Pl 1#64 0 ∗
          AtomSep.stdinStream origStdin ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug37Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug37Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug37Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0'.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug37Pl 1#64 0 ∗
            AtomSep.stdinStream origStdin ∗ CliHwStorageInv bug37Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) Entails.rfl) ?_
      dsimp only [abortEnv]
      repeat rw [sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte, bug37RunEval]
      exact Entails.rfl
  obtain ⟨s0_ro', hload_ro', hruns_ro⟩ := hro_run
  rw [hload_ro] at hload_ro'; injection hload_ro' with heq; subst heq
  obtain ⟨hruns, hno_enter⟩ :=
    processRunsTo_ro_transfer (aligned4Pred_rangeMask (by decide) (by decide)) hrel hruns_ro
  have hnone : cliRun elf nat37RecvInp = none :=
    cliRun_eq_none_of_processRunsTo_unmatched hload hruns
      fun o out ⟨hsig, herr⟩ => nat37_unmatched_outcome o out hsig herr
  exact binaryRefinementRefuted_of_recv_whisper_unmatched hparse nat37StA2 nat37_stA2_in_domain
    nat37MsgBytes nat37MsgBytes_lt_pow32 0#256 hnone
    (nat37_not_sample_ntt_stuck hparse hload hno_enter)

end BugInjection.Proofs.Computational.Natural.Bug37
