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
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.Tier1b.Bug13Witness
import BugInjection.Proofs.Computational.Bug13.Carve
import BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom
import BugInjection.Proofs.Computational.Synthetic.RunnerKit

/-!
# Computational Disproof Carrier of `Synthetic/Bug13` (`synthetic-signal-msg-canonical-mac`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-signal-msg-canonical-mac` via `Bug13.Carve`, `Bug13.SignalMessageTryFrom`,
`Tier1b.SpqrRecvNoDecaps`, `Synthetic.RunnerKit`, and `Tier1b.Bug13Witness`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Synthetic.Bug13

open Arm64
open AtomSep (
  Entails emp pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_elim_left sepExists_elim sepExists_intro
)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx rust_no_alloc_shim_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq decodeVarintSlowOk_of_atom)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  encLenWireSignalMessageAtom wire_signal_message_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom prostEncodeVarintVecAtom prostInt32MergeAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.AllocGrow (vecIntoBoxedSliceAtom)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSpeAtom drop_glue_spe_val_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (vec_into_boxed_slice_budget_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (smSubStackNeed smTryFromStackNeed)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_handshakeKeysDerive
  protocolRatchetPqxdhCtx_to_initBobSession protocolRatchetPqxdhCtx_to_mkgGen
  protocolRatchetPqxdhCtx_to_pqxdhAccept protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (signalMessageTryFromSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageTryFromSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr otrEncryptCoinsSpec)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.Stores1 (
  abiCallOk_of_pre_false cliMainRunLeafDeps_mk cliStoresIntraDeps_mk decode_kyber_pre_key_ok
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortRunEnv cliAbortRunEnv_with_fsEntries
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds storesPollStack_le)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cliSessCodecPhys cliSessCodecSlots
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink (rdlReallocShrinkOk_cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full cli_memcpy_uninit_of_nonProtocol mainCtx_to_lse
  nonProtocol_to_cliAll nonProtocol_to_runtime nonProtocol_to_spqrFull nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff spqrFullLoadedCtx_to_varintSlow
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_initialize_bob_session_of_ctxs
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol cli_protocolExtWire_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_public_key_deserialize_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_consume_mk_of_ctxs cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_nonProtocol
  cli_set_session_state_of_ctx cli_signal_msg_verify_mac_of_atoms
)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  binaryRefinementRefuted_of_recvWhisper_ne
)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (
  cli_spqr_recv_noDecaps_pool_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1b.Bug13Witness (
  bug13Hops bug13HrmStack bug13ProtocolOps bug13SignalMessageTryFrom bug13SpqrRecvTerminates
  bug13StA1 bug13StoresSpqrOps bug13WireBody bug13_recv_exec_and_ne bug13_stA1_in_domain
  bug13_stdin_len_le
)
open BugInjection.Proofs.Computational.Bug13.Carve (
  bug13FullPlacement bug13LoadedCtx bug13Pl bug13TlsLayout
  bug13_carve_static bug13_cliHrm_loaded_ok bug13_cliStoresDirPut_ok bug13_cliTryDecrypt_loaded_ok
  bug13_computeMac_loaded_ok bug13_cst8_offa8_loaded_ok bug13_edwardsTorsionFree_ok
  bug13_findRecvChain_ok bug13_mutantSmEncode_loaded_ok bug13_mutantTryFrom_loaded_ok
  bug13_nonProtocol_loaded_ok bug13_parse_ok bug13_pqxdhCanon_ok
  bug13_protocolCoreSubCtxs_ok bug13_protocolRatchetPqxdh_ok bug13_protocolSession_ok
  bug13_ratchetPanicLoc_ok bug13_serializeAddrs_loaded_ok bug13_sessionSerialize_ok
  bug13_setSessionState_ok bug13_verifyMac_loaded_ok bug13_writable_ok
)
open BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom (
  Bug13TryFromEnv bug13SmTryFromAtom bug13TryFromPhysNeed bug13TryFromSlotsNeed
  bug13TryFromPhysNeed_le_of_canonical bug13WireBody_canonical
  bug13_signal_message_try_from_ok mutBytesMergeAtomId mutDropGlueSpeAtomId
  mutEncLenWireSmAtomId mutEncodeVarintAtomId mutInt32MergeAtomId mutIntoBoxedSliceAtomId
)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  MutantCliDeps cli_mutant_recv_with_runsTo mutantAbortTid mutantM mutantMainCtx mutantOnExit
  vacuous_cliHrm_decPrekey_ok vacuous_cliHrm_enc_ok vacuous_cliHrm_init_ok
)

private theorem bug13_addr_encLen :
    bug13Pl.atomAddr encLenWireSignalMessageAtom.id = bug13Pl.atomAddr mutEncLenWireSmAtomId := by
  decide

private theorem bug13_addr_encodeVarint :
    bug13Pl.atomAddr prostEncodeVarintVecAtom.id = bug13Pl.atomAddr mutEncodeVarintAtomId := by
  decide

private theorem bug13_addr_bytesMerge :
    bug13Pl.atomAddr prostBytesMergeVecAtom.id = bug13Pl.atomAddr mutBytesMergeAtomId := by
  decide

private theorem bug13_addr_int32Merge :
    bug13Pl.atomAddr prostInt32MergeAtom.id = bug13Pl.atomAddr mutInt32MergeAtomId := by
  decide

private theorem bug13_addr_dropSpe :
    bug13Pl.atomAddr dropGlueSpeAtom.id = bug13Pl.atomAddr mutDropGlueSpeAtomId := by
  decide

private theorem bug13_addr_intoBoxed :
    bug13Pl.atomAddr vecIntoBoxedSliceAtom.id = bug13Pl.atomAddr mutIntoBoxedSliceAtomId := by
  decide

private theorem bug13_addr_smTryFrom :
    bug13Pl.symAddr signalMessageTryFromSym = bug13Pl.atomAddr bug13SmTryFromAtom.id := by
  decide

private theorem bug13_tryFrom_env (inp : CryptoVerification.SignalSession.Inputs)
    (oBug : CryptoVerification.SignalSession.Outcome)
    (s0 : Arm64.State) (γ : AtomSep.GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let Q0 : CryptoVerification.SignalSession.Outcome → Prop := (· = oBug)
    let m := mutantM bug13FullPlacement s0.sp inp Q0 2097216#64 9 γ
    let mainCtx := mutantMainCtx bug13FullPlacement bug13LoadedCtx s0.sp inp Q0 2097216#64 9
      γ lseFlag featWord
    Bug13TryFromEnv (ctx := mainCtx) m := by
  intro Q0 m mainCtx
  let hplStart := cliStartupPlacement_of_full bug13FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug13FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug13FullPlacement.wire
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug13_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrtCtx := nonProtocol_to_runtime hnp
  have hprotoWire :
      LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire _ bug13Pl mainCtx m :=
    cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
  have hslow := decodeVarintSlowOk_of_atom hprotoWire
    (spqrFullLoadedCtx_to_varintSlow (nonProtocol_to_spqrFull hnp))
  have hprost := protocolProstPrimitives_ok m bug13FullPlacement.protocolFull.core
    (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.codecsCore)
    (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.allocDrop) hrtCtx hm_ctx hprotoWire hslow
  exact
    { hcode := mainCtx_to_loaded bug13_mutantTryFrom_loaded_ok
      hcodeEnc := mainCtx_to_loaded bug13_mutantSmEncode_loaded_ok
      hroA8 := mainCtx_to_loaded bug13_cst8_offa8_loaded_ok
      hno_ven := fun _ => rfl
      hno_venEnc := fun _ => rfl
      henclen := fun ptr dq msg => bug13_addr_encLen ▸
        wire_signal_message_encoded_len_ctx_ok ptr dq msg
          (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.codecsCore)
      hvarint := fun val vPtr bPtr c bs => bug13_addr_encodeVarint ▸
        hprost.encode_varint_cap_ok val vPtr bPtr c bs
      hmemcpy := cli_memcpy_uninit_of_nonProtocol bug13FullPlacement hnp
      hbytesMerge := fun wt vP bPP sP dP dq oldBs bs pa sa => bug13_addr_bytesMerge ▸
        hprost.bytes_merge_vec_ok wt vP bPP sP dP dq oldBs bs pa sa
      hint32Merge := fun wt vP bPP sP dP dq oldV bs pa sa => bug13_addr_int32Merge ▸
        hprost.int32_merge_ok wt vP bPP sP dP dq oldV bs pa sa
      hnoAllocShim := rust_no_alloc_shim_in_runtime_ctx bug13FullPlacement.runtime hrtCtx
      halloc := fun pa sa =>
        rust_alloc_in_runtime_ctx m pa sa bug13FullPlacement.runtime hrtCtx hm_ctx
      hdropSpe := fun selfPtr rv pa sa => bug13_addr_dropSpe ▸
        drop_glue_spe_val_atom_ok m selfPtr rv pa sa bug13FullPlacement.protocolFull.core
          (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.allocDrop) hrtCtx hm_ctx
      hpkDeser := cli_public_key_deserialize_of_nonProtocol (ExtraCtx := emp) hplStart
        bug13_protocolCoreSubCtxs_ok.core
      hintoBoxed := fun selfPtr bs pa sa => bug13_addr_intoBoxed ▸
        vec_into_boxed_slice_budget_atom_ok m selfPtr bs pa sa
          bug13FullPlacement.protocolFull.core
          (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.allocDrop) hrtCtx hm_ctx
          (rdlReallocShrinkOk_cliMkMallocngGib2 hplStart s0.sp inp Q0 2097216#64 9 γ hrtCtx hm_ctx)
      hdealloc := fun ptr req pa sa => abiCallOk_conseq
        (rust_dealloc_block_in_runtime_ctx m ptr req pa sa bug13FullPlacement.runtime
          hrtCtx hm_ctx)
        (Nat.le_refl _) (fun _ => Entails.rfl)
        (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)) }

private theorem bug13_try_from_ok (inp : CryptoVerification.SignalSession.Inputs)
    (oBug : CryptoVerification.SignalSession.Outcome)
    (s0 : Arm64.State) (γ : AtomSep.GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let Q0 : CryptoVerification.SignalSession.Outcome → Prop := (· = oBug)
    let onExit := mutantOnExit Q0
    let m := mutantM bug13FullPlacement s0.sp inp Q0 2097216#64 9 γ
    let mainCtx := mutantMainCtx bug13FullPlacement bug13LoadedCtx s0.sp inp Q0 2097216#64 9
      γ lseFlag featWord
    ∀ sretPtr slicePtr dq bs pa sa, bs = bug13WireBody →
      AtomSep.AbiCallOk onExit (bug13Pl.symAddr signalMessageTryFromSym) mainCtx
        (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
          bug13SignalMessageTryFrom) := by
  intro Q0 onExit m mainCtx
  have htryEnv := bug13_tryFrom_env inp oBug s0 γ lseFlag featWord
  have hsm_tf_stk : smTryFromStackNeed m ≤ cliProtocolOps.callStack := by
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
    dsimp only [smTryFromStackNeed, smSubStackNeed, cliProtocolOps]; omega
  have hsm_tf_phys := bug13TryFromPhysNeed_le_of_canonical bug13WireBody_canonical
  have hsm_tf_slots : bug13TryFromSlotsNeed ≤ cliProtocolOps.tryFromSlots := by decide
  intro sretPtr slicePtr dq bs pa sa hbs; subst hbs; rw [bug13_addr_smTryFrom]
  refine abiCallOk_conseq
    (bug13_signal_message_try_from_ok m htryEnv sretPtr slicePtr dq bug13WireBody
      bug13WireBody_canonical pa sa) hsm_tf_stk (fun _ => ?_) (fun _ _ => ?_)
  · dsimp only [signalMessageTryFromSpec,
      BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom.bug13SignalMessageTryFromSpec]
    exact AtomSep.sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      pure_intro ⟨h1, h2, h3, h4, h5, h6, h7,
        Nat.le_trans hsm_tf_phys h8, Nat.le_trans hsm_tf_slots h9⟩)
  · dsimp only [signalMessageTryFromSpec,
      BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom.bug13SignalMessageTryFromSpec]
    refine sepExists_elim fun pa' => sepExists_elim fun sa' =>
      pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left
      ⟨Nat.le_trans (Nat.sub_le_sub_left hsm_tf_phys pa) hpa',
       Nat.le_trans (Nat.sub_le_sub_left hsm_tf_slots sa) hsa'⟩ Entails.rfl

private theorem bug13_proto_ok (inp : CryptoVerification.SignalSession.Inputs)
    (oBug : CryptoVerification.SignalSession.Outcome)
    (s0 : Arm64.State) (γ : AtomSep.GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let Q0 : CryptoVerification.SignalSession.Outcome → Prop := (· = oBug)
    let onExit := mutantOnExit Q0
    let abortTidEnv := mutantAbortTid bug13Pl Q0
      CryptoVerification.BugInjection.mutantCliBinPtTlsInitBytes
    let m := mutantM bug13FullPlacement s0.sp inp Q0 2097216#64 9 γ
    let mainCtx := mutantMainCtx bug13FullPlacement bug13LoadedCtx s0.sp inp Q0 2097216#64 9
      γ lseFlag featWord
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol onExit bug13Pl mainCtx m
      realCrypto.F realPqxdhPrims.K bug13ProtocolOps (CliAbortPre abortTidEnv) := by
  intro Q0 onExit abortTidEnv m mainCtx
  let hplStart := cliStartupPlacement_of_full bug13FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug13FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug13FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug13FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug13_nonProtocol_loaded_ok
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug13_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hlse : mainCtx ⊢ _ := mainCtx_to_lse bug13FullPlacement
  exact cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
    (allowExcuse := False) (allowVerifyMac := True) (spqrRecvTerm := bug13SpqrRecvTerminates)
    (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
    (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
    (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
    (createChainEval := cliProtocolOps.createChainEval)
    (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
    (consumeMkDom := cliProtocolOps.consumeMkDom) (verifyMacEval := cliProtocolOps.verifyMacEval)
    (deriveKeys := cliProtocolOps.deriveKeys) (commitSpqrState := true)
    (signalMsgTryFromDom := fun bs => bs = bug13WireBody)
    (signalMsgTryFromEval := bug13SignalMessageTryFrom)
    (signalMsgTryFrom_ser_len := bug13ProtocolOps.signalMsgTryFrom_ser_len)
    (allowPksmTryFrom := False) (allowSetUnack := True)
    hplStart hplFmt hrt hwire rfl bug13_nonProtocol_loaded_ok
    bug13_protocolCoreSubCtxs_ok (fun _ => hfmt_load) (fun h => False.elim h)
    (bug13_try_from_ok inp oBug s0 γ lseFlag featWord) (fun h => False.elim h)
    (fun _ => bug13_protocolSession_ok)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok bug13_setSessionState_ok)
    (fun _ => cli_signal_msg_verify_mac_of_atoms (ExtraCtx := emp) hplStart hrt hwire
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
      bug13_verifyMac_loaded_ok bug13_computeMac_loaded_ok bug13_serializeAddrs_loaded_ok)
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
      (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
    (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
      hplStart hrt hwire {} {} bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
      (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
      (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_initBobSession)
      bug13_pqxdhCanon_ok bug13_edwardsTorsionFree_ok
      (fun pP aP sP dqP dqK u aK pa sa =>
        cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug13FullPlacement hrt _ _ s0.sp γ
          hnp mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide)
          pP aP sP dqP dqK u aK pa sa))
    (fun h => False.elim h)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
      (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
      (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_mkgGen))
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok bug13_findRecvChain_ok)
    (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
      (consumeMkDom := cliProtocolOps.consumeMkDom)
      hplStart hrt hwire bug13TlsLayout rfl bug13_nonProtocol_loaded_ok
      bug13_protocolCoreSubCtxs_ok bug13_findRecvChain_ok
      (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_consumeMk)
      bug13_ratchetPanicLoc_ok)
    (fun pP aP sP dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol bug13FullPlacement hrt _ _ s0.sp γ hnp
        mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
    (cli_spqr_recv_noDecaps_pool_of_nonProtocol (spqrRecvTerm := bug13SpqrRecvTerminates)
      (fun _ _ h => h.1) bug13FullPlacement hrt hplFmt _ _ s0.sp γ lseFlag hnp
      (nonProtocol_to_cliRuntimeFmt hnp) hlse mainCtx_to_maxLogOff hm_ctx)
    (fun h => False.elim h)

private theorem bug13_deps (inp : CryptoVerification.SignalSession.Inputs)
    (oBug : CryptoVerification.SignalSession.Outcome) :
    MutantCliDeps bug13FullPlacement 2097216#64 9
      CryptoVerification.BugInjection.mutantCliBinPtTlsInitBytes
      bug13LoadedCtx inp oBug bug13ProtocolOps bug13Hops := by
  intro s0 γ lseFlag featWord m mainCtx
  let hplStart := cliStartupPlacement_of_full bug13FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug13FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug13FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug13FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug13_nonProtocol_loaded_ok
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug13_nonProtocol_loaded_ok
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrtCtx := nonProtocol_to_runtime hnp
  have hwireCtx := nonProtocol_to_wire hnp
  have hprotoWire :
      LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire _ bug13Pl mainCtx m :=
    cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
  have hproto := bug13_proto_ok inp oBug s0 γ lseFlag featWord
  have hioCtx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx bug13Pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
      (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
  have hpExt : CliParseExtDeps _ bug13Pl mainCtx m :=
    { runtime := hrt, runtimeCtx := hrtCtx, mallocCtx := hm_ctx, wire := hprotoWire
      decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
      read_file_missing_ok := fun sr pp df dp ent pb =>
        LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
          hplStart.cliAll.io hioCtx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
          hplStart.cliAll.io hioCtx hm_ctx }
  have hsExt : CliStoresExtDeps _ bug13Pl mainCtx m
      bug13StoresSpqrOps.sessDec bug13StoresSpqrOps.sessEnc
      bug13StoresSpqrOps.sessDeserBounded bug13StoresSpqrOps.sessSerBounded
      cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots :=
    { runtime := hrt, runtimeCtx := hrtCtx, mallocCtx := hm_ctx
      read_file_missing_ok := hpExt.read_file_missing_ok
      read_file_existing_ok := hpExt.read_file_existing_ok
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
        hplStart bug13_protocolCoreSubCtxs_ok.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
        hplStart hwire bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
      identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug13_nonProtocol_loaded_ok
        bug13_protocolCoreSubCtxs_ok
      session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug13_nonProtocol_loaded_ok
        bug13_protocolCoreSubCtxs_ok
      session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug13_nonProtocol_loaded_ok
        bug13_protocolCoreSubCtxs_ok bug13_sessionSerialize_ok
      pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug13_nonProtocol_loaded_ok
        bug13_protocolCoreSubCtxs_ok }
  have hintra := cliStoresIntraDeps_mk hplStart.cliAll.stores
    (cliAllLoadedCtx_to_stores hcli_ctx) (mainCtx_to_loaded bug13_cliStoresDirPut_ok) hsExt
    (fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrtCtx hm_ctx)
    (fun s sP dq bs pa sa hne =>
      decode_kyber_pre_key_ok m hplStart.cliAll.parse
        (cliAllLoadedCtx_to_parse hcli_ctx) hpExt s sP dq bs pa sa hne)
  have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
    (sops := bug13StoresSpqrOps) hplStart.cliAll.stores bug13FullPlacement.cliStoresSyms
    (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hintra (storesPollStack_le m)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  have hs : CliExtStoresSpqr _ bug13Pl mainCtx m realCrypto.F realPqxdhPrims.K
      bug13ProtocolOps bug13StoresSpqrOps
      (CliAbortPre (mutantAbortTid bug13Pl (· = oBug)
        CryptoVerification.BugInjection.mutantCliBinPtTlsInitBytes)) :=
    { runtime := hrt, runtimeCtx := hrtCtx, wire := hwire, wireCtx := hwireCtx
      decode_varint_slow_ok := hpExt.decode_varint_slow_ok
      protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
        hplStart hplFmt hrt bug13_nonProtocol_loaded_ok hfmt_load
        bug13_protocolCoreSubCtxs_ok.fmtPrimary
      fut_drop_noop_ok := hstores.fut_drop_noop_ok
      vt_load_session := hstores.vt_load_session, vt_store_session := hstores.vt_store_session
      vt_get_id_kp := hstores.vt_get_id_kp, vt_get_local_reg := hstores.vt_get_local_reg
      vt_save_identity := hstores.vt_save_identity, vt_is_trusted_id := hstores.vt_is_trusted_id
      vt_get_identity := hstores.vt_get_identity, vt_get_spk := hstores.vt_get_spk
      vt_get_opk := hstores.vt_get_opk, vt_remove_opk := hstores.vt_remove_opk
      vt_get_kpk := hstores.vt_get_kpk, vt_mark_kpk := hstores.vt_mark_kpk
      load_session_ok := hstores.load_session_ok, store_session_ok := hstores.store_session_ok
      get_id_kp_ok := hstores.get_id_kp_ok, get_local_reg_ok := hstores.get_local_reg_ok
      save_identity_ok := hstores.save_identity_ok, is_trusted_id_ok := hstores.is_trusted_id_ok
      get_identity_ok := hstores.get_identity_ok, get_spk_ok := hstores.get_spk_ok
      get_opk_ok := hstores.get_opk_ok, remove_opk_ok := hstores.remove_opk_ok
      get_kpk_ok := hstores.get_kpk_ok, mark_kpk_ok := hstores.mark_kpk_ok
      poll_load_session_ok := hstores.poll_load_session_ok
      poll_store_session_ok := hstores.poll_store_session_ok trivial
      poll_get_id_kp_ok := hstores.poll_get_id_kp_ok
      poll_get_local_reg_ok := hstores.poll_get_local_reg_ok
      poll_save_identity_ok := hstores.poll_save_identity_ok trivial
      poll_is_trusted_id_ok := hstores.poll_is_trusted_id_ok
      poll_get_identity_ok := hstores.poll_get_identity_ok
      poll_get_spk_ok := hstores.poll_get_spk_ok
      poll_get_opk_ok := hstores.poll_get_opk_ok
      poll_remove_opk_ok := hstores.poll_remove_opk_ok trivial
      poll_get_kpk_ok := hstores.poll_get_kpk_ok
      poll_mark_kpk_ok := hstores.poll_mark_kpk_ok trivial
      otr_encrypt_coins_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        abiCallOk_of_pre_false fun _ => by
          dsimp only [otrEncryptCoinsSpec, bug13StoresSpqrOps]
          exact (sepConj_elim_left _ _).trans (pure_elim fun
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpre, _, _⟩ => pure_intro hpre)
      otr_encrypt_coins_stuck := fun hexc => False.elim hexc
      otr_encrypt_coins_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ hpre _ _ => False.elim hpre
      spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm
          _ _ => False.elim (by
            dsimp only [bug13ProtocolOps, bug13SpqrRecvTerminates] at hterm
            rw [hpan] at hterm; cases hterm.2) }
  have hleaf := cliMainRunLeafDeps_mk
    hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrtCtx hm_ctx
  obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m bug13ProtocolOps bug13StoresSpqrOps
  have hhrm_ctx : mainCtx ⊢ _ := mainCtx_to_loaded bug13_cliHrm_loaded_ok
  have hpool_rt := LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
    (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
      bug13FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
      hhrm_ctx hrtCtx hm_ctx)
    (cliShaHwStorageInv bug13Pl)
  have hrm : CliHrmContracts _ bug13Pl mainCtx m bug13Hops _ :=
    { initiate_ok := vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h)
      decrypt_prekey_ok := vacuous_cliHrm_decPrekey_ok
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      encrypt_ok := vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h)
      decrypt_signal_ok := fun sr smp rp lp sp ip np dsm dr dl df dt ent sm saOpt rn rd ln ld
          c1 c2 c3 tp' pa sa =>
        LibsignalBinary.Proofs.Cli.Ratchet.ratchet_decrypt_signal_ok m hpool_rt
          realCrypto.F realPqxdhPrims.K bug13ProtocolOps bug13StoresSpqrOps bug13Hops
          (CliAbortRunEnv _) sr smp rp lp sp ip np dsm dr dl df dt ent sm saOpt
          rn rd ln ld c1 c2 c3 tp' pa sa hplStart.cliAll.hrm bug13FullPlacement.ndef_memcpy
          hhrm_ctx (mainCtx_to_loaded bug13_cliTryDecrypt_loaded_ok) hm_ctx hproto hs
          (cliAbortRunEnv_with_fsEntries _) rfl rfl (Nat.le_max_right _ _)
          (Nat.le_max_right _ _) hstk_rt }
  exact ⟨hproto, hleaf, hrm⟩

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug13`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug13_parse_ok
  obtain ⟨hpre_exec, hne_out⟩ := bug13_recv_exec_and_ne
  have hparty : bug13StA1.party.other = .B := by
    have h := BugInjection.Proofs.Computational.Tier1b.Bug13Witness.bug13RecvInp_argv
    unfold BugInjection.Proofs.Computational.Tier1b.Bug13Witness.bug13RecvInp
      CryptoVerification.SignalSession.pqRecvInputs
      CryptoVerification.SignalSession.pqInputs at h
    cases hp : bug13StA1.party with
    | A => rfl
    | B =>
      rw [hp] at h
      exact absurd h (by decide)
  dsimp only [BugInjection.Proofs.Computational.Tier1b.Bug13Witness.bug13RecvInp] at hpre_exec hne_out
  rw [← hparty] at hpre_exec hne_out
  have hrun := cli_mutant_recv_with_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, bug13FullPlacement, bug13TlsLayout,
      fun hl => bug13_carve_static hparse hl, bug13_nonProtocol_loaded_ok, bug13_writable_ok⟩
    bug13StA1 bug13_stA1_in_domain (wireWhisper :: bug13WireBody) bug13_stdin_len_le 0#256
    bug13ProtocolOps bug13Hops bug13HrmStack rfl
    (mainValidPhys_default_le bug13ProtocolOps bug13StoresSpqrOps bug13HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le _)
    (mainValidSlots_default_le bug13ProtocolOps bug13StoresSpqrOps bug13HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le _)
    cli_stack_main_le hpre_exec (bug13_deps _ _)
  exact binaryRefinementRefuted_of_recvWhisper_ne hparse bug13StA1 bug13_stA1_in_domain
    bug13WireBody bug13_stdin_len_le 0#256 hrun.2 hne_out

end BugInjection.Proofs.Computational.Synthetic.Bug13
