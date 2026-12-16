/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.SessionClone1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Synthetic.RunnerKit
import BugInjection.Proofs.Computational.SynSkipKey.WitnessBase
import BugInjection.Proofs.Computational.SynSkipKey.Bug15Witness
import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone
import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull
import BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone
import BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk
import BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt
import BugInjection.Proofs.Computational.SynSkipKey.Bug15Carve
import BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper

/-!
# Computational Disproof Carrier of `Synthetic/Bug15` (`synthetic-skipped-key-replay`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-skipped-key-replay` (`RatchetState::take_skipped_key` clones instead of removing, and
`TripleRatchet::decrypt` skips updating `pqr_state` on skipped-key hits).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug15

open AtomSep (emp)
open CryptoGames.LibsignalSession (Mut RatchetState)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom find_receiver_chain_index_of_curve
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (ratchetConsumeMessageKeySym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores)
open LibsignalBinary.Proofs.Cli.RatchetDefs (rd_ctx_memcpy_code tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.Ratchet (
  ratchetSmallPool_of_ratchetDecrypt ratchetSmallPool_withFrame ratchet_decrypt_signal_of_try_ok
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (cliAbortRunEnv_with_fsEntries)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainBridge5 (mut_exec_bind)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds mkCliExtStoresSpqr mkCliParseExtDeps mkCliStoresExtDeps
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliCallocStack cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full nonProtocol_to_cliAll nonProtocol_to_protocolExtRo
  nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_initialize_bob_session_of_ctxs
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx cli_pksm_try_from_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol cli_protocolExtWire_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_public_key_deserialize_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_chain cli_set_session_state_of_ctx
  cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  cli_spqrSend_clean_of_ctx vacuous_cliHrm_decPrekey_ok vacuous_cliHrm_enc_ok vacuous_cliHrm_init_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (mkBaseParty spqrMsgGreater)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15Witness (
  bug15Body bug15Body_cap bug15ConsumeMk bug15ConsumeMkDom bug15Hops bug15HrmStack
  bug15PeekSkippedKey bug15Pqr0 bug15ProtocolOps bug15SpqrState1 bug15St1 bug15StoresSpqrOps
  bug15TryDecryptPred bug15_recv_exec_and_ne bug15_st1_in_domain bug15_tryDecryptHit_witness
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone (bug15MkCloneAtom)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull (bug15MkCloneFullAtom)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone (
  bug15ChainCloneAtom bug15_chain_clone_cloneHeap_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk (
  bug15ConsumeMkAtom bug15ConsumeMkStackNeed bug15FindRecvChainIdxAtomId bug15_consume_mk_ext_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt (
  bug15TryDecryptAtom bug15_try_decrypt_hit_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15Carve (
  bug15FullPlacement bug15Pl bug15TlsLayout bug15_carve_static bug15_chainClone_loaded_ok
  bug15_ckMsgKeys_ok bug15_ckNext_ok bug15_cliRatchetDecrypt_loaded_ok bug15_cliStoresDirPut_ok
  bug15_consumeMk_loaded_ok bug15_edwardsTorsionFree_ok bug15_findRecvChain_ok
  bug15_handshakeKeysDerive_ok bug15_initBobSession_ok bug15_mkCloneFull_loaded_ok bug15_mkgGen_ok
  bug15_nonProtocol_loaded_ok bug15_parse_ok bug15_pqxdhAccept_ok bug15_pqxdhCanon_ok
  bug15_protocolCodecsCore_ok bug15_protocolCodecs_ok bug15_protocolCoreSubCtxs_ok
  bug15_protocolSession_ok bug15_rootKeyCreateChain_ok bug15_sessionSerializeCore_ok
  bug15_setSessionState_ok bug15_tryDecrypt_loaded_ok bug15_writable_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper (
  cli_recv_whisper_refute_of_main cli_spqr_recv_greater_of_nonProtocol
  cli_spqr_recv_greater_panic_impossible
)

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug15`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  have hfind_addr : bug15Pl.atomAddr bug15FindRecvChainIdxAtomId =
      bug15Pl.atomAddr findRecvChainIdxAtom.id := by decide
  have hcmk_sym : bug15Pl.symAddr ratchetConsumeMessageKeySym =
      bug15Pl.atomAddr bug15ConsumeMkAtom.id := by decide
  have hchain_addr : bug15Pl.atomAddr protoChainCloneAtom.id =
      bug15Pl.atomAddr bug15ChainCloneAtom.id := by decide
  have htd_addr : bug15Pl.atomAddr tryDecryptWithStateAtom.id =
      bug15Pl.atomAddr bug15TryDecryptAtom.id := by decide
  refine cli_recv_whisper_refute_of_main
    bug15_parse_ok (fun hparse hl => bug15_carve_static hparse hl)
    bug15FullPlacement bug15TlsLayout bug15_nonProtocol_loaded_ok bug15_writable_ok
    bug15St1 (by unfold bug15St1 mkBaseParty; rfl) bug15_st1_in_domain
    bug15Body bug15Body_cap 0#256
    bug15ProtocolOps bug15Hops bug15HrmStack rfl
    (mainValidPhys_default_le bug15ProtocolOps bug15StoresSpqrOps bug15HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le (wireWhisper :: bug15Body).length)
    (mainValidSlots_default_le bug15ProtocolOps bug15StoresSpqrOps bug15HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le (wireWhisper :: bug15Body).length)
    cli_stack_main_le bug15_recv_exec_and_ne ?_
  intro inp fs0 oBug Q0 onExit hplStart tp s0 γ lseFlag featWord m mainCtx abortTidEnv
  let hplFmt := cliRuntimeFmtPlacement_of_full bug15FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug15FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug15FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug15_nonProtocol_loaded_ok
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug15_nonProtocol_loaded_ok
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrtDec_ctx : mainCtx ⊢ CliRatchetDecryptLoadedCtx bug15Pl :=
    mainCtx_to_loaded bug15_cliRatchetDecrypt_loaded_ok
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfind_idx := fun bufPtr theirEkPtr dqEk rcs theirEk =>
    hfind_addr ▸ find_receiver_chain_index_of_curve m.Block bufPtr theirEkPtr .full dqEk rcs theirEk
      bug15FullPlacement.protocolFull.core (mainCtx_to_loaded bug15_findRecvChain_ok)
      (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
      (cli_public_key_eq_of_nonProtocol (ExtraCtx := emp) hplStart hwire
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core)
      (cli_public_key_deserialize_of_nonProtocol (ExtraCtx := emp) hplStart
        bug15_protocolCoreSubCtxs_ok.core)
  have hproto := cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
    (allowExcuse := False) (allowVerifyMac := True)
    (spqrRecvTerm := fun stBs msgBs => stBs = bug15SpqrState1 ∧ msgBs = spqrMsgGreater)
    (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
    (dhRatchetEvict := true) (tryDecryptPred := bug15TryDecryptPred)
    (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
    (createChainEval := cliProtocolOps.createChainEval)
    (consumeMk := ⟨bug15ProtocolOps.consumeMkEval, bug15ProtocolOps.consumeMk_seed_len_lt⟩)
    (consumeMkDom := bug15ConsumeMkDom) (verifyMacEval := cliProtocolOps.verifyMacEval)
    (deriveKeys := cliProtocolOps.deriveKeys) (commitSpqrState := true)
    (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
    (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
    (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
    (allowPksmTryFrom := True) (allowSetUnack := True)
    hplStart hplFmt hrt hwire rfl bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok
    (fun _ => hfmt_load) (fun h => False.elim h)
    (fun sretPtr slicePtr dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_protocolCodecsCore_ok
        sretPtr slicePtr dq bs pa sa)
    (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_protocolCodecsCore_ok)
    (fun _ => bug15_protocolSession_ok)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_setSessionState_ok)
    (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_protocolCodecs_ok)
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_handshakeKeysDerive_ok)
    (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
      hplStart hrt hwire {} {} bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok
      bug15_pqxdhAccept_ok bug15_initBobSession_ok bug15_pqxdhCanon_ok bug15_edwardsTorsionFree_ok
      (fun pP aP sP dqP dqK u aK pa sa =>
        cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug15FullPlacement hrt _ _ s0.sp γ hnp
          mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
    (fun h => False.elim h)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_rootKeyCreateChain_ok)
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_mkgGen_ok)
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
      bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok bug15_findRecvChain_ok)
    (fun _ sretP rsP ekP ckP aP dqEk dqCk dqA rs ek ck ctr mt addr pa sa =>
      hcmk_sym ▸ bug15_consume_mk_ext_ok m realCrypto.F
        (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv)
        bug15ConsumeMk bug15ConsumeMkDom
        sretP rsP ekP ckP aP dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots cliProtocolOps.callStack
        (by dsimp only [bug15ConsumeMkStackNeed, cliProtocolOps]; rw [hms]; decide)
        hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.sym_memcpy
        (fun off => hplStart.cliAll.hrm.no_veneers bug15ConsumeMkAtom.id off)
        (fun off => hplStart.cliAll.hrm.no_veneers bug15MkCloneAtom.id off)
        (mainCtx_to_loaded bug15_consumeMk_loaded_ok)
        (mainCtx_to_loaded bug15_mkCloneFull_loaded_ok) (rd_ctx_memcpy_code hrtDec_ctx)
        (nonProtocol_to_runtime hnp) hm_ctx (fun bufP rcs => hfind_idx bufP ekP dqEk rcs ek)
        (fun hdom => by
          rcases hdom with ⟨hlt, idx, rc, mk0, tail, hfi, hget, hmks, hctr, h1, hmax, hpn, hsn⟩
          refine ⟨hlt, idx, rc, mk0, tail, hfi, hget, hmks, hctr, h1, hmax, hpn, hsn, ?_⟩
          unfold bug15ConsumeMk; simp only [hlt, ↓reduceIte]; unfold bug15PeekSkippedKey
          simp only [mut_exec_bind, show (get : Mut RatchetState _).exec rs = (.ok rs, rs) from rfl,
            RatchetState.findReceiverChainIndex, hfi, hget, hmks, List.findIdx?_cons,
            hctr, beq_self_eq_true, ↓reduceIte]; rfl))
    (fun pP aP sP dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol bug15FullPlacement hrt _ _ s0.sp γ hnp
        mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
    (fun stP msgP sretP dqSt dqMsg stBs msgBs pa sa =>
      cli_spqr_recv_greater_of_nonProtocol bug15FullPlacement hrt hplFmt _ _ s0.sp γ lseFlag
        bug15Pqr0 hnp (nonProtocol_to_cliRuntimeFmt hnp)
        (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse bug15FullPlacement) mainCtx_to_maxLogOff hm_ctx
        stP msgP sretP dqSt dqMsg stBs msgBs pa sa)
    (fun h => False.elim h)
  obtain ⟨hspqrSend, hspqrPanic⟩ := cli_spqrSend_clean_of_ctx bug15FullPlacement bug15TlsLayout
    hrt hwire _ _ s0.sp γ lseFlag featWord bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok
    bug15_ckMsgKeys_ok bug15_mkgGen_ok bug15_ckNext_ok bug15_protocolCodecs_ok
  let ext : CliExternalSubsystemDeps onExit bug15Pl mainCtx m realCrypto.F realPqxdhPrims.K
      bug15ProtocolOps bug15StoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
      cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) :=
    { runtime := hrt, runtimeCtx := nonProtocol_to_runtime hnp
      wire := hwire, wireCtx := nonProtocol_to_wire hnp
      protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      protocol := hproto, spqrSend := hspqrSend, spqrSendPanic := hspqrPanic
      decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
        hplStart hplFmt hrt bug15_nonProtocol_loaded_ok hfmt_load
        bug15_protocolCoreSubCtxs_ok.fmtPrimary
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
        hplStart bug15_protocolCoreSubCtxs_ok.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
        hplStart hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
        hplStart hrt bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok.core
      identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok
      session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok
      session_record_serialize_ok := fun sretP recP dq prev curr pa sa =>
        cli_session_record_serialize_of_chain (ExtraCtx := emp) (chainStack := 352)
          hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok
          bug15_sessionSerializeCore_ok sretP recP dq prev curr pa sa
          (fun pa5 sa5 sret src ch paC saC =>
            hchain_addr ▸ bug15_chain_clone_cloneHeap_ok bug15FullPlacement.mallocng _ _ _ _ _
              0#8 γ pa5 sa5 _ sret src dq ch paC saC hplStart.cliAll.hrm.runtime
              hplStart.cliAll.hrm.sym_memcpy
              (fun off => hplStart.cliAll.hrm.no_veneers bug15ChainCloneAtom.id off)
              (fun off => hplStart.cliAll.hrm.no_veneers bug15MkCloneFullAtom.id off)
              (mainCtx_to_loaded bug15_chainClone_loaded_ok)
              (mainCtx_to_loaded bug15_mkCloneFull_loaded_ok)
              (rd_ctx_memcpy_code hrtDec_ctx) (nonProtocol_to_runtime hnp) hm_ctx)
      pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) hplStart hrt hwire bug15_nonProtocol_loaded_ok bug15_protocolCoreSubCtxs_ok
      spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
        cli_spqr_recv_greater_panic_impossible bug15Pqr0 rfl hpan hterm }
  have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
  have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
  have hs := mkCliExtStoresSpqr hplStart.cliAll bug15FullPlacement.cliStoresSyms hcli_ctx
    (mainCtx_to_loaded bug15_cliStoresDirPut_ok) hm_ctx bug15FullPlacement.protocolFull.log_align
    cli_dec_phys_le cli_dec_slots_le cli_add_phys_le cli_add_slots_le ext
  have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
    hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
  obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m bug15ProtocolOps bug15StoresSpqrOps
  have hpool_rt := ratchetSmallPool_withFrame
    (ratchetSmallPool_of_ratchetDecrypt bug15FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      hplStart.cliAll.hrm hrtDec_ctx ext.runtimeCtx hm_ctx)
    (cliShaHwStorageInv bug15Pl)
  refine ⟨ext.protocol, hleaf,
    ⟨vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
     vacuous_cliHrm_decPrekey_ok (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h),
     vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
     fun sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa =>
       ratchet_decrypt_signal_of_try_ok m hpool_rt realCrypto.F realPqxdhPrims.K
         bug15ProtocolOps bug15StoresSpqrOps bug15Hops
         (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
         sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa
         hplStart.cliAll.hrm hrtDec_ctx hm_ctx ext.protocol hs
         (cliAbortRunEnv_with_fsEntries abortTidEnv)
         (fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT
             sNm sDv rNm rDv tp'' pA sA =>
           htd_addr ▸ bug15_try_decrypt_hit_ok m realCrypto.F realPqxdhPrims.K bug15ProtocolOps
             (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv)
             (mainCtx_to_loaded bug15_tryDecrypt_loaded_ok)
             (mainCtx_to_loaded bug15_consumeMk_loaded_ok)
             (mainCtx_to_loaded bug15_mkCloneFull_loaded_ok) (rd_ctx_memcpy_code hrtDec_ctx)
             hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.sym_memcpy (by decide)
             (Or.inl (by decide))
             (fun off => hplStart.cliAll.hrm.no_veneers bug15TryDecryptAtom.id off)
             (fun off => hplStart.cliAll.hrm.no_veneers bug15ConsumeMkAtom.id off)
             (fun off => hplStart.cliAll.hrm.no_veneers bug15MkCloneAtom.id off)
             hfind_idx ext.runtimeCtx hm_ctx ext.protocol hs.protocol_addr_fmt_ok
             sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT
             sNm sDv rNm rDv tp'' pA sA
             (fun hp => by
               rcases hp with ⟨rfl, rfl, rfl, rfl, hsdv, rfl, hrdv, rfl⟩
               rw [hsdv, hrdv]; exact bug15_tryDecryptHit_witness))
         rfl rfl (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rt⟩⟩

end BugInjection.Proofs.Computational.Synthetic.Bug15
