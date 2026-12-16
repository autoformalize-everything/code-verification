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
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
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
import BugInjection.Proofs.Computational.SynSkipKey.Bug08Witness
import BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt
import BugInjection.Proofs.Computational.SynSkipKey.Bug08Carve
import BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper

/-!
# Computational Disproof Carrier of `Synthetic/Bug08` (`synthetic-evicted-chain-skipped-key`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-evicted-chain-skipped-key` (`RatchetState::dh_ratchet_step` omits the
`MAX_RECEIVER_CHAINS = 5` eviction loop).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug08

open AtomSep (Entails emp)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_handshakeKeysDerive protocolRatchetPqxdhCtx_to_initBobSession
  protocolRatchetPqxdhCtx_to_mkgGen protocolRatchetPqxdhCtx_to_pqxdhAccept
  protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliRatchetDecryptLoadedCtx cliRatchetDecryptLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (rd_ctx_memcpy_code tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.Ratchet (
  ratchetSmallPool_of_ratchetDecrypt ratchetSmallPool_withFrame ratchet_decrypt_signal_of_try_ok
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (cliAbortRunEnv_with_fsEntries)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_handshake_keys_derive_of_ctx
  cli_initialize_bob_session_of_ctxs cli_mkg_generate_keys_of_ctx cli_pksm_try_from_of_ctx
  cli_ratchet_consume_mk_of_core_ctxs cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx
  cli_signal_msg_verify_mac_of_ctx
)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  cli_spqrSend_clean_of_ratchet mkCliStoresAndLeaf_std
  vacuous_cliHrm_decPrekey_ok vacuous_cliHrm_enc_ok vacuous_cliHrm_init_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (mkBaseParty spqrMsgGreater)
open BugInjection.Proofs.Computational.SynSkipKey.Bug08Witness (
  bug08Body bug08Body_cap bug08ConsumeMkDom bug08Hops bug08HrmStack bug08Pqr0 bug08ProtocolOps
  bug08SpqrState1 bug08St5 bug08StoresSpqrOps bug08TryDecryptPred bug08_recv_exec_and_ne
  bug08_st5_in_domain bug08_tryDecryptDh_witness
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt (
  bug08TryDecryptAtom bug08_try_decrypt_dh_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug08Carve (
  bug08FullPlacement bug08Pl bug08TlsLayout bug08_carve_static bug08_cliRatchetDecrypt_loaded_ok
  bug08_cliStoresDirPut_ok bug08_consumeMk_ok bug08_edwardsTorsionFree_ok bug08_findRecvChain_ok
  bug08_nonProtocol_loaded_ok bug08_parse_ok bug08_pqxdhCanon_ok bug08_protocolCodecsCore_ok
  bug08_protocolCodecs_ok bug08_protocolCoreSubCtxs_ok bug08_protocolRatchetPqxdh_ok
  bug08_protocolSession_ok bug08_sessionSerialize_ok bug08_setSessionState_ok
  bug08_tryDecrypt_loaded_ok bug08_writable_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper (
  cli_recv_whisper_refute_of_main cli_spqr_recv_greater_of_nonProtocol
  cli_spqr_recv_greater_panic_impossible
)

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug08`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  have htd_addr : bug08Pl.atomAddr tryDecryptWithStateAtom.id =
      bug08Pl.atomAddr bug08TryDecryptAtom.id := by decide
  refine cli_recv_whisper_refute_of_main
    bug08_parse_ok (fun hparse hl => bug08_carve_static hparse hl)
    bug08FullPlacement bug08TlsLayout bug08_nonProtocol_loaded_ok bug08_writable_ok
    bug08St5 (by unfold bug08St5 mkBaseParty; rfl) bug08_st5_in_domain
    bug08Body bug08Body_cap 0#256
    bug08ProtocolOps bug08Hops bug08HrmStack rfl
    (mainValidPhys_default_le bug08ProtocolOps bug08StoresSpqrOps bug08HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le (wireWhisper :: bug08Body).length)
    (mainValidSlots_default_le bug08ProtocolOps bug08StoresSpqrOps bug08HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le (wireWhisper :: bug08Body).length)
    cli_stack_main_le bug08_recv_exec_and_ne ?_
  intro inp fs0 oBug Q0 onExit hplStart tp s0 γ lseFlag featWord m mainCtx abortTidEnv
  let hplFmt := cliRuntimeFmtPlacement_of_full bug08FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug08FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug08FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug08_nonProtocol_loaded_ok
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug08_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hproto := cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
    (allowExcuse := False) (allowVerifyMac := True)
    (spqrRecvTerm := fun stBs msgBs => stBs = bug08SpqrState1 ∧ msgBs = spqrMsgGreater)
    (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
    (dhRatchetEvict := false) (tryDecryptPred := bug08TryDecryptPred)
    (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
    (createChainEval := cliProtocolOps.createChainEval)
    (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
    (consumeMkDom := bug08ConsumeMkDom) (verifyMacEval := cliProtocolOps.verifyMacEval)
    (deriveKeys := cliProtocolOps.deriveKeys) (commitSpqrState := true)
    (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
    (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
    (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
    (allowPksmTryFrom := True) (allowSetUnack := True)
    hplStart hplFmt hrt hwire rfl bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
    (fun _ => hfmt_load) (fun h => False.elim h)
    (fun sretPtr slicePtr dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
        bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_protocolCodecsCore_ok
        sretPtr slicePtr dq bs pa sa)
    (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_protocolCodecsCore_ok)
    (fun _ => bug08_protocolSession_ok)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_setSessionState_ok)
    (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_protocolCodecs_ok)
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
      (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
    (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
      hplStart hrt hwire {} {} bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
      (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
      (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_initBobSession)
      bug08_pqxdhCanon_ok bug08_edwardsTorsionFree_ok
      (fun pP aP sP dqP dqK u aK pa sa =>
        cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug08FullPlacement hrt _ _ s0.sp γ hnp
          mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
    (fun h => False.elim h)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
      (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
      (bug08_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_mkgGen))
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
      bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok bug08_findRecvChain_ok)
    (fun _ sretP rsP ekP ckP aP dqEk dqCk dqA rs ek ck ctr mt addr pa sa =>
      cli_ratchet_consume_mk_of_core_ctxs (ExtraCtx := emp) (consumeMkDom := bug08ConsumeMkDom)
        hplStart hrt hwire bug08TlsLayout rfl bug08_nonProtocol_loaded_ok
        bug08_protocolCoreSubCtxs_ok bug08_findRecvChain_ok bug08_consumeMk_ok
        sretP rsP ekP ckP aP dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        (fun hdom hp => False.elim (hdom hp)) (fun hdom hp => False.elim (hdom hp)))
    (fun pP aP sP dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol bug08FullPlacement hrt _ _ s0.sp γ hnp
        mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
    (fun stP msgP sretP dqSt dqMsg stBs msgBs pa sa =>
      cli_spqr_recv_greater_of_nonProtocol bug08FullPlacement hrt hplFmt _ _ s0.sp γ lseFlag
        bug08Pqr0 hnp (nonProtocol_to_cliRuntimeFmt hnp)
        (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse bug08FullPlacement) mainCtx_to_maxLogOff hm_ctx
        stP msgP sretP dqSt dqMsg stBs msgBs pa sa)
    (fun h => False.elim h)
  obtain ⟨hspqrSend, hspqrPanic⟩ := cli_spqrSend_clean_of_ratchet bug08FullPlacement bug08TlsLayout
    hrt hwire _ _ s0.sp γ lseFlag featWord bug08_nonProtocol_loaded_ok bug08_protocolCoreSubCtxs_ok
    bug08_protocolRatchetPqxdh_ok bug08_protocolCodecs_ok
  obtain ⟨hs, hleaf⟩ := mkCliStoresAndLeaf_std bug08FullPlacement hrt hwire _ _ s0.sp γ lseFlag
    featWord bug08ProtocolOps (hnp_load := bug08_nonProtocol_loaded_ok)
    (hprot := bug08_protocolCoreSubCtxs_ok) (hdirPut := bug08_cliStoresDirPut_ok)
    (hser := bug08_sessionSerialize_ok) (hproto := hproto) (hspqrSend := hspqrSend)
    (hspqrPanic := hspqrPanic)
    (hspqrNoPanic := fun _ _ hterm hpan => cli_spqr_recv_greater_panic_impossible bug08Pqr0 rfl hpan hterm)
  obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m bug08ProtocolOps bug08StoresSpqrOps
  have hrtDec_ctx : mainCtx ⊢ CliRatchetDecryptLoadedCtx bug08Pl :=
    mainCtx_to_loaded bug08_cliRatchetDecrypt_loaded_ok
  have hcoins_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.Coins.CoinsCodeCtx bug08Pl :=
    Entails.trans (cliRatchetDecryptLoadedCtx_to_mainCore hrtDec_ctx)
      (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpool_rt := ratchetSmallPool_withFrame
    (ratchetSmallPool_of_ratchetDecrypt bug08FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      hplStart.cliAll.hrm hrtDec_ctx (nonProtocol_to_runtime hnp) hm_ctx)
    (cliShaHwStorageInv bug08Pl)
  refine ⟨hproto, hleaf,
    ⟨vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
     vacuous_cliHrm_decPrekey_ok (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h),
     vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
     fun sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa =>
       ratchet_decrypt_signal_of_try_ok m hpool_rt realCrypto.F realPqxdhPrims.K
         bug08ProtocolOps bug08StoresSpqrOps bug08Hops
         (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
         sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp' pa sa
         hplStart.cliAll.hrm hrtDec_ctx hm_ctx hproto hs (cliAbortRunEnv_with_fsEntries abortTidEnv)
         (fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT
             sNm sDv rNm rDv tp'' pA sA =>
           htd_addr ▸ bug08_try_decrypt_dh_ok m realCrypto.F realPqxdhPrims.K bug08ProtocolOps
             (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv)
             (mainCtx_to_loaded bug08_tryDecrypt_loaded_ok) (rd_ctx_memcpy_code hrtDec_ctx)
             hcoins_ctx hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.coins
             hplStart.cliAll.hrm.sym_memcpy (Or.inl (by decide))
             (fun off => hplStart.cliAll.hrm.no_veneers bug08TryDecryptAtom.id off)
             (nonProtocol_to_runtime hnp) hm_ctx hproto hs.protocol_addr_fmt_ok
             sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT
             sNm sDv rNm rDv tp'' pA sA (hproto.tr_session_after_eq sd0) rfl
             (fun hp => by
               rcases hp with ⟨rfl, rfl, rfl, rfl, hsdv, rfl, hrdv, rfl⟩
               rw [hsdv, hrdv]; exact bug08_tryDecryptDh_witness))
         rfl rfl (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rt⟩⟩

end BugInjection.Proofs.Computational.Synthetic.Bug08
