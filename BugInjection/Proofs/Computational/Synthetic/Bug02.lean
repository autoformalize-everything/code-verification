/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import GeneratedLean.BugInjectionMutantAtoms
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Synthetic.RunnerKit
import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
import BugInjection.Proofs.Computational.Tier1b.Bug02Witness
import BugInjection.Proofs.Computational.Bug02.Carve
import BugInjection.Proofs.Computational.Bug02.Initiate1
import BugInjection.Proofs.Computational.Bug02.Initiate4

/-!
# Computational Disproof Carrier of `Synthetic/Bug02` (`synthetic-unack-prekey-omitted`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-unack-prekey-omitted` (`process_prekey_bundle` omits `set_unacknowledged_pre_key_message`
and `set_unacknowledged_kyber_pre_key_id`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Synthetic.Bug02

open AtomSep (Entails emp)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_handshakeKeysDerive
  protocolRatchetPqxdhCtx_to_initBobSession protocolRatchetPqxdhCtx_to_pqxdhAccept
  protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeInitiateSym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (stores_trait_vtables_of_hrm_ctx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSessionStructureAtom handshakeKemPubSerializeAtom
  hrm_ctx_coins hrm_ctx_memcpy kem_public_key_serialize_hrm_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (
  handshake_drop_glue_session_structure_hrm_ok
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps cliStoresSpqrOps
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
  cli_initialize_bob_session_of_ctxs cli_pksm_try_from_of_ctx cli_ratchet_consume_mk_of_ctxs
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx cli_set_session_state_of_ctx
  cli_signal_msg_try_from_of_ctx
)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  cli_mutant_init_runsTo cli_spqrSend_clean_of_ratchet mkCliStoresAndLeaf_std
  vacuous_cliHrm_decPrekey_ok vacuous_cliHrm_decSignal_ok vacuous_cliHrm_enc_ok
  vacuous_spqr_recv_ok
)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (binaryRefinementRefuted_of_init_ne)
open BugInjection.Proofs.Computational.Tier1b.Bug02Witness (
  bug02Bundle bug02Hops bug02HrmStack bug02ProtocolOps bug02StA0 bug02Tape bug02X
  bug02_init_exec_and_ne bug02_stA0_in_domain
)
open BugInjection.Proofs.Computational.Bug02.Carve (
  bug02FullPlacement bug02InitiateAtom bug02Pl bug02TlsLayout bug02_carve_static
  bug02_cliHandshakeData1_ok bug02_cliHrm_loaded_ok bug02_cliStoresDirPut_ok
  bug02_edwardsTorsionFree_ok bug02_findRecvChain_ok bug02_mutantInitiate_loaded_ok
  bug02_nonProtocol_loaded_ok bug02_parse_ok bug02_pqxdhCanon_ok bug02_protocolCodecsCore_ok
  bug02_protocolCodecs_ok bug02_protocolCoreSubCtxs_ok bug02_protocolRatchetPqxdh_ok
  bug02_ratchetPanicLoc_ok bug02_sessionSerialize_ok bug02_setSessionState_ok bug02_writable_ok
)
open BugInjection.Proofs.Computational.Bug02.Initiate1 (Bug02InitiateEnv)
open BugInjection.Proofs.Computational.Bug02.Initiate4 (bug02_handshake_initiate_ok)

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug02`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug02_parse_ok
  obtain ⟨hpre_exec, hne_out⟩ := bug02_init_exec_and_ne
  let hplStart := cliStartupPlacement_of_full bug02FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug02FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug02FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug02FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug02_nonProtocol_loaded_ok
  have hinit_sym : bug02Pl.symAddr handshakeInitiateSym = bug02Pl.atomAddr bug02InitiateAtom.id := by
    decide
  have hkem_addr : bug02Pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId =
      bug02Pl.atomAddr handshakeKemPubSerializeAtom.id := by
    decide
  have hdrop_addr : bug02Pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId =
      bug02Pl.atomAddr handshakeDropGlueSessionStructureAtom.id := by
    decide
  have hrun := cli_mutant_init_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, bug02FullPlacement, bug02TlsLayout,
      fun hl => bug02_carve_static hparse hl, bug02_nonProtocol_loaded_ok, bug02_writable_ok⟩
    bug02StA0 rfl bug02_stA0_in_domain bug02Bundle bug02Tape
    bug02ProtocolOps bug02Hops bug02HrmStack rfl
    (mainValidPhys_default_le bug02ProtocolOps cliStoresSpqrOps bug02HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le 0)
    (mainValidSlots_default_le bug02ProtocolOps cliStoresSpqrOps bug02HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le 0)
    cli_stack_main_le hpre_exec (by
      intro inp oBug s0 γ lseFlag featWord m mainCtx
      let Q0 : CryptoVerification.SignalSession.Outcome → Prop := (· = oBug)
      let onExit := Synthetic.RunnerKit.mutantOnExit Q0
      let abortTidEnv := Synthetic.RunnerKit.mutantAbortTid bug02Pl Q0
        CryptoVerification.BugInjection.mutantCliBinPtTlsInitBytes
      have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug02_nonProtocol_loaded_ok
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hproto := cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
        (allowExcuse := False) (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
        (createChainEval := cliProtocolOps.createChainEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := False)
        hplStart hplFmt hrt hwire rfl bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok bug02_protocolCodecsCore_ok
            sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok bug02_protocolCodecsCore_ok)
        (fun h => False.elim h)
        (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok bug02_setSessionState_ok)
        (fun h => False.elim h)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
        (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
          hplStart hrt hwire {} {} bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_initBobSession)
          bug02_pqxdhCanon_ok bug02_edwardsTorsionFree_ok
          (fun pP aP sP dqP dqK u aK pa sa =>
            cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug02FullPlacement hrt _ _ s0.sp γ
              hnp mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide)
              pP aP sP dqP dqK u aK pa sa))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
        (fun h => False.elim h)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok bug02_findRecvChain_ok)
        (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
          (consumeMkDom := cliProtocolOps.consumeMkDom)
          hplStart hrt hwire bug02TlsLayout rfl bug02_nonProtocol_loaded_ok
          bug02_protocolCoreSubCtxs_ok bug02_findRecvChain_ok
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_consumeMk)
          bug02_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug02FullPlacement hrt _ _ s0.sp γ hnp
            mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
        vacuous_spqr_recv_ok (fun h => False.elim h)
      obtain ⟨hspqrSend, hspqrPanic⟩ := cli_spqrSend_clean_of_ratchet bug02FullPlacement
        bug02TlsLayout hrt hwire _ _ s0.sp γ lseFlag featWord bug02_nonProtocol_loaded_ok
        bug02_protocolCoreSubCtxs_ok bug02_protocolRatchetPqxdh_ok bug02_protocolCodecs_ok
      obtain ⟨hs, hleaf⟩ := mkCliStoresAndLeaf_std bug02FullPlacement hrt hwire _ _ s0.sp γ
        lseFlag featWord bug02ProtocolOps (hnp_load := bug02_nonProtocol_loaded_ok)
        (hprot := bug02_protocolCoreSubCtxs_ok) (hdirPut := bug02_cliStoresDirPut_ok)
        (hser := bug02_sessionSerialize_ok) (hproto := hproto)
        (hspqrSend := hspqrSend) (hspqrPanic := hspqrPanic)
      obtain ⟨hstk_init, _, _⟩ := hrmStack_bounds m bug02ProtocolOps cliStoresSpqrOps
      have hhrm_ctx : mainCtx ⊢ _ := mainCtx_to_loaded bug02_cliHrm_loaded_ok
      have hinit_env : Bug02InitiateEnv onExit bug02Pl mainCtx m realCrypto.F realPqxdhPrims.K
          bug02ProtocolOps cliStoresSpqrOps
          (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) :=
        { hpl := hplStart.cliAll.hrm
          hcode := mainCtx_to_loaded bug02_mutantInitiate_loaded_ok
          hmemcpy := hrm_ctx_memcpy hhrm_ctx
          hcoins := hrm_ctx_coins hhrm_ctx
          hhsData1 := mainCtx_to_loaded bug02_cliHandshakeData1_ok
          hvtStores := stores_trait_vtables_of_hrm_ctx hhrm_ctx
          hmaxLogOff := mainCtx_to_maxLogOff
          hrt := nonProtocol_to_runtime hnp
          hm := hm_ctx
          hs := hs
          hkemPubSer := fun rawPtr dq rawBs pa sa =>
            hkem_addr ▸ kem_public_key_serialize_hrm_ok m rawPtr dq rawBs pa sa hplStart.cliAll.hrm
              hhrm_ctx (nonProtocol_to_runtime hnp) hm_ctx hrt
          hdropSs := fun selfPtr sd pa sa =>
            hdrop_addr ▸ handshake_drop_glue_session_structure_hrm_ok m selfPtr sd pa sa
              hplStart.cliAll.hrm hhrm_ctx (nonProtocol_to_runtime hnp) hm_ctx
          hcst8Addr := by decide
          archiveCurrBounded_none := hproto.archiveCurrBounded_none
          encaps_len := hproto.encaps_len
          public_key_serialize_ok := hproto.public_key_serialize_ok
          public_key_verify_sig_ok := hproto.public_key_verify_sig_ok
          private_key_derive_pub_ok := hproto.private_key_derive_pub_ok
          x25519_static_drop_ok := hproto.x25519_static_drop_ok
          identity_key_same_account_ok := hproto.identity_key_same_account_ok
          private_key_calc_agr_ok := hproto.private_key_calc_agr_ok
          kyber_encaps_ok := hproto.kyber_encaps_ok trivial
          kem_ct_serialize_ok := hproto.kem_ct_serialize_ok
          handshake_keys_derive_ok := hproto.handshake_keys_derive_ok
          root_key_create_chain_ok := hproto.root_key_create_chain_ok
          spqr_chain_params_ok := hproto.spqr_chain_params_ok
          spqr_initial_state_ok := hproto.spqr_initial_state_ok
          session_state_new_ok := hproto.session_state_new_ok
          session_state_with_recv_ok := hproto.session_state_with_recv_ok
          session_state_with_send_ok := hproto.session_state_with_send_ok
          session_state_set_kyber_ct_ok := hproto.session_state_set_kyber_ct_ok
          session_record_promote_state_ok := hproto.session_record_promote_state_ok }
      refine ⟨hproto, hleaf,
        ⟨fun sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 bdl tp pa sa =>
          hinit_sym.symm ▸ bug02_handshake_initiate_ok m bug02ProtocolOps cliStoresSpqrOps bug02Hops
            (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
            sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 bdl tp pa sa
            hinit_env rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _) hstk_init,
         vacuous_cliHrm_decPrekey_ok (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h),
         vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
         vacuous_cliHrm_decSignal_ok (fun _ _ _ _ _ _ _ _ _ _ h => h)⟩⟩)
  exact binaryRefinementRefuted_of_init_ne hparse bug02X bug02StA0 bug02_stA0_in_domain rfl
    bug02Bundle bug02Tape hrun.2 hne_out

end BugInjection.Proofs.Computational.Synthetic.Bug02
