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
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.Pqxdh3a
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Synthetic.RunnerKit
import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.Tier1b.Bug09Witness
import BugInjection.Proofs.Computational.Bug09.Carve
import BugInjection.Proofs.Computational.Bug09.PqxdhAccept
import BugInjection.Proofs.Computational.Bug09.InitBob

/-!
# Computational Disproof Carrier of `Synthetic/Bug09` (`synthetic-zero-base-key-pqxdh`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-zero-base-key-pqxdh` (`<Pqxdh as Handshake>::accept` skips `PublicKey::is_canonical`
on `their_ephemeral_key` and replaces low-order `calculate_agreement` errors on DH2/DH3/DH4 with
`[0u8; 32]`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug09

open AtomSep (Entails emp)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.SignalSession (Cmd partyAddress pqRecvInputs realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (initBobPostAcceptSubStack)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolExtRoCtx)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps cliSpqrInitB2A
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full cli_memset_uninit_of_nonProtocol
  cli_rust_alloc_zeroed_gib2_10908_of_nonProtocol nonProtocol_to_cryptoFull
  nonProtocol_to_protocolExtRo nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (cliProtocolExtCrypto_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_mkg_generate_keys_of_ctx cli_pksm_try_from_of_ctx
  cli_ratchet_consume_mk_of_ctxs cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx
  cli_signal_msg_verify_mac_of_ctx
)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  cli_mutant_recv_runsTo cli_spqrSend_clean_of_ctx mkCliHrmContracts_clean mkCliStoresAndLeaf_std
  mutantMainCtx vacuous_bob_init_ok
)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  binaryRefinementRefuted_of_recvPrekey_ne
)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (
  cli_spqr_recv_noDecaps_pool_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1b.Bug09Witness (
  bug09AcceptEval bug09BobEval bug09BobPreDecapsOk bug09Hops bug09HrmStack bug09Msg
  bug09ProtocolOps bug09Rc bug09RecvInp bug09RecvInp_argv bug09SpqrRecvTerminates
  bug09StB0 bug09StoresSpqrOps bug09X bug09_msg_inner_lt bug09_msg_len_le
  bug09_recv_exec_and_ne bug09_stB0_in_domain bug09_stB0_no_session
)
open BugInjection.Proofs.Computational.Bug09.Carve (
  bug09FullPlacement bug09Pl bug09TlsLayout bug09_carve_static bug09_ckMsgKeys_ok bug09_ckNext_ok
  bug09_cliHandshakeInit_loaded_ok bug09_cliHrm_loaded_ok bug09_cliStoresDirPut_ok
  bug09_cliTryDecrypt_loaded_ok bug09_consumeMk_ok bug09_findRecvChain_ok
  bug09_handshakeKeysDerive_ok bug09_initBobSession_ok bug09_mkgGen_ok bug09_mutantAccept_loaded_ok
  bug09_nonProtocol_loaded_ok bug09_parse_ok bug09_pqxdhInfoRo_ok
  bug09_protocolCodecsCore_loaded_ok bug09_protocolCodecs_loaded_ok bug09_protocolCoreSubCtxs_ok
  bug09_protocolSession_loaded_ok bug09_ratchetPanicLoc_ok bug09_rootKeyCreateChain_ok
  bug09_sessionSerialize_ok bug09_setSessionState_ok bug09_writable_ok
)
open BugInjection.Proofs.Computational.Bug09.PqxdhAccept (bug09_pqxdh_accept_sym_ok)
open BugInjection.Proofs.Computational.Bug09.InitBob (initialize_bob_session_with_ok)

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug09`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug09_parse_ok
  obtain ⟨hpre_exec, hne_out⟩ := bug09_recv_exec_and_ne
  have hother : bug09StB0.party.other = .A := by
    have h := bug09RecvInp_argv
    unfold bug09RecvInp pqRecvInputs at h
    cases hp : bug09StB0.party with
    | B => rfl
    | A =>
      simp only [hp, CryptoGames.Party.other, partyAddress, Cmd.argv] at h
      cases h
  let hplStart := cliStartupPlacement_of_full bug09FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug09FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug09FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug09FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug09_nonProtocol_loaded_ok
  have hcf := LibsignalBinary.Proofs.Crypto.Top.crypto_full_satisfies bug09FullPlacement.cryptoFull
  have hrun := cli_mutant_recv_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, bug09FullPlacement, bug09TlsLayout,
      fun hl => bug09_carve_static hparse hl, bug09_nonProtocol_loaded_ok, bug09_writable_ok⟩
    bug09StB0 bug09_stB0_in_domain (wirePrekey :: bug09Msg.bytes) bug09_msg_len_le bug09Rc
    bug09ProtocolOps bug09Hops bug09HrmStack rfl
    (mainValidPhys_default_le bug09ProtocolOps bug09StoresSpqrOps bug09HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le _)
    (mainValidSlots_default_le bug09ProtocolOps bug09StoresSpqrOps bug09HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le _)
    cli_stack_main_le (by rw [hother]; exact hpre_exec) (by
      rw [hother]
      intro inp oBug s0 γ lseFlag featWord m mainCtx
      let Q0 : CryptoVerification.SignalSession.Outcome → Prop := (· = oBug)
      let onExit := Synthetic.RunnerKit.mutantOnExit Q0
      let abortTidEnv := Synthetic.RunnerKit.mutantAbortTid bug09Pl Q0
        CryptoVerification.BugInjection.mutantCliBinPtTlsInitBytes
      have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug09_nonProtocol_loaded_ok
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug09Pl.symAddr "__aarch64_have_lse_atomics")
          .discarded lseFlag := by
        rw [bug09FullPlacement.extra.sym_lse]
        dsimp only [mainCtx, mutantMainCtx, CliMainStartupCtx]; sep_cancel
      have hms : m.mallocStackNeed = 4880 := rfl
      have hrs : m.reallocStackNeed = 4960 := rfl
      have hfs : m.freeStackNeed = 1680 := rfl
      have hextCrypto := cliProtocolExtCrypto_of_nonProtocol bug09FullPlacement _ Q0 s0.sp γ hnp hm_ctx
      have hextSupp : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.ProtocolExtSupplement onExit
          bug09Pl mainCtx CryptoGames.MLKEM.kyber1024Decaps :=
        { subtle_black_box_dalek_ok :=
            AtomSep.AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
              (hcf.curve25519.subtle_black_box_u8_ok
                ((nonProtocol_to_cryptoFull hnp).trans (cryptoFullLoadedCtx_curve25519 bug09Pl)))
          subtle_black_box_hpke_ok :=
            AtomSep.AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
              (hwire.subtle_black_box_u8_ok (nonProtocol_to_wire hnp))
          kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
            AtomSep.AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
              (hcf.mlkem.kyber1024_decaps_term_ok
                ((nonProtocol_to_cryptoFull hnp).trans (cryptoFullLoadedCtx_mlkem bug09Pl))
                65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }
      have hspqr_proto : ProtocolExtSpqr onExit bug09Pl mainCtx m cliSpqrInitB2A :=
        ⟨cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
            bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok.core,
          fun pP aP sP dqP dqK u aK pa sa =>
            cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug09FullPlacement hrt _ Q0 s0.sp γ
              hnp mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide)
              pP aP sP dqP dqK u aK pa sa⟩
      have hproto0 := cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
        (allowExcuse := False) (allowVerifyMac := True) (spqrRecvTerm := bug09SpqrRecvTerminates)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := bug09BobEval)
        (createChainEval := cliProtocolOps.createChainEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys) (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
            bug09_protocolCodecsCore_loaded_ok sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
          bug09_protocolCodecsCore_loaded_ok)
        (fun _ => bug09_protocolSession_loaded_ok)
        (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok bug09_setSessionState_ok)
        (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok bug09_protocolCodecs_loaded_ok)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok bug09_handshakeKeysDerive_ok)
        vacuous_bob_init_ok (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok bug09_rootKeyCreateChain_ok)
        (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok bug09_mkgGen_ok)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok bug09_findRecvChain_ok)
        (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
          (consumeMkDom := cliProtocolOps.consumeMkDom)
          hplStart hrt hwire bug09TlsLayout rfl bug09_nonProtocol_loaded_ok
          bug09_protocolCoreSubCtxs_ok bug09_findRecvChain_ok bug09_consumeMk_ok
          bug09_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug09FullPlacement hrt _ _ s0.sp γ hnp
            mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
        (cli_spqr_recv_noDecaps_pool_of_nonProtocol
          (spqrRecvTerm := bug09SpqrRecvTerminates) (fun _ _ h => h.1)
          bug09FullPlacement hrt hplFmt _ _ s0.sp γ lseFlag hnp (mainCtx_to_loaded hfmt_load)
          hlse mainCtx_to_maxLogOff hm_ctx)
        (fun h => False.elim h)
      have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
          onExit bug09Pl mainCtx m realCrypto.F realPqxdhPrims.K bug09ProtocolOps
          (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) :=
        { hproto0 with
          initialize_bob_session_ok := fun _ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk
              tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa =>
            initialize_bob_session_with_ok bug09BobPreDecapsOk
              (bug09AcceptEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps) cliSpqrInitB2A m
              sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs
              oOpk selfS rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots
              cliProtocolOps.callStack pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
              (4944 + pqxdhAcceptSubStack m) bug09FullPlacement.protocolFull.core hrt
              (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.core)
              (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.session)
              (mainCtx_to_loaded bug09_initBobSession_ok)
              (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.allocDrop)
              (nonProtocol_to_runtime hnp) hm_ctx hspqr_proto
              (fun sretAccPtr =>
                bug09_pqxdh_accept_sym_ok m sretAccPtr pPtr ctBoxPtr dqP dqCt
                  oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS pa sa
                  bug09FullPlacement.protocolFull.core hrt hextCrypto hextSupp
                  (mainCtx_to_loaded bug09_mutantAccept_loaded_ok)
                  (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.core)
                  (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.crypto)
                  (mainCtx_to_loaded bug09_pqxdhInfoRo_ok)
                  (Entails.trans (nonProtocol_to_protocolExtRo hnp)
                    (by unfold ProtocolExtRoCtx; sep_cancel))
                  (nonProtocol_to_runtime hnp) hm_ctx
                  (cli_memset_uninit_of_nonProtocol bug09FullPlacement hnp)
                  (fun pa' sa' =>
                    cli_rust_alloc_zeroed_gib2_10908_of_nonProtocol bug09FullPlacement hrt _ _
                      s0.sp γ hnp hm_ctx pa' sa')
                  (by decide) (by decide) (by decide) (by decide) (by decide))
              (by dsimp only [cliProtocolOps]; decide)
              (by dsimp only [cliProtocolOps]; decide)
              (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
                    sessionStateWithSenderChainStackNeed]; rw [hms, hrs, hfs]; decide)
          initialize_bob_session_stuck := fun h => False.elim h }
      obtain ⟨hspqrSend, hspqrPanic⟩ := cli_spqrSend_clean_of_ctx bug09FullPlacement
        bug09TlsLayout hrt hwire _ _ s0.sp γ lseFlag featWord bug09_nonProtocol_loaded_ok
        bug09_protocolCoreSubCtxs_ok bug09_ckMsgKeys_ok bug09_mkgGen_ok bug09_ckNext_ok
        bug09_protocolCodecs_loaded_ok
      obtain ⟨hs, hleaf⟩ := mkCliStoresAndLeaf_std bug09FullPlacement hrt hwire _ _ s0.sp γ
        lseFlag featWord bug09ProtocolOps (hnp_load := bug09_nonProtocol_loaded_ok)
        (hprot := bug09_protocolCoreSubCtxs_ok) (hdirPut := bug09_cliStoresDirPut_ok)
        (hser := bug09_sessionSerialize_ok) (hproto := hproto)
        (hspqrSend := hspqrSend) (hspqrPanic := hspqrPanic)
        (hspqrNoPanic := fun _ _ hterm hpan => by
          dsimp only [bug09ProtocolOps, bug09SpqrRecvTerminates] at hterm
          exact absurd hpan (by rw [hterm.2]; decide))
      have hrm := mkCliHrmContracts_clean bug09FullPlacement hwire _ _ s0.sp γ lseFlag featWord
        bug09ProtocolOps bug09StoresSpqrOps bug09Hops bug09_nonProtocol_loaded_ok
        bug09_cliHrm_loaded_ok bug09_cliHandshakeInit_loaded_ok bug09_cliTryDecrypt_loaded_ok
        hproto hs
      exact ⟨hproto, hleaf, hrm⟩)
  rw [hother] at hrun
  exact binaryRefinementRefuted_of_recvPrekey_ne hparse bug09X bug09StB0 bug09_stB0_in_domain
    bug09_stB0_no_session bug09Msg bug09_msg_len_le bug09_msg_inner_lt bug09Rc hrun.2 hne_out

end BugInjection.Proofs.Computational.Synthetic.Bug09
