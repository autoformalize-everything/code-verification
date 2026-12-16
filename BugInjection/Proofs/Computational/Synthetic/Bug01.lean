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
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
import BugInjection.Proofs.Computational.Tier1b.Bug01Witness
import BugInjection.Proofs.Computational.Bug01.Carve
import BugInjection.Proofs.Computational.Bug01.SignalMessageNew
import BugInjection.Proofs.Computational.Synthetic.RunnerKit

/-!
# Computational Disproof Carrier of `Synthetic/Bug01` (`synthetic-addr-key-leak`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-addr-key-leak` via `Bug01.Carve`, `Bug01.SignalMessageNew`, `Synthetic.RunnerKit`,
and `Tier1b.Bug01Witness`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Synthetic.Bug01

open Arm64
open AtomSep (Entails emp sepConj_elim_left)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (smNewStackNeed)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliCallocStack cliHookStack cliOtrMaxPhys cliOtrMaxSlots cliSpqrSendBudgets
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_nonProtocol cliSpqrSendPanicExtDeps_of_nonProtocol
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (cliExtProtocol_of_nonProtocol)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  binaryRefinementRefuted_of_send_ne
)
open BugInjection.Proofs.Computational.Tier1b.Bug01Witness (
  bug01Hops bug01HrmStack bug01Plaintext bug01ProtocolOps bug01SendSeed
  bug01SignalMessageNew bug01StA1 bug01StoresSpqrOps bug01_send_exec_and_ne
  bug01_stA1_in_domain
)
open BugInjection.Proofs.Computational.Bug01.Carve (
  bug01FullPlacement bug01LoadedCtx bug01Pl bug01TlsLayout
  bug01_carve_static bug01_cliHrm_loaded_ok bug01_cliHandshakeInit_loaded_ok
  bug01_cliStoresDirPut_ok bug01_cliTryDecrypt_loaded_ok bug01_computeMac_loaded_ok
  bug01_edwardsTorsionFree_ok bug01_findRecvChain_ok bug01_mutantSmNew_loaded_ok
  bug01_nonProtocol_loaded_ok bug01_parse_ok bug01_pqxdhCanon_ok
  bug01_protocolCodecsCore_ok bug01_protocolCoreSubCtxs_ok bug01_protocolRatchetPqxdh_ok
  bug01_protocolSession_ok bug01_ratchetPanicLoc_ok bug01_sessionSerialize_ok
  bug01_setSessionState_ok bug01_writable_ok
)
open BugInjection.Proofs.Computational.Bug01.SignalMessageNew (bug01_signal_message_new_ok)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  cli_mutant_send_runsTo mkCliHrmContracts_clean mkCliStoresAndLeaf_std vacuous_spqr_recv_ok
)

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug01`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug01_parse_ok
  obtain ⟨hpre_exec, hne_out⟩ := bug01_send_exec_and_ne
  let hplStart := cliStartupPlacement_of_full bug01FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug01FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug01FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug01FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug01_nonProtocol_loaded_ok
  have hrun := cli_mutant_send_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, bug01FullPlacement, bug01TlsLayout,
      fun hl => bug01_carve_static hparse hl, bug01_nonProtocol_loaded_ok, bug01_writable_ok⟩
    bug01StA1 rfl bug01_stA1_in_domain bug01Plaintext (by decide) bug01SendSeed
    bug01ProtocolOps bug01Hops bug01HrmStack rfl
    (mainValidPhys_default_le bug01ProtocolOps bug01StoresSpqrOps bug01HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le _)
    (mainValidSlots_default_le bug01ProtocolOps bug01StoresSpqrOps bug01HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le _)
    cli_stack_main_le hpre_exec fun s0 γ lseFlag featWord => by
      intro m mainCtx
      have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug01_nonProtocol_loaded_ok
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hlse : mainCtx ⊢ _ :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse bug01FullPlacement
      have hms : m.mallocStackNeed = 4880 := rfl
      have hfs : m.freeStackNeed = 1680 := rfl
      have hproto := cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
        hplStart hplFmt hrt hwire {} {} bug01TlsLayout rfl bug01_nonProtocol_loaded_ok
        bug01_protocolCoreSubCtxs_ok bug01_protocolCodecsCore_ok bug01_protocolSession_ok
        bug01_pqxdhCanon_ok bug01_edwardsTorsionFree_ok bug01_protocolRatchetPqxdh_ok
        bug01_setSessionState_ok bug01_findRecvChain_ok bug01_ratchetPanicLoc_ok hfmt_load
        (fun h => False.elim h) (fun h => False.elim h)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug01FullPlacement hrt _ _ s0.sp γ
            hnp mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide)
            pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug01FullPlacement hrt _ _ s0.sp γ hnp
            mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
        vacuous_spqr_recv_ok (fun h => False.elim h)
      have hsm_new : ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
          remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
          addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa,
          LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.OtrValidAddrs m.Block localAddrOptPtr
            remoteAddrPtr serializedAddrs addrOwn →
          AtomSep.AbiCallOk _
            (bug01Pl.symAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.signalMessageNewSym) mainCtx
            (LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.signalMessageNewCallSpec realCrypto.F
              m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
              remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
              serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
              (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
              (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
              cliSpqrSendBudgets.signalMsgNewStack (bug01SignalMessageNew realCrypto.F)) :=
        fun macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
            sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
            counter prevCounter ct pqMsg localIk remoteIk pa sa _ =>
          LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq
            (bug01_signal_message_new_ok realCrypto.F m macKeyPtr localAddrOptPtr remoteAddrPtr
              srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik
              dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk
              remoteIk pa sa bug01FullPlacement.protocolFull.core hrt
              (mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.core)
              (mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.crypto)
              (mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.codecsCore)
              (mainCtx_to_loaded bug01_computeMac_loaded_ok)
              (mainCtx_to_loaded bug01_mutantSmNew_loaded_ok)
              (nonProtocol_to_runtime hnp) hm_ctx
              (by decide) (fun _ => rfl) (by decide) (by decide) (by decide)
              (cli_sha256_compress_of_nonProtocol bug01FullPlacement _ _ s0.sp γ hnp hm_ctx)
              (cli_memcpy_uninit_of_nonProtocol bug01FullPlacement hnp)
              (cli_memset_uninit_of_nonProtocol bug01FullPlacement hnp))
            (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
              dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      have hspqrSend := cliSpqrSendExtDeps_of_nonProtocol (allowOtr := True) bug01FullPlacement hrt
        _ _ s0.sp γ lseFlag hnp
        (fun _ => mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.crypto)
        (fun _ => mainCtx_to_loaded bug01_protocolRatchetPqxdh_ok)
        hlse mainCtx_to_maxLogOff hm_ctx (smBuild := bug01SignalMessageNew realCrypto.F)
        (fun _ => hsm_new)
      have hspqrPanic := cliSpqrSendPanicExtDeps_of_nonProtocol (allowOtr := True)
        bug01FullPlacement hrt _ _ s0.sp γ lseFlag hnp
        (fun _ => mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.crypto)
        (fun _ => mainCtx_to_loaded bug01_protocolRatchetPqxdh_ok) hlse hm_ctx
        (cliPanicLocContracts_of_nonProtocol bug01FullPlacement bug01TlsLayout _ _
          s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
            bug01_nonProtocol_loaded_ok))
      obtain ⟨hs, hleaf⟩ := mkCliStoresAndLeaf_std bug01FullPlacement hrt hwire _ _ s0.sp γ
        lseFlag featWord bug01ProtocolOps (smBuild := bug01SignalMessageNew)
        (hnp_load := bug01_nonProtocol_loaded_ok) (hprot := bug01_protocolCoreSubCtxs_ok)
        (hdirPut := bug01_cliStoresDirPut_ok) (hser := bug01_sessionSerialize_ok)
        (hproto := hproto) (hspqrSend := hspqrSend) (hspqrPanic := hspqrPanic)
      have hrm := mkCliHrmContracts_clean bug01FullPlacement hwire _ _ s0.sp γ lseFlag featWord
        bug01ProtocolOps bug01StoresSpqrOps bug01Hops
        bug01_nonProtocol_loaded_ok bug01_cliHrm_loaded_ok bug01_cliHandshakeInit_loaded_ok
        bug01_cliTryDecrypt_loaded_ok hproto hs
      exact ⟨hproto, hleaf, hrm⟩
  exact binaryRefinementRefuted_of_send_ne hparse bug01StA1 bug01_stA1_in_domain bug01Plaintext
    (by decide) bug01SendSeed hrun.2 hne_out

end BugInjection.Proofs.Computational.Synthetic.Bug01
