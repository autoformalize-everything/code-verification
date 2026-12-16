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
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import BugInjection.Proofs.Computational.SynOpk.Ops
import BugInjection.Proofs.Computational.SynOpk.MdpCommon
import BugInjection.Proofs.Computational.SynOpk.RecvWiring
import BugInjection.Proofs.Computational.SynOpk.Bug04Witness
import BugInjection.Proofs.Computational.SynOpk.Bug04Atoms
import BugInjection.Proofs.Computational.SynOpk.Bug04Carve
import BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey

/-!
# Computational Disproof Carrier of `Synthetic/Bug04` (`synthetic-keep-opk`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-keep-opk` (`message_decrypt_prekey` omits `pre_key_store.remove_pre_key(opk_id)`,
leaving the consumed one-time prekey file in `opk/` on disk after PQXDH `recv-prekey`).

## Proof Structure
1. **Static ELF64 carving (`SynOpk.Bug04Carve`):** carves `mutantCliElfBytes` against `bug04Pl`,
   projecting `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`, `ProtocolCodecsCtx`,
   `TryDecryptLoadedCtx`, and the mutant `decrypt_prekey` / `message_decrypt_prekey` /
   `drop_glue` / `.rodata` / `Chain::clone` atoms.
2. **Patched machine-code contract (`SynOpk.Bug04DecryptPrekey`):** proves `bug04_decrypt_prekey_ok`
   on `bug04Hops` (fresh Bob PQXDH path that skips `remove_pre_key`, leaving `chOpk` unchanged).
3. **Whole-process execution & pure separation (`SynOpk.RecvWiring` + `SynOpk.Bug04Witness`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `bug04RecvInp`
   (`bug04StB` receiving `bug04PreMsg` with `opkId = 1`), proving the mutant exits `0` with the OPK
   file still present on disk while clean `pqRecvPrekeyModel` deletes it, refuting
   `CliPqxdhElfCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug04

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open AtomSep (Entails)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Runtime.Top (runtime_satisfies)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full nonProtocol_to_cliAll nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (mainCtx_to_maxLogOff)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (try_decrypt_with_state_of_narrow_ctx)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  drop_ss_of_twin synOpkPool_of_mkMallocngIface
)
open BugInjection.Proofs.Computational.SynOpk.RecvWiring (
  handshakeDecryptPrekeySpec_abortEnv_of_noPanic storesTraitVtables_of_cliAll
  synOpkPool_withFrame synOpk_recv_disproof
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Witness (
  bug04DecPrekeyDom bug04DecPrekeyEval bug04Hops bug04PreMsg bug04PreMsg_inner_bound
  bug04PreMsg_stdin_cap bug04StB bug04StB_in_domain bug04_recv_exec_and_ne
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Atoms (
  bug04DropSsId bug04OuterAtom bug04TryDecryptId
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Carve (
  bug04ChainCloneAtom bug04FullPlacement bug04LoadedCtx bug04Pl bug04TlsLayout bug04WritableInit
  bug04_carve_static bug04_chainClone_loaded_ok bug04_cliStoresDirPut_ok bug04_cst16Off20Atom_loaded_ok
  bug04_cst16Off30Atom_loaded_ok bug04_dropChain_loaded_ok bug04_dropPpiAtom_loaded_ok
  bug04_dropSpeAtom_loaded_ok bug04_dropSpeJtAtom_loaded_ok bug04_dropSs_loaded_ok
  bug04_findRecvChain_ok bug04_lanon89Atom_loaded_ok bug04_mdpAtom_loaded_ok
  bug04_edwardsTorsionFree_ok bug04_nonProtocol_loaded_ok bug04_outerAtom_loaded_ok bug04_parse_ok
  bug04_pqxdhCanon_ok bug04_protocolCodecsCore_ok bug04_protocolCodecs_ok
  bug04_protocolCoreSubCtxs_ok bug04_protocolRatchetPqxdh_ok bug04_protocolSession_ok
  bug04_ratchetPanicLoc_ok bug04_sessionSerialize_ok bug04_setSessionState_ok
  bug04_tryDecrypt_loaded_ok bug04_writable_ok cleanHsDropSsAtom
)
open BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey (
  bug04Hops_decPrekeyEval_not_panic_of_dom bug04_decrypt_prekey_ok
)

private theorem bug04_chainClone_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom.id,
                   .atom bug04ChainCloneAtom.id 0)] }
      bug04ChainCloneAtom LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom = true := by
  rfl_kernel

private theorem bug04_dropSs_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom.id,
                   .atom cleanHsDropSsAtom.id 0),
                  (LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom.id,
                   .atom LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom.id 0)] }
      cleanHsDropSsAtom LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom = true := by
  rfl_kernel

private theorem bug04_dropChain_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom.id,
                   .atom cleanHsDropSsAtom.id 0),
                  (LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom.id,
                   .atom LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom.id 0)] }
      LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom
      LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug04`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  refine synOpk_recv_disproof mutantCliElfBytes bug04Pl 0x241ab0#64 0x200040#64
    mutantCliBinTlsVaddr 9 mutantCliBinTlsIdx mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
    bug04LoadedCtx bug04WritableInit bug04StB bug04PreMsg 0#256
    bug04DecPrekeyDom bug04DecPrekeyEval
    bug04_parse_ok bug04FullPlacement bug04TlsLayout bug04_carve_static
    bug04_nonProtocol_loaded_ok bug04_cliStoresDirPut_ok bug04_protocolCoreSubCtxs_ok {} {}
    bug04_protocolCodecsCore_ok bug04_protocolSession_ok bug04_pqxdhCanon_ok
    bug04_edwardsTorsionFree_ok bug04_protocolRatchetPqxdh_ok
    bug04_protocolCodecs_ok bug04_setSessionState_ok bug04_sessionSerialize_ok
    bug04_findRecvChain_ok bug04_ratchetPanicLoc_ok bug04_writable_ok
    bug04StB_in_domain bug04PreMsg_stdin_cap bug04PreMsg_inner_bound
    (fun _ _ h => by cases h)
    bug04_recv_exec_and_ne
    fun sp0 γ lseFlag featWord hproto hs hload_proj hnp hm_ctx => ?_
  let hplStart := cliStartupPlacement_of_full bug04FullPlacement
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hmc_code : _ ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom bug04Pl :=
    Entails.trans hrt_ctx (by unfold LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx; sep_cancel)
  have hvt : _ ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded bug04Pl :=
    storesTraitVtables_of_cliAll hcli_ctx
  have hpool := synOpkPool_withFrame
    (synOpkPool_of_mkMallocngIface bug04FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      bug04ChainCloneAtom hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
      hplStart.cliAll.hrm.sym_memcpy hmc_code
      (Entails.trans hload_proj bug04_chainClone_loaded_ok)
      bug04_chainClone_twin_ok hrt_ctx hm_ctx)
    (cliShaHwStorageInv bug04Pl)
  have htry_addr : bug04Pl.atomAddr bug04TryDecryptId =
      bug04Pl.atomAddr LibsignalBinary.Proofs.Cli.HandshakeBase.tryDecryptWithStateAtom.id := by
    decide
  have hdrop_addr : bug04Pl.atomAddr bug04DropSsId = bug04Pl.atomAddr cleanHsDropSsAtom.id := by
    decide
  have hsym_dp : bug04Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.handshakeDecryptPrekeySym =
      bug04Pl.atomAddr bug04OuterAtom.id := by
    decide
  obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds _ synOpkProtocolOps cliStoresSpqrOps
  exact fun sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail =>
    handshakeDecryptPrekeySpec_abortEnv_of_noPanic _ bug04Hops _ _ _
      sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
      (bug04_decrypt_prekey_ok _ _ hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
        hsym_dp hplStart.cliAll.hrm.sym_memcpy hmc_code
        (Entails.trans hload_proj bug04_outerAtom_loaded_ok)
        (Entails.trans hload_proj bug04_mdpAtom_loaded_ok)
        (Entails.trans hload_proj bug04_dropPpiAtom_loaded_ok)
        (Entails.trans hload_proj bug04_dropSpeAtom_loaded_ok)
        (Entails.trans hload_proj bug04_dropSpeJtAtom_loaded_ok)
        (Entails.trans hload_proj bug04_cst16Off20Atom_loaded_ok)
        (Entails.trans hload_proj bug04_cst16Off30Atom_loaded_ok)
        (Entails.trans hload_proj bug04_lanon89Atom_loaded_ok)
        (runtime_satisfies hplStart.cliAll.hrm.runtime)
        hvt mainCtx_to_maxLogOff hm_ctx hproto hs hpool
        (fun sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa => by
          rw [htry_addr]
          exact try_decrypt_with_state_of_narrow_ctx _ realCrypto.F realPqxdhPrims.K
            synOpkProtocolOps _ hplStart.cliAll.hrm bug04FullPlacement.ndef_memcpy
            (Entails.trans hload_proj bug04_tryDecrypt_loaded_ok) hrt_ctx hm_ctx
            hproto hs.protocol_addr_fmt_ok hs.spqr_recv_panic
            sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa)
        (fun ptr sd pa sa => by
          rw [hdrop_addr]
          exact drop_ss_of_twin _ cleanHsDropSsAtom
            LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom
            ptr sd pa sa hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
            hrt_ctx hm_ctx (Entails.trans hload_proj bug04_dropSs_loaded_ok)
            (Entails.trans hload_proj bug04_dropChain_loaded_ok)
            bug04_dropSs_twin_ok bug04_dropChain_twin_ok)
        hstk_dec
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
      (fun hdom => bug04Hops_decPrekeyEval_not_panic_of_dom hdom)

end BugInjection.Proofs.Computational.Synthetic.Bug04
