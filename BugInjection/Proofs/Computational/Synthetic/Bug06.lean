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
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import BugInjection.Proofs.Computational.SynOpk.Ops
import BugInjection.Proofs.Computational.SynOpk.PromotedFixture
import BugInjection.Proofs.Computational.SynOpk.MdpCommon
import BugInjection.Proofs.Computational.SynOpk.RecvWiring
import BugInjection.Proofs.Computational.SynOpk.Bug06Witness
import BugInjection.Proofs.Computational.SynOpk.Bug06Atoms
import BugInjection.Proofs.Computational.SynOpk.Bug06Carve
import BugInjection.Proofs.Computational.SynOpk.Bug06DecryptPrekey

/-!
# Computational Disproof Carrier of `Synthetic/Bug06` (`synthetic-promoted-prekey-headers`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-promoted-prekey-headers` (`message_decrypt_prekey` promotes a matching existing session
before calling `is_trusted_identity` and `remote_identity_key`).

## Proof Structure
1. **Static ELF64 carving (`SynOpk.Bug06Carve`):** carves `mutantCliElfBytes` against `bug06Pl`,
   projecting `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`, `ProtocolCodecsCtx`,
   `TryDecryptLoadedCtx`, and the mutant `decrypt_prekey`/`message_decrypt_prekey`/`Chain::clone`
   atoms.
2. **Patched machine-code contract (`SynOpk.Bug06DecryptPrekey`):** proves `bug06_decrypt_prekey_ok`
   on `bug06Hops` (promoted-session trust-skipping branch).
3. **Whole-process execution & pure separation (`SynOpk.RecvWiring` + `SynOpk.Bug06Witness`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `bug06RecvInp`
   (`stA1` receiving `bug06PreMsg` with forged untrusted `idPub`), proving the mutant exits `0`
   with `[0x42#8]` while clean `pqRecvPrekeyModel` exits `1`, refuting `CliPqxdhElfCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug06

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open AtomSep (Entails)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full nonProtocol_to_cliAll nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (mainCtx_to_maxLogOff)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (try_decrypt_with_state_of_narrow_ctx)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.PromotedFixture (stA1 stA1_in_domain)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  drop_ss_of_twin synOpkPool_of_mkMallocngIface
)
open BugInjection.Proofs.Computational.SynOpk.RecvWiring (
  handshakeDecryptPrekeySpec_abortEnv_of_noPanic storesTraitVtables_of_cliAll
  synOpkPool_withFrame synOpk_recv_disproof
)
open BugInjection.Proofs.Computational.SynOpk.Bug06Witness (
  bug06DecPrekeyDom bug06DecPrekeyEval bug06Hops bug06PreMsg bug06PreMsg_inner_bound bug06PreMsg_matches
  bug06PreMsg_stdin_cap bug06_recv_exec_and_ne
)
open BugInjection.Proofs.Computational.SynOpk.Bug06Atoms (
  bug06DropSsId bug06TryDecryptId
)
open BugInjection.Proofs.Computational.SynOpk.Bug06Carve (
  bug06ChainCloneAtom bug06FullPlacement bug06LoadedCtx bug06Pl bug06TlsLayout bug06WritableInit
  bug06_carve_static bug06_chainClone_loaded_ok bug06_cliStoresDirPut_ok bug06_dropChain_loaded_ok bug06_dropSs_loaded_ok
  bug06_edwardsTorsionFree_ok bug06_findRecvChain_ok bug06_mdpAtom_loaded_ok
  bug06_nonProtocol_loaded_ok bug06_outerAtom_loaded_ok bug06_parse_ok
  bug06_pqxdhCanon_ok bug06_protocolCodecsCore_ok bug06_protocolCodecs_ok
  bug06_protocolCoreSubCtxs_ok bug06_protocolRatchetPqxdh_ok bug06_protocolSession_ok
  bug06_ratchetPanicLoc_ok bug06_sessionSerialize_ok
  bug06_setSessionState_ok bug06_tryDecrypt_loaded_ok bug06_writable_ok cleanHsDropSsAtom
)
open BugInjection.Proofs.Computational.SynOpk.Bug06DecryptPrekey (bug06_decrypt_prekey_ok)

private theorem bug06_chainClone_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom.id,
                   .atom bug06ChainCloneAtom.id 0)] }
      bug06ChainCloneAtom LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom = true := by
  rfl_kernel

private theorem bug06_dropSs_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom.id,
                   .atom cleanHsDropSsAtom.id 0),
                  (LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom.id,
                   .atom LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom.id 0)] }
      cleanHsDropSsAtom LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom = true := by
  rfl_kernel

private theorem bug06_dropChain_twin_ok :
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
(`BinaryRefinementRefuted`) on `Synthetic/Bug06`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  refine synOpk_recv_disproof mutantCliElfBytes bug06Pl 0x241ad0#64 0x200040#64
    mutantCliBinTlsVaddr 9 mutantCliBinTlsIdx mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
    bug06LoadedCtx bug06WritableInit stA1 bug06PreMsg 0#256
    bug06DecPrekeyDom bug06DecPrekeyEval
    bug06_parse_ok bug06FullPlacement bug06TlsLayout bug06_carve_static
    bug06_nonProtocol_loaded_ok bug06_cliStoresDirPut_ok bug06_protocolCoreSubCtxs_ok {} {}
    bug06_protocolCodecsCore_ok bug06_protocolSession_ok bug06_pqxdhCanon_ok
    bug06_edwardsTorsionFree_ok bug06_protocolRatchetPqxdh_ok
    bug06_protocolCodecs_ok bug06_setSessionState_ok bug06_sessionSerialize_ok
    bug06_findRecvChain_ok bug06_ratchetPanicLoc_ok bug06_writable_ok
    stA1_in_domain bug06PreMsg_stdin_cap bug06PreMsg_inner_bound bug06PreMsg_matches
    bug06_recv_exec_and_ne
    fun sp0 γ lseFlag featWord hproto hs hload_proj hnp hm_ctx => ?_
  let hplStart := cliStartupPlacement_of_full bug06FullPlacement
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hmc_code : _ ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom bug06Pl :=
    Entails.trans hrt_ctx (by unfold LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx; sep_cancel)
  have hvt : _ ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded bug06Pl :=
    storesTraitVtables_of_cliAll hcli_ctx
  have hpool := synOpkPool_withFrame
    (synOpkPool_of_mkMallocngIface bug06FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      bug06ChainCloneAtom hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
      hplStart.cliAll.hrm.sym_memcpy hmc_code
      (Entails.trans hload_proj bug06_chainClone_loaded_ok)
      bug06_chainClone_twin_ok hrt_ctx hm_ctx)
    (cliShaHwStorageInv bug06Pl)
  have htry_addr : bug06Pl.atomAddr bug06TryDecryptId =
      bug06Pl.atomAddr LibsignalBinary.Proofs.Cli.HandshakeBase.tryDecryptWithStateAtom.id := by
    decide
  have hdrop_addr : bug06Pl.atomAddr bug06DropSsId = bug06Pl.atomAddr cleanHsDropSsAtom.id := by
    decide
  have hsym_dp : bug06Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.handshakeDecryptPrekeySym =
      bug06Pl.atomAddr BugInjection.Proofs.Computational.SynOpk.Bug06Atoms.bug06OuterAtom.id := by
    decide
  obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds _ synOpkProtocolOps cliStoresSpqrOps
  exact fun sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail =>
    handshakeDecryptPrekeySpec_abortEnv_of_noPanic _ bug06Hops _ _ _
      sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
      (bug06_decrypt_prekey_ok _ _ hproto hs hpool hsym_dp
        (Entails.trans hload_proj bug06_outerAtom_loaded_ok)
        (Entails.trans hload_proj bug06_mdpAtom_loaded_ok)
        hplStart.cliAll.hrm.no_veneers hplStart.cliAll.hrm.runtime hm_ctx hvt
        mainCtx_to_maxLogOff hplStart.cliAll.hrm.sym_memcpy hmc_code
        (fun sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa => by
          rw [htry_addr]
          exact try_decrypt_with_state_of_narrow_ctx _ realCrypto.F realPqxdhPrims.K
            synOpkProtocolOps _ hplStart.cliAll.hrm bug06FullPlacement.ndef_memcpy
            (Entails.trans hload_proj bug06_tryDecrypt_loaded_ok) hrt_ctx hm_ctx
            hproto hs.protocol_addr_fmt_ok hs.spqr_recv_panic
            sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa)
        (fun ptr sd pa sa => by
          rw [hdrop_addr]
          exact drop_ss_of_twin _ cleanHsDropSsAtom
            LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom
            ptr sd pa sa hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
            hrt_ctx hm_ctx (Entails.trans hload_proj bug06_dropSs_loaded_ok)
            (Entails.trans hload_proj bug06_dropChain_loaded_ok)
            bug06_dropSs_twin_ok bug06_dropChain_twin_ok)
        hstk_dec
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
      (by intro hdom
          dsimp only [bug06Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
            bug06DecPrekeyDom] at hdom
          obtain ⟨sd, pt, sd'', serBs, hload, _, _, _, _, _, htry, _, henc⟩ :=
            hdom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          simp [bug06Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
            bug06DecPrekeyEval, hload, htry, henc, LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic])

end BugInjection.Proofs.Computational.Synthetic.Bug06
