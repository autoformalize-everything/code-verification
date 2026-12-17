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
import BugInjection.Proofs.Computational.SynOpk.Bug07Witness
import BugInjection.Proofs.Computational.SynOpk.Bug07Atoms
import BugInjection.Proofs.Computational.SynOpk.Bug07Carve
import BugInjection.Proofs.Computational.SynOpk.Bug07DecryptPrekey

/-!
# Computational Disproof Carrier of `Synthetic/Bug07` (`synthetic-implicit-reject-mac`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-implicit-reject-mac` (`try_decrypt_from_record` swallows decryption errors with
`.unwrap_or_default()`, returning empty plaintext `[]` instead of propagating the error).

## Proof Structure
1. **Static ELF64 carving (`SynOpk.Bug07Carve`):** carves `mutantCliElfBytes` against `bug07Pl`,
   projecting `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`, `ProtocolCodecsCtx`,
   `TryDecryptLoadedCtx`, and the mutant `decrypt_prekey` / `message_decrypt_prekey` /
   `try_decrypt_from_record` / `drop_glue` / `Chain::clone` atoms.
2. **Patched machine-code contract (`SynOpk.Bug07DecryptPrekey`):** proves `bug07_decrypt_prekey_ok`
   on `bug07Hops` (error-swallowing `.unwrap_or_default()` branch).
3. **Whole-process execution & pure separation (`SynOpk.RecvWiring` + `SynOpk.Bug07Witness`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `bug07RecvInp`
   (`stA1` receiving `bug07PreMsg` with `counter = 25001 > maxForwardJumps`), proving the mutant
   exits `0` with `[]` while clean `pqRecvPrekeyModel` exits `1`, refuting `CliPqxdhElfCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug07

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
open BugInjection.Proofs.Computational.SynOpk.Bug07Witness (
  bug07DecPrekeyDom bug07DecPrekeyEval bug07Hops bug07PreMsg bug07PreMsg_inner_bound
  bug07PreMsg_matches bug07PreMsg_stdin_cap bug07_recv_exec_and_ne
)
open BugInjection.Proofs.Computational.SynOpk.Bug07Atoms (
  bug07DropSsId bug07OuterAtom bug07TryDecryptId
)
open BugInjection.Proofs.Computational.SynOpk.Bug07Carve (
  bug07ChainCloneAtom bug07FullPlacement bug07LoadedCtx bug07Pl bug07TlsLayout bug07WritableInit
  bug07_carve_static bug07_chainClone_loaded_ok bug07_cliStoresDirPut_ok bug07_cst16Off40Atom_loaded_ok
  bug07_dropChain_loaded_ok bug07_dropPpiAtom_loaded_ok bug07_dropSpeAtom_loaded_ok
  bug07_dropSpeJtAtom_loaded_ok bug07_dropSs_loaded_ok bug07_edwardsTorsionFree_ok
  bug07_findRecvChain_ok bug07_lanon20Atom_loaded_ok bug07_mdpAtom_loaded_ok
  bug07_nonProtocol_loaded_ok bug07_outerAtom_loaded_ok bug07_parse_ok
  bug07_pqxdhCanon_ok bug07_protocolCodecsCore_ok bug07_protocolCodecs_ok
  bug07_protocolCoreSubCtxs_ok bug07_protocolRatchetPqxdh_ok bug07_protocolSession_ok bug07_ratchetPanicLoc_ok bug07_sessionSerialize_ok
  bug07_setSessionState_ok bug07_tryDecRecAtom_loaded_ok bug07_tryDecrypt_loaded_ok
  bug07_writable_ok cleanHsDropSsAtom
)
open BugInjection.Proofs.Computational.SynOpk.Bug07DecryptPrekey (bug07_decrypt_prekey_ok)

private theorem bug07_chainClone_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom.id,
                   .atom bug07ChainCloneAtom.id 0)] }
      bug07ChainCloneAtom LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom = true := by
  rfl_kernel

private theorem bug07_dropSs_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom.id,
                   .atom cleanHsDropSsAtom.id 0),
                  (LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom.id,
                   .atom LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom.id 0)] }
      cleanHsDropSsAtom LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom = true := by
  rfl_kernel

private theorem bug07_dropChain_twin_ok :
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
(`BinaryRefinementRefuted`) on `Synthetic/Bug07`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  refine synOpk_recv_disproof mutantCliElfBytes bug07Pl 0x241ad0#64 0x200040#64
    mutantCliBinTlsVaddr 9 mutantCliBinTlsIdx mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
    bug07LoadedCtx bug07WritableInit stA1 bug07PreMsg 0#256
    bug07DecPrekeyDom bug07DecPrekeyEval
    bug07_parse_ok bug07FullPlacement bug07TlsLayout bug07_carve_static
    bug07_nonProtocol_loaded_ok bug07_cliStoresDirPut_ok bug07_protocolCoreSubCtxs_ok {} {}
    bug07_protocolCodecsCore_ok bug07_protocolSession_ok bug07_pqxdhCanon_ok
    bug07_edwardsTorsionFree_ok bug07_protocolRatchetPqxdh_ok
    bug07_protocolCodecs_ok bug07_setSessionState_ok bug07_sessionSerialize_ok
    bug07_findRecvChain_ok bug07_ratchetPanicLoc_ok bug07_writable_ok
    stA1_in_domain bug07PreMsg_stdin_cap bug07PreMsg_inner_bound bug07PreMsg_matches
    bug07_recv_exec_and_ne
    fun sp0 γ lseFlag featWord hproto hs hload_proj hnp hm_ctx => ?_
  let hplStart := cliStartupPlacement_of_full bug07FullPlacement
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hmc_code : _ ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom bug07Pl :=
    Entails.trans hrt_ctx (by unfold LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx; sep_cancel)
  have hvt : _ ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded bug07Pl :=
    storesTraitVtables_of_cliAll hcli_ctx
  have hpool := synOpkPool_withFrame
    (synOpkPool_of_mkMallocngIface bug07FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      bug07ChainCloneAtom hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
      hplStart.cliAll.hrm.sym_memcpy hmc_code
      (Entails.trans hload_proj bug07_chainClone_loaded_ok)
      bug07_chainClone_twin_ok hrt_ctx hm_ctx)
    (cliShaHwStorageInv bug07Pl)
  have htry_addr : bug07Pl.atomAddr bug07TryDecryptId =
      bug07Pl.atomAddr LibsignalBinary.Proofs.Cli.HandshakeBase.tryDecryptWithStateAtom.id := by
    decide
  have hdrop_addr : bug07Pl.atomAddr bug07DropSsId = bug07Pl.atomAddr cleanHsDropSsAtom.id := by
    decide
  have hsym_dp : bug07Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.handshakeDecryptPrekeySym =
      bug07Pl.atomAddr bug07OuterAtom.id := by
    decide
  obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds _ synOpkProtocolOps cliStoresSpqrOps
  exact fun sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail =>
    handshakeDecryptPrekeySpec_abortEnv_of_noPanic _ bug07Hops _ _ _
      sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
      (bug07_decrypt_prekey_ok _ _ hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
        hsym_dp hplStart.cliAll.hrm.sym_memcpy hmc_code
        (Entails.trans hload_proj bug07_outerAtom_loaded_ok)
        (Entails.trans hload_proj bug07_mdpAtom_loaded_ok)
        (Entails.trans hload_proj bug07_dropPpiAtom_loaded_ok)
        (Entails.trans hload_proj bug07_tryDecRecAtom_loaded_ok)
        (Entails.trans hload_proj bug07_dropSpeAtom_loaded_ok)
        (Entails.trans hload_proj bug07_dropSpeJtAtom_loaded_ok)
        (Entails.trans hload_proj bug07_lanon20Atom_loaded_ok)
        (Entails.trans hload_proj bug07_cst16Off40Atom_loaded_ok)
        hvt mainCtx_to_maxLogOff hm_ctx hproto hs hpool
        (fun sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa => by
          rw [htry_addr]
          exact try_decrypt_with_state_of_narrow_ctx _ realCrypto.F realPqxdhPrims.K
            synOpkProtocolOps _ hplStart.cliAll.hrm bug07FullPlacement.ndef_memcpy
            (Entails.trans hload_proj bug07_tryDecrypt_loaded_ok) hrt_ctx hm_ctx
            hproto hs.protocol_addr_fmt_ok hs.spqr_recv_panic
            sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa)
        (fun ptr sd pa sa => by
          rw [hdrop_addr]
          exact drop_ss_of_twin _ cleanHsDropSsAtom
            LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom
            ptr sd pa sa hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
            hrt_ctx hm_ctx (Entails.trans hload_proj bug07_dropSs_loaded_ok)
            (Entails.trans hload_proj bug07_dropChain_loaded_ok)
            bug07_dropSs_twin_ok bug07_dropChain_twin_ok)
        hstk_dec
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
      (by intro _
          dsimp only [bug07Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
            bug07DecPrekeyEval]
          split
          · split <;> rfl
          · rfl)

end BugInjection.Proofs.Computational.Synthetic.Bug07
