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
import BugInjection.Proofs.Computational.PrekeyReject.RecvWiring
import BugInjection.Proofs.Computational.PrekeyReject.BaseFixture
import BugInjection.Proofs.Computational.PrekeyReject.V3Witness
import BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms
import BugInjection.Proofs.Computational.PrekeyReject.Bug08Carve
import BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey

/-!
# Computational Disproof Carrier of `Natural/Bug08` (`natural-08-prekey-version-lt-bound`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`natural-08-prekey-version-lt-bound` (`process_prekey_impl` checks `message_version() < 3`
instead of `== 3`, accepting downgraded v3 `0x33` outer `PreKeySignalMessage` headers).

## Proof Structure
1. **Static ELF64 carving (`PrekeyReject.Bug08Carve`):** carves `mutantCliElfBytes` against
   `bug08Pl`, projecting `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`, `ProtocolRatchetPqxdhCtx`,
   `ProtocolCodecsCtx`, `TryDecryptLoadedCtx`, and the mutant `decrypt_prekey` /
   `message_decrypt_prekey` / `drop_glue` / `.rodata` / `Chain::clone` atoms.
2. **Patched machine-code contract (`PrekeyReject.Bug08DecryptPrekey{1,2,}`):** verifies
   `bug08OuterAtom` + `bug08MdpAtom` on `v3Hops` (v3-accepting fresh PQXDH receive path with
   `opk = none`, last-resort Kyber prekey).
3. **Whole-process Clause-6 refutation (`PrekeyReject.RecvWiring` + `PrekeyReject.V3Witness`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `prekeyStB`
   receiving `wirePrekey :: v3Body` (outer version byte `0x33`), proving the mutant exits `0`
   with `bug04Pt` while Clause 6 of `CliPqxdhElfCorrect` requires exit `1`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug08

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
  synOpkPool_withFrame
)
open BugInjection.Proofs.Computational.PrekeyReject.RecvWiring (prekeyReject_recv_disproof)
open BugInjection.Proofs.Computational.PrekeyReject.BaseFixture (
  prekeyStB prekeyStB_in_domain
)
open BugInjection.Proofs.Computational.PrekeyReject.V3Witness (
  v3DecPrekeyDom v3DecPrekeyEval v3Hops v3Body v3Body_stdin_cap
  v3_pksm_rejected v3_recv_exec_and_ne
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms (
  bug08OuterAtom bug08DropSsId bug08TryDecryptId
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08Carve (
  bug08ChainCloneAtom bug08FullPlacement bug08LoadedCtx bug08Pl bug08TlsLayout bug08WritableInit
  bug08_carve_static bug08_chainClone_loaded_ok bug08_cliStoresDirPut_ok bug08_cst16Off20Atom_loaded_ok
  bug08_cst16Off30Atom_loaded_ok bug08_dropChain_loaded_ok bug08_dropPpiAtom_loaded_ok
  bug08_dropSpeAtom_loaded_ok bug08_dropSpeJtAtom_loaded_ok bug08_dropSs_loaded_ok
  bug08_edwardsTorsionFree_ok bug08_findRecvChain_ok bug08_lanon89Atom_loaded_ok bug08_mdpAtom_loaded_ok
  bug08_nonProtocol_loaded_ok bug08_outerAtom_loaded_ok bug08_parse_ok
  bug08_pqxdhCanon_ok bug08_protocolCodecsCore_ok bug08_protocolCodecs_ok
  bug08_protocolCoreSubCtxs_ok bug08_protocolRatchetPqxdh_ok bug08_protocolSession_ok
  bug08_ratchetPanicLoc_ok bug08_sessionSerialize_ok bug08_setSessionState_ok
  bug08_tryDecrypt_loaded_ok bug08_writable_ok cleanHsDropSsAtom
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey (
  bug08_decrypt_prekey_ok v3Hops_decPrekeyEval_not_panic_of_dom
)

private theorem bug08_chainClone_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom.id,
                   .atom bug08ChainCloneAtom.id 0)] }
      bug08ChainCloneAtom LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom = true := by
  rfl_kernel

private theorem bug08_dropSs_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom.id,
                   .atom cleanHsDropSsAtom.id 0),
                  (LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom.id,
                   .atom LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom.id 0)] }
      cleanHsDropSsAtom LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom = true := by
  rfl_kernel

private theorem bug08_dropChain_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom.id,
                   .atom cleanHsDropSsAtom.id 0),
                  (LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom.id,
                   .atom LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom.id 0)] }
      LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom
      LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
/-- Live-ELF computational disproof of `Natural/Bug08` (`natural-08-prekey-version-lt-bound`):
the mutant `libsignal-cli` ELF refutes `CliPqxdhElfCorrect` under Clause 6. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  refine prekeyReject_recv_disproof mutantCliElfBytes bug08Pl 0x241ad0#64 0x200040#64
    mutantCliBinTlsVaddr 9 mutantCliBinTlsIdx mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
    bug08LoadedCtx bug08WritableInit prekeyStB v3Body 0#256
    v3DecPrekeyDom v3DecPrekeyEval
    bug08_parse_ok bug08FullPlacement bug08TlsLayout bug08_carve_static
    bug08_nonProtocol_loaded_ok bug08_cliStoresDirPut_ok bug08_protocolCoreSubCtxs_ok {} {}
    bug08_protocolCodecsCore_ok bug08_protocolSession_ok bug08_pqxdhCanon_ok
    bug08_edwardsTorsionFree_ok bug08_protocolRatchetPqxdh_ok
    bug08_protocolCodecs_ok bug08_setSessionState_ok bug08_sessionSerialize_ok
    bug08_findRecvChain_ok bug08_ratchetPanicLoc_ok bug08_writable_ok
    prekeyStB_in_domain v3Body_stdin_cap v3_pksm_rejected v3_recv_exec_and_ne
    fun sp0 γ lseFlag featWord hproto hs hload_proj hnp hm_ctx => ?_
  let hplStart := cliStartupPlacement_of_full bug08FullPlacement
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hmc_code : _ ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom bug08Pl :=
    Entails.trans hrt_ctx (by unfold LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx; sep_cancel)
  have hvt : _ ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded bug08Pl :=
    storesTraitVtables_of_cliAll hcli_ctx
  have hpool := synOpkPool_withFrame
    (synOpkPool_of_mkMallocngIface bug08FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      bug08ChainCloneAtom hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
      hplStart.cliAll.hrm.sym_memcpy hmc_code
      (Entails.trans hload_proj bug08_chainClone_loaded_ok)
      bug08_chainClone_twin_ok hrt_ctx hm_ctx)
    (cliShaHwStorageInv bug08Pl)
  have htry_addr : bug08Pl.atomAddr bug08TryDecryptId =
      bug08Pl.atomAddr LibsignalBinary.Proofs.Cli.HandshakeBase.tryDecryptWithStateAtom.id := by
    decide
  have hdrop_addr : bug08Pl.atomAddr bug08DropSsId = bug08Pl.atomAddr cleanHsDropSsAtom.id := by
    decide
  have hsym_dp : bug08Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.handshakeDecryptPrekeySym =
      bug08Pl.atomAddr bug08OuterAtom.id := by
    decide
  obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds _ synOpkProtocolOps cliStoresSpqrOps
  exact fun sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail =>
    handshakeDecryptPrekeySpec_abortEnv_of_noPanic _ v3Hops _ _ _
      sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
      (bug08_decrypt_prekey_ok _ _ hproto hs hpool hsym_dp
        (Entails.trans hload_proj bug08_outerAtom_loaded_ok)
        (Entails.trans hload_proj bug08_mdpAtom_loaded_ok)
        (Entails.trans hload_proj bug08_dropPpiAtom_loaded_ok)
        (Entails.trans hload_proj bug08_dropSpeAtom_loaded_ok)
        (Entails.trans hload_proj bug08_dropSpeJtAtom_loaded_ok)
        (Entails.trans hload_proj bug08_cst16Off20Atom_loaded_ok)
        (Entails.trans hload_proj bug08_cst16Off30Atom_loaded_ok)
        (Entails.trans hload_proj bug08_lanon89Atom_loaded_ok)
        (runtime_satisfies bug08FullPlacement.runtime)
        hplStart.cliAll.hrm.no_veneers hplStart.cliAll.hrm.runtime hm_ctx hvt
        mainCtx_to_maxLogOff hplStart.cliAll.hrm.sym_memcpy hmc_code
        (fun sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa => by
          rw [htry_addr]
          exact try_decrypt_with_state_of_narrow_ctx _ realCrypto.F realPqxdhPrims.K
            synOpkProtocolOps _ hplStart.cliAll.hrm bug08FullPlacement.ndef_memcpy
            (Entails.trans hload_proj bug08_tryDecrypt_loaded_ok) hrt_ctx hm_ctx
            hproto hs.protocol_addr_fmt_ok hs.spqr_recv_panic
            sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa)
        (fun ptr sd pa sa => by
          rw [hdrop_addr]
          exact drop_ss_of_twin _ cleanHsDropSsAtom
            LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom
            ptr sd pa sa hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
            hrt_ctx hm_ctx (Entails.trans hload_proj bug08_dropSs_loaded_ok)
            (Entails.trans hload_proj bug08_dropChain_loaded_ok)
            bug08_dropSs_twin_ok bug08_dropChain_twin_ok)
        hstk_dec
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
      (fun hdom => v3Hops_decPrekeyEval_not_panic_of_dom hdom)

end BugInjection.Proofs.Computational.Natural.Bug08
