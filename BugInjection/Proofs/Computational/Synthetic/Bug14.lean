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
import BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms
import BugInjection.Proofs.Computational.PrekeyReject.Bug14Carve
import BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey

/-!
# Computational Disproof Carrier of `Synthetic/Bug14` (`synthetic-prekey-start-v3-accept`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-prekey-start-v3-accept` (`process_prekey_impl` removes the v3 `PreKeySignalMessage`
rejection guard, accepting downgraded v3 `0x33` outer `PreKeySignalMessage` headers).

## Proof Structure
1. **Static ELF64 carving (`PrekeyReject.Bug14Carve`):** carves `mutantCliElfBytes` against
   `bug14Pl`, projecting `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`, `ProtocolRatchetPqxdhCtx`,
   `ProtocolCodecsCtx`, `TryDecryptLoadedCtx`, and the mutant `decrypt_prekey` /
   `message_decrypt_prekey` / `drop_glue` / `.rodata` / `Chain::clone` atoms.
2. **Patched machine-code contract (`PrekeyReject.Bug14DecryptPrekey{1,2,}`):** verifies
   `bug14OuterAtom` + `bug14MdpAtom` on `v3Hops` (v3-accepting fresh PQXDH receive path with
   `opk = none`, last-resort Kyber prekey).
3. **Whole-process Clause-6 refutation (`PrekeyReject.RecvWiring` + `PrekeyReject.V3Witness`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `prekeyStB`
   receiving `wirePrekey :: v3Body` (outer version byte `0x33`), proving the mutant exits `0`
   with `bug04Pt` while Clause 6 of `CliPqxdhElfCorrect` requires exit `1`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug14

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
open BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms (
  bug14OuterAtom bug14DropSsId bug14TryDecryptId
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug14Carve (
  bug14ChainCloneAtom bug14FullPlacement bug14LoadedCtx bug14Pl bug14TlsLayout bug14WritableInit
  bug14_carve_static bug14_chainClone_loaded_ok bug14_cliStoresDirPut_ok bug14_cst16Off20Atom_loaded_ok
  bug14_cst16Off30Atom_loaded_ok bug14_dropChain_loaded_ok bug14_dropPpiAtom_loaded_ok
  bug14_dropSpeAtom_loaded_ok bug14_dropSpeJtAtom_loaded_ok bug14_dropSs_loaded_ok
  bug14_edwardsTorsionFree_ok bug14_findRecvChain_ok bug14_lanon88Atom_loaded_ok bug14_mdpAtom_loaded_ok
  bug14_nonProtocol_loaded_ok bug14_outerAtom_loaded_ok bug14_parse_ok
  bug14_pqxdhCanon_ok bug14_protocolCodecsCore_ok bug14_protocolCodecs_ok
  bug14_protocolCoreSubCtxs_ok bug14_protocolRatchetPqxdh_ok bug14_protocolSession_ok
  bug14_ratchetPanicLoc_ok bug14_sessionSerialize_ok bug14_setSessionState_ok
  bug14_tryDecrypt_loaded_ok bug14_writable_ok cleanHsDropSsAtom
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey (
  bug14_decrypt_prekey_ok v3Hops_decPrekeyEval_not_panic_of_dom
)

private theorem bug14_chainClone_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom.id,
                   .atom bug14ChainCloneAtom.id 0)] }
      bug14ChainCloneAtom LibsignalBinary.Proofs.Cli.RatchetDefs.chainCloneAtom = true := by
  rfl_kernel

private theorem bug14_dropSs_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom.id,
                   .atom cleanHsDropSsAtom.id 0),
                  (LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom.id,
                   .atom LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom.id 0)] }
      cleanHsDropSsAtom LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom = true := by
  rfl_kernel

private theorem bug14_dropChain_twin_ok :
    LibsignalBinary.Proofs.Cli.AutoCliTransfer.checkTwinCodeAtom
      { atoms := [(LibsignalBinary.Proofs.Cli.RatchetDefs.dropSessionStructureAtom.id,
                   .atom cleanHsDropSsAtom.id 0),
                  (LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom.id,
                   .atom LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom.id 0)] }
      LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom
      LibsignalBinary.Proofs.Cli.RatchetDefs.dropChainAtom = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
/-- Live-ELF computational disproof of `Synthetic/Bug14` (`synthetic-prekey-start-v3-accept`):
the mutant `libsignal-cli` ELF refutes `CliPqxdhElfCorrect` under Clause 6. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  refine prekeyReject_recv_disproof mutantCliElfBytes bug14Pl 0x241ac0#64 0x200040#64
    mutantCliBinTlsVaddr 9 mutantCliBinTlsIdx mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
    bug14LoadedCtx bug14WritableInit prekeyStB v3Body 0#256
    v3DecPrekeyDom v3DecPrekeyEval
    bug14_parse_ok bug14FullPlacement bug14TlsLayout bug14_carve_static
    bug14_nonProtocol_loaded_ok bug14_cliStoresDirPut_ok bug14_protocolCoreSubCtxs_ok {} {}
    bug14_protocolCodecsCore_ok bug14_protocolSession_ok bug14_pqxdhCanon_ok
    bug14_edwardsTorsionFree_ok bug14_protocolRatchetPqxdh_ok
    bug14_protocolCodecs_ok bug14_setSessionState_ok bug14_sessionSerialize_ok
    bug14_findRecvChain_ok bug14_ratchetPanicLoc_ok bug14_writable_ok
    prekeyStB_in_domain v3Body_stdin_cap v3_pksm_rejected v3_recv_exec_and_ne
    fun sp0 γ lseFlag featWord hproto hs hload_proj hnp hm_ctx => ?_
  let hplStart := cliStartupPlacement_of_full bug14FullPlacement
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hcli_ctx := nonProtocol_to_cliAll hnp
  have hmc_code : _ ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom bug14Pl :=
    Entails.trans hrt_ctx (by unfold LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx; sep_cancel)
  have hvt : _ ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded bug14Pl :=
    storesTraitVtables_of_cliAll hcli_ctx
  have hpool := synOpkPool_withFrame
    (synOpkPool_of_mkMallocngIface bug14FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      bug14ChainCloneAtom hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
      hplStart.cliAll.hrm.sym_memcpy hmc_code
      (Entails.trans hload_proj bug14_chainClone_loaded_ok)
      bug14_chainClone_twin_ok hrt_ctx hm_ctx)
    (cliShaHwStorageInv bug14Pl)
  have htry_addr : bug14Pl.atomAddr bug14TryDecryptId =
      bug14Pl.atomAddr LibsignalBinary.Proofs.Cli.HandshakeBase.tryDecryptWithStateAtom.id := by
    decide
  have hdrop_addr : bug14Pl.atomAddr bug14DropSsId = bug14Pl.atomAddr cleanHsDropSsAtom.id := by
    decide
  have hsym_dp : bug14Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.handshakeDecryptPrekeySym =
      bug14Pl.atomAddr bug14OuterAtom.id := by
    decide
  obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds _ synOpkProtocolOps cliStoresSpqrOps
  exact fun sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail =>
    handshakeDecryptPrekeySpec_abortEnv_of_noPanic _ v3Hops _ _ _
      sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
      (bug14_decrypt_prekey_ok _ _ hproto hs hpool hsym_dp
        (Entails.trans hload_proj bug14_outerAtom_loaded_ok)
        (Entails.trans hload_proj bug14_mdpAtom_loaded_ok)
        (Entails.trans hload_proj bug14_dropPpiAtom_loaded_ok)
        (Entails.trans hload_proj bug14_dropSpeAtom_loaded_ok)
        (Entails.trans hload_proj bug14_dropSpeJtAtom_loaded_ok)
        (Entails.trans hload_proj bug14_cst16Off20Atom_loaded_ok)
        (Entails.trans hload_proj bug14_cst16Off30Atom_loaded_ok)
        (Entails.trans hload_proj bug14_lanon88Atom_loaded_ok)
        (runtime_satisfies bug14FullPlacement.runtime)
        hplStart.cliAll.hrm.no_veneers hplStart.cliAll.hrm.runtime hm_ctx hvt
        mainCtx_to_maxLogOff hplStart.cliAll.hrm.sym_memcpy hmc_code
        (fun sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa => by
          rw [htry_addr]
          exact try_decrypt_with_state_of_narrow_ctx _ realCrypto.F realPqxdhPrims.K
            synOpkProtocolOps _ hplStart.cliAll.hrm bug14FullPlacement.ndef_memcpy
            (Entails.trans hload_proj bug14_tryDecrypt_loaded_ok) hrt_ctx hm_ctx
            hproto hs.protocol_addr_fmt_ok hs.spqr_recv_panic
            sr stP sP rP smP nP dqS dqR' dqSm dqT sd sm smA mt stT sN sD rN rD tp' pa sa)
        (fun ptr sd pa sa => by
          rw [hdrop_addr]
          exact drop_ss_of_twin _ cleanHsDropSsAtom
            LibsignalBinary.Proofs.Cli.HandshakeBase.handshakeDropGlueChainAtom
            ptr sd pa sa hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
            hrt_ctx hm_ctx (Entails.trans hload_proj bug14_dropSs_loaded_ok)
            (Entails.trans hload_proj bug14_dropChain_loaded_ok)
            bug14_dropSs_twin_ok bug14_dropChain_twin_ok)
        hstk_dec
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
      (fun hdom => v3Hops_decPrekeyEval_not_panic_of_dom hdom)

end BugInjection.Proofs.Computational.Synthetic.Bug14
