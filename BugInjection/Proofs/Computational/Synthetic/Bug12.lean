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
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner
import BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow
import BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal
import BugInjection.Proofs.Computational.SynRatchet.Bug12Carve

/-! Computational disproof carrier for `Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`). -/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug12

open AtomSep (Entails)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  dropChainAtom dropSessionStructureAtom evalTryDecryptWithState tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_memcpy_uninit_of_nonProtocol nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  bug12_recv_exec_and_ne evalTryDecryptClean_rik synProtocolOps syn_ratchet_stack_le
)
open BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner (
  syn_recv_binaryRefinementRefuted_set
)
open BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow (
  ratchet_try_decrypt_happy_of_narrow
)
open BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal (
  Bug12DecryptDeps bug12TryDecryptAtom bug12SmallPool_of_code bug12SmallPool_withFrame
  bug12_decrypt_signal_happy_ok
)
open BugInjection.Proofs.Computational.SynRatchet.Bug12Carve

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug12`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug12_parse_ok
  refine syn_recv_binaryRefinementRefuted_set False True
    (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps) (fun sd _ => sd)
    hparse hwf hentry hphdr hphent hphnum hbrk bug12FullPlacement bug12TlsLayout
    (fun hl => bug12_carve_static hparse hl)
    bug12_nonProtocol_loaded_ok bug12_cliStoresDirPut_ok {} {} bug12_protocolCoreSubCtxs_ok
    bug12_protocolCodecsCore_ok bug12_protocolSession_ok bug12_pqxdhCanon_ok
    bug12_edwardsTorsionFree_ok bug12_protocolRatchetPqxdh_ok
    (fun h => False.elim h) bug12_sessionSerialize_ok bug12_findRecvChain_ok
    (fun _ => bug12_ratchetPanicLoc_ok) bug12_protocolCodecs_loaded_ok bug12_writable_ok
    bug12_recv_exec_and_ne ?_
  intro s0 γ lseFlag featWord _ _ _ _ onExit _ _ m mainCtx _ hproto hs _hfmt_ok
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug12_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrn : mainCtx ⊢ _ := mainCtx_to_loaded bug12_ratchetNarrow_loaded_ok
  have hmemcpy := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) bug12FullPlacement hnp
  have hpool := bug12SmallPool_withFrame
    (bug12SmallPool_of_code bug12FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      bug12FullPlacement.cliAll.hrm.no_veneers bug12FullPlacement.runtime
      (Entails.trans hrn (by sep_cancel)) hmemcpy (nonProtocol_to_runtime hnp) hm_ctx)
    (cliShaHwStorageInv bug12Pl)
  have hdec_deps : Bug12DecryptDeps onExit bug12Pl mainCtx m :=
    { no_veneers := bug12FullPlacement.cliAll.hrm.no_veneers
      sym_decrypt_signal := by decide
      addr_waker_vt := by decide
      addr_drop_ss := by decide
      runtime := bug12FullPlacement.runtime
      code_dec := Entails.trans hrn (by sep_cancel)
      code_drop_ss := Entails.trans hrn (by sep_cancel)
      code_drop_ch := Entails.trans hrn (by sep_cancel)
      memcpy := hmemcpy
      vt_stores := mainCtx_to_loaded bug12_storesTraitVtables_ok
      rt := nonProtocol_to_runtime hnp
      m_ctx := hm_ctx }
  have htd_addr : bug12Pl.atomAddr bug12TryDecryptAtom.id =
      bug12Pl.atomAddr tryDecryptWithStateAtom.id := by decide
  intro sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
  exact bug12_decrypt_signal_happy_ok m hpool realCrypto.F realPqxdhPrims.K
    (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps) _
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
    hdec_deps mainCtx_to_maxLogOff hproto.session_state_remote_ik_ok hs evalTryDecryptClean_rik
    (by
      simp only [htd_addr]
      exact ratchet_try_decrypt_happy_of_narrow m _ bug12FullPlacement.cliAll.hrm (by decide)
        (Entails.trans hrn (by sep_cancel)) (nonProtocol_to_runtime hnp) hm_ctx hproto hs)
    (syn_ratchet_stack_le m rfl rfl)

end BugInjection.Proofs.Computational.Synthetic.Bug12
