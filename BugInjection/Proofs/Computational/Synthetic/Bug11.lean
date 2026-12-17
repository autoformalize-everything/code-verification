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
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers
import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy
import BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner
import BugInjection.Proofs.Computational.SynRatchet.Bug11Carve
import BugInjection.Proofs.Computational.SynRatchet.Bug11TryDecrypt

/-!
# Computational Disproof Carrier of `Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-dh-ratchet-no-send-step` (`double_ratchet.rs` omits the sending DH half-step on a
receiver-ratchet advance, leaving `sender_chain` stale and setting `root_key = new_root_key`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug11

open AtomSep (AbiCallOk Entails)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_curve25519)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.Ratchet (ratchetSmallPool_withFrame)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  chainCloneAtom decryptSignalAtom dropChainAtom dropSessionStructureAtom tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cryptoFull nonProtocol_to_protocolExtRo nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (cli_sha256_compress_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  bug11_recv_exec_and_ne evalTryDecryptBug11 evalTryDecryptBug11_rik
  synProtocolOps synRecvInp syn_ratchet_stack_le
)
open BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers (
  consume_message_key_zero_jump_proto_ok
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (
  DecryptHappyDeps decrypt_signal_happy_ops_ok ratchetSmallPool_of_code
)
open BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner (
  syn_recv_binaryRefinementRefuted_set
)
open BugInjection.Proofs.Computational.SynRatchet.Bug11Carve
open BugInjection.Proofs.Computational.SynRatchet.Bug11TryDecrypt (
  Bug11TryDecryptDeps bug11_try_decrypt_happy_ok
)

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug11`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug11_parse_ok
  refine syn_recv_binaryRefinementRefuted_set True False
    (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd')
    hparse hwf hentry hphdr hphent hphnum hbrk bug11FullPlacement bug11TlsLayout
    (fun hl => bug11_carve_static hparse hl)
    bug11_nonProtocol_loaded_ok bug11_cliStoresDirPut_ok {} {} bug11_protocolCoreSubCtxs_ok
    bug11_protocolCodecsCore_ok bug11_protocolSession_ok bug11_pqxdhCanon_ok
    bug11_edwardsTorsionFree_ok bug11_protocolRatchetPqxdh_ok
    (fun _ => bug11_setSessionState_ok) bug11_sessionSerialize_ok bug11_findRecvChain_ok
    (fun h => False.elim h) bug11_protocolCodecs_loaded_ok bug11_writable_ok
    bug11_recv_exec_and_ne ?_
  intro s0 γ lseFlag featWord _ _ _ _ onExit _ _ m mainCtx _ hproto hs hfmt_ok
  have hcf := crypto_full_satisfies bug11FullPlacement.cryptoFull
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug11_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrn : mainCtx ⊢ _ := mainCtx_to_loaded bug11_ratchetNarrow_loaded_ok
  have hmemcpy := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) bug11FullPlacement hnp
  have hmemset := cli_memset_uninit_of_nonProtocol (onExit := onExit) bug11FullPlacement hnp
  have hsha := cli_sha256_compress_of_nonProtocol bug11FullPlacement synRecvInp _ s0.sp γ hnp hm_ctx
  have hbb : AbiCallOk onExit _ mainCtx _ :=
    AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (hcf.curve25519.subtle_black_box_u8_ok
        (Entails.trans (nonProtocol_to_cryptoFull hnp) (cryptoFullLoadedCtx_curve25519 bug11Pl)))
  have hpool := ratchetSmallPool_withFrame
    (ratchetSmallPool_of_code bug11FullPlacement.mallocng _ _ _ _ _ 0#8 γ
      bug11FullPlacement.cliAll.hrm.no_veneers bug11FullPlacement.runtime
      (Entails.trans hrn (by sep_cancel)) hmemcpy (nonProtocol_to_runtime hnp) hm_ctx)
    (cliShaHwStorageInv bug11Pl)
  have hdec_deps : DecryptHappyDeps onExit bug11Pl mainCtx m :=
    { no_veneers := bug11FullPlacement.cliAll.hrm.no_veneers
      sym_decrypt_signal := bug11FullPlacement.cliAll.hrm.sym_decrypt_signal
      runtime := bug11FullPlacement.runtime
      code_dec := Entails.trans hrn (by sep_cancel)
      code_drop_ss := Entails.trans hrn (by sep_cancel)
      code_drop_ch := Entails.trans hrn (by sep_cancel)
      memcpy := hmemcpy
      vt_stores := mainCtx_to_loaded bug11_storesTraitVtables_ok
      rt := nonProtocol_to_runtime hnp
      m_ctx := hm_ctx }
  have htd_deps : Bug11TryDecryptDeps onExit bug11Pl mainCtx m _ :=
    { no_veneers := bug11FullPlacement.cliAll.hrm.no_veneers bug11TryDecryptAtom.id
      vt_fmt := by decide
      code_td := Entails.trans hrn (by sep_cancel)
      rt_pl := bug11FullPlacement.runtime
      rt_ctx := nonProtocol_to_runtime hnp
      m_ctx := hm_ctx
      memcpy := hmemcpy
      pext := hproto
      consume_mk_proto := fun sretP rsP ekP ckP addrP dqEk dqAddr rs rcChs ek ck mt addr ci ch0 pa sa =>
        consume_message_key_zero_jump_proto_ok m realCrypto.F sretP rsP ekP ckP addrP dqEk dqAddr
          rs rcChs ek ck mt addr ci ch0 pa sa synProtocolOps.callStack
          bug11FullPlacement.protocolFull.core
          (mainCtx_to_loaded bug11_protocolCoreSubCtxs_ok.core)
          (mainCtx_to_loaded bug11_protocolCoreSubCtxs_ok.crypto)
          (mainCtx_to_loaded bug11_findRecvChain_ok)
          (mainCtx_to_loaded bug11_protocolRatchetPqxdh_ok)
          (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
          mainCtx_to_maxLogOff (nonProtocol_to_runtime hnp) hm_ctx
          hsha hbb hmemset (by decide) (by decide)
          (by change 480 + max 5120 (max 4880 1680) ≤ 262144; decide)
      fmt_ok := hfmt_ok }
  have htd_addr : bug11Pl.atomAddr tryDecryptWithStateAtom.id =
      bug11Pl.atomAddr bug11TryDecryptAtom.id := by decide
  intro sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
  exact decrypt_signal_happy_ops_ok
    (allowConsumeMk := False) (allowAllocFmt := synProtocolOps.allowAllocFormat)
    (bobPre := synProtocolOps.bobPre)
    (otrPqrValid := LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps.otrPqrValid)
    m hpool realCrypto.F realPqxdhPrims.K
    (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps) _
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
    hdec_deps hproto hs evalTryDecryptBug11_rik
    (by simp only [htd_addr]; exact bug11_try_decrypt_happy_ok m _ htd_deps)
    (syn_ratchet_stack_le m rfl rfl)

end BugInjection.Proofs.Computational.Synthetic.Bug11
