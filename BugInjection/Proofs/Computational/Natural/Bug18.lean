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
import GeneratedLean.BugInjectionMutantPlacement
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey
import BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver
import BugInjection.Proofs.Computational.Tier1a.SendMutPure
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Natural/Bug18` (`ChainKey` Swaps HMAC Key & Seed)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug18` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug18

open Arm64
open Arm64.Process (STACK_BASE_MIN bytesOfString)
open AtomSep (SepProp SepPersistent Entails memPool)
open AtomSep.ObjLink (AtomId)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.LinkBase (cliAllLoadedCtx_to_spqrSend)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicConstLocationCtx)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (panicConstLocationCtx_of_roAtoms)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCleanCtx protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey (
  bug18MsgKeysAtom bug18NextCkAtom
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (codeAtom_xfer)
open BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver (
  bug18_smNew_len_le cli_bug18_mut_ext_deps cli_mutant_send_otrMut_aliceSt0_runsTo
  otrMut_panic_of_nzDom
)
open BugInjection.Proofs.Computational.Tier1a.SendMutPure (
  bug18OtrOps bug18_aliceSt0_send_ne_clean
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (refute_aliceSt0_send_ne_wire)

private def bug18ExtraAliases : List (AtomId × AtomId) :=
  (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtom,
      rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom,
      rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256Atom,
      rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom,
      cst8_off20Atom, cst8_off28Atom, cst8_off30Atom,
      cst16_off150Atom, cst16_off160Atom, cst16_off170Atom, cst16_off180Atom, cst16_off190Atom,
      str1_1_offb19Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_402Atom ]) ++
  [ (bug18MsgKeysAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtomId),
    (bug18NextCkAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtomId) ]

private def bug18Alias : AtomId → Option AtomId := aliasWithExtra bug18ExtraAliases

declare_mutant_carve private bug18 bug18Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

declare_xfer_bundle bug18ExtraXfers bug18ExtraXfers_ok bug18ReboundLoadedCtx bug18Pl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256Atom ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ cst8_off20Atom, cst8_off28Atom, cst8_off30Atom, cst16_off160Atom, cst16_off190Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Cli
    [ (cst16_off150Atom, libsignal_cli_ratchet_cst16_off40Atom),
      (cst16_off180Atom, libsignal_cli_ratchet_cst16_off50Atom) ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol
    [ (cst16_off170Atom, cst16_off1c0Atom) ]
  ro_reloc_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_402Atom ]

private def bug18LoadedPlus : SepProp :=
  MutantLoadedPlus bug18Pl bug18ReboundLoadedCtx ∗ bug18ExtraXfers

private instance instSepPersistentBug18LoadedPlus : SepPersistent bug18LoadedPlus := by
  unfold bug18LoadedPlus; infer_instance

private theorem bug18Rebound_to_plus : bug18ReboundLoadedCtx ⊢ bug18LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug18ExtraXfers_ok

private theorem bug18FmtPlacement : CliRuntimeFmtPlacement bug18Pl := {}

private theorem bug18_nonProtocol_ok :
    bug18LoadedPlus ⊢ CliNonProtocolLoaded bug18Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  prove_cli_nonProtocol_loaded bug18FullPlacement

private theorem bug18_prot_ok : ProtocolCoreSubCtxs bug18Pl bug18LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

private theorem bug18_loc321_ok :
    bug18LoadedPlus ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow")
      (bug18Pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id) :=
  panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow")
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom
    LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom
    50 0x000000a8#32 0x00000014#32
    (by extract_loaded_ctx) (by extract_loaded_ctx) (by decide) (by decide)

public section

/-- **Computational disproof for `Natural/Bug18`:** the real compiled
`libsignal-cli` mutant ELF (`ChainKey` swaps HMAC key and seed) refutes
byte-exact Lemma-4 refinement `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug18_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug18FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug18FullPlacement.wire
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug18LoadedPlus ∗ bug18WritableInit) := fun s0 hload =>
    Entails.trans (bug18_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug18LoadedCtx_eq ▸ bug18Rebound_to_plus) Entails.rfl))
  obtain ⟨smMut, _, _, _, heval, _, hrun⟩ :=
    cli_mutant_send_otrMut_aliceSt0_runsTo
      bug18FullPlacement bug18FmtPlacement bug18FullPlacement.cliStoresSyms (by decide)
      bug18TlsLayout hrt hwire hwf hentry hphdr hphent hphnum hbrk
      (bug18OtrOps CryptoVerification.SignalSession.realCrypto.F)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl) bug18_smNew_len_le (fun _ _ _ => trivial)
      hcarve bug18_nonProtocol_ok (by extract_loaded_ctx) (by extract_loaded_ctx)
      bug18_prot_ok (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (Entails.trans (by extract_loaded_ctx : bug18LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug18Pl)
        protocolFindRecvChainCleanCtx_to_findRecvChain)
      bug18_writable_ok
      (fun s0 _ γ lseFlag featWord _ => by
        dsimp only
        let inp := CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0
        let pops := BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver.otrMutProtocolOps
        let sops := BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver.otrMutStoresSpqrOps
          (bug18OtrOps CryptoVerification.SignalSession.realCrypto.F)
        let hops := BugInjection.Proofs.Computational.Tier1a.SingleCallExec.sendOnlyHrmOps
          pops sops (LibsignalBinary.Proofs.Cli.MainDeps.hrmStackMax pops sops)
        let o := LibsignalBinary.Proofs.Cli.MainBridge8.cliExecEval
          (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval hops)
          (.send (CryptoVerification.SignalSession.partyAddress .B))
          (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs inp))
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0.toList
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
        let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8
          (bug18Pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
        let m := LibsignalBinary.Proofs.Cli.MainExecStartup.cliMkMallocngGib2
          (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cliStartupPlacement_of_full bug18FullPlacement)
          s0.sp inp (· = o) 0x200040#64 9 γ
        let mainCtx := CliMainStartupCtx m (bug18LoadedPlus ∗ AtomSep.emp) s0.sp inp
          0x200040#64 CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr
          tp 9 lseFlag featWord
        have hproj : ∀ {P : SepProp}, bug18LoadedPlus ⊢ P → mainCtx ⊢ P := fun h =>
          Entails.trans (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel) h
        have hnp := hproj bug18_nonProtocol_ok
        have hpanic := cliPanicLocContracts_of_nonProtocol bug18FullPlacement
          bug18TlsLayout inp (· = o) s0.sp γ lseFlag featWord
          (Entails.trans (by sep_cancel : (bug18LoadedPlus ∗ AtomSep.emp) ⊢ bug18LoadedPlus)
            bug18_nonProtocol_ok)
        obtain ⟨hextMut, hckp⟩ := cli_bug18_mut_ext_deps
          bug18FullPlacement hrt hwire inp (· = o) s0.sp γ lseFlag hnp
          { core := hproj bug18_prot_ok.core, crypto := hproj bug18_prot_ok.crypto
            codecsCore := hproj bug18_prot_ok.codecsCore, session := hproj bug18_prot_ok.session
            allocDrop := hproj bug18_prot_ok.allocDrop, ratchetCore := hproj bug18_prot_ok.ratchetCore
            extra := hproj bug18_prot_ok.extra, fmtPrimary := hproj bug18_prot_ok.fmtPrimary }
          (hproj (by extract_loaded_ctx)) (hproj (by extract_loaded_ctx))
          (hproj (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtom))
          (hproj (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom))
          (hproj bug18_loc321_ok)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          hpanic (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
        have hspqr_ctx : mainCtx ⊢ CliSpqrSendLoadedCtx bug18Pl :=
          cliAllLoadedCtx_to_spqrSend (Entails.trans hnp (by unfold CliNonProtocolLoaded; sep_cancel))
        exact ⟨hextMut, fun rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt
            tape pa sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 _ _ hsf1
            hsf2 hpt1 hpt2 hpqr_len hval hterm hpan _ hpa hsa hsend_ok hsend_p =>
          otrMut_panic_of_nzDom bug18FullPlacement.cliAll.spqrSend hspqr_ctx
            hextMut hckp (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
            rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap
            haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsf1 hsf2 hpt1 hpt2
            hpqr_len hval hterm hpan hpa hsa hsend_ok hsend_p⟩)
  exact refute_aliceSt0_send_ne_wire hparse hrun (bug18_aliceSt0_send_ne_clean heval)

end

end BugInjection.Proofs.Computational.Natural.Bug18
