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
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.Pqxdh3a
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.Pqxdh4
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Synthetic.RunnerKit
import BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers
import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
import BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk
import BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs
import BugInjection.Proofs.Computational.SynPqxdh.Bug10Accept
import BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness
import BugInjection.Proofs.Computational.SynPqxdh.Bug10Carve

/-!
# Computational Disproof Carrier of `Synthetic/Bug10` (`synthetic-pqxdh-kem-ss-omitted`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-pqxdh-kem-ss-omitted` (`Pqxdh::accept` omits the 32-byte ML-KEM-1024 shared secret from
`HandshakeKeys::derive`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug10

open AtomSep (
  AbiCallOk Entails emp pure_elim pure_intro sepConj_elim_left sepConj_emp sepConj_mono_left
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open CryptoVerification.LibsignalSpqrV1 (spqrV1Init)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  ProtocolExtSupplement publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (public_key_is_canonical_sym_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptEval pqxdhBobEval)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4 (initialize_bob_session_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliMainStartupCtx cliAbortRunEnv_with_fsEntries
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps cliSpqrInitB2A cliStoresSpqrOps
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cryptoFull nonProtocol_to_protocolExtRo nonProtocol_to_runtime nonProtocol_to_wire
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
  cli_mutant_recv_runsTo cli_spqrSend_clean_of_ctx mkCliStoresAndLeaf_std mutantMainCtx
  vacuous_cliHrm_init_ok
)
open BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers (
  binaryRefinementRefuted_of_recv_prekey_ne
)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synStB0 synStB0_in_domain synX
)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk (synPqMsg0)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps (
  cli_spqr_recv_zeroChunk_pool_of_nonProtocol spqr_recv_zeroChunk_not_panic
)
open BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs (
  bug10AcceptEval bug10AcceptPre bug10BobEval
)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10Accept (bug10_pqxdh_accept_sym_ok)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness (
  bug10Hops bug10HrmStack bug10ProtocolOps bug10_recv_exec
  synCleanMsg synCleanMsg_bytes_le_cap synCleanMsg_inner_lt synRc
)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10Carve (
  bug10FullPlacement bug10Pl bug10TlsLayout bug10_carve_static bug10_ckMsgKeys_ok bug10_ckNext_ok
  bug10_cliHrm_loaded_ok bug10_cliStoresDirPut_ok bug10_cliTryDecrypt_loaded_ok bug10_codecs_ok
  bug10_consumeMk_ok bug10_derive_ok bug10_edwardsTorsionFree_ok bug10_findRecvChain_ok
  bug10_initBobSession_ok bug10_mkgGen_ok bug10_mutantAccept_loaded_ok bug10_nonProtocol_loaded_ok
  bug10_parse_ok bug10_pqxdhCanon_ok bug10_protocolCodecsCore_ok bug10_protocolCoreSubCtxs_ok
  bug10_protocolSession_ok bug10_ratchetPanicLoc_ok bug10_ro362_loaded_ok
  bug10_rootKeyCreateChain_ok bug10_sessionSerialize_ok bug10_setSessionState_ok bug10_writable_ok
)

private theorem pqxdhAcceptEval_nil_eq_bug10
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (kd : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (oSk oSpk tIk tEk kSec ctBs oOpk) :
    pqxdhAcceptEval F (fun _ _ => []) oSk oSpk tIk tEk kSec ctBs oOpk =
      bug10AcceptEval F kd oSk oSpk tIk tEk kSec ctBs oOpk := by
  unfold pqxdhAcceptEval bug10AcceptEval
  by_cases h0 : (!publicKeyIsCanonicalPure tEk) = true <;> simp only [h0, ↓reduceIte]
  by_cases h1 : ((x25519Ref oSpk.privateKey.bytes tIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = true <;> simp only [h1, ↓reduceIte]
  by_cases h2 : ((x25519Ref oSk.bytes tEk.bytes).toList ==
      List.replicate 32 0#8) = true <;> simp only [h2, ↓reduceIte]
  by_cases h3 : ((x25519Ref oSpk.privateKey.bytes tEk.bytes).toList ==
      List.replicate 32 0#8) = true <;> simp only [h3, ↓reduceIte]
  cases oOpk with
  | none =>
    cases ctBs with
    | nil => rfl
    | cons b0 rest => simp only [List.append_nil]
  | some opk =>
    by_cases h4 : ((x25519Ref opk.privateKey.bytes tEk.bytes).toList ==
        List.replicate 32 0#8) = true
    · simp only [h4, ↓reduceIte]
    · simp only [h4, Bool.false_eq_true, ↓reduceIte]
      cases ctBs with
      | nil => rfl
      | cons b0 rest => simp only [List.append_nil]

private theorem pqxdhBobEval_nil_eq_bug10
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (kd : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqr : Bool → List (BitVec 8) → List (BitVec 8)) :
    pqxdhBobEval F (fun _ _ => []) spqr = bug10BobEval F kd spqr := by
  funext oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
  unfold pqxdhBobEval bug10BobEval
  rw [pqxdhAcceptEval_nil_eq_bug10 F kd]
  cases bug10AcceptEval F kd oSk oSpk tIk tEk kSec ctBs oOpk <;> rfl

private theorem bug10_pqxdhCanon_pl :
    LibsignalBinary.Proofs.Protocol.Placement.ProtocolPqxdhCanonPlacement bug10Pl := {}

set_option maxRecDepth 4096 in
private theorem bug10_edwardsTf_pl :
    LibsignalBinary.Proofs.Crypto.Curve25519.Edwards.EdwardsTorsionFreePlacement bug10Pl := {}

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug10`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug10_parse_ok
  obtain ⟨hpre_exec, hne_out⟩ := bug10_recv_exec
  let hplStart := cliStartupPlacement_of_full bug10FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug10FullPlacement
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug10FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug10FullPlacement.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt bug10_nonProtocol_loaded_ok
  have cf := crypto_full_satisfies bug10FullPlacement.cryptoFull
  have hrun := cli_mutant_recv_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, bug10FullPlacement, bug10TlsLayout,
      fun hl => bug10_carve_static hparse hl, bug10_nonProtocol_loaded_ok, bug10_writable_ok⟩
    synStB0 synStB0_in_domain (wirePrekey :: synCleanMsg.bytes) synCleanMsg_bytes_le_cap synRc
    bug10ProtocolOps bug10Hops bug10HrmStack rfl
    (mainValidPhys_default_le bug10ProtocolOps cliStoresSpqrOps bug10HrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le _)
    (mainValidSlots_default_le bug10ProtocolOps cliStoresSpqrOps bug10HrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le _)
    cli_stack_main_le hpre_exec (by
      intro inp oBug s0 γ lseFlag featWord m mainCtx
      let Q0 : CryptoVerification.SignalSession.Outcome → Prop := (· = oBug)
      let onExit := Synthetic.RunnerKit.mutantOnExit Q0
      let abortTidEnv := Synthetic.RunnerKit.mutantAbortTid bug10Pl Q0
        CryptoVerification.BugInjection.mutantCliBinPtTlsInitBytes
      have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug10_nonProtocol_loaded_ok
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug10Pl.symAddr "__aarch64_have_lse_atomics")
          .discarded lseFlag := by
        rw [bug10FullPlacement.extra.sym_lse]
        dsimp only [mainCtx, mutantMainCtx, CliMainStartupCtx]; sep_cancel
      have hms : m.mallocStackNeed = 4880 := rfl
      have hrs : m.reallocStackNeed = 4960 := rfl
      have hfs : m.freeStackNeed = 1680 := rfl
      have hcrypto_ext := cliProtocolExtCrypto_of_nonProtocol bug10FullPlacement _ Q0 s0.sp γ hnp hm_ctx
      have hcfull := nonProtocol_to_cryptoFull hnp
      have hsupp_ext : ProtocolExtSupplement onExit bug10Pl mainCtx CryptoGames.MLKEM.kyber1024Decaps :=
        { subtle_black_box_dalek_ok :=
            AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
              (cf.curve25519.subtle_black_box_u8_ok
                (Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 bug10Pl)))
          subtle_black_box_hpke_ok :=
            AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
              (hwire.subtle_black_box_u8_ok (nonProtocol_to_wire hnp))
          kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
            AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
              (cf.mlkem.kyber1024_decaps_term_ok
                (Entails.trans hcfull (cryptoFullLoadedCtx_mlkem bug10Pl))
                65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }
      have hcanon : ∀ pkPtr dq pk,
          AbiCallOk onExit (bug10Pl.atomAddr publicKeyIsCanonicalAtom.id) mainCtx
            (publicKeyIsCanonicalSpec pkPtr dq pk) :=
        fun pkPtr dq pk => bug10_pqxdhCanon_pl.sym_22 ▸
          public_key_is_canonical_sym_ok (Rep := Ed51Rep) pkPtr dq pk
            bug10FullPlacement.protocolFull.core bug10_pqxdhCanon_pl
            (mainCtx_to_loaded bug10_pqxdhCanon_ok) hcrypto_ext.mont_to_ed_ok
            (fun ptPtr dqPt pt Pt => hcrypto_ext.ed_torsion_free_ok ptPtr dqPt pt Pt
              bug10_edwardsTf_pl (mainCtx_to_loaded bug10_edwardsTorsionFree_ok))
      have hspqr_proto : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtSpqr
          onExit bug10Pl mainCtx m cliSpqrInitB2A :=
        ⟨cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
            bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core,
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug10FullPlacement hrt _ Q0
            s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide)⟩
      have hproto := cliExtProtocol_of_ratchetCore (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := True)
        (spqrRecvTerm := fun s ms =>
          ms = synPqMsg0 ∧ ∃ pqr0, s = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := bug10AcceptPre) (bobEval := bug10ProtocolOps.bobEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys) (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok
            bug10_protocolCodecsCore_ok sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_protocolCodecsCore_ok)
        (fun _ => bug10_protocolSession_ok)
        (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_setSessionState_ok)
        (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_codecs_ok)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_derive_ok)
        (fun sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk
            selfS rKp pa sa => by
          by_cases hpre : bug10AcceptPre oIk oSk oSpk tIk tEk ctBs oOpk
          · have hbob_eq := pqxdhBobEval_nil_eq_bug10 realCrypto.F
              CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A
            have h1 := initialize_bob_session_sym_of_ctx_ok realCrypto.F (fun _ _ => [])
              cliSpqrInitB2A m sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
              kPub kSec ctBs oOpk selfS rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots
              cliProtocolOps.callStack pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
              (4944 + pqxdhAcceptSubStack m) bug10FullPlacement.protocolFull.core hrt
              (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.core)
              (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.session)
              (mainCtx_to_loaded bug10_initBobSession_ok)
              (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.allocDrop)
              (nonProtocol_to_runtime hnp) hm_ctx hspqr_proto
              (fun sretAccPtr =>
                abiCallOk_conseq
                  (bug10_pqxdh_accept_sym_ok realCrypto.F CryptoGames.MLKEM.kyber1024Decaps m
                    sretAccPtr pPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS
                    pa sa pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
                    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                    bug10FullPlacement.protocolFull.core bug10_pqxdhCanon_pl (by decide)
                    (mainCtx_to_loaded bug10_mutantAccept_loaded_ok)
                    (mainCtx_to_loaded bug10_ro362_loaded_ok)
                    (by decide) (by decide) (by decide) (fun _ => rfl)
                    hcrypto_ext hsupp_ext
                    (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.core)
                    (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.crypto)
                    (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
                    (nonProtocol_to_runtime hnp) hm_ctx
                    (cli_memset_uninit_of_nonProtocol bug10FullPlacement hnp) hcanon)
                  (Nat.le_refl _)
                  (fun _ => sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
                    pure_intro ⟨h1, h2, h3, h4, hpre, h5, h6, h7⟩))
                  (fun _ _ => by
                    dsimp only [BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs.pqxdhAcceptSpecWith,
                      LibsignalBinary.Proofs.Protocol.Pqxdh2.pqxdhAcceptSpec]
                    rw [pqxdhAcceptEval_nil_eq_bug10 realCrypto.F CryptoGames.MLKEM.kyber1024Decaps]
                    exact Entails.rfl))
              (by dsimp only [cliProtocolOps, pqxdhAcceptPhysNeed, initBobPostAcceptPhysNeed]; decide)
              (by dsimp only [cliProtocolOps, pqxdhAcceptSlotsNeed, initBobPostAcceptSlotsNeed]; decide)
              (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
                    sessionStateWithSenderChainStackNeed]; rw [hms, hrs, hfs]; decide)
              bug10AcceptPre
            dsimp only [bug10ProtocolOps]
            rw [← hbob_eq]
            exact h1
          · exact LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
              (sepConj_elim_left _ _).trans
                (pure_elim fun ⟨_, _, _, _, _, _, hp, _, _⟩ => pure_intro (hpre hp)))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_rootKeyCreateChain_ok)
        (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_mkgGen_ok)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_findRecvChain_ok)
        (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) hplStart hrt hwire
          bug10TlsLayout rfl bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok
          bug10_findRecvChain_ok bug10_consumeMk_ok bug10_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug10FullPlacement hrt _ _ s0.sp γ hnp
            mainCtx_to_maxLogOff hm_ctx pP aP sP dqP dqK params ePre pa sa)
        (fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
          cli_spqr_recv_zeroChunk_pool_of_nonProtocol bug10FullPlacement hrt hplFmt _ _ s0.sp γ
            lseFlag hnp (mainCtx_to_loaded hfmt_load) hlse mainCtx_to_maxLogOff hm_ctx
            stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)
        (fun h => False.elim h)
      obtain ⟨hspqrSend, hspqrPanic⟩ := cli_spqrSend_clean_of_ctx bug10FullPlacement
        bug10TlsLayout hrt hwire _ _ s0.sp γ lseFlag featWord bug10_nonProtocol_loaded_ok
        bug10_protocolCoreSubCtxs_ok bug10_ckMsgKeys_ok bug10_mkgGen_ok bug10_ckNext_ok
        bug10_codecs_ok
      obtain ⟨hs, hleaf⟩ := mkCliStoresAndLeaf_std bug10FullPlacement hrt hwire _ _ s0.sp γ
        lseFlag featWord bug10ProtocolOps (hnp_load := bug10_nonProtocol_loaded_ok)
        (hprot := bug10_protocolCoreSubCtxs_ok) (hdirPut := bug10_cliStoresDirPut_ok)
        (hser := bug10_sessionSerialize_ok) (hproto := hproto)
        (hspqrSend := hspqrSend) (hspqrPanic := hspqrPanic)
        (hspqrNoPanic := fun _ _ hterm hpan => spqr_recv_zeroChunk_not_panic hterm hpan)
      obtain ⟨_, hstk_dec, hstk_rt⟩ := hrmStack_bounds m bug10ProtocolOps cliStoresSpqrOps
      have hhrm_ctx : mainCtx ⊢ _ := mainCtx_to_loaded bug10_cliHrm_loaded_ok
      have htry_ctx : mainCtx ⊢ _ := mainCtx_to_loaded bug10_cliTryDecrypt_loaded_ok
      have hpool_hs := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
          bug10FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
          hhrm_ctx (nonProtocol_to_wire hnp) (nonProtocol_to_runtime hnp) hm_ctx)
        (cliShaHwStorageInv bug10Pl) hplStart.cliAll.hrm hwire
        (nonProtocol_to_wire hnp) (nonProtocol_to_runtime hnp)
      have hpool_rt := LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
          bug10FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
          hhrm_ctx (nonProtocol_to_runtime hnp) hm_ctx)
        (cliShaHwStorageInv bug10Pl)
      have hdec_pk := fun sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
          ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa =>
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey.handshake_decrypt_prekey_ok m hpool_hs
          realCrypto.F realPqxdhPrims.K bug10ProtocolOps cliStoresSpqrOps bug10Hops
          (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
          sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
          ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa
          hplStart.cliAll.hrm bug10FullPlacement.ndef_memcpy hhrm_ctx htry_ctx hm_ctx
          hproto hs rfl rfl (Nat.le_max_left _ _) (Nat.le_max_left _ _) hstk_dec
          ⟨emp, by rw [sepConj_emp]; exact cliAbortRunEnv_with_fsEntries abortTidEnv ent⟩
      have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
        realCrypto.F realPqxdhPrims.K bug10ProtocolOps cliStoresSpqrOps bug10Hops
        (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
        hplStart.cliAll.hrm bug10FullPlacement.ndef_memcpy hhrm_ctx htry_ctx hm_ctx
        hproto hs (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
        (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
      exact ⟨hproto, hleaf,
        ⟨vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
         hdec_pk, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩⟩)
  exact binaryRefinementRefuted_of_recv_prekey_ne hparse synX synStB0 synStB0_in_domain
    synCleanMsg synRc synCleanMsg_bytes_le_cap synCleanMsg_inner_lt
    (fun _ _ h => by cases h) hrun.2 hne_out

end BugInjection.Proofs.Computational.Synthetic.Bug10
