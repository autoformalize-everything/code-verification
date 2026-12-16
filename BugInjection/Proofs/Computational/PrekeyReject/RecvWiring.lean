/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Ops
public import BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec
public import BugInjection.Proofs.Computational.PrekeyReject.RecvRefute
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
import BugInjection.Proofs.Computational.Synthetic.RunnerKit

/-!
# Whole-Process Clause-6 `recv` Disproof Drivers (`PrekeyReject.RecvWiring`)

Image-free Clause-6 (`PksmRejectedAt st body`) whole-process refutation drivers backed by
`Synthetic.RunnerKit`:
- `prekeyReject_recv_disproof`: clean `Protocol`, caller-supplied mutated `decrypt_prekey`
  (`Natural/Bug08`, `Synthetic/Bug14`).
- `prekeyReject_bob_recv_disproof`: clean `CliHrmLoadedCtx` / `handshake_decrypt_prekey_of_dom_ok`,
  caller-supplied mutated `initialize_bob_session` (`Natural/Bug05`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.RecvWiring

open Arm64
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome STACK_BASE_MIN initFsState)
open AtomSep (SepProp SepPersistent Dfrac GName Entails AbiCallOk emp memPool sepConj_emp)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (IdentityKey KeyPair PrivateKey PublicKey SignalProtocolError)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess PksmRejectedAt PqParty PqxdhPartyInSpecDomain
  cliProcessInputs filesOf partyAddress pqRecvInputs realCrypto realPEParams realPqxdhPrims
  stdinCapBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolPqxdhCanonPlacement
  ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolConsumeMkCtx
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (initializeBobSessionSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  DirChanges HrmEval handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliTryDecryptCodeCtx handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cliRunPhys cliRunSlots)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainStartupCtx cliAbortRunEnv_with_fsEntries
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2 cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliCallocStack cliHookStack cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps cliSpqrSendBudgets
  cliStoresSpqrOps cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le
  cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cliProtocolOpsWith cliExtProtocol_of_nonProtocol cliExtProtocol_of_ratchetCore
  cli_handshake_keys_derive_of_ctx cli_mkg_generate_keys_of_ctx cli_pksm_try_from_of_ctx
  cli_ratchet_consume_mk_of_ctxs cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyDom handshakeDecPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  handshakeSmallPool_of_mkMallocngIface handshakeSmallPool_withFrame
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey (handshake_decrypt_prekey_of_dom_ok)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  cli_mutant_recv_runsTo cli_spqrSend_clean_of_ctx cli_spqrSend_clean_of_ratchet
  mkCliStoresAndLeaf_std mutantAbortTid mutantM mutantMainCtx mutantOnExit
  vacuous_bob_init_ok vacuous_cliHrm_decSignal_ok vacuous_cliHrm_enc_ok vacuous_cliHrm_init_ok
)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (spqrRecv_gt_init)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  spqrRecvGtDom synOpkProtocolOps synOpkHrmStack mkSynOpkHops
)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec (cli_spqr_recv_gt_of_nonProtocol)
open BugInjection.Proofs.Computational.PrekeyReject.RecvRefute (
  binaryRefinementRefuted_of_recv_pksm_rejected_ne
)

/-- Core Clause-6 whole-process refutation driver parameterized by `pops`, `hproto_fn`,
`hspqr_fn`, and `hdec_pk`. -/
private theorem prekeyReject_recv_core
    (elfBytes : List (BitVec 8)) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableCtx : SepProp) [SepPersistent LoadedCtx]
    (pops : CliProtocolModelOps)
    (hcall_stack : pops.callStack = synOpkProtocolOps.callStack)
    (hcall_phys : pops.callPhys = synOpkProtocolOps.callPhys)
    (hcall_slots : pops.callSlots = synOpkProtocolOps.callSlots)
    (htf_phys : pops.tryFromPhys = synOpkProtocolOps.tryFromPhys)
    (htf_slots : pops.tryFromSlots = synOpkProtocolOps.tryFromSlots)
    (hspqr_term : pops.spqrRecvTerminates = spqrRecvGtDom)
    (st : PqParty) (body : List (BitVec 8)) (rc : BitVec 256)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges))
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = Except.ok img ∧ img.WellFormed = true ∧
      img.entry = entryAddr ∧ img.phdrVaddr = phdrAddr ∧ img.phent = 56 ∧
      img.phnum = phnum ∧ img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = Except.ok img → ElfImage.loadState img inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableCtx))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hwrite : WritableCtx ⊢ LibsignalCliStaticWritable pl)
    (hst_dom : PqxdhPartyInSpecDomain realPEParams st)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hrej : PksmRejectedAt st body)
    (hpre_and_ne :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wirePrekey :: body) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) ≠
        .exited 1 [] (filesOf inp.files))
    (hproto_fn :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) (.recv (partyAddress st.party.other))
        (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        CliExtProtocol (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)))
    (hspqr_fn :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) (.recv (partyAddress st.party.other))
        (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
        LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.CliSpqrSendExtDeps
          (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets ∧
        LibsignalBinary.Proofs.Cli.SpqrSend1a.CliSpqrSendPanicExtDeps
          (mutantOnExit Q0) pl mainCtx m realCrypto.F cliSpqrSendBudgets cliCallocStack cliHookStack
          (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)))
    (hdec_pk :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) (.recv (partyAddress st.party.other))
        (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := mutantM hfull sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := mutantMainCtx hfull LoadedCtx sp0 inp Q0 phdrAddr phnum γ lseFlag featWord
        CliExtProtocol (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)) →
        CliExtStoresSpqr (mutantOnExit Q0) pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          cliStoresSpqrOps (CliAbortPre (mutantAbortTid pl Q0 tdataBytes)) →
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        ∀ (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
          (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
          (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
          (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
          (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
          (tape : List (BitVec 8)) (physAvail slotsAvail : Nat),
          AbiCallOk (mutantOnExit Q0) (pl.symAddr handshakeDecryptPrekeySym) mainCtx
            (handshakeDecryptPrekeySpec m hops (CliAbortRunEnv (mutantAbortTid pl Q0 tdataBytes))
              sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
              dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
              chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail))
    (htfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : pops.signalMsgTryFromEval =
      CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hpksm : pops.allowPksmTryFrom := by trivial) :
    BugInjection.Computational.BinaryRefinementRefuted elfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := hparse_ok
  obtain ⟨hpre_exec, hne_out⟩ := hpre_and_ne
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  let hops := mkSynOpkHops decDom decEval
  have hrun_phys_eq : cliRunPhys pops hops = cliRunPhys synOpkProtocolOps hops := by
    funext n; unfold cliRunPhys LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunRecvPhys; rw [htf_phys]
  have hrun_slots_eq : cliRunSlots pops hops = cliRunSlots synOpkProtocolOps hops := by
    funext n; unfold cliRunSlots LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunMsgSlots; rw [htf_slots]
  have hrun := cli_mutant_recv_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, hfull, htls,
      fun hl => hcarve hparse hl, hnp_load, hwrite⟩
    st hst_dom (wirePrekey :: body) hcap rc pops hops synOpkHrmStack rfl
    (by rw [hrun_phys_eq]; exact mainValidPhys_default_le synOpkProtocolOps cliStoresSpqrOps
          synOpkHrmStack cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le _)
    (by rw [hrun_slots_eq]; exact mainValidSlots_default_le synOpkProtocolOps cliStoresSpqrOps
          synOpkHrmStack cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le _)
    (by rw [hcall_stack]; exact cli_stack_main_le)
    hpre_exec (fun s0 γ lseFlag featWord => by
      intro m mainCtx
      have hload_proj : mainCtx ⊢ LoadedCtx := mainCtx_to_loaded Entails.rfl
      have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
        mainCtx_to_loaded hnp_load
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hproto := hproto_fn s0.sp γ lseFlag featWord hload_proj hnp hm_ctx
      obtain ⟨hspqrSend, hspqrPanic⟩ := hspqr_fn s0.sp γ lseFlag featWord
      obtain ⟨hs, hleaf⟩ := mkCliStoresAndLeaf_std hfull hrt hwire _ _ s0.sp γ lseFlag featWord
        pops (hnp_load := hnp_load) (hprot := hprot) (hdirPut := hdirPut) (hser := hser)
        (hproto := hproto) (hspqrSend := hspqrSend) (hspqrPanic := hspqrPanic)
        (hspqrNoPanic := fun _ _ hterm hpan => by
          rw [hspqr_term] at hterm; rcases hterm with ⟨⟨dir, k, rfl⟩, rfl⟩
          obtain ⟨_, hr⟩ := spqrRecv_gt_init realCrypto.F realPqxdhPrims.K dir k
          rw [hr] at hpan; cases hpan)
        (hcall_phys := hcall_phys) (hcall_slots := hcall_slots) (hcall_stack := hcall_stack)
      refine ⟨hproto, hleaf,
        ⟨vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
         hdec_pk s0.sp γ lseFlag featWord hproto hs hload_proj hnp hm_ctx,
         vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
         vacuous_cliHrm_decSignal_ok (fun _ _ _ _ _ _ _ _ _ _ h => h)⟩⟩)
    htfDom htfEval hpksm
  exact binaryRefinementRefuted_of_recv_pksm_rejected_ne hparse st hst_dom
    body rc hcap hrej hrun.2 hne_out

/-- Whole-process Clause-6 refutation driver with clean `Protocol` and caller-supplied mutant
`decrypt_prekey` contract (`Natural/Bug08` and `Synthetic/Bug14`). -/
theorem prekeyReject_recv_disproof
    (elfBytes : List (BitVec 8)) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableCtx : SepProp) [SepPersistent LoadedCtx]
    (st : PqParty) (body : List (BitVec 8)) (rc : BitVec 256)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges))
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = Except.ok img ∧ img.WellFormed = true ∧
      img.entry = entryAddr ∧ img.phdrVaddr = phdrAddr ∧ img.phent = 56 ∧
      img.phnum = phnum ∧ img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = Except.ok img → ElfImage.loadState img inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableCtx))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hcodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hrat : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hset : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hwrite : WritableCtx ⊢ LibsignalCliStaticWritable pl)
    (hst_dom : PqxdhPartyInSpecDomain realPEParams st)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hrej : PksmRejectedAt st body)
    (hpre_and_ne :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wirePrekey :: body) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) ≠
        .exited 1 [] (filesOf inp.files))
    (hdec_pk :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
          tp phnum lseFlag featWord
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps
          (CliAbortPre abortTidEnv) →
        CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps
          cliStoresSpqrOps (CliAbortPre abortTidEnv) →
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        ∀ (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
          (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
          (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
          (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
          (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
          (tape : List (BitVec 8)) (physAvail slotsAvail : Nat),
          AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) mainCtx
            (handshakeDecryptPrekeySpec m hops (CliAbortRunEnv abortTidEnv)
              sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
              dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
              chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)) :
    BugInjection.Computational.BinaryRefinementRefuted elfBytes := by
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt hnp_load
  exact prekeyReject_recv_core elfBytes pl entryAddr phdrAddr tdataVaddr phnum tlsIdx
    phdrBytes tdataBytes LoadedCtx WritableCtx synOpkProtocolOps
    rfl rfl rfl rfl rfl rfl
    st body rc decDom decEval hparse_ok hfull htls hcarve hnp_load hdirPut hprot hser hwrite
    hst_dom hcap hrej hpre_and_ne
    (fun sp0 γ lseFlag featWord _ hnp hm_ctx =>
      cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := True) (spqrRecvTerm := spqrRecvGtDom)
        hplStart hplFmt hrt hwire hplCanon hplTf htls rfl hnp_load hprot hcodecsCore hsessFull
        hcanonCtx htfCtx hrat hset hfind hroLoc hfmt_load
        (fun h => False.elim h) (fun _ => hcodecs)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt _ _ sp0 γ hnp
            mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide) pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol hfull hrt _ _ sp0 γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stP msgP srP dqSt dqMsg stBs msgBs pa sa =>
          cli_spqr_recv_gt_of_nonProtocol hfull hrt hplFmt _ _ sp0 γ lseFlag hnp
            (nonProtocol_to_cliRuntimeFmt hnp)
              (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse hfull)
            mainCtx_to_maxLogOff hm_ctx stP msgP srP dqSt dqMsg stBs msgBs pa sa)
        (fun h => False.elim h))
    (fun sp0 γ lseFlag featWord =>
      cli_spqrSend_clean_of_ratchet hfull htls hrt hwire _ _ sp0 γ lseFlag featWord
        hnp_load hprot hrat hcodecs)
    hdec_pk

/-- Replace `bobPreDecapsOk` and `bobPre` in a `CliExtProtocol` whose `allowSampleNttExcuse = False`. -/
private theorem cliExtProtocol_with_bob
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : CryptoGames.LibsignalSession.ShaCompress} {K : CryptoVerification.LibsignalSpqrV1.MlKem} {abortPre : SepProp}
    {ops : CliProtocolModelOps}
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (h : CliExtProtocol onExit pl ctx m F K ops abortPre)
    (hbob : ∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
      kPub kSec ctBs oOpk selfS rKp pa sa,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Pqxdh1a.initializeBobSessionSym) ctx
        (initializeBobSessionSpec m.Heap m.Block bobPreDecapsOk ops.bobEval
          sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
          pa sa ops.callPhys ops.callSlots ops.callStack bobPre))
    (hnoExc : ops.allowSampleNttExcuse → False) :
    CliExtProtocol onExit pl ctx m F K
      { ops with bobPreDecapsOk := bobPreDecapsOk, bobPre := bobPre } abortPre :=
  { h with
    initialize_bob_session_ok := fun _ => hbob
    initialize_bob_session_stuck := fun he => False.elim (hnoExc he) }

/-- Whole-process Clause-6 refutation driver with clean `CliHrmLoadedCtx` /
`handshake_decrypt_prekey_of_dom_ok` and caller-supplied mutated `initialize_bob_session`
(`Natural/Bug05`). -/
theorem prekeyReject_bob_recv_disproof
    (elfBytes : List (BitVec 8)) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableCtx : SepProp) [SepPersistent LoadedCtx]
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData)
    (st : PqParty) (body : List (BitVec 8)) (rc : BitVec 256)
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = Except.ok img ∧ img.WellFormed = true ∧
      img.entry = entryAddr ∧ img.phdrVaddr = phdrAddr ∧ img.phent = 56 ∧
      img.phnum = phnum ∧ img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = Except.ok img → ElfImage.loadState img inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableCtx))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hcliHrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (htryDecCode : LoadedCtx ⊢ CliTryDecryptCodeCtx pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hset : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hcreate_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hck_mk_ctx : LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hck_next_ctx : LoadedCtx ⊢ ProtocolChainKeyNextCtx pl)
    (hwrite : WritableCtx ⊢ LibsignalCliStaticWritable pl)
    (hst_dom : PqxdhPartyInSpecDomain realPEParams st)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hrej : PksmRejectedAt st body)
    (hpre_and_ne :
      let pops := { cliProtocolOpsWith False True spqrRecvGtDom (bobPre := bobPre) (bobEval := bobEval) with
        bobPreDecapsOk := bobPreDecapsOk }
      let decDom := handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
      let decEval := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wirePrekey :: body) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) ≠
        .exited 1 [] (filesOf inp.files))
    (hbob_ok :
      let pops := { cliProtocolOpsWith False True spqrRecvGtDom (bobPre := bobPre) (bobEval := bobEval) with
        bobPreDecapsOk := bobPreDecapsOk }
      let decDom := handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
      let decEval := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      ∀ (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
          tp phnum lseFlag featWord
        (mainCtx ⊢ LoadedCtx) →
        (mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
        (mainCtx ⊢ m.Ctx) →
        ∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
          kPub kSec ctBs oOpk selfS rKp pa sa,
          AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Pqxdh1a.initializeBobSessionSym) mainCtx
            (initializeBobSessionSpec m.Heap m.Block bobPreDecapsOk bobEval
              sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
              pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack bobPre)) :
    BugInjection.Computational.BinaryRefinementRefuted elfBytes := by
  let pops := { cliProtocolOpsWith False True spqrRecvGtDom (bobPre := bobPre) (bobEval := bobEval) with
    bobPreDecapsOk := bobPreDecapsOk }
  let decDom := handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
  let decEval := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops cliStoresSpqrOps
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt hnp_load
  exact prekeyReject_recv_core elfBytes pl entryAddr phdrAddr tdataVaddr phnum tlsIdx
    phdrBytes tdataBytes LoadedCtx WritableCtx pops
    rfl rfl rfl rfl rfl rfl
    st body rc decDom decEval hparse_ok hfull htls hcarve hnp_load hdirPut hprot hser hwrite
    hst_dom hcap hrej hpre_and_ne
    (fun sp0 γ lseFlag featWord hload_proj hnp hm_ctx =>
      cliExtProtocol_with_bob
        (ops := cliProtocolOpsWith False True spqrRecvGtDom
          (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := bobEval))
        bobPreDecapsOk bobPre
        (cliExtProtocol_of_ratchetCore (ExtraCtx := emp) (allowExcuse := False)
          (allowVerifyMac := True) (spqrRecvTerm := spqrRecvGtDom)
          (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := bobEval)
          (commitSpqrState := true)
          (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
          (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
          (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
          (allowPksmTryFrom := True) (allowSetUnack := True)
          hplStart hplFmt hrt hwire rfl hnp_load hprot (fun _ => hfmt_load)
          (fun h => False.elim h)
          (fun sretPtr slicePtr dq bs pa sa _ =>
            cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
              hcodecsCore sretPtr slicePtr dq bs pa sa)
          (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
            hcodecsCore)
          (fun _ => hsessFull)
          (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot hset)
          (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hcodecs)
          (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot hderive_ctx)
          vacuous_bob_init_ok (fun h => False.elim h)
          (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hcreate_ctx)
          (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot hmkg_ctx)
          (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire hnp_load hprot hfind)
          (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
            (consumeMkDom := cliProtocolOps.consumeMkDom)
            hplStart hrt hwire htls rfl hnp_load hprot hfind hcmk_ctx hroLoc)
          (fun pP aP sP dqP dqK params ePre pa sa =>
            cli_spqr_initial_state_of_nonProtocol hfull hrt _ _ sp0 γ hnp mainCtx_to_maxLogOff hm_ctx
              pP aP sP dqP dqK params ePre pa sa)
          (fun stP msgP srP dqSt dqMsg stBs msgBs pa sa =>
            cli_spqr_recv_gt_of_nonProtocol hfull hrt hplFmt _ _ sp0 γ lseFlag hnp
              (nonProtocol_to_cliRuntimeFmt hnp)
              (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse hfull)
              mainCtx_to_maxLogOff hm_ctx stP msgP srP dqSt dqMsg stBs msgBs pa sa)
          (fun h => False.elim h))
        (hbob_ok sp0 γ lseFlag featWord hload_proj hnp hm_ctx)
        (fun h => False.elim h))
    (fun sp0 γ lseFlag featWord =>
      cli_spqrSend_clean_of_ctx hfull htls hrt hwire _ _ sp0 γ lseFlag featWord
        hnp_load hprot hck_mk_ctx hmkg_ctx hck_next_ctx hcodecs)
    fun sp0 γ _ _ hproto hs hload_proj hnp hm_ctx => by
      have hrt_ctx := nonProtocol_to_runtime hnp
      have hw_ctx := nonProtocol_to_wire hnp
      have hhrm_ctx : _ ⊢ CliHrmLoadedCtx pl := Entails.trans hload_proj hcliHrm
      have hpool := handshakeSmallPool_withFrame
        (handshakeSmallPool_of_mkMallocngIface hfull.mallocng _ _ _ _ _ 0#8 γ
          hplStart.cliAll.hrm hwire hhrm_ctx hw_ctx hrt_ctx hm_ctx)
        (cliShaHwStorageInv pl) hplStart.cliAll.hrm hwire hw_ctx hrt_ctx
      obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds _ pops cliStoresSpqrOps
      exact fun sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail =>
        handshake_decrypt_prekey_of_dom_ok _ hpool realCrypto.F realPqxdhPrims.K pops
          cliStoresSpqrOps (mkSynOpkHops decDom decEval) _
          sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
          hplStart.cliAll.hrm hfull.ndef_memcpy hhrm_ctx
          (Entails.trans hload_proj htryDecCode) hm_ctx hproto hs
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) rfl
          (by dsimp only [mkSynOpkHops, LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
                LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
              exact Nat.le_max_left _ _)
          (by dsimp only [mkSynOpkHops, LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
                LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
              exact Nat.le_max_left _ _)
          hstk_dec
          (⟨emp, Entails.trans (cliAbortRunEnv_with_fsEntries _ _)
            (by rw [sepConj_emp]; exact Entails.rfl)⟩)
          rfl

end BugInjection.Proofs.Computational.PrekeyReject.RecvWiring
