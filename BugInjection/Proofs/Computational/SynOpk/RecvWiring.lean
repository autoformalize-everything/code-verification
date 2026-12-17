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
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Ops
public import BugInjection.Proofs.Computational.SynOpk.MdpCommon
public import BugInjection.Proofs.Computational.SynOpk.RecvRefute
public import BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Synthetic.CarveExtras
import BugInjection.Proofs.Computational.Synthetic.RunnerKit

/-!
# Shared Whole-Process `recv` Disproof Wiring for `Synthetic/Bug{04,06,07}` (`SynOpk.RecvWiring`)

Image-free whole-process refutation driver (`synOpk_recv_disproof`), `synOpkPool_withFrame`, and
re-exported vtable/abort-env helpers backed by `Common.CarveKit` and `Synthetic.RunnerKit`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.RecvWiring

open Arm64
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome STACK_BASE_MIN initFsState)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails AbiCallOk emp memPool sepConj_mono_left
)
open AtomSep.ObjLink (AtomId LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess PqParty PqSessionMatches PqxdhPartyInSpecDomain
  cliProcessInputs partyAddress pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome
  realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolPqxdhCanonPlacement
  ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame abiCallOk_frame_conseq)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps DirChanges HrmEval handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliOtrMaxPhys cliOtrMaxSlots cliStoresSpqrOps
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs cliExtProtocol_of_nonProtocol)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  cli_mutant_recv_runsTo cli_spqrSend_clean_of_ratchet mkCliStoresAndLeaf_std
  vacuous_cliHrm_decSignal_ok vacuous_cliHrm_enc_ok vacuous_cliHrm_init_ok
)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (spqrRecv_gt_init)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  spqrRecvGtDom synOpkProtocolOps synOpkHrmStack mkSynOpkHops
)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (SynOpkPool)
open BugInjection.Proofs.Computational.SynOpk.RecvRefute (
  dummyUnreachedPrims binaryRefinementRefuted_of_recv_prekey_ne
)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec (cli_spqr_recv_gt_of_nonProtocol)

/-- Frame an arbitrary invariant `R` (e.g. `cliShaHwStorageInv pl`) onto a `SynOpkPool`. -/
theorem synOpkPool_withFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {chainCloneId : AtomId}
    (hp : SynOpkPool onExit pl ctx m chainCloneId) (R : SepProp) :
    SynOpkPool onExit pl ctx (mallocngWithFrame m R) chainCloneId := by
  rcases hp with ⟨PoolHeap, hpFor⟩
  refine ⟨fun pa sa => PoolHeap pa sa ∗ R,
    { mono := fun hp' hs' => sepConj_mono_left R (hpFor.mono hp' hs')
      enter := fun pa sa => sepConj_mono_left R (hpFor.enter pa sa)
      exit := fun pa sa => sepConj_mono_left R (hpFor.exit pa sa)
      alloc_std_ok := fun pa sa =>
        abiCallOk_frame_conseq R (hpFor.alloc_std_ok pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by
            dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by
            dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec, mallocngWithFrame]; sep_perm))
      chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
        abiCallOk_frame_conseq R (hpFor.chain_clone_ok srcBlock sretPtr srcPtr dq ch pa sa)
          (Nat.le_refl _)
          (fun _ => Entails.of_eq (by
            dsimp only [LibsignalBinary.Proofs.Cli.SmallClonePool3.amortizedProtoChainCloneSpec,
              mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by
            dsimp only [LibsignalBinary.Proofs.Cli.SmallClonePool3.amortizedProtoChainCloneSpec,
              mallocngWithFrame]; sep_perm)) }⟩

/-- Extracts `StoresTraitVtablesLoaded pl` directly from `CliAllLoadedCtx pl`. -/
theorem storesTraitVtables_of_cliAll {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx pl) :
    ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded pl :=
  Synthetic.CarveExtras.storesTraitVtables_of_cliAll hctx

/-- Replace `abortEnv1` with `abortEnv2` in `handshakeDecryptPrekeySpec` whenever `decPrekeyDom`
rules out `.panic`. -/
theorem handshakeDecryptPrekeySpec_abortEnv_of_noPanic
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv1 abortEnv2 : SepProp)
    (addr sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcall : AbiCallOk onExit addr ctx
      (handshakeDecryptPrekeySpec m hops abortEnv1
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail))
    (hnp : hops.decPrekeyDom entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape →
      (hops.decPrekeyEval entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false) :
    AbiCallOk onExit addr ctx
      (handshakeDecryptPrekeySpec m hops abortEnv2
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  Synthetic.RunnerKit.handshakeDecryptPrekeySpec_abortEnv_of_noPanic m hops abortEnv1 abortEnv2
    addr sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail hcall hnp

/-- Whole-process single-`recv` computational disproof driver shared by `Synthetic/Bug{04,06,07}`. -/
theorem synOpk_recv_disproof
    (elfBytes : List (BitVec 8)) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableCtx : SepProp) [SepPersistent LoadedCtx]
    (st : PqParty) (preMsg : PreKeyMessageFields) (rc : BitVec 256)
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
    (hroLoc : LoadedCtx ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hwrite : WritableCtx ⊢ LibsignalCliStaticWritable pl)
    (hst_dom : PqxdhPartyInSpecDomain realPEParams st)
    (hcap : (wirePrekey :: preMsg.bytes).length ≤ stdinCapBytes)
    (hinner : preMsg.inner.length + 2048 < 2 ^ 32)
    (hmatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g preMsg)
    (hpre_and_ne :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: preMsg.bytes) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wirePrekey :: preMsg.bytes) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: preMsg.bytes) ≠
        pqxdhExpectedOutcome realPEParams inp
          (pqRecvPrekeyModel dummyUnreachedPrims realPEParams st preMsg rc))
    (hdec_pk :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: preMsg.bytes) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress st.party.other)
      let hops := mkSynOpkHops decDom decEval
      let oBug := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: preMsg.bytes)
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
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := hparse_ok
  obtain ⟨hpre_exec, hne_out⟩ := hpre_and_ne
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt hnp_load
  let hops := mkSynOpkHops decDom decEval
  have hrun := cli_mutant_recv_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, hfull, htls,
      fun hl => hcarve hparse hl, hnp_load, hwrite⟩
    st hst_dom (wirePrekey :: preMsg.bytes) hcap rc synOpkProtocolOps hops synOpkHrmStack rfl
    (mainValidPhys_default_le synOpkProtocolOps cliStoresSpqrOps synOpkHrmStack
      cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le _)
    (mainValidSlots_default_le synOpkProtocolOps cliStoresSpqrOps synOpkHrmStack
      cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le _)
    cli_stack_main_le hpre_exec fun s0 γ lseFlag featWord => by
      intro m mainCtx
      have hload_proj : mainCtx ⊢ LoadedCtx := mainCtx_to_loaded Entails.rfl
      have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
        mainCtx_to_loaded hnp_load
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hproto := cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := True) (spqrRecvTerm := spqrRecvGtDom)
        hplStart hplFmt hrt hwire hplCanon hplTf htls rfl hnp_load hprot hcodecsCore hsessFull
        hcanonCtx htfCtx hrat hset hfind hroLoc hfmt_load
        (fun h => False.elim h) (fun _ => hcodecs)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt _ _ s0.sp γ hnp
            mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide) pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol hfull hrt _ _ s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stP msgP srP dqSt dqMsg stBs msgBs pa sa =>
          cli_spqr_recv_gt_of_nonProtocol hfull hrt hplFmt _ _ s0.sp γ lseFlag hnp
            (nonProtocol_to_cliRuntimeFmt hnp)
            (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse hfull)
            mainCtx_to_maxLogOff hm_ctx stP msgP srP dqSt dqMsg stBs msgBs pa sa)
        (fun h => False.elim h)
      obtain ⟨hspqrSend, hspqrPanic⟩ := cli_spqrSend_clean_of_ratchet hfull htls hrt hwire
        _ _ s0.sp γ lseFlag featWord hnp_load hprot hrat hcodecs
      obtain ⟨hs, hleaf⟩ := mkCliStoresAndLeaf_std hfull hrt hwire _ _ s0.sp γ lseFlag featWord
        synOpkProtocolOps (hnp_load := hnp_load) (hprot := hprot) (hdirPut := hdirPut) (hser := hser)
        (hproto := hproto) (hspqrSend := hspqrSend) (hspqrPanic := hspqrPanic)
        (hspqrNoPanic := fun _ _ hterm hpan => by
          rcases hterm with ⟨⟨dir, k, rfl⟩, rfl⟩
          obtain ⟨_, hr⟩ := spqrRecv_gt_init realCrypto.F realPqxdhPrims.K dir k
          rw [hr] at hpan; cases hpan)
      refine ⟨hproto, hleaf,
        ⟨vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
         hdec_pk s0.sp γ lseFlag featWord hproto hs hload_proj hnp hm_ctx,
         vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
         vacuous_cliHrm_decSignal_ok (fun _ _ _ _ _ _ _ _ _ _ h => h)⟩⟩
  exact binaryRefinementRefuted_of_recv_prekey_ne hparse dummyUnreachedPrims st hst_dom
    preMsg rc hcap hinner hmatch hrun.2 hne_out

end BugInjection.Proofs.Computational.SynOpk.RecvWiring
