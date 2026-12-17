/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.Synthetic.RunnerKit
import BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec

/-!
# Shared Whole-Process Whisper-`recv` Disproof Runner (`SynRatchet.MainRecvRunner`)

Image-free driver shared by `Synthetic/Bug03`, `Synthetic/Bug11`, and `Synthetic/Bug12`,
backed by `Synthetic.RunnerKit` and `SynOpk.SpqrRecvGtVDec`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN initFsState)
open AtomSep (AbiCallOk Dfrac GName SepPersistent SepProp emp memPool)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (IdentityKey SignalMessage)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs partyAddress
  pqRecvWhisperModel pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims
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
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_handshakeKeysDerive
  protocolRatchetPqxdhCtx_to_initBobSession protocolRatchetPqxdhCtx_to_mkgGen
  protocolRatchetPqxdhCtx_to_pqxdhAccept protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (ratchetDecryptSignalSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr protocolAddressFmtSpec protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval ratchetDecryptSignalSpec)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunInitPhys cliRunInitSlots cliRunMsgSlots cliRunPhys cliRunRecvPhys
  cliRunSendPhys cliRunSlots
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (mainValidPhys mainValidSlots)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre defaultHrmModelOps mainValidPhys_default_le mainValidSlots_default_le
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliOtrMaxPhys cliOtrMaxSlots cliStoresSpqrOps
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded cliStartupPlacement_of_full)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cliExtProtocol_of_ratchetCore cli_handshake_keys_derive_of_ctx
  cli_initialize_bob_session_of_ctxs cli_initialize_bob_session_stuck_of_ctxs
  cli_mkg_generate_keys_of_ctx cli_pksm_try_from_of_ctx cli_ratchet_consume_mk_of_ctxs
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx cli_set_session_state_of_ctx
  cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticWritable)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (
  cli_mutant_recv_runsTo cli_spqrSend_clean_of_ratchet mkCliStoresAndLeaf_std
  vacuous_cliHrm_decPrekey_ok vacuous_cliHrm_enc_ok vacuous_cliHrm_init_ok
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  binaryRefinementRefuted_of_recv_whisper_ne mkSynHops synHrmStack synProtocolOps
  synRc synRecvInp synRecvInp_argv synRecv_stdin_within_cap synSm
  synSpqrRecvGreater synSpqrRecvGreater_not_panic synStA1 synStA1_in_domain
)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec (
  cli_spqr_recv_gt_of_nonProtocol
)

private theorem cli_spqr_recv_greater_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : LibsignalBinary.Proofs.Runtime.Spec.RuntimeSatisfiesModule pl)
    (hplRtFmt : LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtPlacement pl)
    (i : CryptoVerification.SignalSession.Inputs)
    (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ LibsignalBinary.Proofs.Spqr.InitApiDefs.SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps.trPqrValid
        synSpqrRecvGreater m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl)
        (LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl)
        pa sa LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps.spqrRecvPhys
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps.spqrRecvSlots
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps.callStack) := by
  intro onExit m rb cap hsp hcap
  refine AtomSep.Reaches.mono_pre ?_
    (cli_spqr_recv_gt_of_nonProtocol hfull hrt hplRtFmt i Q sp0 γ lseFlag hstat hctxRtFmt hlse hlog hm
      stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa rb cap hsp hcap)
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec]
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.pure_sepConj_elim_left fun h => ?_)))
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hgt, h17, h18⟩ := h
  refine AtomSep.pure_sepConj_intro_left
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_, h17, h18⟩
    AtomSep.Entails.rfl
  rcases hgt with ⟨pqr0, rfl, rfl⟩
  exact ⟨⟨.a2b, pqr0, rfl⟩, rfl⟩

private theorem mainValidPhys_synHops_le
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData) (stdinLen : Nat) :
    mainValidPhys (cliRunPhys synProtocolOps (mkSynHops evalTry persistMut)) stdinLen ≤ 2 ^ 30 := by
  have hdef := mainValidPhys_default_le synProtocolOps cliStoresSpqrOps synHrmStack
    cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinLen
  have hrun_le : ∀ n, cliRunPhys synProtocolOps (mkSynHops evalTry persistMut) n ≤
      cliRunPhys synProtocolOps (defaultHrmModelOps synProtocolOps cliStoresSpqrOps synHrmStack) n := by
    intro n
    dsimp only [cliRunPhys, cliRunInitPhys, cliRunSendPhys, cliRunRecvPhys,
      mkSynHops, defaultHrmModelOps, LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) (Nat.le_max_left _ _),
         Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)⟩)
        (Nat.le_max_right _ _)⟩
  refine Nat.le_trans ?_ hdef
  dsimp only [mainValidPhys]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.max_le.mpr ⟨Nat.le_trans (hrun_le 0) (Nat.le_max_left _ _),
      Nat.le_trans (hrun_le (Nat.min LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP stdinLen))
        (Nat.le_max_right _ _)⟩) _) _

private theorem mainValidSlots_synHops_le
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData) (stdinLen : Nat) :
    mainValidSlots (cliRunSlots synProtocolOps (mkSynHops evalTry persistMut)) stdinLen ≤ 130800 := by
  have hdef := mainValidSlots_default_le synProtocolOps cliStoresSpqrOps synHrmStack
    cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinLen
  have hrun_le : ∀ n, cliRunSlots synProtocolOps (mkSynHops evalTry persistMut) n ≤
      cliRunSlots synProtocolOps (defaultHrmModelOps synProtocolOps cliStoresSpqrOps synHrmStack) n := by
    intro n
    dsimp only [cliRunSlots, cliRunInitSlots, cliRunMsgSlots,
      mkSynHops, defaultHrmModelOps, LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.add_le_add_left (Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
         Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩) _)
        (Nat.le_max_right _ _)⟩
  refine Nat.le_trans ?_ hdef
  dsimp only [mainValidSlots]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.max_le.mpr ⟨Nat.le_trans (hrun_le 0) (Nat.le_max_left _ _),
      Nat.le_trans (hrun_le (Nat.min LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP stdinLen))
        (Nat.le_max_right _ _)⟩) _) _

/-- Variant of `synProtocolOps` parameterizing `allowSetSessionState` and `allowConsumeMk`. -/
@[expose] noncomputable def synProtocolOpsSet (allowSet : Prop)
    (allowConsumeMk : Prop := True) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps :=
  { synProtocolOps with
    allowSetSessionState := allowSet
    allowConsumeMk := allowConsumeMk }

/-- Shared whole-process whisper-`recv` disproof driver parameterized by `allowSet` and
`allowConsumeMk`. -/
theorem syn_recv_binaryRefinementRefuted_set
    (allowSet allowConsumeMk : Prop)
    {bytes : List (BitVec 8)} {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (hparse : ElfImage.parse bytes = .ok elf)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = 0x200040#64) (hphent : elf.phent = 56) (hphnum : elf.phnum = 9)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout 0x200040#64 9 tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State},
      ElfImage.loadState elf inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl 0x200040#64 tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hrat_full : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hset_ctx : allowSet → LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hser_ctx : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hpanicLoc : allowConsumeMk →
      LoadedCtx ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hwr : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hsep :
      let fs0 := initFsState (cliProcessInputs synRecvInp)
      let cmd := Cmd.recv (partyAddress .B)
      let hops := mkSynHops evalTry persistMut
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
      cliExecEval (cliRunEval hops) cmd fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
        pqxdhExpectedOutcome realPEParams synRecvInp
          (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc))
    (hdec_ok : ∀ (s0 : State) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
      let hops := mkSynHops evalTry persistMut
      let fs0 := initFsState (cliProcessInputs synRecvInp)
      let oBug := cliExecEval (cliRunEval hops) (Cmd.recv (partyAddress .B)) fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let hplStart := cliStartupPlacement_of_full hfull
      let m := cliMkMallocngGib2 hplStart s0.sp synRecvInp Q0 0x200040#64 9 γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp synRecvInp
        0x200040#64 entryAddr tp 9 lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        (synProtocolOpsSet allowSet allowConsumeMk) (CliAbortPre abortTidEnv) →
      CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        (synProtocolOpsSet allowSet allowConsumeMk) cliStoresSpqrOps (CliAbortPre abortTidEnv) →
      (∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
        AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
          (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
            nameBytes dev32 pa sa synProtocolOps.callPhys synProtocolOps.callSlots
            synProtocolOps.callStack)) →
      ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
        entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) mainCtx
        (ratchetDecryptSignalSpec m hops (CliAbortRunEnv abortTidEnv)
          sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
          dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSess tape pa sa)) :
    BugInjection.Computational.BinaryRefinementRefuted bytes := by
  obtain ⟨hpre_exec, hne_out⟩ := hsep
  have hother : synStA1.party.other = .B := by
    have h := synRecvInp_argv
    unfold synRecvInp CryptoVerification.SignalSession.pqRecvInputs at h
    cases hp : synStA1.party with
    | A => rfl
    | B =>
      simp only [hp, CryptoGames.Party.other, partyAddress, Cmd.argv] at h
      cases h
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  have hfmt_load := nonProtocol_to_cliRuntimeFmt hnp_load
  let hops := mkSynHops evalTry persistMut
  let pops := synProtocolOpsSet allowSet allowConsumeMk
  have hrun := cli_mutant_recv_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, hfull, htls, hcarve, hnp_load, hwr⟩
    synStA1 synStA1_in_domain (wireWhisper :: synSm.serialized) synRecv_stdin_within_cap synRc
    pops hops synHrmStack rfl
    (mainValidPhys_synHops_le evalTry persistMut _)
    (mainValidSlots_synHops_le evalTry persistMut _)
    cli_stack_main_le (by rw [hother]; exact hpre_exec) fun s0 γ lseFlag featWord => by
      rw [hother]
      intro m mainCtx
      have hnp : mainCtx ⊢ CliNonProtocolLoaded pl 0x200040#64 tdataVaddr phdrBytes tdataBytes :=
        mainCtx_to_loaded hnp_load
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hproto := cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
        (allowExcuse := False) (allowVerifyMac := True) (spqrRecvTerm := synSpqrRecvGreater)
        (allowSetSessionState := allowSet) (allowAllocFormat := True)
        (allowConsumeMk := allowConsumeMk)
        (dhRatchetEvict := true) (tryDecryptPred := synProtocolOps.tryDecryptPred)
        (bobPre := synProtocolOps.bobPre) (bobEval := synProtocolOps.bobEval)
        (createChainEval := synProtocolOps.createChainEval)
        (consumeMk := ⟨synProtocolOps.consumeMkEval, synProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := synProtocolOps.consumeMkDom)
        (verifyMacEval := synProtocolOps.verifyMacEval)
        (deriveKeys := synProtocolOps.deriveKeys) (commitSpqrState := true)
        (signalMsgTryFromDom := synProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := synProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := synProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl hnp_load hprot (fun _ => hfmt_load)
        (fun h => False.elim h)
        (fun sretP sliceP dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            hnp_load hprot hcodecsCore sretP sliceP dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          hnp_load hprot hcodecsCore)
        (fun _ => hsessFull)
        (fun h => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot (hset_ctx h))
        (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hcodecs)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
        (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := synProtocolOps.bobPre)
          hplStart hrt hwire hplCanon hplTf hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
          (hrat_full.trans protocolRatchetPqxdhCtx_to_initBobSession) hcanonCtx htfCtx
          (fun pP aP sP dqP dqK u aK pa sa =>
            cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt _ _ s0.sp γ hnp
              mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
        (fun _ => cli_initialize_bob_session_stuck_of_ctxs (ExtraCtx := emp)
          hplStart hwire hplCanon hplTf hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
          (hrat_full.trans protocolRatchetPqxdhCtx_to_initBobSession) hcanonCtx htfCtx)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
        (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_mkgGen))
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire hnp_load hprot hfind_ctx)
        (fun hcmk => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) (consumeMkDom := synProtocolOps.consumeMkDom)
          hplStart hrt hwire htls rfl hnp_load hprot hfind_ctx
          (hrat_full.trans protocolRatchetPqxdhCtx_to_consumeMk) (hpanicLoc hcmk))
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol hfull hrt _ _ s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stP msgP srP dqSt dqMsg stBs msgBs pa sa =>
          cli_spqr_recv_greater_of_nonProtocol hfull hrt hplFmt _ _ s0.sp γ lseFlag hnp
            (nonProtocol_to_cliRuntimeFmt hnp)
            (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse hfull)
            mainCtx_to_maxLogOff hm_ctx stP msgP srP dqSt dqMsg stBs msgBs pa sa)
        (fun h => False.elim h)
      obtain ⟨hspqrSend, hspqrPanic⟩ := cli_spqrSend_clean_of_ratchet hfull htls hrt hwire
        _ _ s0.sp γ lseFlag featWord hnp_load hprot hrat_full hcodecs
      obtain ⟨hs, hleaf⟩ := mkCliStoresAndLeaf_std hfull hrt hwire _ _ s0.sp γ lseFlag featWord
        pops (hnp_load := hnp_load) (hprot := hprot) (hdirPut := hdirPut) (hser := hser_ctx)
        (hproto := hproto) (hspqrSend := hspqrSend) (hspqrPanic := hspqrPanic)
        (hspqrNoPanic := fun _ _ hterm hpan => absurd hpan (by rw [synSpqrRecvGreater_not_panic hterm]; decide))
      refine ⟨hproto, hleaf,
        ⟨vacuous_cliHrm_init_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
         vacuous_cliHrm_decPrekey_ok (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h),
         vacuous_cliHrm_enc_ok (fun _ _ _ _ _ _ _ _ _ _ h => h),
         hdec_ok s0 γ lseFlag featWord hproto hs hs.protocol_addr_fmt_ok⟩⟩
  rw [hother] at hrun
  exact binaryRefinementRefuted_of_recv_whisper_ne hparse synStA1 synStA1_in_domain
    synSm.serialized synRecv_stdin_within_cap synRc hrun.2 hne_out

/-- Shared whole-process whisper-`recv` disproof driver with `allowSetSessionState := True`
(used by `Synthetic/Bug03`). -/
theorem syn_recv_binaryRefinementRefuted
    {bytes : List (BitVec 8)} {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (hparse : ElfImage.parse bytes = .ok elf)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = 0x200040#64) (hphent : elf.phent = 56) (hphnum : elf.phnum = 9)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout 0x200040#64 9 tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State},
      ElfImage.loadState elf inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl 0x200040#64 tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hrat_full : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hser_ctx : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hpanicLoc :
      LoadedCtx ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hwr : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hsep :
      let fs0 := initFsState (cliProcessInputs synRecvInp)
      let cmd := Cmd.recv (partyAddress .B)
      let hops := mkSynHops evalTry persistMut
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
      cliExecEval (cliRunEval hops) cmd fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
        pqxdhExpectedOutcome realPEParams synRecvInp
          (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc))
    (hdec_ok : ∀ (s0 : State) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
      let hops := mkSynHops evalTry persistMut
      let fs0 := initFsState (cliProcessInputs synRecvInp)
      let oBug := cliExecEval (cliRunEval hops) (Cmd.recv (partyAddress .B)) fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let hplStart := cliStartupPlacement_of_full hfull
      let m := cliMkMallocngGib2 hplStart s0.sp synRecvInp Q0 0x200040#64 9 γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp synRecvInp
        0x200040#64 entryAddr tp 9 lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K synProtocolOps
        (CliAbortPre abortTidEnv) →
      CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K synProtocolOps
        cliStoresSpqrOps (CliAbortPre abortTidEnv) →
      (∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
        AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
          (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
            nameBytes dev32 pa sa synProtocolOps.callPhys synProtocolOps.callSlots
            synProtocolOps.callStack)) →
      ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
        entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) mainCtx
        (ratchetDecryptSignalSpec m hops (CliAbortRunEnv abortTidEnv)
          sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
          dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSess tape pa sa)) :
    BugInjection.Computational.BinaryRefinementRefuted bytes :=
  syn_recv_binaryRefinementRefuted_set True True evalTry persistMut hparse hwf hentry hphdr hphent
    hphnum hbrk hfull htls hcarve hnp_load hdirPut hplCanon hplTf hprot hcodecsCore hsessFull hcanonCtx
    htfCtx hrat_full (fun _ => hset_ctx) hser_ctx hfind_ctx
    (fun _ => hpanicLoc) hcodecs hwr hsep hdec_ok

end BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner
