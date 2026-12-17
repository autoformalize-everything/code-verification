/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.SynSkipKey.RecvRefute
public import BugInjection.Proofs.Computational.SynSkipKey.WitnessBase
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.LinkBudgets
import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.Synthetic.RunnerKit

/-!
# Shared Whisper-`recv` Whole-Process Disproof Driver (`SynSkipKey.RecvMainHelper`)

Image-free reusable bridge shared by `Synthetic/Bug08` and `Synthetic/Bug15`, backed by
`Synthetic.RunnerKit` and `SpqrGreaterCert`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper

open Arm64
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome STACK_BASE_MIN initFsState)
open AtomSep (AbiCallOk Dfrac Entails GName SepPersistent SepProp emp memPool ptsToU8)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.LibsignalSpqrV1 (
  States recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome OutcomeMatchesProcess PqParty PqxdhPartyInSpecDomain
  cliProcessInputs partyAddress pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  handshakeDecryptPrekeySym handshakeInitiateSym ratchetEncryptSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrRecvSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrRecvSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps DirChanges
  handshakeDecryptPrekeySpec handshakeInitiateSpec ratchetEncryptSpec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  CliMainRunLeafDeps cliRunDom cliRunEval cliRunPhys cliRunSlots
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliAbortRunEnv CliAbortTidEnv CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge8 (cliExecEval cliExecPre)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (MutantCliStartupPlacement)
open BugInjection.Proofs.Computational.Synthetic.RunnerKit (cli_mutant_recv_runsTo)
open BugInjection.Proofs.Computational.SynSkipKey.RecvRefute (
  binaryRefinementRefuted_of_recv_whisper_ne
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (
  spqrDecodeState_state1 spqrMsgGreater spqrPb0 spqrPb1 spqrRecv_state1_greater spqrState1
)

/-- Projects `MutantCliStartupPlacement` from `LibsignalCliFullPlacement`. -/
theorem mutantCliStartupPlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) :
    MutantCliStartupPlacement pl entryAddr :=
  Synthetic.RunnerKit.mutantCliStartupPlacement_of_full hfull

private theorem spqrState1_noEk (pqr0 : BitVec 256) :
    BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps.spqrStateNoEkSentCt1
      realCrypto.F realPqxdhPrims.K (spqrState1 pqr0) := by
  intro statePb pb st0 hd hin hfp s hst
  rw [spqrDecodeState_state1 pqr0] at hd; cases hd
  dsimp only [spqrPb1, spqrPb0] at hin; cases hin
  dsimp only [States.from_pb, Functor.map, Except.map] at hfp
  cases h1 : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb
      (spqrAuthApi realCrypto.F) _ with
  | error e => rw [h1] at hfp; cases hfp
  | ok x => rw [h1] at hfp; cases hfp; cases hst

/-- Turnkey `.gib2` `spqrRecvSpec` contract for the singleton `Ordering::Greater` witness
`(spqrState1 pqr0, spqrMsgGreater)` directly from `Tier1b.SpqrRecvNoDecaps`. -/
theorem cli_spqr_recv_greater_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    (pqr0 : BitVec 256) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
        (fun st msg => st = spqrState1 pqr0 ∧ msg = spqrMsgGreater)
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots
        cliProtocolOps.callStack) :=
  BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps.cli_spqr_recv_noDecaps_pool_of_nonProtocol
    (fun _ _ ⟨hst, _⟩ => hst ▸ spqrState1_noEk pqr0)
    hfull hrt hplRtFmt i Q sp0 γ lseFlag hstat hctxRtFmt hlse hlog hm
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

/-- On the singleton `Ordering::Greater` witness `(spqrState1 pqr0, spqrMsgGreater)`,
`spqr::recv` always returns `.ok`, so `spqr_recv_panic` is vacuously impossible. -/
theorem cli_spqr_recv_greater_panic_impossible {P : Prop} {pops : CliProtocolModelOps}
    (pqr0 : BitVec 256)
    (hterm_eq : pops.spqrRecvTerminates =
      fun st msg => st = spqrState1 pqr0 ∧ msg = spqrMsgGreater)
    {stBs msgBs : List (BitVec 8)}
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = true)
    (hterm : pops.spqrRecvTerminates stBs msgBs) : P := by
  rw [hterm_eq] at hterm; rcases hterm with ⟨rfl, rfl⟩
  rw [spqrRecv_state1_greater pqr0] at hpan; cases hpan

/-- Vacuous `handshake::initiate` discharge when `hops.initDom` is identically `False`. -/
theorem vacuous_cliHrm_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e rn rd ln ld c1 c2 c3 b tp, ¬ hops.initDom e rn rd ln ld c1 c2 c3 b tp)
    (sr rp lp sp ip bp np : BitVec 64) (dr dl db df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 : DirChanges)
    (b : LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeyBundleData)
    (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sr rp lp sp ip bp np
        dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 b tp pa sa) :=
  Synthetic.RunnerKit.vacuous_cliHrm_init_ok hF sr rp lp sp ip bp np dr dl db df dt dsp
    ent rn rd ln ld c1 c2 c3 b tp pa sa

/-- Vacuous `handshake::decrypt_prekey` discharge when `hops.decPrekeyDom` is `False`. -/
theorem vacuous_cliHrm_decPrekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp,
      ¬ hops.decPrekeyDom e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp)
    (sr cp rp lp sp ip op spp kp np : BitVec 64) (dc dr dl dspk df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage)
    (ia : Option (List (BitVec 8))) (rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 c4 c5 c6 c7 : DirChanges)
    (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sr cp rp lp sp ip op spp kp np
        dc dr dl dspk df dt dsp ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa) :=
  Synthetic.RunnerKit.vacuous_cliHrm_decPrekey_ok hF sr cp rp lp sp ip op spp kp np
    dc dr dl dspk df dt dsp ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa

/-- Vacuous `ratchet::encrypt` discharge when `hops.encDom` is identically `False`. -/
theorem vacuous_cliHrm_enc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e pt rn rd ln ld c1 c2 c3 tp, ¬ hops.encDom e pt rn rd ln ld c1 c2 c3 tp)
    (sr pp rp lp sp ip np : BitVec 64) (dp dr dl df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (pt rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 : DirChanges)
    (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np
        dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa) :=
  Synthetic.RunnerKit.vacuous_cliHrm_enc_ok hF sr pp rp lp sp ip np dp dr dl df dt dsp
    ent pt rn rd ln ld c1 c2 c3 tp pa sa

/-- Unconditionally proves `BinaryRefinementRefuted bytes` from a single whisper `recv`
witness (`pqRecvInputs realPEParams st (wireWhisper :: body) rc`) plus per-startup
`CliExtProtocol`, `CliMainRunLeafDeps`, and `CliHrmContracts` proofs. -/
theorem cli_recv_whisper_refute_of_main {bytes : List (BitVec 8)}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hparse : ∃ img : ElfImage,
      ElfImage.parse bytes = Except.ok img ∧ img.WellFormed = true ∧
      img.entry = entryAddr ∧ img.phdrVaddr = phdrAddr ∧ img.phent = 56 ∧
      img.phnum = phnum ∧ img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse bytes = Except.ok img → ElfImage.loadState img inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hnonProto : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (st : PqParty) (hparty : st.party = .A) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (hCap : (wireWhisper :: body).length ≤ stdinCapBytes)
    (rc : BitVec 256)
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_phys : LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
      (cliRunPhys pops hops) (wireWhisper :: body).length ≤ 2 ^ 30)
    (hmain_slots : LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
      (cliRunSlots pops hops) (wireWhisper :: body).length ≤ 130800)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    (hpre_ne :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress .B)
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wireWhisper :: body) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wireWhisper :: body) ≠
        pqxdhExpectedOutcome realPEParams inp (pqRecvWhisperModel realPEParams st body rc))
    (hdeps_mk :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let oBug := cliExecEval (cliRunEval hops) (Cmd.recv (partyAddress .B)) fs0
        (keyToBytes32 rc) (wireWhisper :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      ∀ (s0 : State) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart s0.sp inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp
          phdrAddr entryAddr tp phnum lseFlag featWord
        let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) ∧
        CliMainRunLeafDeps onExit pl mainCtx m ∧
        CliHrmContracts onExit pl mainCtx m hops (CliAbortRunEnv abortTidEnv))
    (htfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : pops.signalMsgTryFromEval =
      CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hpksm : pops.allowPksmTryFrom := by trivial) :
    BugInjection.Computational.BinaryRefinementRefuted bytes := by
  obtain ⟨elf, hparse_ok, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := hparse
  have hother : st.party.other = .B := by rw [hparty]; rfl
  obtain ⟨hpre_exec, hne_out⟩ := hpre_ne
  have hrun := cli_mutant_recv_runsTo
    ⟨hwf, hentry, hphdr, hphent, hphnum, hbrk, hfull, htls,
      fun hl => hcarve hparse_ok hl, hnonProto, hwritable⟩
    st hDom (wireWhisper :: body) hCap rc pops hops hrmStk hhrmStk
    hmain_phys hmain_slots hmain_stack (by rw [hother]; exact hpre_exec)
    (by rw [hother]; exact hdeps_mk) htfDom htfEval hpksm
  rw [hother] at hrun
  exact binaryRefinementRefuted_of_recv_whisper_ne hparse_ok st hDom body hCap rc
    hrun.2 hne_out

end BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper
