/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps

/-!
# Zero-Excuse Pooled `spqr::recv` on `initPbA` (`NatTail.SpqrRecvNoDecaps`)

Thin specialization of `Tier1b.SpqrRecvNoDecaps.cli_spqr_recv_noDecaps_pool_of_nonProtocol`
to `SpqrRecvNoDecapsDom` (initial `.a2b` `initPbA` state, which decodes to `.keysUnsampled`
and never reaches `.ekSentCt1Received` / `mlkem768::decapsulate`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.SpqrRecvNoDecaps

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac GName SepPersistent SepProp ptsToU8)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open CryptoVerification.LibsignalSpqrV1 (
  States pbToPqRatchetState spqrAuthApi spqrDeps spqrPolyApi
)
open CryptoVerification.LibsignalSpqrV1.Proto (spqrDecodeState)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Defs (spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (initPbA)

/-- Valid zero-decaps `spqr::recv` input domain: an initial `.a2b` `initPbA` state paired with
the 4-byte `version = 1, epoch = 1, index = 0, payload = .none` SPQR message. -/
@[expose] def SpqrRecvNoDecapsDom (stBs msgBs : List (BitVec 8)) : Prop :=
  ∃ ak rk mk : List (BitVec 8),
    ak.length = 32 ∧ rk.length = 32 ∧ mk.length = 32 ∧
    stBs.isEmpty = false ∧
    spqrDecodeState stBs = .ok (pbToPqRatchetState (initPbA ak rk mk)) ∧
    msgBs = [1#8, 1#8, 0#8, 0#8]

private theorem spqrRecvNoDecapsDom_noEk {stBs msgBs : List (BitVec 8)}
    (hdom : SpqrRecvNoDecapsDom stBs msgBs) :
    BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps.spqrStateNoEkSentCt1
      realCrypto.F realPqxdhPrims.K stBs := by
  obtain ⟨ak, rk, mk, _, _, _, hne, hdec, _⟩ := hdom
  have hdec' : CryptoVerification.LibsignalSpqrV1.Proto.decodeState stBs =
      .ok (pbToPqRatchetState (initPbA ak rk mk)) := by
    dsimp only [spqrDecodeState] at hdec; rw [hne] at hdec
    simp only [Bool.false_eq_true, ↓reduceIte] at hdec
    dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.decodeState]
    cases hd : CryptoVerification.LibsignalSpqrV1.PqRatchetState.decode stBs with
    | ok st => rw [hd] at hdec; exact congrArg Except.ok (Except.ok.inj hdec)
    | error e => rw [hd] at hdec; cases hdec
  have hds : CryptoVerification.LibsignalSpqrV1.decodeState
      (spqrDeps realCrypto.F realPqxdhPrims.K) stBs = .ok (initPbA ak rk mk) := by
    unfold CryptoVerification.LibsignalSpqrV1.decodeState; rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, spqrDeps, hdec',
      CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb, pbToPqRatchetState, initPbA,
      Option.map]
  intro statePb pb st0 hd hin hfp s hst
  rw [hds] at hd; cases hd
  dsimp only [initPbA] at hin; cases hin
  dsimp only [States.from_pb, Bind.bind, Except.bind, Pure.pure, Except.pure,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb] at hfp
  cases hfp; cases hst

/-- Zero-excuse pooled `.gib2` `spqr::recv` contract on `SpqrRecvNoDecapsDom`
(`CliNonProtocolLoaded`, no `SampleNttExcuseCtx`, no `mlkem768_decapsulate`). -/
theorem cli_spqr_recv_noDecaps_of_nonProtocol
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec realCrypto.F realPqxdhPrims.K
        cliProtocolOps.trPqrValid SpqrRecvNoDecapsDom
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) :=
  BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps.cli_spqr_recv_noDecaps_pool_of_nonProtocol
    (spqrRecvTerm := SpqrRecvNoDecapsDom)
    (fun _ _ hdom => spqrRecvNoDecapsDom_noEk hdom)
    hfull hrt hplRtFmt i Q sp0 γ lseFlag hstat hctxRtFmt hlse hlog hm
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

end BugInjection.Proofs.Computational.NatTail.SpqrRecvNoDecaps
