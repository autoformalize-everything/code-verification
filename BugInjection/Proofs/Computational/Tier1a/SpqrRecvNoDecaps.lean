/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.MainExecStartup
import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps

/-!
# Excuse-Free Pooled `spqr::recv` for `.noHeaderReceived` (`Tier1a.SpqrRecvNoDecaps`)

Thin specialization of `Tier1b.SpqrRecvNoDecaps.cli_spqr_recv_noDecaps_pool_of_nonProtocol_msg`
to `SpqrRecvNoHdrDom`, serving all Tier 1a receive-path disproofs without `SampleNttExcuseCtx`.
-/

set_option autoImplicit false

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac GName SepPersistent SepProp ptsToU8)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (
  States decodeState msgPreamble recv spqrAuthApi spqrDeps spqrHkdfWith
  spqrPolyApi stateVersion
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Defs (spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
)

/-- Decidable-friendly non-panicking `.noHeaderReceived` domain for `spqr::recv`
(serving all 9 Tier 1a receive-path disproofs without `SampleNttExcuseCtx`). -/
def SpqrRecvNoHdrDom (stBs msgBs : List (BitVec 8)) : Prop :=
  (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
    stBs msgBs).isPanic = false ∧
  match msgPreamble msgBs,
        decodeState (spqrDeps realCrypto.F realPqxdhPrims.K) stBs with
  | .ok mp, .ok pre =>
    let curVer : BitVec 8 := (stateVersion pre).toU8
    mp.version = curVer ∧ curVer ≠ 0#8 ∧
    (match pre.versionNegotiation with
     | some vn => ¬ (mp.version < vn.minVersion.truncate 8)
     | none => True) ∧
    (match pre.inner with
     | none => True
     | some pb =>
       match States.from_pb spqrPolyApi (spqrAuthApi realCrypto.F) pb with
       | .ok (.noHeaderReceived _) => True
       | .error _ => True
       | _ => False)
  | _, _ => True

/-- Vacuous panic-branch discharge under `SpqrRecvNoHdrDom`. -/
theorem spqr_recv_noHdr_not_panic {stBs msgBs : List (BitVec 8)}
    (hterm : SpqrRecvNoHdrDom stBs msgBs)
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = true) : False := by
  rw [hterm.1] at hpan; cases hpan

/-- Excuse-free pooled `.gib2` `spqr::recv` contract under `SpqrRecvNoHdrDom`,
matching `CliExtProtocol.spqr_recv_ok` with zero `SampleNttExcuseCtx`. -/
theorem cli_spqr_recv_noHdr_pool_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hplRtFmt : CliRuntimeFmtPlacement pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
        SpqrRecvNoHdrDom m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
        stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots
        cliProtocolOps.callStack) :=
  BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps.cli_spqr_recv_noDecaps_pool_of_nonProtocol_msg
    (spqrRecvTerm := SpqrRecvNoHdrDom)
    (fun stBs msgBs hdom mp statePb pb st0 hmp hdec hin hfp s hst => by
      have h2 := hdom.2
      rw [hmp, hdec] at h2
      have h3 := h2.2.2.2
      rw [hin] at h3
      dsimp only at h3
      rw [hfp, hst] at h3
      exact h3)
    hfull hrt hplRtFmt i Q sp0 γ lseFlag hstat hctxRtFmt hlse hlog hm
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

end BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
