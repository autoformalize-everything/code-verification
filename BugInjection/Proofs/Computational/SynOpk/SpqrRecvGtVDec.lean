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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Ops
public import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SpqrV1Sync.InSyncCalib

/-!
# Excuse-Free Pooled `spqr::recv` on `spqrRecvGtDom` (`SynOpk.SpqrRecvGtVDec`)

Thin specialization of `Tier1b.SpqrRecvNoDecaps.cli_spqr_recv_noDecaps_pool_of_nonProtocol`
for fresh `spqrV1Init` states (`spqrRecvGtDom`), which decode to `.keysUnsampled` (`.a2b`) or
`.noHeaderReceived` (`.b2a`) and therefore never enter `.ekSentCt1Received` / `mlkem768::decapsulate`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac GName SepPersistent SepProp ptsToU8)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (SpqrDirection)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Direction States spqrAuthApi spqrDeps spqrPolyApi spqrV1Init
  spqrV1InitialStateFor libsignalSpqrParams libsignalChainParams_false
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open CryptoVerification.SpqrV1Sync.TopSync (decodeState_topBytes topBytes topPb vnOf)
open CryptoVerification.SpqrV1Sync.InSync (decoderNew_eq freshDec)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_init topStateTight_length_le
)
open LibsignalBinary.Proofs.Spqr.Defs (spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open BugInjection.Proofs.Computational.SynOpk.Ops (spqrRecvGtDom)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (
  spqrStateNoEkSentCt1 cli_spqr_recv_noDecaps_pool_of_nonProtocol
)

/-- Any fresh `spqrV1Init realCrypto.F realPqxdhPrims.K dir k` decodes to `.keysUnsampled` (`.a2b`)
or `.noHeaderReceived` (`.b2a`), never `.ekSentCt1Received`. -/
theorem spqrV1Init_noEkSentCt1 (dir : SpqrDirection) (k : BitVec 256) :
    spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K
      (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) := by
  have hlen : (spqrV1Init realCrypto.F realPqxdhPrims.K dir k).length ≤ 286196 :=
    topStateTight_length_le realCrypto.F realPqxdhPrims.K
      (topStateTight_init realCrypto.F realPqxdhPrims.K dir k)
  cases dir with
  | a2b =>
    let st : States spqrPolyApi (spqrAuthApi realCrypto.F) :=
      .keysUnsampled { uc := { epoch := 1#64, auth := Authenticator.new realCrypto.F (keyToBytes32 k) 1#64 } }
    have hbytes : spqrV1Init realCrypto.F realPqxdhPrims.K .a2b k =
        topBytes realCrypto.F realPqxdhPrims.K st
          (some (vnOf (Direction.ofSpqrDirection .a2b) (keyToBytes32 k))) none := rfl
    have hdec := decodeState_topBytes realCrypto.F realPqxdhPrims.K st
      (some (vnOf (Direction.ofSpqrDirection .a2b) (keyToBytes32 k))) none (by rw [← hbytes]; omega)
    rw [← hbytes] at hdec
    intro statePb pb st0 hd hin hfp s hst
    rw [hdec] at hd; cases hd
    dsimp only [topPb, st, States.into_pb] at hin
    cases hin
    dsimp only [States.from_pb, Functor.map, Except.map] at hfp
    cases h1 : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb
        (spqrAuthApi realCrypto.F) _ with
    | error e => rw [h1] at hfp; cases hfp
    | ok x => rw [h1] at hfp; cases hfp; cases hst
  | b2a =>
    have hdecN : ∀ n, n = 96 → spqrPolyApi.decoder_new n = .ok (.ok (freshDec 96)) := by
      rintro n rfl; simp only [spqrPolyApi, decoderNew_eq 96 (by decide), Except.mapError]
    have hb : States.init_b spqrPolyApi (spqrAuthApi realCrypto.F) (keyToBytes32 k) =
        .ok (.noHeaderReceived
          { uc := { epoch := 1#64, auth := Authenticator.new realCrypto.F (keyToBytes32 k) 1#64 },
            receiving_hdr := freshDec 96 }) := by
      simp only [States.init_b,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new]
      rw [hdecN]; all_goals rfl
    let st : States spqrPolyApi (spqrAuthApi realCrypto.F) :=
      .noHeaderReceived
        { uc := { epoch := 1#64, auth := Authenticator.new realCrypto.F (keyToBytes32 k) 1#64 },
          receiving_hdr := freshDec 96 }
    have hbytes : spqrV1Init realCrypto.F realPqxdhPrims.K .b2a k =
        topBytes realCrypto.F realPqxdhPrims.K st
          (some (vnOf (Direction.ofSpqrDirection .b2a) (keyToBytes32 k))) none := by
      simp only [spqrV1Init, spqrV1InitialStateFor,
        CryptoVerification.LibsignalSpqrV1.initialState,
        libsignalSpqrParams, libsignalChainParams_false,
        Direction.ofSpqrDirection, CryptoVerification.LibsignalSpqrV1.initInner,
        spqrDeps, hb, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic,
        topBytes, topPb, vnOf]
      rfl
    have hdec := decodeState_topBytes realCrypto.F realPqxdhPrims.K st
      (some (vnOf (Direction.ofSpqrDirection .b2a) (keyToBytes32 k))) none (by rw [← hbytes]; omega)
    rw [← hbytes] at hdec
    intro statePb pb st0 hd hin hfp s hst
    rw [hdec] at hd; cases hd
    dsimp only [topPb, st, States.into_pb] at hin
    cases hin
    dsimp only [States.from_pb, Functor.map, Except.map] at hfp
    cases h1 : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb
        spqrPolyApi (spqrAuthApi realCrypto.F) _ with
    | error e => rw [h1] at hfp; cases hfp
    | ok x => rw [h1] at hfp; cases hfp; cases hst

/-- Turnkey excuse-free pooled `.gib2` `spqr::recv` contract on `spqrRecvGtDom` (`0-sorry`). -/
theorem cli_spqr_recv_gt_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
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
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid spqrRecvGtDom
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
        cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) :=
  cli_spqr_recv_noDecaps_pool_of_nonProtocol (spqrRecvTerm := spqrRecvGtDom)
    (fun _ _ ⟨⟨dir, k, hst⟩, _⟩ => hst ▸ spqrV1Init_noEkSentCt1 dir k)
    hfull hrt hplRtFmt i Q sp0 γ lseFlag hstat hctxRtFmt hlse hlog hm
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

end BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec
