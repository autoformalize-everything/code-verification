/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBExclPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.AcceptCliPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.OooPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.Tie.AcceptFramePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.A2bSameOriginPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoBPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecRecvRkOkRatchetDHPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetWAtHelpersPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2Pure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.SharedHelpers
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure

/-!
# Promote Record-State Tie, `CHist` Step, and Clean-Read Extraction

Consolidates clean-read extraction on `promAccBlk`, post-move `recordBytes` and `CHist`
preservation (`prom_cHist_step`), residual seed facts (`prom_tieResid_at_clean`), and all
binary/model branch ties (`prom_rcvDecTie_at`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open
cref_open_tr

open DY DY.Libsignal
open DY.Libsignal.Refinement (sha256CompressFunction ExternCryptoLawsHold)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli)
open DY.Libsignal.HwEvents (MachineEvent StateAndMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalProtoCodec
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalTripleRatchet.Seeds
open CryptoVerification.E2E.Record
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec receiverChainToChainRec)
open Symbolic.Swarm.TRREF
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR (serializedKey normPending)
open Symbolic.Swarm.CREF.TR.RecvDecStep Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.CHistStep (RecRecvRkOk)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (stateRel_sessionToRecordRec_extract_TR
  gamma_litOf gamma_trMsgKeys_eq_generateKeys gamma_computeMac_tr)
open Symbolic.Swarm.CREF.CliPure.RpkCli
open Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure (A2bSeedShapeEqRes A2bSeedRkAliasRes
  a2b_seedEq_of_shapeRes a2b_tieB_ratchet_tail_of_steps a2b_tieB_skip_tail_of_steps)
open CryptoGames.HKDF (Salt)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

/-! ## Promote Decrypt Branch Selectors, Adapters, and Raw Witness -/

/-- Cached skipped-key branch: existing chain for `msg.senderRatchetKey` with `msg.counter < ck.index`. -/
@[expose] def PromDecSelSkipped (sess : Session (List (BitVec 8))) (msg : SignalMessage)
    (mid : List MachineEvent) (coins : BitVec 256) : Prop :=
  ∃ (ci : Nat) (rc : ReceiverChain) (ck : ChainKey), mid = [] ∧ coins = 0#256 ∧
    sess.state.receiverChains[ci]? = some rc ∧ rc.senderRatchetKey = msg.senderRatchetKey ∧
    rc.chainKey = some ck ∧ msg.counter < ck.index

/-- Existing-chain branch without DH ratchet: `ck.index <= msg.counter`. -/
@[expose] def PromDecSelNoRatchet (sess : Session (List (BitVec 8))) (msg : SignalMessage)
    (mid : List MachineEvent) (coins : BitVec 256) : Prop :=
  ∃ (ci : Nat) (rc : ReceiverChain) (ck : ChainKey), mid = [] ∧ coins = 0#256 ∧
    sess.state.receiverChains[ci]? = some rc ∧ rc.senderRatchetKey = msg.senderRatchetKey ∧
    rc.chainKey = some ck ∧ ck.index ≤ msg.counter

/-- New-chain DH-ratchet branch: one 32-byte `rng` draw and no matching receiver chain. -/
@[expose] def PromDecSelRatchetDH (sess : Session (List (BitVec 8))) (msg : SignalMessage)
    (mid : List MachineEvent) (coins : BitVec 256) : Prop :=
  ∃ rngBytes : HwBytes, mid = [.rng rngBytes] ∧ rngBytes.length = 32 ∧
    coins = pinCoins (some rngBytes) ∧
    ∀ rc ∈ sess.state.receiverChains, rc.senderRatchetKey ≠ msg.senderRatchetKey

private theorem prom_find_eq_of_getElem {st : SessionState (List (BitVec 8))} {their : PublicKey}
    {ci : Nat} {rc : ReceiverChain} {ck ck' : ChainKey}
    (hnodup : (st.receiverChains.map ReceiverChain.senderRatchetKey).Nodup)
    (hrc : st.receiverChains[ci]? = some rc) (hrc_key : rc.senderRatchetKey = their)
    (hck : rc.chainKey = some ck)
    (hFind : (ratchetStateOf st).findReceiverChainKey their = .ok (some ck')) : ck' = ck := by
  obtain ⟨ci', rc', _, hrc', hsrk', hck'⟩ := findReceiverChainKey_ok_some _ _ _ hFind
  have hci := getElem?_receiverChains_inj_of_nodup hnodup hrc' hrc hsrk' hrc_key
  subst hci; cases Option.some.inj (hrc'.symm.trans hrc)
  exact Option.some.inj (hck'.symm.trans hck)

theorem prom_noChain_of_find_none {st : SessionState (List (BitVec 8))} {their : PublicKey}
    (hFind : (ratchetStateOf st).findReceiverChainKey their = .ok none) :
    ∀ rc ∈ st.receiverChains, rc.senderRatchetKey ≠ their := fun rc hMem hEq => by
  have hci := findReceiverChainKey_ok_none _ _ hFind
  unfold RatchetState.findReceiverChainIndex at hci; rw [List.findIdx?_eq_none_iff] at hci
  have hFalse := hci rc hMem; simp [hEq] at hFalse

/-- Branch-independent post-execution facts extracted from `PromBinAcceptOut`. -/
structure PromExecBase (interpretation : ExternInterpretation)
    (sm : StateAndMessage) (pf : PreKeyFields) (sess sess' : Session (List (BitVec 8)))
    (pt : List (BitVec 8)) (remIk : IdentityKey) (r2 : RatchetState)
    (mkGen : MessageKeyGenerator) (newPqrState : List (BitVec 8)) (pqrKey : Salt)
    (st' : SessionState (List (BitVec 8))) : Prop where
  hRem : sess.state.remoteIdentity = some remIk
  hSpqr : (spqrModelOf interpretation).recv sess.state.pqRatchetState pf.inner.pqRatchet =
    .ok (newPqrState, pqrKey)
  hDec : (interpW interpretation).dec
    (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
    (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv pf.inner.ciphertext = some pt
  hSt' : st' = { sess.state with
    rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
    receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
  hsess' : sess'.state = st'
  hstate : sm.state = encodeRecord ⟨some sess'⟩

section AdapterOut
variable {interpretation : ExternInterpretation} {r : ProtocolSetup}
  {rec b : HwBytes} {mid : List MachineEvent} {sm : StateAndMessage} {pf : PreKeyFields}
  {sess sess' : Session (List (BitVec 8))}
  {coins : BitVec 256} {expected : Option (List (BitVec 8))} {pt : List (BitVec 8)}

theorem prom_exec_branch_out
    (hOut : PromBinAcceptOut interpretation r rec b mid sm pf sess sess' coins expected pt) :
    ∃ (remIk : IdentityKey) (r2 : RatchetState) (mkGen : MessageKeyGenerator)
      (newPqrState : List (BitVec 8)) (pqrKey : Salt) (st' : SessionState (List (BitVec 8))),
      PromExecBase interpretation sm pf sess sess' pt remIk r2 mkGen newPqrState pqrKey st' ∧
      DecryptOkBranch (cryptoOf' interpretation) (ratchetStateOf sess.state) remIk
        sess.state.localIdentity expected pf.inner .preKey coins pqrKey r2 mkGen := by
  obtain ⟨remIk, tr_out, hRem, hTr, hSt2⟩ := tryDecryptWithStateW_ok_inv hOut.hexec
  obtain ⟨_, _, r2, mkGen, newPqrState, pqrKey, hEnsure, hConsume, hSpqr, hMac, hDec, rfl⟩ :=
    tripleRatchet_decryptW_ok_inv hTr
  exact ⟨remIk, r2, mkGen, newPqrState, pqrKey, _, ⟨hRem, hSpqr, hDec, rfl, hSt2, hOut.hstate⟩,
    decryptOkBranch_of_ensure_consume hEnsure hConsume hMac⟩

theorem prom_br_skipped {remIk : IdentityKey} {r2 : RatchetState} {mkGen : MessageKeyGenerator}
    {pqrKey : Salt}
    (hBr : DecryptOkBranch (cryptoOf' interpretation) (ratchetStateOf sess.state) remIk
      sess.state.localIdentity expected pf.inner .preKey coins pqrKey r2 mkGen)
    (hnodup : (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup)
    (hsel : PromDecSelSkipped sess pf.inner mid coins) :
    ∃ ck : ChainKey, mid = [] ∧ coins = 0#256 ∧
      (ratchetStateOf sess.state).findReceiverChainKey pf.inner.senderRatchetKey = .ok (some ck) ∧
      pf.inner.counter < ck.index ∧
      Mut.exec (RatchetState.takeSkippedKey pf.inner.senderRatchetKey pf.inner.counter)
        (ratchetStateOf sess.state) = (.ok (some mkGen), r2) ∧
      pf.inner.verifyMacWithAddresses (cryptoOf' interpretation).F expected remIk
        sess.state.localIdentity
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true := by
  obtain ⟨_, rc, ck, hmid, hcoins, hrc, hrc_key, hck, hlt⟩ := hsel
  cases hBr with
  | skipped ck' hFind hLt hTake hMac => exact ⟨ck', hmid, hcoins, hFind, hLt, hTake, hMac⟩
  | existing ck' _ _ _ hFind hNotLt _ _ _ _ _ _ =>
    cases prom_find_eq_of_getElem hnodup hrc hrc_key hck hFind; exact absurd hlt hNotLt
  | ratchet _ _ _ _ _ hFind _ _ _ _ _ _ _ _ =>
    exact absurd hrc_key (prom_noChain_of_find_none hFind rc (List.mem_of_getElem? hrc))

theorem prom_br_noRatchet {remIk : IdentityKey} {r2 : RatchetState} {mkGen : MessageKeyGenerator}
    {pqrKey : Salt}
    (hBr : DecryptOkBranch (cryptoOf' interpretation) (ratchetStateOf sess.state) remIk
      sess.state.localIdentity expected pf.inner .preKey coins pqrKey r2 mkGen)
    (hnodup : (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup)
    (hsel : PromDecSelNoRatchet sess pf.inner mid coins) :
    ∃ (ck ck_adv ck_next : ChainKey) (r_adv : RatchetState), mid = [] ∧ coins = 0#256 ∧
      (ratchetStateOf sess.state).findReceiverChainKey pf.inner.senderRatchetKey = .ok (some ck) ∧
      ¬ (pf.inner.counter < ck.index) ∧
      (pf.inner.counter - ck.index).toNat ≤ (ratchetStateOf sess.state).maxForwardJumps ∧
      Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F pf.inner.senderRatchetKey
        pf.inner.counter (pf.inner.counter - ck.index).toNat ck) (ratchetStateOf sess.state) =
        (.ok ck_adv, r_adv) ∧
      ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next ∧
      Mut.exec (RatchetState.setReceiverChainKey pf.inner.senderRatchetKey ck_next) r_adv =
        (.ok (), r2) ∧
      mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F ∧
      pf.inner.verifyMacWithAddresses (cryptoOf' interpretation).F expected remIk
        sess.state.localIdentity
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true := by
  obtain ⟨_, rc, ck, hmid, hcoins, hrc, hrc_key, hck, hle⟩ := hsel
  cases hBr with
  | skipped ck' hFind hLt _ _ =>
    cases prom_find_eq_of_getElem hnodup hrc hrc_key hck hFind
    exact absurd hLt (BitVec.not_lt.mpr hle)
  | existing ck' ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    exact ⟨ck', ck_adv, ck_next, r_adv, hmid, hcoins, hFind, hNotLt, hJump, hAdv, hNext, hSet,
      hMkGen, hMac⟩
  | ratchet _ _ _ _ _ hFind _ _ _ _ _ _ _ _ =>
    exact absurd hrc_key (prom_noChain_of_find_none hFind rc (List.mem_of_getElem? hrc))

theorem prom_br_ratchetDH {remIk : IdentityKey} {r2 : RatchetState} {mkGen : MessageKeyGenerator}
    {pqrKey : Salt}
    (hBr : DecryptOkBranch (cryptoOf' interpretation) (ratchetStateOf sess.state) remIk
      sess.state.localIdentity expected pf.inner .preKey coins pqrKey r2 mkGen)
    (hsel : PromDecSelRatchetDH sess pf.inner mid coins) :
    ∃ (rngBytes : HwBytes) (ck ck_adv ck_next : ChainKey) (r1 r_adv : RatchetState),
      mid = [.rng rngBytes] ∧ rngBytes.length = 32 ∧ coins = pinCoins (some rngBytes) ∧
      (ratchetStateOf sess.state).findReceiverChainKey pf.inner.senderRatchetKey = .ok none ∧
      Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interpretation) pf.inner.senderRatchetKey
        (pinCoins (some rngBytes))) (ratchetStateOf sess.state) = (.ok ck, r1) ∧
      ¬ (pf.inner.counter < ck.index) ∧ (pf.inner.counter - ck.index).toNat ≤ r1.maxForwardJumps ∧
      Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F pf.inner.senderRatchetKey
        pf.inner.counter (pf.inner.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv) ∧
      ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next ∧
      Mut.exec (RatchetState.setReceiverChainKey pf.inner.senderRatchetKey ck_next) r_adv =
        (.ok (), r2) ∧
      mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F ∧
      pf.inner.verifyMacWithAddresses (cryptoOf' interpretation).F expected remIk
        sess.state.localIdentity
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true := by
  obtain ⟨rngBytes, hmid, hlen, hcoins, hnone⟩ := hsel
  cases hBr with
  | skipped _ hFind _ _ _ | existing _ _ _ _ hFind _ _ _ _ _ _ _ =>
    obtain ⟨_, rc, _, hrc, hsrk, _⟩ := findReceiverChainKey_ok_some _ _ _ hFind
    exact absurd hsrk (hnone rc (List.mem_of_getElem? hrc))
  | ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    exact ⟨rngBytes, ck, ck_adv, ck_next, r1, r_adv, hmid, hlen, hcoins, hFind, hcoins ▸ hDh,
      hNotLt, hJump, hAdv, hNext, hSet, hMkGen, hMac⟩

/-- Branch trichotomy over `PromBinAcceptOut` when `mid = []` implies `pureDrawsCoins = false`. -/
theorem prom_decSel_cases_out
    (hOut : PromBinAcceptOut interpretation r rec b mid sm pf sess sess' coins expected pt)
    (hND : mid = [] →
      pureDrawsCoins (cryptoOf' interpretation) sess.state pf.inner.senderRatchetKey = false) :
    PromDecSelSkipped sess pf.inner mid coins ∨ PromDecSelNoRatchet sess pf.inner mid coins ∨
      PromDecSelRatchetDH sess pf.inner mid coins := by
  obtain ⟨_, _, _, _, _, _, hBase, hBr⟩ := prom_exec_branch_out hOut
  have hfound : ∀ ck : ChainKey,
      (ratchetStateOf sess.state).findReceiverChainKey pf.inner.senderRatchetKey = .ok (some ck) →
      mid = [] ∧ coins = 0#256 := fun ck hFind => by
    have hdraw : pureDrawsCoins (cryptoOf' interpretation) sess.state pf.inner.senderRatchetKey = false := by
      unfold pureDrawsCoins
      change (sess.state.remoteIdentity.isSome && (match (ratchetStateOf sess.state).findReceiverChainKey
        pf.inner.senderRatchetKey with | .ok none => _ | _ => false)) = false
      rw [hFind, Bool.and_false]
    rcases hOut.hcoins with ⟨h0, hnil⟩ | ⟨_, _, _, _, hd⟩
    · exact ⟨hnil, h0⟩
    · rw [hdraw] at hd; cases hd
  cases hBr with
  | skipped ck hFind hLt _ _ =>
    obtain ⟨hmid, hcoins⟩ := hfound ck hFind
    obtain ⟨ci, rc, _, hrc, hsrk, hck⟩ := findReceiverChainKey_ok_some _ _ _ hFind
    exact .inl ⟨ci, rc, ck, hmid, hcoins, hrc, hsrk, hck, hLt⟩
  | existing ck _ _ _ hFind hNotLt _ _ _ _ _ _ =>
    obtain ⟨hmid, hcoins⟩ := hfound ck hFind
    obtain ⟨ci, rc, _, hrc, hsrk, hck⟩ := findReceiverChainKey_ok_some _ _ _ hFind
    exact .inr (.inl ⟨ci, rc, ck, hmid, hcoins, hrc, hsrk, hck, BitVec.not_lt.mp hNotLt⟩)
  | ratchet ck _ _ _ _ hFind hDh _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hsc, hcc, _, _⟩ := dhRatchetStep_ok_inv hDh
    have hdraw : pureDrawsCoins (cryptoOf' interpretation) sess.state pf.inner.senderRatchetKey = true :=
      TR.PureRecvEval.pureDrawsCoins_true_of_ratchet hBase.hRem hFind hsc hcc
    rcases hOut.hcoins with ⟨_, hnil⟩ | ⟨rb, hmid, hlen, hpin, _⟩
    · rw [hND hnil] at hdraw; cases hdraw
    · exact .inr (.inr ⟨rb, hmid, hlen, hpin, prom_noChain_of_find_none hFind⟩)

end AdapterOut

theorem prom_noDrawOK_proved {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} :
    PromNoDrawOK interpretation r S who ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hC => hC.nodraw rfl

/-- Raw-decrypt and attacker-known-salt witness tuple consumed by `cBadG2_of_rawWitness` and
`explains_append_decrypt_step`. -/
@[expose] def PromXplRawKnWitness (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (acc mid : List MachineEvent)
    (p : Participant) (tag : BitVec 8) (body b pt : HwBytes) : Prop :=
  ∃ (g₁ : Ghost) (stateIdx : Nat) (spqrMsgIdx : UInt32) (pqSalt t_m : DY.Bytes) (m : Move),
    CBadSigmaFrame g g₁ (runTraceMoves r ms).length ∧
    t_m ∈ recvRepresentations interpretation r S g ms b ∧
    pqSalt.AttackerKnows (runTraceMoves r ms) ∧
    DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceMoves r ms) stateIdx = true ∧
    (m = Move.decrypt p stateIdx ((runTraceMoves r ms).length + 1) (runTraceMoves r ms).length
          spqrMsgIdx (decide (tag ≠ wireWhisperTag)) ∨
      ∃ skIdx, m = Move.decryptSkipped p stateIdx ((runTraceMoves r ms).length + 1) skIdx
        (runTraceMoves r ms).length spqrMsgIdx (decide (tag ≠ wireWhisperTag))) ∧
    RawDecryptMatched interpretation r S g₁ (ms ++ ([.attackerSend pqSalt, .attackerSend t_m] ++ [m]))
      (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt]))

private abbrev PromStE :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)

/-- Synthetic `RecvWireGhost` packaging `sess` and `rec` for lemmas inspecting only
`.sess` and `.stateBytes`. -/
@[expose] def promGhost (rec : HwBytes) (sess : Session (List (BitVec 8))) : RecvWireGhost :=
  { who := 0, aPtr := 0, meBytes := [], stateBytes := rec, sess := sess, wirePtr := 0,
    wireBytes := [], cur := 0, rest := [], tlsInit := none }

private theorem prom_accBlk_nil_no_rng (b pt : HwBytes) :
    ∀ e ∈ promAccBlk b [] pt, eventKind e ≠ .rng := by
  intro e he
  simp only [promAccBlk, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [eventKind]

private theorem prom_nodup_rc {sess : Session (List (BitVec 8))}
    (hnd : ((sessionToRecordRec sess).current.receiverChains.map ChainRec.senderRatchetKey).Nodup) :
    (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup := by
  have hmap : (sessionToRecordRec sess).current.receiverChains.map ChainRec.senderRatchetKey =
      (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).map PublicKey.serialize := by
    dsimp only [sessionToRecordRec, sessionToSessionRec]; rw [List.map_map, List.map_map]; rfl
  exact List.Nodup.of_map PublicKey.serialize (hmap ▸ hnd)

private theorem prom_hacc_vis {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hacc : ∃ e ∈ blk, eventKind e = .accept) :
    ∃ v ∈ m.vis (runTraceMoves r (ms₀ ++ pre)), v.kind = .accept := by
  obtain ⟨e, he, hk⟩ := hacc
  obtain ⟨v, hv, hev⟩ := Symbolic.Swarm.CREF.xpl_forall₂_mem_left (a2b_block_vis hB hpre hpost) e he
  exact ⟨v, hv, hev.1.symm.trans hk⟩

section PromTieAll
variable {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {who : List Participant} {ok : Nat → Bool}
  {j : Nat} {e' : PromTurn} {mid acc : List MachineEvent}
  {rec b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
  {sess sess' : Session (List (BitVec 8))}
  {coins : BitVec 256} {expected : Option (List (BitVec 8))} {pt : List (BitVec 8)}

/-! ## Clean-explanation read extraction on `promAccBlk` -/

private theorem prom_rep_of_clean {g : Ghost} {ms₀ pre post : List Move} {m : Move} {t : DY.Bytes}
    (hpf : parsePreKeyWire b = some pf)
    (hc : Clean interpretation r S who ok g (ms₀ ++ (pre ++ m :: post)) (acc ++ promAccBlk b mid pt))
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc (promAccBlk b mid pt))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (ht : rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m = some t) :
    t ∈ recvRepresentations interpretation r S g (ms₀ ++ pre) pf.message := by
  have hvis_all : runVis r (ms₀ ++ (pre ++ m :: post)) =
      runVis r ms₀ ++ m.vis (runTraceMoves r (ms₀ ++ pre)) := by
    rw [runVis_append, b5_runMoves_append_snd, a2b_invisible_vis_nil pre _ hpre, List.nil_append,
      runMoves_cons_snd, a2b_invisible_vis_nil post _ hpost, List.append_nil, TR.runTrace_append]
  have hbv := a2b_block_vis hB hpre hpost
  have hwrap : ∀ stateIdx msgIdx wrapped,
      (runTraceMoves r (ms₀ ++ pre)).getMessageSentAt msgIdx = some t →
      m.vis (runTraceMoves r (ms₀ ++ pre)) =
        decVis (runTraceMoves r (ms₀ ++ pre)) (m.next (runTraceMoves r (ms₀ ++ pre)))
          stateIdx msgIdx wrapped ++
          exposures (runTraceMoves r (ms₀ ++ pre)) (m.next (runTraceMoves r (ms₀ ++ pre))) →
      t ∈ recvRepresentations interpretation r S g (ms₀ ++ pre) pf.message := by
    intro stateIdx msgIdx wrapped hget hmvis
    cases wrapped with
    | false =>
      have hcons : ∃ vs, m.vis (runTraceMoves r (ms₀ ++ pre)) = ⟨.recv, [t], .whisper, none⟩ :: vs := by
        rw [hmvis]; unfold decVis; rw [hget]; exact ⟨_, rfl⟩
      obtain ⟨_, hcons⟩ := hcons; rw [hcons] at hbv
      cases hbv with
      | cons hhead _ =>
        obtain ⟨_, _, _, hb_eq⟩ := hhead; change b = _ at hb_eq; subst hb_eq
        exact absurd rfl (promXpl_tag_ne_wireWhisperTag_of_parsePreKeyWire hpf)
    | true =>
      let v₀ : VisEntry :=
        ⟨.recv, [t], .preKeyInner (sessionBaseKeys (runTraceMoves r (ms₀ ++ pre)) stateIdx), none⟩
      have hcons : ∃ vs, m.vis (runTraceMoves r (ms₀ ++ pre)) = v₀ :: vs := by
        rw [hmvis]; unfold decVis; rw [hget]; exact ⟨_, rfl⟩
      obtain ⟨_, hcons⟩ := hcons
      have hmem_zip : (MachineEvent.recv b, v₀) ∈
          (acc ++ promAccBlk b mid pt).zip (runVis r (ms₀ ++ (pre ++ m :: post))) := by
        rw [hvis_all, hcons, List.zip_append hB.pre.2.2.2.2.2.length_eq]
        exact List.mem_append_right _ List.mem_cons_self
      have hrf := hc.matched.2.2.2.2.1 (MachineEvent.recv b, v₀) hmem_zip rfl pf hpf
      exact ⟨Trace.MessageSentAt_implies_AttackerKnows _ t msgIdx
        ((Trace.MessageSentAt_eq_getMessageSentAt t msgIdx _).mpr hget), hrf.2⟩
  cases m with
  | decrypt _ stateIdx msgIdx _ _ wrapped => exact hwrap stateIdx msgIdx wrapped ht rfl
  | decryptSkipped _ stateIdx msgIdx _ _ _ wrapped => exact hwrap stateIdx msgIdx wrapped ht rfl
  | _ => simp [rcvMoveTerm, Move.decryptMsgIdx?] at ht

theorem prom_not_recvCollision_of_not_dirtyAt₂ (interpretation : ExternInterpretation)
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} {t : DY.Bytes}
    (hpf : parsePreKeyWire b = some pf)
    (hc : CleanBy interpretation r S who ok g (ms₀ ++ (pre ++ m :: post)) (acc ++ promAccBlk b mid pt))
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc (promAccBlk b mid pt))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hmid : mid = [] ∨ ∃ rb : List (BitVec 8), mid = [.rng rb] ∧ rb.length = 32)
    (ht : rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m = some t) :
    ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t :=
  not_recvCollision_of_not_readCollision hc.not_readCollision hB.pre.2.2.2.2.2
    (a2b_invisible_vis_nil pre _ hpre) (prom_hmid_filter_head hmid)
    (prom_recvBody_of_parsePreKeyWire hpf) ht

theorem prom_currentRead_of_not_dirtyAt₂ (interpretation : ExternInterpretation)
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} (hpf : parsePreKeyWire b = some pf)
    (hc : CleanBy interpretation r S who ok g (ms₀ ++ (pre ++ m :: post)) (acc ++ promAccBlk b mid pt))
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc (promAccBlk b mid pt))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (_hmid : mid = [] ∨ ∃ rb : List (BitVec 8), mid = [.rng rb] ∧ rb.length = 32) :
    RcvCurrentRead interpretation r S g (ms₀ ++ pre) pf.message m := by
  have hsnap := TR.rcvCurrentSnapshot_of_xplBlock hB hpre hpost (prom_accBlk_has_accept b mid pt)
  cases m <;> first | exact trivial | exact ⟨hsnap, fun _ ht => prom_rep_of_clean hpf hc hB hpre hpost ht⟩

/-! ## Record encoding, receiver-chain inclusion, and `CHist` step -/

theorem recordBytes_of_promAcceptOut
    (hOut : PromBinAcceptOut interpretation r rec b mid sm pf sess sess' coins expected pt) :
    recordBytes (sessionToRecordRecPending sess') = sm.state := by
  obtain ⟨_, _, _, _, _, h62, _⟩ := hOut.hwrc
  rw [hOut.hstate]
  exact recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sess'
    (by rw [← hOut.hstate]; omega)

theorem prom_sm_recordBytes
    (hout : PromBinAcceptOut interpretation r rec b mid sm pf sess sess' coins expected pt) :
    sm.state = recordBytes (sessionToRecordRecPending sess') ∧ sm.state ≠ [] :=
  let hbytes := (recordBytes_of_promAcceptOut hout).symm
  ⟨hbytes, hbytes ▸ prom_recordBytes_ne_nil _⟩

private theorem prom_recRecvRkOk_of_acceptOut {rr₀ : RecordRec}
    (hEq : ExternCryptoLawsHold interpretation) (hrec : rec = recordBytes rr₀) (hok₀ : RecRecvRkOk rr₀)
    (hOut : PromBinAcceptOut interpretation r rec b mid sm pf sess sess' coins expected pt) :
    ∀ rec' : RecordRec, sm.state = recordBytes rec' → RecRecvRkOk rec' := by
  intro rec' hrec'
  have hrc_in : rr₀.current.receiverChains = (sessionToRecordRec sess).current.receiverChains := by
    change (normPending rr₀).current.receiverChains =
      (normPending (sessionToRecordRecPending sess)).current.receiverChains
    exact congrArg (fun x : RecordRec => x.current.receiverChains)
      (TR.recordBytes_injective (by rw [← hrec,
        (RpkCli.recordBytes_sessionToRecordRecPending_of_canonical_Q hOut.hcan_in).2]))
  have hrc_out : rec'.current.receiverChains = (sessionToRecordRec sess').current.receiverChains := by
    change (normPending rec').current.receiverChains =
      (normPending (sessionToRecordRecPending sess')).current.receiverChains
    exact congrArg (fun x : RecordRec => x.current.receiverChains)
      (TR.recordBytes_injective (by rw [← hrec', recordBytes_of_promAcceptOut hOut]))
  obtain ⟨_, r2, _, _, _, _, hBase, hBr⟩ := prom_exec_branch_out hOut
  have hrc_st' : sess'.state.receiverChains = r2.receiverChains := by rw [hBase.hsess', hBase.hSt']
  have hsub_ok : (∀ rc' ∈ sess'.state.receiverChains,
      ∃ rc₀ ∈ sess.state.receiverChains, rc'.senderRatchetKey = rc₀.senderRatchetKey) →
      RecRecvRkOk rec' := fun hsub rc hrc => by
    have hmem : rc ∈ (sessionToRecordRec sess').current.receiverChains := hrc_out ▸ hrc
    simp only [sessionToRecordRec, sessionToSessionRec, List.mem_map] at hmem
    obtain ⟨rc', hrc', rfl⟩ := hmem
    obtain ⟨rc₀, hrc₀, heq⟩ := hsub rc' hrc'
    have hkey : (receiverChainToChainRec rc').senderRatchetKey =
        (receiverChainToChainRec rc₀).senderRatchetKey := by simp [receiverChainToChainRec, heq]
    rw [hkey]; exact hok₀ (receiverChainToChainRec rc₀) (by
      rw [hrc_in]; simp only [sessionToRecordRec, sessionToSessionRec, List.mem_map]
      exact ⟨rc₀, hrc₀, rfl⟩)
  cases hBr with
  | skipped _ _ _ hTake _ =>
    exact hsub_ok fun rc' hrc' => takeSkippedKey_senderRatchetKey_mem pf.inner.senderRatchetKey
      pf.inner.counter (ratchetStateOf sess.state) (by erw [hTake]; exact hrc_st' ▸ hrc')
  | existing ck _ ck_next r_adv _ _ _ hAdv _ hSet _ _ =>
    refine hsub_ok fun rc' hrc' => ?_
    obtain ⟨rc₁, hrc₁, heq₁⟩ := setReceiverChainKey_senderRatchetKey_mem pf.inner.senderRatchetKey
      ck_next r_adv (by rw [hSet]; exact hrc_st' ▸ hrc')
    obtain ⟨rc₀, hrc₀, heq₀⟩ := advanceChain_senderRatchetKey_mem (cryptoOf' interpretation).F
      pf.inner.senderRatchetKey pf.inner.counter (pf.inner.counter - ck.index).toNat ck
      (ratchetStateOf sess.state) (by erw [hAdv]; exact hrc₁)
    exact ⟨rc₀, hrc₀, heq₁.trans heq₀⟩
  | ratchet ck _ ck_next r1 r_adv _ hDh _ _ hAdv _ hSet _ _ =>
    refine TR.CHistStep.recRecvRkOk_of_subset_or_dhRatchetStep
      interpretation hEq (fun _ b => b) (fun _ b => b) (rec := rr₀) (rec' := rec') hok₀ hDh ?_
    intro k hk; rw [hrc_out] at hk; rw [hrc_in]
    simp only [sessionToRecordRec, sessionToSessionRec, List.map_map, List.mem_map] at hk ⊢
    obtain ⟨rc', hrc', rfl⟩ := hk
    obtain ⟨rc₂, hrc₂, heq₂⟩ := setReceiverChainKey_senderRatchetKey_mem pf.inner.senderRatchetKey
      ck_next r_adv (by rw [hSet]; exact hrc_st' ▸ hrc')
    obtain ⟨rc₁, hrc₁, heq₁⟩ := advanceChain_senderRatchetKey_mem (cryptoOf' interpretation).F
      pf.inner.senderRatchetKey pf.inner.counter (pf.inner.counter - ck.index).toNat ck r1
      (by rw [hAdv]; exact hrc₂)
    exact (dhRatchetStep_senderRatchetKey_mem hDh hrc₁).elim
      (fun ⟨rc₀, hrc₀, heq₀⟩ => Or.inl ⟨rc₀, hrc₀, by simp [receiverChainToChainRec, (heq₂.trans heq₁).trans heq₀]⟩)
      (fun hnew => Or.inr (by simp [receiverChainToChainRec, (heq₂.trans heq₁).trans hnew]))

private theorem quiet_trRecordStateInv_symm {Z : TR.PureTRSlots} {g : Ghost} {ms ms' : List Move}
    {records : Participant → Option HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hrsi : TR.PureTRRecordStateInv interpretation r S Z g ms' records) :
    TR.PureTRRecordStateInv interpretation r S Z g ms records := by
  intro q b hqb
  obtain ⟨hq_mem, rec, st, stateIdx, hb, hget, hcur, hrel, hsk, hcanon, hks, hnd⟩ := hrsi q b hqb
  refine ⟨hq_mem, rec, st, stateIdx, hb, by rwa [← quiet_getLocalState h],
    by rwa [← quiet_isCurrentSnapshot h], hrel, fun c hc k hk => ?_, hcanon, hks, hnd⟩
  obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hsk c hc k hk
  refine ⟨pk, rIdx, srcIdx, skIdx, seed, (quiet_eventLoggedAt h _ _).mp hlog, ?_, ?_, hgam, hsrk,
    hfind⟩
  · unfold TripleRatchet.skippedKeyUsedB at hsu ⊢; rwa [← quiet_someEventOnTraceB h]
  · unfold TripleRatchet.receiverKeyUsedB at hru ⊢; rwa [← quiet_someEventOnTraceB h]

private theorem prom_unpack_pre_state {g : Ghost} {ms : List Move} {p : Participant}
    {stateIdx : Nat} {st : TRState}
    (hrr : PureTRRecordStateInv interpretation r S (pureTrSlots r) g ms
      (fun q => if q = p then some rec else none))
    (hrole : RoleSnapshots r (runTraceMoves r ms))
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r ms)).1 = some st)
    (hcur : isCurrentSnapshot (runTraceMoves r ms) stateIdx = true)
    (hcan : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec sess) :
    ∃ rec₀ : RecordRec,
      (p = r.alice ∨ p = r.bob) ∧ rec = recordBytes rec₀ ∧
      StateRel interpretation S g st rec₀ ∧
      (∀ c ∈ (sessionToRecordRec sess).current.receiverChains,
        ∀ k ∈ c.messageKeys, ∃ pk rIdx srcIdx skIdx seed,
          (runTraceMoves r ms).EventLoggedAt
            (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec k.1) seed rIdx srcIdx)
            skIdx ∧ (!skippedKeyUsedB (runTraceMoves r ms) skIdx) = true ∧
          (!receiverKeyUsedB (runTraceMoves r ms) (st.sessionInfo p)
            seed (UInt32.ofBitVec k.1) rIdx) = true ∧
          gamma interpretation S g seed = k.2 ∧
          c.senderRatchetKey = serializedKey (gamma interpretation S g pk) ∧
          (findRecvChain st.toDRState.recv pk).isSome = true) ∧
      TRKeyShape interpretation S g st ∧
      StateRel interpretation S g st (sessionToRecordRec sess) ∧
      sess.state.pqRatchetState = gamma interpretation S g st.spqr ∧
      RecordChainsWF3 (sessionToRecordRec sess) := by
  obtain ⟨hp_mem, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, hsk_pre₀, _, hks₀, hnd₀⟩ :=
    hrr p rec (by simp)
  cases a2b_currentSnapshot_unique_of_role hrole hst hst₀ hcur hcur₀
  cases Option.some.inj (hst.symm.trans hst₀)
  obtain ⟨hnorm_eq, hrel_sess, hpq_sess, _, _, _, _⟩ :=
    pqRatchetState_eq_gamma_pending interpretation S g rec rec₀ st st (promGhost rec sess)
      hrecBytes₀ hrel₀ hcan rfl
  have hrc_rec₀ : rec₀.current.receiverChains = (sessionToRecordRec sess).current.receiverChains :=
    congrArg (fun x => x.current.receiverChains) hnorm_eq
  exact ⟨rec₀, hp_mem, hrecBytes₀, hrel₀, fun c hc => hsk_pre₀ c (hrc_rec₀.symm ▸ hc),
    hks₀, hrel_sess, hpq_sess, ⟨hrc_rec₀ ▸ hnd₀.1, hrc_rec₀ ▸ hnd₀.2.1, hrc_rec₀ ▸ hnd₀.2.2⟩⟩

private theorem prom_skippedInstallByteFresh_decrypt_noRatchet {g : Ghost}
    {ms₀ pre post : List Move} {p : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ .decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc (promAccBlk b [] pt))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hBF : TR.SkippedInstallByteFresh interpretation S g r (ms₀ ++ pre)) :
    TR.SkippedInstallByteFresh interpretation S g r
      (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) := by
  let ms := ms₀ ++ pre
  obtain ⟨st, t, msg, c, c', seed, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse, hver, _,
      hfind, _, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
    noRatchet_of_matched (a2b_block_vis hB hpre hpost) (prom_accBlk_nil_no_rng b pt)
      (prom_accBlk_has_accept b [] pt)
  let tr₀ := runTraceMoves r ms
  let tr_k := tr₀.append (⟨key⟩ : Network.ExecEntryT)
  have htr_post : runTraceMoves r (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) =
      TR.RecvDec.decTailTr tr_k p stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr'
        msg.counter := by
    rw [TR.runTrace_snoc]
    exact TR.RecvDec.decrypt_next_noRatchet_eq hst hmsg hparse hver hfind hcons hspqr hpqSalt
      hmac_eq hdec
  have hno_new_pre : ∀ s' pk' n' seed' rIdx' src' i',
      tr_k.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' →
      tr₀.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := fun _ _ _ _ _ _ _ hlog => by
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢; dsimp only [tr_k] at hlog
    rwa [TR.RecvDec.at?_append_non_entry _ _ rfl] at hlog
  have hst_pre : ∀ {p₀ : Participant} {st₀ : TRState} {src : Nat}, src < tr₀.length →
      TR.TRStateStoredAt p₀ st₀ src
        (TR.RecvDec.decTailTr tr_k p stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr'
          msg.counter) → TR.TRStateStoredAt p₀ st₀ src tr₀ := fun hlt hst_tail =>
    TR.trStateStoredAt_of_le_of_lt (by
      rw [← htr_post, TR.runTrace_snoc]
      exact TR.le_runMoves_fst [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped] tr₀)
      hlt hst_tail
  have hstH : TR.TRStateStoredAt p st stateIdx tr_k := by
    change (tr_k.at? stateIdx : Option PromStE) = some ⟨⟨p, st⟩⟩
    dsimp only [tr_k]; rw [TR.RecvDec.at?_append_non_entry _ _ rfl]
    exact TR.FreshSigma.at?_eq_some_of_getLocalState_some hst
  intro s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀ hlog hst₀ hrc c_m hc_m
  rw [htr_post] at hlog hst₀
  exact TR.skippedInstallByteFresh_decTailTr_of_findRecvChain_some interpretation S g r ms
    (Trace.append_le tr₀ _) hno_new_pre hst_pre hstH hfind
    (RpkCli.Skr.skippedKeySrcLt_runTrace r ms) hBF s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀
    hlog hst₀ hrc c_m hc_m

private theorem prom_skippedInstallByteFresh_decrypt_ratchet₂ {rngBytes : HwBytes} {g : Ghost}
    {ms₀ pre post : List Move} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hwf : ProtocolSetupWF r)
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' [.rng rngBytes] acc rec b sm pf
      sess sess' coins expected pt)
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ .decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc
      (promAccBlk b [.rng rngBytes] pt))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hcurR : RcvCurrentRead interpretation r S g (ms₀ ++ pre) pf.message
      (.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    (hrr : PureCRecRel interpretation r S g (ms₀ ++ pre) r.bob rec)
    (hrole : RoleSnapshots r (runTraceMoves r (ms₀ ++ pre)))
    (hBF : TR.SkippedInstallByteFresh interpretation S g r (ms₀ ++ pre)) :
    TR.SkippedInstallByteFresh interpretation S g r
      (ms₀ ++ pre ++ [.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) := by
  let ms := ms₀ ++ pre
  have hrng_blk : .rng rngBytes ∈ promAccBlk b [.rng rngBytes] pt := by simp [promAccBlk]
  obtain ⟨_, st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
      hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
    ratchet_of_matched (a2b_block_vis hB hpre hpost) hrng_blk
      (prom_accBlk_has_accept b [.rng rngBytes] pt)
  have hrc_none : ∀ rc ∈ sess.state.receiverChains,
      rc.senderRatchetKey ≠ pf.inner.senderRatchetKey := by
    rcases hC.out.hcoins with ⟨_, hnil⟩ | ⟨_, _, _, _, hd⟩
    · cases hnil
    · unfold pureDrawsCoins at hd
      cases hrem : sess.state.remoteIdentity <;> rw [hrem] at hd
      · cases hd
      · cases hf : RatchetState.findReceiverChainKey
            ⟨sess.state.rootKey, sess.state.senderChain, sess.state.receiverChains,
              sess.state.previousCounter, LibsignalSession.maxForwardJumps⟩
            pf.inner.senderRatchetKey with
        | error _ => rw [hf] at hd; cases hd
        | ok opt => cases opt with
          | none => exact prom_noChain_of_find_none hf
          | some _ => rw [hf] at hd; cases hd
  obtain ⟨_, _, _, _, _, _, hrel_sess, _, _⟩ := prom_unpack_pre_state
    (hrr.elim id fun ⟨hab, _⟩ => absurd hab.symm hwf.1) hrole hst hcurR.1 hC.out.hcan_in
  have hTheir : pf.inner.senderRatchetKey = ⟨vec32 (gamma interpretation S g msg.ratchetKey)⟩ :=
    (publicKey_eq_vec32_of_toList_eq (((hcurR.2 t hmsg).2.2.2 msg hparse).2.2.2 pf.inner
      (parsePreKeyWire_inner_tryFrom hC.out.hpf)).2.1.symm).1
  have hByteFresh_new : ∀ c_m ∈ st.recv,
      gamma interpretation S g c_m.ratchetKey ≠ gamma interpretation S g msg.ratchetKey := by
    intro c_m hc_m hγ_eq
    have heq : eraseSkipped (eraseUnmodelled (sessionToSessionRec sess)) =
        sessionOf interpretation (gamma interpretation S g) st := by
      simpa [StateRel, sessionToRecordRec] using hrel_sess
    have hmap := congrArg (List.map ChainRec.senderRatchetKey) (by
      rw [← congrArg SessionRec.receiverChains heq]
      simp only [eraseSkipped, eraseUnmodelled, sessionToSessionRec, List.map_map]; rfl :
      (sess.state.receiverChains.map eraseRecvChain).map recChainOfErased =
        (sessionOf interpretation (gamma interpretation S g) st).receiverChains)
    simp only [sessionOf, List.map_map, Function.comp_def, recChainOfErased, eraseRecvChain,
      PublicKey.serialize, CryptoGames.LibsignalSession.djbType, serializedKey, ecKey] at hmap
    have hmem := List.mem_map_of_mem (f := fun c : RecvChain => 0x05#8 :: gamma interpretation S g c.ratchetKey) hc_m
    rw [← hmap] at hmem
    obtain ⟨rc, hrcMem, hrcEq⟩ := List.mem_map.mp hmem
    exact hrc_none rc hrcMem (by
      rw [(publicKey_eq_vec32_of_toList_eq (List.cons.inj hrcEq).2).1, hγ_eq, hTheir])
  let tr₀ := runTraceMoves r ms
  let st1 := (TR.RecvDec.trDhRatchetState st msg.ratchetKey tr₀.length).1
  let c_new := (TR.RecvDec.trDhRatchetState st msg.ratchetKey tr₀.length).2
  let tr_pre := TR.RecvDec.decRatchetPreTr tr₀ r.bob st1 msg.ratchetKey key
  let T := TR.RecvDec.decTailTr tr_pre r.bob stateIdx st1 c_new c' msg.ratchetKey seed pqSalt
    ptTerm spqr' msg.counter
  have htr : runTraceMoves r (ms ++ [.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) = T := by
    rw [TR.runTrace_snoc]
    exact TR.RecvDec.decrypt_next_ratchet_eq hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt
      hmac_eq hdec
  have hle : tr₀ ≤ T :=
    DY.Trace.le_trans _ _ _ (le_decRatchetPreTr _ _ _ _ _) (le_decTailTr _ _ _ _ _ _ _ _ _ _ _ _)
  intro s pk n' seed' rIdx src i p₀ st_src c₀ hev hsrc hrcf
  rw [htr] at hev hsrc
  rcases eventLoggedAt_decTailTr_skippedKeyStored hev with hev_pre | ⟨hpk_eq, hsrc_eq⟩
  · have hev₀ := eventLoggedAt_decRatchetPreTr_skippedKeyStored hev_pre
    have hlt_src := RpkCli.Skr.skippedKeySrcLt_runTrace r ms s pk n' seed' rIdx src i hev₀
    exact hBF s pk n' seed' rIdx src i p₀ st_src c₀ hev₀
      (TR.trStateStoredAt_of_le_of_lt hle hlt_src hsrc) hrcf
  · cases hpk_eq; cases hsrc_eq.symm
    have hat₀ : TR.TRStateStoredAt r.bob st stateIdx tr₀ :=
      TR.FreshSigma.at?_eq_some_of_getLocalState_some hst
    have hlt_idx : stateIdx < tr₀.length := by
      have hlen := Trace.at?_eq_some_implies_length_le (EntryT := PromStE) tr₀ stateIdx
      change (tr₀.at? stateIdx : Option PromStE) = some _ at hat₀; rwa [hat₀] at hlen
    have heq : (some ⟨⟨r.bob, st⟩⟩ : Option PromStE) = some ⟨⟨p₀, st_src⟩⟩ :=
      hat₀.symm.trans (TR.trStateStoredAt_of_le_of_lt hle hlt_idx hsrc)
    injection heq with h1; injection h1 with h2; injection h2 with _ hst_eq; subst hst_eq
    exact hByteFresh_new

theorem prom_cHist_step (hext : ExternContractsHoldCli interpretation) (hwf : ProtocolSetupWF r)
    (hC : PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt) :
    PromHistStep interpretation r S who ok r.bob rec sm.state acc (promAccBlk b mid pt) := by
  intro g ms₀ δ hc hB h1 ⟨hch₀, hrole₀⟩ hrec hrec'
  obtain ⟨pre, m, post, rfl, hpre, hstep, hpost⟩ := h1
  have hm : DecryptBy r.bob m := hstep.2.2 (prom_accBlk_has_accept b mid pt)
  have hcur := prom_currentRead_of_not_dirtyAt₂ interpretation hC.out.hpf hc hB hpre hpost hC.hmid
  have hq_pre := rcvHist_quietPre hpre
  have hrr_pre := quiet_pureCRecRel hq_pre hrec
  have hrole_pre := a2b_roleSnapshots_of_quietPre hpre hrole₀
  have hpost' : MovesFrom InvisibleNoEffect (m.next (runTraceMoves r (ms₀ ++ pre))) post := by
    rwa [TR.runTrace_append]
  have hrsi : PureTRRecordStateInv interpretation r S (pureTrSlots r) g (ms₀ ++ pre ++ [m])
      (fun q => if q = r.bob then some sm.state else none) :=
    quiet_trRecordStateInv_symm (rcvHist_quietPost hpost')
      (hrec'.elim id fun ⟨hab, _⟩ => absurd hab.symm hwf.1)
  have hrole_pair : ∀ (st₁ st₂ : TRState) (i j : Nat),
      ((runTraceMoves r (ms₀ ++ pre ++ [m])).at? i : Option PromStE) = some ⟨⟨r.bob, st₁⟩⟩ →
      ((runTraceMoves r (ms₀ ++ pre ++ [m])).at? j : Option PromStE) = some ⟨⟨r.bob, st₂⟩⟩ →
      st₁.initiator = st₂.initiator := fun st₁ st₂ i j h₁ h₂ => by
    have hrm : RoleSnapshots r (runTraceMoves r (ms₀ ++ pre ++ [m])) := by
      rw [TR.runTrace_snoc]; exact roleSnapshots_of_bobStartBy_or_decryptBy hwf.1 (Or.inr hm) hrole_pre
    rw [hrm r.bob st₁ i h₁, hrm r.bob st₂ j h₂]
  obtain ⟨rr₀, hrec_rr₀, _, hok₀⟩ := rcv_recRecvRkOk_entry_of_cRecRel hch₀ hrec
  have hbf : TR.SkippedInstallByteFresh interpretation S g r (ms₀ ++ pre) →
      TR.SkippedInstallByteFresh interpretation S g r (ms₀ ++ pre ++ [m]) := fun hBF => by
    cases m with
    | decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped =>
      exact RpkCli.Skr.skippedInstallByteFresh_decryptSkipped' interpretation S g r (ms₀ ++ pre)
        me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped hBF
    | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
      have hme : me = r.bob := hm; subst hme
      rcases hC.hmid with rfl | ⟨rngBytes, rfl, _⟩
      · exact prom_skippedInstallByteFresh_decrypt_noRatchet hB hpre hpost hBF
      · exact prom_skippedInstallByteFresh_decrypt_ratchet₂ hwf hC hB hpre hpost hcur hrr_pre
          hrole_pre hBF
    | _ => nomatch hm
  exact quiet_cHist (rcvHist_quietPost hpost')
    (rcvHist_snoc_of_parts hm (quiet_cHist hq_pre hch₀) hbf
      (rcvHist_store_of_inv hrsi hrole_pair
        (prom_recRecvRkOk_of_acceptOut hext.1 hrec_rr₀ hok₀ hC.out)))

/-! ## Residual seed facts (`prom_tieResid_at_clean`) -/

/-- Assembles the five residual seed facts consumed by `prom_rcvDecTie_at`. -/
theorem prom_tieResid_at_clean (interpretation : ExternInterpretation)
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} {blk : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g (ms₀ ++ (pre ++ m :: post)) (acc ++ blk))
    (hmp₀ : MatchedPrefix interpretation r S who g ms₀ acc)
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hrkAlias : A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc) :
    TR.TRRecvFreshAll r ms₀ ∧ TR.G1.G1cAttackerBuiltSeedExcl' interpretation r S g (ms₀ ++ pre) ∧
      TR.RecvDecStep.A2bCrossSeedExcl interpretation r S g (ms₀ ++ pre) acc ∧
      A2bSeedShapeEqRes interpretation r S g (ms₀ ++ pre) acc ∧
      A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc := by
  refine ⟨trRecvFreshAll_of_matchedPrefix interpretation hmp₀,
    rcv_abs_of_xplBlock interpretation hmp hB, rcv_hcross_pure interpretation (acc := acc), ?_,
    hrkAlias⟩
  intro p stateIdx st c c' t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt body
    hst _ _ hfind _ _ _ _ hsk _ hcons _ hsh
  have hreach : TR.G1.ReachableTrace (runTraceMoves r (ms₀ ++ pre)) := (a2b_modelRun_pre hB).2.2.1.1
  obtain ⟨_, _, _, st₀, c₀, _, _, _, _, _, _, hc₀_rk, _, hc₀_seed, _, _, hst₀, _, hdisj⟩ :=
    TR.RecvDecStep.skippedPkLineage_of_reachable hreach skIdx (st.sessionInfo p) msg.ratchetKey
      msg.counter seed_s rIdx_s srcIdx hsk
  exact (TR.RecvDecStep.a2b_sameOrigin_seed_eq_core interpretation S g hreach
    (TR.G1.Spine.recvLinkStored_of_reachable hreach)
    (fun h₁ h₂ hd => (TR.G1.trStateStoredAt_rk_eq_of_dhs_eq hreach h₁ h₂ hd).1)
    hst hfind hcons hsk hsh hst₀ hc₀_rk hc₀_seed
    (hdisj.imp id (Or.imp id fun ⟨_, _, hr, hi⟩ => ⟨hr, hi⟩))).1

/-! ## Record-state tie across all branches (`prom_rcvDecTie_at`) -/

section TieBranchLeaves
variable (hceh : ExternCryptoLawsHold interpretation) (hwf : ProtocolSetupWF r)
  (hS : S = compSemOf interpretation r)
  (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf
    sess sess' coins expected pt)
  (hsel : PromDecSelNoRatchet sess pf.inner mid coins)
  (g : Ghost) (ms₀ pre post : List Move)
  (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
  (hrole : RoleSnapshots r (runTraceMoves r (ms₀ ++ pre)))
  (hat : RecvDecStepAt.RecvAtFacts interpretation r S g (ms₀ ++ pre))
include hceh hwf hS hC hsel g ms₀ pre post hpre hrole hat

private theorem prom_not_decryptSkipped_of_binStep (blk : List MachineEvent)
    (p : Participant) (stateIdx msgIdx skIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ .decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped :: post) acc blk)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hacc : ∃ e ∈ blk, eventKind e = .accept)
    (hnocol : ∀ t, rcvMoveTerm (runTraceMoves r (ms₀ ++ pre))
        (.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped) = some t →
      ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t)
    (hcurR : RcvCurrentRead interpretation r S g (ms₀ ++ pre) pf.message
      (.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped))
    (hrr : PureTRRecordStateInv interpretation r S (pureTrSlots r) g (ms₀ ++ pre)
      (fun q => if q = p then some rec else none))
    (hX : A2bCrossSeedExcl interpretation r S g (ms₀ ++ pre) acc)
    (hA : A2bSeedShapeEqRes interpretation r S g (ms₀ ++ pre) acc)
    (hRk : A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc) : False := by
  let ms := ms₀ ++ pre
  obtain ⟨st, t, msg, seed_s, rIdx_s, srcIdx, _, _, pqSalt, _, hst, hmsg, hparse, hver,
      hsk, _, _, _, hmac_eq, _, _, hfind_s⟩ :=
    skippedHit_of_decryptSkipped (prom_hacc_vis hB hpre hpost hacc)
  have hrep := hcurR.2 t hmsg; have hnc := hnocol t hmsg
  obtain ⟨_, hp_mem, _, _, _, hks₀, hrel_sess, hpq_sess, hnd_wf⟩ :=
    prom_unpack_pre_state hrr hrole hst hcurR.1 hC.out.hcan_in
  have ⟨ci, rc, ck, _, _, hrc, hrc_key, hck, hle⟩ := hsel
  have htry := parsePreKeyWire_inner_tryFrom hC.out.hpf
  obtain ⟨c₀, hc₀, hidx_eq, hγ_c₁⟩ := a2b_modelChain_of_binChain hrel_sess hrc hck
  obtain ⟨hwire_t, hmac_t, _, hfld⟩ := hrep.2.2.2 msg hparse
  obtain ⟨_, hrk_m, _, hctr_m, _⟩ := hfld pf.inner htry
  have hctr_eq : UInt32.ofBitVec pf.inner.counter = msg.counter := UInt32.ext hctr_m.symm
  have hle' : c₀.index ≤ msg.counter := by
    rw [← hctr_eq]; show c₀.index.toBitVec ≤ pf.inner.counter; rw [hidx_eq]; exact hle
  have hc₀_mem := List.mem_of_getElem? hc₀
  have hrun := a2b_modelRun_pre hB
  obtain ⟨remIk, _, mkGen, newPqrState, pqrKey, _, hBase, hBr⟩ := prom_exec_branch_out hC.out
  obtain ⟨_, ck_adv, _, _, _, _, hFind, hNotLt, hJump, hAdv, hNext, hSet, hMkGen, hMac⟩ :=
    prom_br_noRatchet hBr (prom_nodup_rc hnd_wf.1) hsel
  have hst_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r ms
    (TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
  obtain ⟨_, _, c_e, _, seed_c, c', _, hc_e, _, _, htheir, _, _, hcons₀_bv, hSeedEq, hCntEq,
      _, _, _, _, _⟩ :=
    stateRel_and_consumeMessageKey_of_existing_tr interpretation S g hrel_sess
      (nodup_ratchetKey_of_stateRel_tr hrel_sess hnd_wf.1)
      ((trStateRkCkIk_of_getLocalState hrun hst).recv_ck_len interpretation S g hwf hB.1.1)
      (gamma_litOf interpretation S g newPqrState) hFind hNotLt hJump hAdv hNext hSet
  have hγ_c_e : gamma interpretation S g c_e.ratchetKey = pf.inner.senderRatchetKey.bytes.toList := by
    rw [htheir]; simp [vec32, hat.lens st hst_avail c_e (List.mem_of_getElem? hc_e)]
  have hce_eq : c_e = c₀ := a2b_recvChain_eq_of_gamma hrel_sess hnd_wf.1 (List.mem_of_getElem? hc_e)
    hc₀_mem (by rw [hγ_c_e, hγ_c₁, hrc_key])
  subst hce_eq
  have hcons : consumeMessageKey c_e msg.counter = some (seed_c, c') := hctr_eq ▸ hcons₀_bv
  have hseq : seed_s = seed_c :=
    Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_seedEq_of_crossSeed_and_shapeRes
      hceh hS hrun hX hA hRk hst hcurR.1 (g_rw := promGhost rec sess) hrel_sess hnd_wf.1 hver
      hc₀_mem hrep hparse hnc hsk hmac_eq hfind_s (hγ_c_e.trans hrk_m.symm) hcons htry hpq_sess
      hks₀ hBase.hRem hMkGen hSeedEq hCntEq hMac hBase.hSpqr
  have hr := skippedSeed_ne_chainSeed hrun p stateIdx st c_e msg.counter seed_c c' skIdx
    msg.ratchetKey msg.counter seed_s rIdx_s srcIdx hst hc₀_mem hcons hsk hseq
  have hlog : (runTraceMoves r ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter seed_s c_e.rIdx srcIdx)
      skIdx := by rw [← hr, DY.Trace.EventLoggedAt_eq_1]; exact hsk
  exact UInt32.not_lt.mpr hle'
    (((hat.fresh p stateIdx st hp_mem hst hcurR.1).1.1 c_e hc₀_mem).2 _ _ _ _ _ hlog)

private theorem prom_tieA_leaf (sent : List HwBytes) (stateIdx msgIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (wrapped : Bool)
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ .decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc
      (promAccBlk b mid pt))
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hcurR : RcvCurrentRead interpretation r S g (ms₀ ++ pre) pf.message
      (.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    (hrr : PureTRRecordStateInv interpretation r S (pureTrSlots r) g (ms₀ ++ pre)
      (fun q => if q = r.bob then some rec else none))
    (hns : TRNsBound r (ms₀ ++ pre) sent) :
    PureTRRecordStateInv interpretation r S (pureTrSlots r) g
        (ms₀ ++ pre ++ [.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = r.bob then some sm.state else none) ∧
      TRNsBound r (ms₀ ++ pre ++ [.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) sent := by
  have hsel' := hsel
  obtain ⟨-, -, -, hmid, -, -, -, -, -⟩ := hsel'; subst hmid
  obtain ⟨st, t, msg, c, c', seed, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse, hver, _,
      hfind, _, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
    noRatchet_of_matched (a2b_block_vis hB hpre hpost) (prom_accBlk_nil_no_rng b pt)
      (prom_accBlk_has_accept b [] pt)
  have hrun := a2b_modelRun_pre hB; have hrep := hcurR.2 t hmsg
  have htry := parsePreKeyWire_inner_tryFrom hC.out.hpf
  obtain ⟨_, hp_mem, _, _, hsk_pre₀, hks₀, hrel_sess, hpq_sess, hnd_sess⟩ :=
    prom_unpack_pre_state hrr hrole hst hcurR.1 hC.out.hcan_in
  obtain ⟨_, _, _, newPqrState, pqrKey, _, hBase, hBr⟩ := prom_exec_branch_out hC.out
  obtain ⟨_, _, ck_next, _, _, _, hFind, hNotLt, hJump, hAdv, hNext, hSet, _, _⟩ :=
    prom_br_noRatchet hBr (prom_nodup_rc hnd_sess.1) hsel
  have hspqr'_eq : spqr' =
      ({ st := st.spqr, msg := msg.pqRatchet } : DY.Spqr.RecvState.SubF DY.Bytes).pack :=
    DY.Spqr.spqrRecv_state _ _ _ _ hspqr
  have hspqr'_gam : gamma interpretation S g spqr' = newPqrState := by
    rw [hspqr'_eq]
    exact (spqrRecv_step_gamma_state_and_key interpretation hceh r S hS g (ms₀ ++ pre) pf.message st
      (promGhost rec sess) t msg pf.inner newPqrState pqrKey hpq_sess hrep hparse htry
      hBase.hSpqr).1
  have hst_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r (ms₀ ++ pre)
    (TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
  obtain ⟨ci₀, ch, c₀, mks', seed₀, c₀', hch0, hc0, _, hsrk0, htheir, _, _,
      hcons₀_bv, _, _, _, _, hR2Eq, hRel_c, hMks'⟩ :=
    stateRel_and_consumeMessageKey_of_existing_tr interpretation S g hrel_sess
      (nodup_ratchetKey_of_stateRel_tr hrel_sess hnd_sess.1)
      ((trStateRkCkIk_of_getLocalState hrun hst).recv_ck_len interpretation S g hwf hB.pre.1)
      hspqr'_gam hFind hNotLt hJump hAdv hNext hSet
  obtain ⟨_, hrk_m, _, hctr_m, _⟩ := (hrep.2.2.2 msg hparse).2.2.2 pf.inner htry
  have hγ_c₀_rk : gamma interpretation S g c₀.ratchetKey = pf.inner.senderRatchetKey.bytes.toList := by
    rw [htheir]; simp [vec32, hat.lens st hst_avail c₀ (List.mem_of_getElem? hc0)]
  have hfind' := hfind; unfold findRecvChain at hfind'
  have hc_mem : c ∈ st.recv := List.mem_of_find?_eq_some hfind'
  have hc_rk : c.ratchetKey = msg.ratchetKey := by simpa using List.find?_some hfind'
  cases a2b_recvChain_eq_of_gamma hrel_sess hnd_sess.1 (List.mem_of_getElem? hc0) hc_mem
    (by rw [hγ_c₀_rk, hc_rk, hrk_m])
  have hctr_eq : UInt32.ofBitVec pf.inner.counter = msg.counter := UInt32.ext hctr_m.symm
  have hcons_eq : some (seed₀, c₀') = some (seed, c') := hcons₀_bv.symm.trans (hctr_eq ▸ hcons)
  injection hcons_eq with hpair; injection hpair with hs hc'; cases hs; cases hc'
  have hRcs' : sess'.state.receiverChains = sess.state.receiverChains.set ci₀
      { ch with chainKey := some ck_next, messageKeys := mks' } := by
    rw [hBase.hsess', hBase.hSt', hR2Eq]; rfl
  have hrel' : StateRel interpretation S g
      { st with recv := setRecvChain st.recv c', spqr := spqr' } (sessionToRecordRec sess') :=
    stateRel_of_decrypt_update_tr (by rw [hR2Eq]) (by rw [hR2Eq]) (by rw [hR2Eq])
      (hBase.hsess'.trans hBase.hSt') hRel_c
  have hSub_c' : ∀ c_k ∈ (sessionToRecordRec sess').current.receiverChains, ∀ k ∈ c_k.messageKeys,
      (∃ c_old ∈ (sessionToRecordRec sess).current.receiverChains,
        c_old.senderRatchetKey = c_k.senderRatchetKey ∧ k ∈ c_old.messageKeys) ∨
      (c_k.senderRatchetKey = serializedKey (gamma interpretation S g msg.ratchetKey) ∧
        ∃ j < msg.counter.toNat - c.index.toNat,
          UInt32.ofBitVec k.1 = c.index + UInt32.ofNat j ∧ UInt32.ofBitVec k.1 ≠ msg.counter ∧
          k.2 = gamma interpretation S g (kdfCk (chainKeyAt c.chainKey j)).2) := by
    intro c_k hc_k k hk
    simp only [sessionToRecordRec, sessionToSessionRec, hRcs', List.mem_map] at hc_k
    rcases hc_k with ⟨rc', hrc', rfl⟩
    simp only [receiverChainToChainRec, List.mem_map] at hk; rcases hk with ⟨mk, hmk, rfl⟩
    rcases LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey.mem_set_or sess.state.receiverChains ci₀
        { ch with chainKey := some ck_next, messageKeys := mks' } rc' hrc' with rfl | hrc_old
    · rcases hMks' mk hmk with hmk_old | ⟨j, hjLt, _, hjU32, hjNe, hjSeed, _⟩
      · exact Or.inl ⟨receiverChainToChainRec ch,
          by simp only [sessionToRecordRec, sessionToSessionRec]
             exact List.mem_map_of_mem (List.mem_of_getElem? hch0),
          rfl, by simp only [receiverChainToChainRec, List.mem_map]; exact ⟨mk, hmk_old, rfl⟩⟩
      · exact Or.inr ⟨by show ch.senderRatchetKey.serialize = _; rw [hsrk0, hrk_m]; rfl,
          j, hctr_eq ▸ hjLt, hjU32, hctr_eq ▸ hjNe, hjSeed⟩
    · exact Or.inl ⟨receiverChainToChainRec rc',
        by simp only [sessionToRecordRec, sessionToSessionRec]; exact List.mem_map_of_mem hrc_old,
        rfl, by simp only [receiverChainToChainRec, List.mem_map]; exact ⟨mk, hmk, rfl⟩⟩
  have htr := a2b_runTrace_decrypt_noRatchet (wrapped := wrapped) hst hmsg hparse hver hfind hcons
    hspqr hpqSalt hmac_eq hdec
  exact ⟨a2b_trRecordStateInv_decTail_single hp_mem htr (recordBytes_of_promAcceptOut hC.out).symm
    ((stateRel_sessionToRecordRecPending_iff ..).mpr hrel')
    (a2b_skippedOk_existing_decTail hrun.2.2.1.1 (hat.fresh r.bob stateIdx st hp_mem hst hcurR.1).1
      hc_mem hc_rk hcons htr hsk_pre₀ hSub_c')
    hC.out.hcanon_out hks₀
    (nodup_and_lt_of_existing_tr hFind hNotLt hAdv hNext hSet (by rw [hBase.hsess', hBase.hSt'])
      hnd_sess),
    a2b_trNsBound_decTail hns hst htr⟩

end TieBranchLeaves

/-- Re-establishes `PureTRRecordStateInv` and `TRNsBound` at a single explanation
`(g, ms₀, pre, mv, post)` of an accepting promote call, given the residual seed facts. -/
theorem prom_rcvDecTie_at
    (hceh : ExternCryptoLawsHold interpretation)
    (hwf : ProtocolSetupWF r) (hS : S = compSemOf interpretation r)
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt)
    (hsel : PromDecSelSkipped sess pf.inner mid coins ∨ PromDecSelNoRatchet sess pf.inner mid coins ∨
      PromDecSelRatchetDH sess pf.inner mid coins)
    (g : Ghost) (ms₀ pre : List Move) (mv : Move) (post : List Move)
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ mv :: post) acc (promAccBlk b mid pt))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) (hdec : DecryptBy r.bob mv)
    (hpost : MovesFrom InvisibleNoEffect (mv.next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hch₀ : CHistBy interpretation r S g ms₀)
    (hnocol : ∀ t, rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) mv = some t →
      ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t)
    (hcurR : RcvCurrentRead interpretation r S g (ms₀ ++ pre) pf.message mv)
    (hrel : PureCRecRel interpretation r S g (ms₀ ++ pre) r.bob rec)
    (hns : TR.TRNsBound r (ms₀ ++ pre) e'.sent)
    (hfresh : TR.TRRecvFreshAll r ms₀)
    (hX : TR.RecvDecStep.A2bCrossSeedExcl interpretation r S g (ms₀ ++ pre) acc)
    (hA : A2bSeedShapeEqRes interpretation r S g (ms₀ ++ pre) acc)
    (hRk : A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc) :
    TR.PureTRRecordStateInv interpretation r S (pureTrSlots r) g (ms₀ ++ pre ++ [mv])
        (fun q => if q = r.bob then some sm.state else none) ∧
      TR.TRNsBound r (ms₀ ++ pre ++ [mv]) e'.sent := by
  have hrole := a2b_roleSnapshots_of_quietPre hpre hch₀.2
  have hq := a2b_quietPre hpre
  obtain ⟨hlen, hlow, hbf, hh⟩ := quiet_cHist hq hch₀.1
  have hat : RecvDecStepAt.RecvAtFacts interpretation r S g (ms₀ ++ pre) :=
    ⟨hlen, hlow, hbf, hh, a2b_trRecvFreshAll_of_quietExt hq hfresh⟩
  have hacc := prom_accBlk_has_accept b mid pt
  have htry := parsePreKeyWire_inner_tryFrom hC.out.hpf
  have hrr : PureTRRecordStateInv interpretation r S (pureTrSlots r) g (ms₀ ++ pre)
      (fun q => if q = r.bob then some rec else none) :=
    hrel.elim id fun ⟨hab, _⟩ => absurd hab.symm hwf.1
  cases mv
  case decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
    have hme : me = r.bob := hdec; subst hme
    rcases hsel with ⟨ci, rc, ck, rfl, _, hrc, hrc_key, hck, hlt⟩ | hnr | hdh
    · exact (a2b_not_decrypt_of_binSkip interpretation r S g ms₀ pre post acc _ r.bob stateIdx
        msgIdx pqIdx spqrMsgIdx wrapped rec pf.message hB hpre hpost (prom_accBlk_nil_no_rng b pt)
        hacc hcurR hrr hrole (promGhost rec sess) pf.inner ci rc ck hC.out.hcan_in htry hrc hrc_key
        hck hlt).elim
    · exact prom_tieA_leaf hceh hwf hS hC hnr g ms₀ pre post hpre hrole hat e'.sent stateIdx
        msgIdx pqIdx spqrMsgIdx wrapped hB hpost hcurR hrr hns
    · obtain ⟨_, r2, _, newPqrState, pqrKey, st', hBase, hBr⟩ := prom_exec_branch_out hC.out
      obtain ⟨rngBytes, ck, ck_adv, ck_next, r1, r_adv, hmid, hrng_len, _, hFind, hDh, hNotLt,
          hJump, hAdv, hNext, hSet, _, _⟩ := prom_br_ratchetDH hBr hdh
      subst hmid
      have hrng_blk : .rng rngBytes ∈ promAccBlk b [.rng rngBytes] pt := by simp [promAccBlk]
      obtain ⟨hRng, st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
          hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
        ratchet_of_matched (a2b_block_vis hB hpre hpost) hrng_blk
          (prom_accBlk_has_accept b [.rng rngBytes] pt)
      have hrun := a2b_modelRun_pre hB
      have hJump' : (pf.inner.counter - ck.index).toNat ≤
          CryptoGames.LibsignalSession.maxForwardJumps := by
        obtain ⟨_, _, _, _, _, _, _, hr1⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
        rwa [hr1] at hJump
      exact a2b_tieB_ratchet_tail_of_steps
        interpretation hceh r hwf S hS g (ms₀ ++ pre) e'.sent r.bob stateIdx msgIdx pqIdx
        spqrMsgIdx wrapped rec pf.message rngBytes sm.state sess sess' pf.inner newPqrState pqrKey
        st t msg c' seed spqr' key pqSalt ptTerm ck ck_adv ck_next r1 r_adv r2 st'
        hRng hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
        hrun.2.2.1.1 hrun hB.pre.1 hcurR.1 (hcurR.2 t hmsg) hrr hns hrole hat
        hC.out.hcan_in hrng_len htry hFind hDh hNotLt hJump' hAdv hNext hSet hBase.hSpqr
        hBase.hSt' hBase.hsess' (fun _ => (recordBytes_of_promAcceptOut hC.out).symm)
        hC.out.hcanon_out
  case decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped =>
    have hme : me = r.bob := hdec; subst hme
    rcases hsel with hsk | hnr | ⟨rngBytes, rfl, _, _, _⟩
    · obtain ⟨st, t, msg, seed, rIdx, srcIdx, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse, hver,
          hsk', hunused, hspqr, hpqSalt, hmac_eq, hdec, _, hfind⟩ :=
        skippedHit_of_decryptSkipped (prom_hacc_vis hB hpre hpost hacc)
      obtain ⟨_, _, _, _, _, _, _, _, hnd_sess⟩ :=
        prom_unpack_pre_state hrr hrole hst hcurR.1 hC.out.hcan_in
      obtain ⟨_, r2, mkGen, newPqrState, pqrKey, st', hBase, hBr⟩ := prom_exec_branch_out hC.out
      obtain ⟨_, _, _, _, _, hTake, _⟩ := prom_br_skipped hBr (prom_nodup_rc hnd_sess.1) hsk
      exact a2b_tieB_skip_tail_of_steps
        interpretation hceh r S hS g (ms₀ ++ pre) (fun q => if q = r.bob then some rec else none)
        e'.sent hrr hns hrole hat r.bob stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped
        st t msg seed rIdx srcIdx spqr' key pqSalt ptTerm
        hst hcurR.1 hmsg hparse hver hsk' hunused hspqr hpqSalt hmac_eq hdec hfind
        rec pf.message sm.state sess sess' (TR.RecvDecStep.sessionToRecordRecPending sess')
        pf.inner r2 mkGen newPqrState pqrKey st' (by simp only [↓reduceIte]) (hcurR.2 t hmsg)
        hC.out.hcan_in htry hTake hBase.hSpqr hBase.hSt' hBase.hsess'
        (recordBytes_of_promAcceptOut hC.out).symm
        (stateRel_sessionToRecordRecPending_iff _ _ _ _ _).mpr rfl hC.out.hcanon_out
    · exact (prom_not_decryptSkipped_of_binStep hceh hwf hS hC hnr g ms₀ pre post hpre hrole hat _
        r.bob stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped hB hpost hacc hnocol hcurR hrr hX hA
        hRk).elim
    · exact (a2b_not_decryptSkipped_of_rng interpretation r S g ms₀ pre post acc _ r.bob stateIdx
        msgIdx skIdx pqIdx spqrMsgIdx wrapped hB hpre hpost hacc
        ⟨.rng rngBytes, by simp [promAccBlk], rfl⟩).elim
  all_goals exact hdec.elim

end PromTieAll

namespace TR.RecvDecStep

abbrev a2b_memo_mem_computeMac_seed :=
  @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_memo_mem_computeMac_seed
abbrev a2b_self_memo_of_hmac :=
  @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_self_memo_of_hmac
abbrev a2b_consume_seed_hmac :=
  @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_consume_seed_hmac
abbrev a2b_skippedSeed_hmac :=
  @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_skippedSeed_hmac

end TR.RecvDecStep

end Symbolic.Swarm.CREF.CliPure
