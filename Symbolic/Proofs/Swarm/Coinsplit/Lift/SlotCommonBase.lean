/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DY.ALaCarte.Basic
import DY.Actions.ProtocolEvent
import DY.Bytes.Basic
import DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.A2bSameOriginPure
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoBPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendCoinsBridge
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.PromDecTiePure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2Pure
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.Coinsplit.Probe.P3SuffixExcuses
import Symbolic.Proofs.Swarm.SharedHelpers

/-!
# Shared Cut-Polymorphic CLI Slot Helpers and Bridge C (`SlotCommonBase`)

Factors out `ExplainsCli` prefix splitting, unified exit-1 `CliLiveAtCli` stepping,
Bridge C (ratchet vs. no-ratchet decrypt collision extraction), reselection non-collision,
and `τ₂ = mid ++ [.accept out]` cut-pinning proofs across the CLI slot modules.
-/

public section

set_option autoImplicit false

open scoped Symbolic.Swarm.CREF
open CryptoGames.LibsignalSession (GhostState SignalMessage)
open CryptoVerification.E2E (PEParams RecordExtras)
open CryptoVerification.SignalSession (PqParty)
open Symbolic.Swarm.CREF (AcceptCollision InvisibleNoEffect MovesFrom PureCRel XplBlock compSemOf
  isReadMove matchedPrefix_prefix_reachable matchedPrefix_split rcvMoveTerm xpl_accept_by
  xpl_exposures_kind xpl_forall₂_mem_left xpl_forall₂_mem_right xpl_head_entry
  xpl_kind_of_matches xpl_oneMove xpl_recvHeadKind xpl_vis_eq)
open Symbolic.Swarm.CREF.Cli (interpOfParams pqSession)
open Symbolic.Swarm.CREF.CliPure (rcvMoveTerm_of_decryptMsgIdx_some)
open Symbolic.Swarm.Coinsplit.Lift (BinarySessionDecryptOk CliLiveAtCli explainsCli_toClean)

namespace Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase

cref_hide_foreign_instances
cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open Proofs.libsignal.Hooks2 (cryptoOf')
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureDrawsCoins)
open Symbolic.Swarm.Coinsplit.S1 (NoAdjRng callStarts_eq_of_coinSplit coinSplit_append_cons_nonRng
  coinSplit_blk_of_draw coinSplit_drop_rng coinSplit_tail_of_draw noAdjRng_append_pair_rng)
open Symbolic.Swarm.Coinsplit.Lift (GoodStepCut)
open Symbolic.Swarm.Coinsplit.Lift.L02 (outcomeFaithfulCli_of_goodExit0Cut bridgeB_quiet_fail)
open Symbolic.Swarm.Coinsplit.P3 (acceptsViaCli_iff_two_mids
  accepted_recv_blk_dichotomy_of_rngLengths)
open CryptoGames.HMAC (keyToBytes32)

/-! ## `ExplainsCli`, `MovesFrom`, and Unified Exit-1 Step Helpers -/

theorem invisible_vis_nil :
    ∀ (δ : List Move) (tr : _root_.DY.ExecTrace),
      MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = []
  | [], _, _ => rfl
  | m :: δ, tr, ⟨⟨hv, _⟩, hδ⟩ => by
    rw [runMoves_cons_snd, hv, invisible_vis_nil δ (m.next tr) hδ, List.nil_append]

theorem explainsCli_prefix_of_split {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {σ_pre blk_cli τ_pre blk' : List MachineEvent} {g : Ghost} {ms : List Move}
    (hcs_pre : CoinSplit σ_pre τ_pre)
    (hhead : ∀ e ∈ blk'.head?, eventKind e = .recv ∨ eventKind e = .pt)
    (hex : ExplainsCli interp r S who ok (σ_pre ++ blk_cli) (τ_pre ++ blk') g ms)
    (hnrc : ¬ ReadCollision interp r S g ms (τ_pre ++ blk')) :
    ∃ ms₀ δ,
      ms = ms₀ ++ δ ∧
      ExplainsCli interp r S who ok σ_pre τ_pre g ms₀ ∧
      Clean interp r S who ok g ms₀ τ_pre ∧
      Clean interp r S who ok g (ms₀ ++ δ) (τ_pre ++ blk') ∧
      XplBlock interp r S who g ms₀ δ τ_pre blk' := by
  have hc_ext : Clean interp r S who ok g ms (τ_pre ++ blk') := explainsCli_toClean hex hnrc
  obtain ⟨ms₀, δ, rfl, hpre, hmatch⟩ :=
    matchedPrefix_split hc_ext.matched hhead (matchedPrefix_prefix_reachable hc_ext.matched)
  have hc₀ : Clean interp r S who ok g ms₀ τ_pre :=
    clean_prefix hpre.2.2.2.2.2.length_eq hc_ext
  have hex₀ : ExplainsCli interp r S who ok σ_pre τ_pre g ms₀ :=
    ⟨hcs_pre, hpre,
      _root_.Symbolic.Proofs.Swarm.SharedHelpers.outcomeFaithfulCli_prefix hex.2.2.1 hc₀.1.2,
      _root_.Symbolic.Proofs.Swarm.SharedHelpers.rngLengthsFaithfulCli_prefix hex.2.2.2⟩
  exact ⟨ms₀, δ, rfl, hex₀, hc₀, hc_ext, ⟨hpre, hc_ext.matched.2.1, hmatch⟩⟩

theorem explainsCli_clean_split_recv {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {σ_pre σ₂ τ' : List MachineEvent} {w : HwBytes} {g' : Ghost} {ms' : List Move}
    (hex' : ExplainsCli interp r S who ok (σ_pre ++ (.recv w :: σ₂)) τ' g' ms')
    (hnrc' : ¬ ReadCollision interp r S g' ms' τ') :
    ∃ τ'_pre τ₂ ms'_pre δ,
      τ' = τ'_pre ++ (.recv w :: τ₂) ∧
      ms' = ms'_pre ++ δ ∧
      CoinSplit σ_pre τ'_pre ∧
      CoinSplit σ₂ τ₂ ∧
      ExplainsCli interp r S who ok σ_pre τ'_pre g' ms'_pre ∧
      Clean interp r S who ok g' ms'_pre τ'_pre ∧
      Clean interp r S who ok g' (ms'_pre ++ δ) (τ'_pre ++ (.recv w :: τ₂)) ∧
      XplBlock interp r S who g' ms'_pre δ τ'_pre (.recv w :: τ₂) := by
  obtain ⟨τ'_pre, τ₂, rfl, hcs_pre, hcs₂⟩ :=
    coinSplit_append_cons_nonRng (by simp [eventKind]) hex'.1
  have hhead : ∀ e ∈ (MachineEvent.recv w :: τ₂).head?,
      eventKind e = .recv ∨ eventKind e = .pt := fun e he => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he; exact Or.inl rfl
  obtain ⟨ms'_pre, δ, rfl, hex_pre, hc_pre, hc_ext, hB⟩ :=
    explainsCli_prefix_of_split hcs_pre hhead hex' hnrc'
  exact ⟨τ'_pre, τ₂, ms'_pre, δ, rfl, rfl, hcs_pre, hcs₂, hex_pre, hc_pre, hc_ext, hB⟩

/-- Unified exit-1 `CliLiveAtCli` preservation across a `[e₀, .rng coins]` failing CLI call block
(where `e₀` is `.recv w` or `.pt pt`), combining `L02.outcomeFaithfulCli_of_goodExit0Cut` and
`L02.bridgeB_quiet_fail`. -/
theorem exit1_cliLiveAtCli {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t t' : CliTurn} {accepted : List HwBytes} {σ_pre blk_cli : List MachineEvent}
    {e₀ : MachineEvent} {coins : HwBytes}
    (hwf : ProtocolSetupWF r) (hlive : CliLiveAtCli interp' r S who ok t accepted σ_pre)
    (hblk : blk_cli = [e₀, .rng coins])
    (he₀ : (∃ w, e₀ = .recv w) ∨ (∃ pt, e₀ = .pt pt))
    (hok : ok (callStarts σ_pre).length = false)
    (hlr : t'.leakRecords r = t.leakRecords r) (hsent : t'.sent = t.sent)
    (hopk : t'.opkUsed r = t.opkUsed r)
    (hwit : ∀ τ₀ g₀ ms₀, ExplainsCli interp' r S who ok σ_pre τ₀ g₀ ms₀ →
      ¬ ReadCollision interp' r S g₀ ms₀ τ₀ →
      PureCRel interp' r S who ok (t.leakRecords r) t.sent accepted τ₀ →
      ok (callStarts τ₀).length = false →
      ∃ g₁ ms₁ δ₁,
        (ms₁ = ms₀ ∨ ms₁ = Symbolic.Swarm.CREF.Sanitize.sanitizeMoves (setupTrace r) ms₀) ∧
        (∀ ts < (runTraceMoves r ms₀).length, ∀ sz, g₁.σ ts sz = g₀.σ ts sz) ∧
        Clean interp' r S who ok g₁ (ms₁ ++ δ₁) (τ₀ ++ [e₀])) :
    CliLiveAtCli interp' r S who ok t' accepted (σ_pre ++ blk_cli) := by
  have he₀_k : eventKind e₀ = .recv ∨ eventKind e₀ = .pt := by
    rcases he₀ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have he₀_nr : eventKind e₀ ≠ .rng := by rcases he₀_k with h | h <;> simp [h]
  obtain ⟨τ₀, g₀, ms₀, hex₀, hnrc₀⟩ := hlive.witness
  obtain ⟨hrel₀, _⟩ := hlive.cutRel τ₀ ⟨g₀, ms₀, hex₀, hnrc₀⟩
  have hok₀ : ok (callStarts τ₀).length = false := by
    rw [← congrArg List.length (callStarts_eq_of_coinSplit hex₀.1)]; exact hok
  obtain ⟨g₁, ms₁, δ₁, hms₁, hg₁, hcl₁⟩ := hwit τ₀ g₀ ms₀ hex₀ hnrc₀ hrel₀ hok₀
  have hcs_blk : CoinSplit blk_cli [e₀] := hblk ▸ coinSplit_drop_rng he₀_nr
  have hgood : GoodStepCut ok (callStarts τ₀).length [e₀] := by
    rcases he₀ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .callRecvFail hok₀
    · exact .callSendFail (by simp) hok₀
  have ⟨hex₁, hnrc₁⟩ := outcomeFaithfulCli_of_goodExit0Cut hex₀ hcs_blk hgood hms₁ hg₁ hcl₁
  refine ⟨hblk ▸ noAdjRng_append_pair_rng hlive.noAdjRng he₀_nr,
    ⟨τ₀ ++ [e₀], g₁, ms₁ ++ δ₁, hex₁, hnrc₁⟩, fun τ' ⟨g', ms', hex', hnrc'⟩ => ?_⟩
  rw [hblk] at hex'
  obtain ⟨τ'_pre, τ₂, rfl, hcs_pre, hcs₂⟩ := coinSplit_append_cons_nonRng he₀_nr hex'.1
  have hhead : ∀ e ∈ (e₀ :: τ₂).head?, eventKind e = .recv ∨ eventKind e = .pt := fun e he => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he; subst he; exact he₀_k
  obtain ⟨ms'_pre, _, _, hex'_pre, hc'_pre, _, _⟩ :=
    explainsCli_prefix_of_split hcs_pre hhead hex' hnrc'
  obtain ⟨hrel_pre, hopk_pre⟩ := hlive.cutRel τ'_pre ⟨g', ms'_pre, hex'_pre, hc'_pre.2⟩
  have hok_pre : ok (callStarts τ'_pre).length = false := by
    rw [← congrArg List.length (callStarts_eq_of_coinSplit hcs_pre)]; exact hok
  rw [hlr, hsent, hopk]
  exact bridgeB_quiet_fail hwf he₀_k
    (.keep (fun _ h => he₀_nr (by rw [h]; rfl)) hcs₂) hok_pre hrel_pre hopk_pre

/-! ## Bridge C: Ratchet vs. No-Ratchet Decrypt Collision Bridges -/

section BridgeC

open Symbolic.Swarm
open Symbolic.Swarm.COMPOSED.CompRatchet (CompChainRootFrom1 CompRecvChainScheduleOK CompSessionAt
  compScheduleInv_reachable consumeMessageKey_compSchedule)
open Symbolic.Swarm.CREF.TR (PureTRRecordStateInv TRRecvFreshAll)
open Symbolic.Swarm.CREF.TR.FreshSigma (at?_eq_some_of_getLocalState_some updateFreshAt
  stampsLt_createChain stampsLt_spqrRecvKey_pack stampsLt_consumeMessageKey stampsLt_trMsgKeys
  stampsLt_computeMac gamma_updateFreshAt_of_stampsLt)
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)
open Symbolic.Swarm.CREF.TR.RecvHistStep2 (mem_availableStates_of_at?)
open Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet (QuietExt quietExt_of_movesFrom quiet_pureCRecRel)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (a2b_currentSnapshot_unique_of_role
  a2b_consume_seed_hmac a2b_skippedSeed_hmac a2b_memo_mem_computeMac_seed a2b_self_memo_of_hmac
  compChainRootFrom1_depth_eq_of_shape_eq shape_chainKeyAt_inj' shape_kdfCk_snd_inj'
  compSessionAt_same_sinfo_eq spqrRecv_step_gamma_state_and_key)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open _root_.DY.Libsignal.TripleRatchet (TRState TRSignalMsg RecvChain TREvent messageVersion
  parseTrSignalMsg findRecvChain recvChainFor consumeMessageKey computeMac trMsgKeys kdfCk
  chainKeyAt hmac isCurrentSnapshot)
open _root_.DY.PersistentLocalState (getLocalState)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.E2E.RecordX
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)
open Symbolic.Swarm.CREF
open Symbolic.Swarm.CREF.CliPure hiding pureDrawsCoins
open Symbolic.Swarm.CREF.Cli

section BridgeCHelpers
variable {interp interp' : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
  {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
  {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
  {g g₁ : Ghost} {ms ms₁ : List Move} {me : Participant}

private theorem binarySessionDecryptOk_tryDecryptW
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras} {g_st : GhostState HwBytes}
    {w inner_wire out : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    (hagree : ModelAgree interp P)
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_st w inner_wire out inner rc) :
    let interp' := interpOfParams interp P
    ∃ (msgType : MessageType) (s' : SessionState HwBytes),
      Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
        Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
        (encodeRecordUnderExtras (fun _ => x) g_st) (pqSession x g_st) ∧
      Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW
        (cryptoOf' interp') (interpW interp') (pureSpqr (spqrModelOf interp'))
        ((pqxdhSessionParams P).expectedAddrs g_st.party)
        inner msgType rc (pqSession x g_st).state = (.ok out, s') := by
  intro interp'; obtain ⟨_, _, hwfSt, hsess, _, _, _, htry, hcases⟩ := hbin
  have hb := modelHookBridge_interpOfParams hagree
  have hcan_q := recordCanonical_Q_of_wfPq hwfSt hsess
  rcases hcases with ⟨rfl, hmod⟩ | ⟨q, hparse_w, rfl, _, hmod⟩
  · unfold pqRecvWhisperModel pqxdhSessionDecryptModel at hmod
    rw [hsess, htry] at hmod; dsimp only at hmod
    rcases hdec : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
        ((pqxdhSessionParams P).expectedAddrs g_st.party) inner .whisper rc g_st.session with
        ⟨err | pt0, s'⟩
    · rw [hdec] at hmod; cases err <;> simp at hmod
    · rw [hdec] at hmod; dsimp only at hmod
      rcases hk : s'.remoteIdentity with _ | _ <;> simp only [hk] at hmod
      · cases hmod
      · split_ifs at hmod; · simp at hmod
        simp only [Option.some.injEq, Prod.mk.injEq] at hmod; rcases hmod with ⟨_, rfl⟩
        exact ⟨.whisper, s', hcan_q,
          (tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge hb _ _ _ _ _).symm.trans hdec⟩
  · obtain ⟨s', _, _, hdec, _⟩ := pqRecvMatchingFieldsModel_ok_inv hmod
    unfold parsePreKeyWire at hparse_w; cases w with | nil => simp at hparse_w | cons _ _ =>
      dsimp only at hparse_w; split at hparse_w
      · obtain ⟨_, _, htry_q, _⟩ := parsePreKey_some_inv hparse_w
        have hinner_eq : q.inner = inner := by rw [htry] at htry_q; exact (Except.ok.inj htry_q).symm
        rw [hinner_eq] at hdec
        exact ⟨.preKey, s', hcan_q,
          (tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge hb _ _ _ _ _).symm.trans hdec⟩
      · simp at hparse_w

private theorem cNew_consume_root {stateIdx₀ ts : Nat} {st₀ : TRState} {msg : TRSignalMsg}
    {seed_mod : _root_.DY.Bytes} {c_mod' : RecvChain}
    (hreach : (runTraceMoves r ms₁).Reachable _root_.DY.Libsignal.Composed.reachability)
    (hst₀ : ((getLocalState me stateIdx₀ : _root_.DY.Traceful TRState).run
      (runTraceMoves r ms₁)).1 = some st₀)
    (hcons_mod : consumeMessageKey (trDhRatchetState st₀ msg.ratchetKey ts).2 msg.counter =
      some (seed_mod, c_mod')) :
    ∃ doneIdx ikm dh₁ ck₀_mod,
      CompSessionAt (runTraceMoves r ms₁) (st₀.sessionInfo me) doneIdx ikm dh₁ ∧
      (∀ c ∈ st₀.recv, CompRecvChainScheduleOK dh₁ ikm st₀.initiator st₀.rIdx c) ∧
      CompChainRootFrom1 dh₁ ikm (st₀.rIdx + 1) ck₀_mod ∧
      seed_mod = (kdfCk (chainKeyAt ck₀_mod msg.counter.toNat)).2 := by
  obtain ⟨hpos₀, _, _, ⟨doneIdx, ikm, dh₁, hs_c, hrk₀, _, hrecv_c⟩, _⟩ :=
    (compScheduleInv_reachable hreach).stateOK me st₀ stateIdx₀ (at?_eq_some_of_getLocalState_some hst₀)
  have hcNew : CompRecvChainScheduleOK dh₁ ikm st₀.initiator (st₀.rIdx + 2)
      (trDhRatchetState st₀ msg.ratchetKey ts).2 :=
    ⟨by dsimp [trDhRatchetState]; omega, by dsimp [trDhRatchetState]; omega,
      by dsimp [trDhRatchetState]; omega, _,
      CompChainRootFrom1.of_step_pos hpos₀ hrk₀ msg.ratchetKey st₀.dhs, rfl⟩
  obtain ⟨_, _, _, _, _, ck₀_mod, hroot_mod, _, hseed_mod, _⟩ := consumeMessageKey_compSchedule hcNew hcons_mod
  exact ⟨doneIdx, ikm, dh₁, ck₀_mod, hs_c, hrecv_c, hroot_mod, hseed_mod⟩

private theorem seed_shape_depth_eq {dh₁ ikm ck₀₁ ck₀₂ seed₁ seed₂ : _root_.DY.Bytes}
    {d₁ d₂ cnt : Nat}
    (hroot₁ : CompChainRootFrom1 dh₁ ikm d₁ ck₀₁) (hroot₂ : CompChainRootFrom1 dh₁ ikm d₂ ck₀₂)
    (hs₁ : seed₁ = (kdfCk (chainKeyAt ck₀₁ cnt)).2) (hs₂ : seed₂ = (kdfCk (chainKeyAt ck₀₂ cnt)).2)
    (hsh : (gamma' interp' S g₁ seed₁).shape = (gamma' interp' S g₁ seed₂).shape) : d₁ = d₂ :=
  compChainRootFrom1_depth_eq_of_shape_eq interp' S g₁ hroot₁ hroot₂ <|
    shape_chainKeyAt_inj' interp' S g₁ cnt <|
      shape_kdfCk_snd_inj' interp' S g₁ (by rwa [← hs₁, ← hs₂])

private theorem existing_seed_shape_eq_false {stateIdx₀ ts : Nat} {st₀ : TRState}
    {msg : TRSignalMsg} {c c_ex' c_mod' : RecvChain} {seed_ex seed_mod : _root_.DY.Bytes}
    (hreach : (runTraceMoves r ms₁).Reachable _root_.DY.Libsignal.Composed.reachability)
    (hst₀ : ((getLocalState me stateIdx₀ : _root_.DY.Traceful TRState).run
      (runTraceMoves r ms₁)).1 = some st₀)
    (hc_mem : c ∈ st₀.recv) (hcons_ex : consumeMessageKey c msg.counter = some (seed_ex, c_ex'))
    (hcons_mod : consumeMessageKey (trDhRatchetState st₀ msg.ratchetKey ts).2 msg.counter =
      some (seed_mod, c_mod'))
    (hsh : (gamma' interp' S g₁ seed_ex).shape = (gamma' interp' S g₁ seed_mod).shape) : False := by
  obtain ⟨_, _, _, _, _, hrecv_c, hroot_mod, hseed_mod⟩ := cNew_consume_root hreach hst₀ hcons_mod
  have hc_sched := hrecv_c c hc_mem
  have hc_pos := hc_sched.1; have hc_le := hc_sched.2.1
  obtain ⟨_, _, _, _, _, _, hroot_ex, _, hseed_ex, _⟩ := consumeMessageKey_compSchedule hc_sched hcons_ex
  have := seed_shape_depth_eq hroot_ex hroot_mod hseed_ex hseed_mod hsh; omega

private theorem skipped_seed_shape_eq_false {stateIdx₀ skIdx rIdx_s srcIdx ts : Nat}
    {st₀ : TRState} {msg : TRSignalMsg} {pk_s seed_s seed_mod : _root_.DY.Bytes} {c_mod' : RecvChain}
    (hreach : (runTraceMoves r ms₁).Reachable _root_.DY.Libsignal.Composed.reachability)
    (hfresh : TRRecvFreshAll r ms₁) (hme : me = r.alice ∨ me = r.bob)
    (hst₀ : ((getLocalState me stateIdx₀ : _root_.DY.Traceful TRState).run
      (runTraceMoves r ms₁)).1 = some st₀)
    (hcur₀ : isCurrentSnapshot (runTraceMoves r ms₁) stateIdx₀ = true)
    (hsk : ((runTraceMoves r ms₁).at? skIdx :
        Option (_root_.DY.ProtocolEvent.ExecEntryT TREvent)) =
      some ⟨TREvent.SkippedKeyStored (st₀.sessionInfo me) pk_s msg.counter seed_s rIdx_s srcIdx⟩)
    (hcons_mod : consumeMessageKey (trDhRatchetState st₀ msg.ratchetKey ts).2 msg.counter =
      some (seed_mod, c_mod'))
    (hsh : (gamma' interp' S g₁ seed_s).shape = (gamma' interp' S g₁ seed_mod).shape) : False := by
  obtain ⟨_, _, _, _, hs_c, _, hroot_mod, hseed_mod⟩ := cNew_consume_root hreach hst₀ hcons_mod
  rw [← DY.Trace.EventLoggedAt_eq_1] at hsk
  obtain ⟨_, _, _, _, _, _, hs_s, hroot_s, hseed_s⟩ := (compScheduleInv_reachable hreach).eventOK
    (TREvent.SkippedKeyStored (st₀.sessionInfo me) pk_s msg.counter seed_s rIdx_s srcIdx) ⟨skIdx, hsk⟩
  obtain ⟨rfl, rfl⟩ := compSessionAt_same_sinfo_eq hs_c hs_s
  have := seed_shape_depth_eq hroot_s hroot_mod hseed_s hseed_mod hsh
  have hrIdx_le : rIdx_s ≤ st₀.rIdx := (hfresh me stateIdx₀ st₀ hme hst₀ hcur₀).1.2.2.1 _ _ _ _ _ _ hsk
  omega

private theorem mem_whisperTrials_of_skipped_at? {st₀ : TRState} {msg : TRSignalMsg}
    {skIdx rIdx_s srcIdx : Nat} {pk_s seed_s : _root_.DY.Bytes}
    (hver : msg.version = messageVersion) (hst_av : st₀ ∈ availableStates r (runTraceMoves r ms₁))
    (hfind_pk : (findRecvChain st₀.toDRState.recv pk_s).isSome = true)
    (hsk : ((runTraceMoves r ms₁).at? skIdx : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) =
      some ⟨TREvent.SkippedKeyStored (st₀.sessionInfo me) pk_s msg.counter seed_s rIdx_s srcIdx⟩)
    (hγ_pk : gamma interp' S g₁ pk_s = gamma interp' S g₁ msg.ratchetKey) :
    Stage1Wire.skippedTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg)
        (st₀.sessionInfo me) seed_s ∈
      whisperTrials interp' r S g₁ (runTraceMoves r ms₁) msg :=
  Stage1Wire.mem_whisperTrials_of_skippedKeyStored hver hst_av hfind_pk
    (by by_contra hge; rw [RpkCli.XplQuiet.at?_none_of_ge (Nat.le_of_not_lt hge)] at hsk; cases hsk)
    (by simp only [DY.Trace.getEventAt_eq_1]; rw [hsk]) hγ_pk rfl

private theorem movesFrom_invisible_map_attackerSend (ext : List _root_.DY.Bytes) (tr : ExecTrace) :
    MovesFrom InvisibleNoEffect tr (ext.map .attackerSend) := by
  induction ext generalizing tr with
  | nil => trivial
  | cons u _ ih => exact ⟨⟨vis_attackerSend_nil u tr, XplSteps.xpl_noEff_attackerSend u tr⟩, ih _⟩

private theorem matchedPrefix_append_map_attackerSend {τ_pre : List MachineEvent}
    (ext : List _root_.DY.Bytes) (hext_kn : ∀ u ∈ ext, u.AttackerKnows (runTraceMoves r ms))
    (hmp : MatchedPrefix interp' r S who g₁ ms τ_pre) :
    MatchedPrefix interp' r S who g₁ (ms ++ ext.map .attackerSend) τ_pre := by
  induction ext generalizing ms with
  | nil => simpa using hmp
  | cons u rest ih =>
    rw [show ms ++ (u :: rest).map Move.attackerSend =
      (ms ++ [.attackerSend u]) ++ rest.map Move.attackerSend by simp [List.append_assoc]]
    exact ih (fun v hv => _root_.DY.Bytes.AttackerKnows_le v _ _ (CREF.runTrace_le_append r ms [.attackerSend u])
      (hext_kn v (List.mem_cons_of_mem u hv))) (matchedPrefix_attackerSend hmp (hext_kn u List.mem_cons_self))

private theorem bridgeC_unpack
    {τ_pre blk : List MachineEvent} {st st' : PqParty} {d_me : DirectorySnapshot}
    {x : RecordExtras} {g_st : GhostState HwBytes} {w inner_wire out : HwBytes}
    {inner : SignalMessage} {rc : BitVec 256} {ext : List _root_.DY.Bytes} {m : Move}
    {t_rep : _root_.DY.Bytes}
    (hagree : ModelAgree interp P) (hwho : who[(callStarts τ_pre).length]? = some me)
    (hcrel : PureCRel (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok records sent accepted τ_pre)
    (hclean : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) who ok g ms τ_pre)
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_st w inner_wire out inner rc)
    (ht_rep : t_rep ∈ recvRepresentations (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) g ms inner_wire)
    (hnocol : ¬ RecvCollision (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) g ms t_rep)
    (hext_kn : ∀ u ∈ ext, u.AttackerKnows (runTraceMoves r ms)) (haddr : g₁.addr = g.addr)
    (hσ : ∀ ts < (runTraceMoves r ms).length, g₁.σ ts = g.σ ts)
    (hExpl : ExplainsMoves (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok g₁ (ms ++ ext.map .attackerSend ++ [m]) (τ_pre ++ blk)) :
    let interp' := interpOfParams interp P; let S := compSemOf interp' r
    let ms₁ := ms ++ ext.map .attackerSend
    let recBytes := encodeRecordUnderExtras (fun _ => x) g_st
    ∃ (msg₀ : TRSignalMsg) (slots : TR.PureTRSlots) (msgType : MessageType) (s' : SessionState HwBytes),
      ¬ RecvCollision interp' r S g₁ ms₁ t_rep ∧
      t_rep ∈ recvRepresentations interp' r S g₁ ms₁ inner_wire ∧
      parseTrSignalMsg t_rep = some msg₀ ∧
      MatchedPrefix interp' r S who g₁ ms₁ τ_pre ∧
      RoleSnapshots r (runTraceMoves r ms₁) ∧
      TRRecvFreshAll r ms₁ ∧
      (runTraceMoves r ms₁).Reachable _root_.DY.Libsignal.Composed.reachability ∧
      PureTRRecordStateInv interp' r S slots g₁ ms₁ (fun q => if q = me then some recBytes else none) ∧
      List.Forall₂ (EventMatchesEntry interp' r S g₁) blk (m.vis (runTraceMoves r ms₁)) ∧
      XplBlock interp' r S who g₁ ms₁ ([] ++ m :: []) τ_pre blk ∧
      (∀ p, m.party? = some p → p = me) ∧
      Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
        Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q recBytes (pqSession x g_st) ∧
      Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW
        (cryptoOf' interp') (interpW interp') (pureSpqr (spqrModelOf interp'))
        ((pqxdhSessionParams P).expectedAddrs g_st.party)
        inner msgType rc (pqSession x g_st).state = (.ok out, s') := by
  intro interp' S ms₁ recBytes
  obtain ⟨msgType, s', hcan_q, hdecW⟩ := binarySessionDecryptOk_tryDecryptW hagree hbin
  obtain ⟨_, _, hwf_st, hsess, hrec_me, _, _, _, _⟩ := hbin
  let pre := ext.map Move.attackerSend
  have hfr : CBadSigmaFrame g g₁ (runTraceMoves r ms).length := ⟨fun ts hts len => congrFun (hσ ts hts) len, haddr⟩
  have hc₁ : CleanBy interp' r S who ok g₁ ms τ_pre := cbadG2_cleanBy_transfer hfr hclean
  have ht_rep₁_ms := cbadG2_recvRep_of_sigmaFrame hfr hclean.matched ht_rep
  have hnc₁ : ¬ RecvCollision interp' r S g₁ ms₁ t_rep :=
    not_recvCollision_append_map_attackerSend ext hext_kn
      (cbadG2_notRecvCollision_of_sigmaFrame hfr hclean.matched ht_rep.1 hnocol)
  have ht_rep₁ : t_rep ∈ recvRepresentations interp' r S g₁ ms₁ inner_wire :=
    ⟨_root_.DY.Bytes.AttackerKnows_le t_rep _ _ (CREF.runTrace_le_append r ms pre) ht_rep₁_ms.1, ht_rep₁_ms.2⟩
  obtain ⟨msg₀, hparse₀⟩ := Option.isSome_iff_exists.mp ht_rep₁.2.2.1
  have hmp₁ := matchedPrefix_append_map_attackerSend ext hext_kn hc₁.matched
  have hpre := movesFrom_invisible_map_attackerSend ext (runTraceMoves r ms)
  have hq : QuietExt (runTraceMoves r ms) (runTraceMoves r ms₁) := by
    dsimp only [ms₁, pre]; rw [CREF.runTrace_append]
    exact quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)
  obtain ⟨⟨hrec_at, _, _, hrole_ms⟩, _⟩ := hcrel.clean g₁ ms hc₁
  have hcrel_ms₁ := quiet_pureCRecRel hq
    (pureCRecRelH_single (hrec_at me recBytes hrec_me).2.2
      (Cli.Slots.singleSession_encodeRecordX_of_wfPq hwf_st hsess))
  obtain ⟨slots, hrsi⟩ : ∃ slots, PureTRRecordStateInv interp' r S slots g₁ ms₁
      (fun q => if q = me then some recBytes else none) :=
    hcrel_ms₁.elim (fun h => ⟨pureTrSlots r, h⟩) fun ⟨ha, hp⟩ =>
      ⟨CliPureRcv.TR.RecvDecStepTiePure.pureTrSlotsPend r,
        CliPureRcv.TR.RecvDecStepTiePure.trRecordStateInv_pend_of_aliceInitPending ha hp⟩
  have hfull_match : List.Forall₂ (EventMatchesEntry interp' r S g₁)
      (τ_pre ++ blk) (runVis r ms₁ ++ (runMoves [m] (runTraceMoves r ms₁)).2) := by
    rw [← CREF.runVis_append]; simpa [ms₁, pre, List.append_assoc] using hExpl.1.2.2.2.2.2
  have hblk_match := (xpl_forall₂_append_split hmp₁.2.2.2.2.2.length_eq hfull_match).2
  have hmatch_m : List.Forall₂ (EventMatchesEntry interp' r S g₁) blk (m.vis (runTraceMoves r ms₁)) := by
    simpa [runMoves] using hblk_match
  have hparty_eq : ∀ p, m.party? = some p → p = me := fun p hp => by
    have hmp_m : MatchedPrefix interp' r S who g₁ (ms₁ ++ [m]) (τ_pre ++ blk) := by
      simpa [ms₁, pre, List.append_assoc] using hExpl.1
    have hrf := hmp_m.2.2.1 ms₁.length m p (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) hp
    rw [List.take_left, CREF.callCount_eq_callStarts_length hmp₁.2.2.2.2.2, hwho] at hrf
    exact Option.some.inj hrf.symm
  exact ⟨msg₀, slots, msgType, s', hnc₁, ht_rep₁, hparse₀, hmp₁,
    CliPureRcv.TR.RecvDecStepTiePure.a2b_roleSnapshots_of_quietPre hpre hrole_ms,
    CliPureRcv.TR.RecvDecStepTiePure.a2b_trRecvFreshAll_of_quietExt hq
      (CREF.trRecvFreshAll_of_matchedPrefix interp' hc₁.matched),
    b5_modelRun_reachable hmp₁.2.1, hrsi, hmatch_m,
    ⟨hmp₁, by simpa [ms₁, pre, List.append_assoc] using hExpl.1.2.1, hblk_match⟩,
    hparty_eq, hcan_q, hdecW⟩

private theorem not_mem_ptAtoms_of_hmac (r : ProtocolSetup) (ms₁ : List Move)
    {k m s : _root_.DY.Bytes} (hform : s = hmac k m) : s ∉ plaintextTerms (runVis r ms₁) := by
  have h := CREF.TR.G1.not_mem_ptAtoms_of_view_random_isNone r ms₁ []
    (fun _ h => absurd h List.not_mem_nil) s (by
      subst hform
      show ((({ salt := k, ikm := m } : _root_.DY.KdfExtract.KdfExtract.SubF _root_.DY.Bytes).pack).view?
        _root_.DY.Random.Random).isNone = true
      rw [DY.BytesView.view?_pack_eq_none _root_.DY.Random.Random _]; rfl)
  rwa [List.append_nil] at h

private theorem recvCollision_of_two_trials {st₀ : TRState} {t : _root_.DY.Bytes}
    {msg : TRSignalMsg} {ctx_bin ctx_mod : TrialCtx}
    {seed_bin k_own seed_mod pqSalt_mod : _root_.DY.Bytes}
    (hparse : parseTrSignalMsg t = some msg)
    (hctx_bin : ctx_bin ∈ whisperTrials interp' r S g₁ (runTraceMoves r ms₁) msg)
    (hseed_bin : ctx_bin.seed? = some seed_bin) (hk_own_bin : k_own ∈ ctx_bin.ownSalts)
    (hpeer_bin : ctx_bin.peerIk = st₀.peerIk) (hmy_bin : ctx_bin.myIk = st₀.myIk)
    (hmac_bin : gamma interp' S g₁ (computeMac (trMsgKeys k_own seed_bin).macKey
      st₀.peerIk st₀.myIk msg.wire) = gamma interp' S g₁ msg.mac)
    (hbin_hmac : ∃ kb mb, seed_bin = hmac kb mb)
    (hctx_mod : ctx_mod ∈ whisperTrials interp' r S g₁ (runTraceMoves r ms₁) msg)
    (hseed_mod_ctx : ctx_mod.seed? = some seed_mod)
    (hmac_mod : msg.mac = computeMac (trMsgKeys pqSalt_mod seed_mod).macKey
      st₀.peerIk st₀.myIk msg.wire)
    (hmod_hmac : ∃ km mm, seed_mod = hmac km mm)
    (hno_shape_eq : (gamma' interp' S g₁ seed_bin).shape = (gamma' interp' S g₁ seed_mod).shape → False) :
    RecvCollision interp' r S g₁ ms₁ t := by
  by_cases hγ : gamma interp' S g₁ seed_bin = gamma interp' S g₁ seed_mod
  · by_cases hsh : (gamma' interp' S g₁ seed_bin).shape = (gamma' interp' S g₁ seed_mod).shape
    · exact False.elim (hno_shape_eq hsh)
    · obtain ⟨kb, mb, hb_form⟩ := hbin_hmac; obtain ⟨km, mm, hm_form⟩ := hmod_hmac
      unfold RecvCollision; simp only [hparse]; refine Or.inl ?_; unfold MemoCollisionOn; dsimp only
      have hm_t : (seed_mod, (gamma' interp' S g₁ seed_mod).shape, gamma interp' S g₁ seed_mod) ∈
          (gamma' interp' S g₁ t).memo := by
        rw [CREF.TR.G1.parseTrSignalMsg_eq_concat hparse]
        exact CREF.TR.G1.memo_rhs_subset_memo_concat interp' S g₁ _ _
          (hmac_mod ▸ a2b_memo_mem_computeMac_seed interp' S g₁ _ _ _ _ _ (a2b_self_memo_of_hmac interp' S g₁ hm_form))
      have hb_rt : computeMac (trMsgKeys _root_.DY.Spqr.zeroKey seed_bin).macKey
          ctx_bin.peerIk ctx_bin.myIk msg.wire ∈
          (whisperTrials interp' r S g₁ (runTraceMoves r ms₁) msg).flatMap (trialTerms (honestSalts r ms₁) msg) :=
        List.mem_flatMap.mpr ⟨ctx_bin, hctx_bin,
          (Stage1Wire.keyTerms_sub_trialTerms hseed_bin (List.mem_cons_self ..)).2.2.2⟩
      refine ⟨_, List.mem_flatMap.mpr ⟨t, List.mem_cons_self .., hm_t⟩, _,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_cons_of_mem _ hb_rt,
          a2b_memo_mem_computeMac_seed interp' S g₁ _ _ _ _ _ (a2b_self_memo_of_hmac interp' S g₁ hb_form)⟩),
        fun h => hsh h.symm, Or.inl (by
          subst hm_form; unfold assumedInjective
          rw [show ((hmac km mm).view? _root_.DY.KdfExtract.KdfExtract.SubF).isSome = true by
            show ((({ salt := km, ikm := mm } : _root_.DY.KdfExtract.KdfExtract.SubF _root_.DY.Bytes).pack).view? _).isSome = true
            rw [_root_.DY.BytesView.view_pack]; rfl]; simp),
        fun h => absurd (by rwa [List.append_nil] at h) (not_mem_ptAtoms_of_hmac r ms₁ hm_form),
        fun h => absurd (by rwa [List.append_nil] at h) (not_mem_ptAtoms_of_hmac r ms₁ hb_form), hγ.symm⟩
  · exact Stage1Wire.recvCollision_of_ownSaltMacCollision hparse
      (Stage1Wire.ownSaltMacCollision_of_cross_seed_term hctx_bin hseed_bin hk_own_bin
        (by rw [hpeer_bin, hmy_bin]; exact hmac_bin) hctx_mod hseed_mod_ctx hγ hmac_mod rfl)

private theorem matched_move_eqs {stateIdx stateIdx₀ msgIdx : Nat} {st_m st₀ : TRState}
    {t_m t_rep : _root_.DY.Bytes} {msg_m msg₀ : TRSignalMsg}
    (hrole : RoleSnapshots r (runTraceMoves r ms₁))
    (hst_m : ((getLocalState me stateIdx : _root_.DY.Traceful TRState).run (runTraceMoves r ms₁)).1 = some st_m)
    (hst₀ : ((getLocalState me stateIdx₀ : _root_.DY.Traceful TRState).run (runTraceMoves r ms₁)).1 = some st₀)
    (hcur_m : isCurrentSnapshot (runTraceMoves r ms₁) stateIdx = true)
    (hcur₀ : isCurrentSnapshot (runTraceMoves r ms₁) stateIdx₀ = true)
    (hmsg_m : (runTraceMoves r ms₁).getMessageSentAt msgIdx = some t_m)
    (hget : (runTraceMoves r ms₁).getMessageSentAt msgIdx = some t_rep)
    (hparse_m : parseTrSignalMsg t_m = some msg_m) (hparse₀ : parseTrSignalMsg t_rep = some msg₀) :
    stateIdx₀ = stateIdx ∧ st₀ = st_m ∧ t_rep = t_m ∧ msg₀ = msg_m := by
  have hidx := a2b_currentSnapshot_unique_of_role hrole hst₀ hst_m hcur₀ hcur_m; subst hidx
  have ht := Option.some.inj (hget.symm.trans hmsg_m); subst ht
  exact ⟨rfl, Option.some.inj (hst₀.symm.trans hst_m), rfl, Option.some.inj (hparse₀.symm.trans hparse_m)⟩

private theorem chainTrialCtx_fields {st₀ : TRState} {salts : List _root_.DY.Bytes}
    {c c' : RecvChain} {cnt : UInt32} {seed k_own : _root_.DY.Bytes}
    (hcons : consumeMessageKey c cnt = some (seed, c')) (hk : k_own ∈ salts) :
    let ctx := Stage1Wire.chainTrialCtx st₀ salts c cnt
    ctx.seed? = some seed ∧ k_own ∈ ctx.ownSalts ∧ ctx.peerIk = st₀.peerIk ∧ ctx.myIk = st₀.myIk := by
  dsimp only [Stage1Wire.chainTrialCtx]; rw [hcons]; exact ⟨rfl, hk, rfl, rfl⟩

private theorem msg_ver_ctr_of_rep {inner_wire : HwBytes} {inner : SignalMessage}
    {t : _root_.DY.Bytes} {msg : TRSignalMsg} {st₀ : TRState}
    {sess : CryptoGames.LibsignalSessionApi.Session HwBytes}
    (hrel : CREF.TR.StateRel interp' S g st₀
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec sess))
    (ht : t ∈ recvRepresentations interp' r S g ms₁ inner_wire)
    (hparse : parseTrSignalMsg t = some msg)
    (htry : SignalMessage.tryFrom protoSignalCodec inner_wire = .ok inner)
    (hVer : sess.state.version.toNat = inner.messageVersion.toNat) :
    msg.version = messageVersion ∧ msg.counter = UInt32.ofBitVec inner.counter := by
  have hver_s := (TR.SendRetCoins.stateRel_sessionToRecordRec_extract_TR
    interp' S g st₀ sess hrel).1
  have hp := (ht.2.2.2 msg hparse).2.2.2 inner htry
  have h4 : sess.state.version.toNat = 4 := by unfold SessionState.version; rw [hver_s]; rfl
  exact ⟨UInt8.ext (hp.2.2.2.2.trans (hVer.symm.trans h4)), UInt32.ext hp.2.2.2.1⟩

private theorem pinCoins_keyToBytes32 (rc : BitVec 256) :
    RpkCli.pinCoins (some (HMAC.keyToBytes32 rc)) = rc := by
  have hlen : (HMAC.keyToBytes32 rc).length = 32 := by simp [HMAC.keyToBytes32]
  unfold RpkCli.pinCoins RpkCli.pureCoinsOf; dsimp only
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact Proofs.libsignal.RngG.CliPure.DecCrypto.bytesToKey32_keyToBytes32 rc

end BridgeCHelpers

private theorem bridgeC_caseA
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {τ_pre : List MachineEvent} {me : Participant}
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras} {g_st : GhostState HwBytes}
    {w inner_wire out rb : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {g : Ghost} {ms : List Move} {t_rep : _root_.DY.Bytes}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P) (hwf : ProtocolSetupWF r)
    (hwho : who[(callStarts τ_pre).length]? = some me)
    (hcrel : PureCRel (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok records sent accepted τ_pre)
    (hclean : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) who ok g ms τ_pre)
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_st w inner_wire out inner rc)
    (hdraws : pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_st).state
      inner.senderRatchetKey = false)
    (ht_rep : t_rep ∈ recvRepresentations (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) g ms inner_wire)
    (hacc : ModelAcceptsTermAfterCoinSplit (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) who ok g ms τ_pre (.recv w) [.rng rb, .accept out] t_rep) :
    RecvCollision (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) g ms t_rep := by
  let interp' := interpOfParams interp P; let S := compSemOf interp' r
  by_contra hnocol
  have hext' := externContractsHoldCli_interpOfParams P hext
  have ⟨hme, _, _, _, _, _, _, htry, _⟩ := hbin
  obtain ⟨ext, m, msgIdx, k, pt, g₁, hext_kn, hm_idx, haddr, hσ, hget, hk, _, hExpl⟩ := hacc
  obtain ⟨hrng_blk, hacc_pt_blk⟩ : MachineEvent.rng rb ∈ (MachineEvent.recv w :: ([.rng rb, .accept out] : List MachineEvent).take (k + 1)) ∧
      MachineEvent.accept pt ∈ (MachineEvent.recv w :: ([.rng rb, .accept out] : List MachineEvent).take (k + 1)) := by
    cases k with
    | zero => simp at hk
    | succ k' =>
      obtain ⟨hlt, hget'⟩ := List.getElem?_eq_some_iff.mp hk
      exact ⟨List.mem_cons_of_mem _ (by simp),
        List.mem_cons_of_mem _ (List.mem_take_iff_getElem.mpr ⟨k' + 1, by simp at hlt ⊢; omega, hget'⟩)⟩
  let ms₁ := ms ++ ext.map Move.attackerSend
  let blk : List MachineEvent := .recv w :: ([.rng rb, .accept out] : List MachineEvent).take (k + 1)
  let recBytes := encodeRecordUnderExtras (fun _ => x) g_st; let g_rw := promGhost recBytes (pqSession x g_st)
  obtain ⟨msg₀, _, _, _, hnc₁, ht_rep₁, hparse₀, hmp₁, hrole₁, hfresh₁, hreach₁,
      hrsi, hmatch_m, hB₁, hparty_eq, hcan_q, hdecW⟩ :=
    bridgeC_unpack hagree hwho hcrel hclean hbin ht_rep hnocol hext_kn haddr hσ hExpl
  obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, hsk_pre₀, _, hks₀, hnd₀⟩ :=
    hrsi me recBytes (by simp [recBytes])
  obtain ⟨_, hrel₀_sess, hpq_sess, _, _, _, _⟩ :=
    TR.PureRecvEval.pqRatchetState_eq_gamma_pending_pure interp' S g₁ recBytes rec₀ st₀ st₀
      g_rw hrecBytes₀ hrel₀ hcan_q rfl
  have hrc_rec₀ : rec₀.current.receiverChains =
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec g_rw.sess).current.receiverChains :=
    congrArg (·.current.receiverChains) (TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q hrecBytes₀ hcan_q)
  obtain ⟨remIk, _, mkGen, newPqrState, pqrKey, hVer, hRem, hSpqr', _, _, hBr⟩ :=
    Proofs.libsignal.RngG.R3.decryptW_ok_branch hdecW
  have hst_av := mem_availableStates_of_at? r ms₁ (at?_eq_some_of_getLocalState_some hst₀)
  obtain ⟨hver₀, hctr₀⟩ := msg_ver_ctr_of_rep hrel₀_sess ht_rep₁ hparse₀ htry hVer
  have hrk_gam : gamma interp' S g₁ msg₀.ratchetKey = inner.senderRatchetKey.bytes.toList :=
    ((ht_rep₁.2.2.2 msg₀ hparse₀).2.2.2 inner htry).2.1
  let k_own : _root_.DY.Bytes :=
    ({ st := st₀.spqr, msg := msg₀.pqRatchet } : _root_.DY.Spqr.RecvKey.SubF _root_.DY.Bytes).pack
  have hk_own : k_own ∈ ownKeys r (runTraceMoves r ms₁) st₀ msg₀ :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨hst_av, beq_self_eq_true _⟩)
  have hk_own_gam := (spqrRecv_step_gamma_state_and_key interp' hext'.1 r S rfl g₁ ms₁ inner_wire
    st₀ g_rw t_rep msg₀ inner newPqrState pqrKey hpq_sess ht_rep₁ hparse₀ htry hSpqr').2
  have ⟨ctx_bin, seed_bin, hctx_bin, hseed_bin, hk_own_bin, hpeer_bin, hmy_bin, hmac_bin,
      hbin_hmac, hno_shape_eq⟩ : ∃ (ctx_bin : TrialCtx) (seed_bin : _root_.DY.Bytes),
      ctx_bin ∈ whisperTrials interp' r S g₁ (runTraceMoves r ms₁) msg₀ ∧
      ctx_bin.seed? = some seed_bin ∧ k_own ∈ ctx_bin.ownSalts ∧
      ctx_bin.peerIk = st₀.peerIk ∧ ctx_bin.myIk = st₀.myIk ∧
      gamma interp' S g₁ (computeMac (trMsgKeys k_own seed_bin).macKey
        st₀.peerIk st₀.myIk msg₀.wire) = gamma interp' S g₁ msg₀.mac ∧
      (∃ kb mb, seed_bin = hmac kb mb) ∧
      (∀ (ts : Nat) (seed_mod : _root_.DY.Bytes) (c_mod' : RecvChain),
        consumeMessageKey (trDhRatchetState st₀ msg₀.ratchetKey ts).2 msg₀.counter =
          some (seed_mod, c_mod') →
        (gamma' interp' S g₁ seed_bin).shape = (gamma' interp' S g₁ seed_mod).shape → False) := by
    cases hBr with
    | ratchet _ _ _ _ _ hFind hDh _ _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, hsc, hrc1, _, _⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
      have htrue := TR.PureRecvEval.pureDrawsCoins_true_of_ratchet hRem hFind hsc hrc1
      rw [hdraws] at htrue; cases htrue
    | existing _ ck_adv _ _ hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
      have hCkLens := (CREF.TR.RecvDecStep.trStateRkCkIk_of_getLocalState hmp₁.2.1 hst₀).recv_ck_len
        interp' S g₁ hwf hmp₁.1
      obtain ⟨_, _, c, _, seed_ex, _, hch0, hc0, _, hsrk0, _, _, hch_ck, hcons_bv, hSeedEq, hCntEq, _⟩ :=
        TR.RecvDecStep.stateRel_and_consumeMessageKey_of_existing_tr interp' S g₁ hrel₀_sess
          (TR.RecvDecStep.nodup_ratchetKey_of_stateRel_tr hrel₀_sess (hrc_rec₀ ▸ hnd₀.1))
          hCkLens (TR.SendRetCoins.gamma_litOf interp' S g₁ newPqrState) hFind hNotLt hJump hAdv hNext hSet
      have hc_mem : c ∈ st₀.recv := List.mem_of_getElem? hc0
      have hcons_ex := hctr₀ ▸ hcons_bv
      obtain ⟨c₀, hc₀, _, hrk₀⟩ := CliPureRcv.TR.RecvDecStepTiePure.a2b_modelChain_of_binChain hrel₀_sess hch0 hch_ck
      cases Option.some.inj (hc₀.symm.trans hc0)
      obtain ⟨hf1, hf2, hf3, hf4⟩ := chainTrialCtx_fields hcons_ex hk_own
      exact ⟨Stage1Wire.chainTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg₀) c msg₀.counter, seed_ex,
        Stage1Wire.mem_whisperTrials_of_recv_chain hver₀ hst_av hc_mem (by rw [hrk₀, hsrk0, hrk_gam]),
        hf1, hf2, hf3, hf4,
        (TR.PureRecvEval.macBytes_of_stateRel hrel₀_sess hks₀ ⟨rfl, rfl⟩ hRem ht_rep₁ hparse₀ htry
          hk_own_gam (TR.PureRecvEval.mkGen_eq_of_chainKey hMkGen hSeedEq hCntEq) hMac).symm.trans
          (ht_rep₁.2.2.2 msg₀ hparse₀).2.1.symm,
        a2b_consume_seed_hmac hcons_ex,
        fun _ _ _ hcons_mod hsh => existing_seed_shape_eq_false hreach₁ hst₀ hc_mem hcons_ex hcons_mod hsh⟩
    | skipped _ _ _ hTake hMac =>
      obtain ⟨_, _, _, _, _, _, _, _, hmk_ctr, _, _, _⟩ := Proofs.libsignal.RngG.CliPure.R3.takeSkippedKey_ok_some_inv hTake
      obtain ⟨pk_s, rIdx_s, srcIdx, skIdx, seed_s, _, hsk_bv, _, _, hseed_gam, hpk_ser, hfind_pk⟩ :=
        Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.extract_skippedKeyStored_of_takeSkippedKey_g1
          interp' r S g₁ ms₁ rfl (hrc_rec₀ ▸ hsk_pre₀) hTake
      have hsk : ((runTraceMoves r ms₁).at? skIdx : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) =
          some ⟨TREvent.SkippedKeyStored (st₀.sessionInfo me) pk_s msg₀.counter seed_s rIdx_s srcIdx⟩ :=
        hctr₀ ▸ hsk_bv
      have hγ_pk : gamma interp' S g₁ pk_s = gamma interp' S g₁ msg₀.ratchetKey := by
        simp only [CREF.TR.serializedKey, PublicKey.serialize] at hpk_ser
        exact (List.cons.inj hpk_ser).2.trans hrk_gam.symm
      have hmkGen_eq : mkGen = ⟨gamma interp' S g₁ seed_s, inner.counter⟩ := by
        cases mkGen; dsimp only at hseed_gam hmk_ctr; subst hseed_gam hmk_ctr; rfl
      exact ⟨Stage1Wire.skippedTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg₀)
          (st₀.sessionInfo me) seed_s, seed_s,
        mem_whisperTrials_of_skipped_at? hver₀ hst_av hfind_pk hsk hγ_pk,
        rfl, by unfold Stage1Wire.skippedTrialCtx; simp [Stage1Wire.sinfo_me, hk_own], rfl, rfl,
        (TR.PureRecvEval.macBytes_of_stateRel hrel₀_sess hks₀ ⟨rfl, rfl⟩ hRem ht_rep₁ hparse₀ htry
          hk_own_gam hmkGen_eq hMac).symm.trans (ht_rep₁.2.2.2 msg₀ hparse₀).2.1.symm,
        a2b_skippedSeed_hmac hreach₁ hsk,
        fun _ _ _ hcons_mod hsh => skipped_seed_shape_eq_false hreach₁ hfresh₁ hme hst₀ hcur₀ hsk hcons_mod hsh⟩
  have hacc_blk : ∃ e ∈ blk, eventKind e = .accept := ⟨.accept pt, hacc_pt_blk, rfl⟩
  have hcur_m := CREF.TR.rcvCurrentSnapshot_of_xplBlock hB₁ trivial trivial hacc_blk
  cases m with
  | decryptSkipped p stateIdx msgIdx' skIdx pqIdx spqrMsgIdx wrapped =>
    exact False.elim (CliPureRcv.TR.RecvDecStepTiePure.a2b_not_decryptSkipped_of_rng
      interp' r S g₁ ms₁ [] [] τ_pre blk p stateIdx msgIdx' skIdx pqIdx spqrMsgIdx wrapped
      hB₁ trivial trivial hacc_blk ⟨.rng rb, hrng_blk, rfl⟩)
  | decrypt p stateIdx msgIdx' pqIdx spqrMsgIdx wrapped =>
    cases hparty_eq p rfl
    simp only [Move.decryptMsgIdx?, Option.some.injEq] at hm_idx; subst hm_idx
    obtain ⟨_, st_m, t_m, msg_m, c_mod', seed_mod, _, _, _, _,
        hst_m, hmsg_m, hparse_m, _, hfind_m, hlow_m, hcons_mod, _, _, hmac_mod, _, _⟩ :=
      CREF.ratchet_of_matched hmatch_m hrng_blk hacc_blk
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      matched_move_eqs hrole₁ hst_m hst₀ (by simpa using hcur_m) hcur₀ hmsg_m hget hparse_m hparse₀
    have hrcf_mod : recvChainFor st₀.toDRState msg₀.ratchetKey =
        some ((trDhRatchetState st₀ msg₀.ratchetKey (runTraceMoves r ms₁).length).2, true) := by
      unfold recvChainFor
      have hf' : findRecvChain st₀.toDRState.recv msg₀.ratchetKey = none := hfind_m
      simp [hf', hlow_m, trDhRatchetState]
    exact hnc₁ (recvCollision_of_two_trials hparse₀ hctx_bin hseed_bin hk_own_bin hpeer_bin hmy_bin
      hmac_bin hbin_hmac
      (Stage1Wire.mem_whisperTrials_of_recvChainFor_fresh (interpretation := interp') (S := S)
        (g := g₁) hver₀ hst_av hrcf_mod)
      (by unfold Stage1Wire.chainTrialCtx; rw [hcons_mod]) hmac_mod
      (a2b_consume_seed_hmac hcons_mod) (hno_shape_eq (runTraceMoves r ms₁).length seed_mod c_mod' hcons_mod))
  | _ => cases hm_idx

private theorem bridgeC_caseB
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {τ_pre : List MachineEvent} {me : Participant}
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras} {g_st : GhostState HwBytes}
    {w inner_wire out : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {g : Ghost} {ms : List Move} {t_rep : _root_.DY.Bytes}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P) (hwf : ProtocolSetupWF r)
    (hwho : who[(callStarts τ_pre).length]? = some me)
    (hcrel : PureCRel (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok records sent accepted τ_pre)
    (hclean : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) who ok g ms τ_pre)
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_st w inner_wire out inner rc)
    (hdraws : pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_st).state
      inner.senderRatchetKey = true)
    (ht_rep : t_rep ∈ recvRepresentations (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) g ms inner_wire)
    (hacc : ModelAcceptsTermAfterCoinSplit (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) who ok g ms τ_pre (.recv w) [.accept out] t_rep) :
    RecvCollision (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) g ms t_rep := by
  let interp' := interpOfParams interp P; let S := compSemOf interp' r
  by_contra hnocol
  have hext' := externContractsHoldCli_interpOfParams P hext
  have ⟨hme, _, _, _, _, _, _, htry, _⟩ := hbin
  obtain ⟨ext, m, msgIdx, k, pt, g₁, hext_kn, hm_idx, haddr, hσ, hget, hk, hrng_take, hExpl⟩ := hacc
  have hk0 : k = 0 := by cases k with | zero => rfl | succ _ => simp [eventKind] at hrng_take
  subst hk0
  simp only [List.getElem?_cons_zero, Option.some.injEq, MachineEvent.accept.injEq] at hk; subst hk
  simp only [Nat.zero_add, List.take_succ_cons, List.take_zero] at hExpl
  let ms₁ := ms ++ ext.map Move.attackerSend; let blk : List MachineEvent := [.recv w, .accept out]
  let recBytes := encodeRecordUnderExtras (fun _ => x) g_st; let g_rw := promGhost recBytes (pqSession x g_st)
  obtain ⟨msg₀, slots, _, _, hnc₁, ht_rep₁, hparse₀, hmp₁, hrole₁, hfresh₁, hreach₁,
      hrsi, hmatch_m, hB₁, hparty_eq, hcan_q, hdecW⟩ :=
    bridgeC_unpack hagree hwho hcrel hclean hbin ht_rep hnocol hext_kn haddr hσ hExpl
  obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, _, _, hks₀, _⟩ :=
    hrsi me recBytes (by simp [recBytes])
  obtain ⟨_, hrel₀_sess, _, _, _, _, _⟩ :=
    TR.PureRecvEval.pqRatchetState_eq_gamma_pending_pure interp' S g₁ recBytes rec₀ st₀ st₀
      g_rw hrecBytes₀ hrel₀ hcan_q rfl
  obtain ⟨hFindNone, _⟩ := TR.PureRecvEval.pureDrawsCoins_cases (cryptoOf' interp') (pqSession x g_st).state
    inner.senderRatchetKey hdraws
  have hFindNone' : (Proofs.libsignal.RngG.R3.ratchetStateOf (pqSession x g_st).state).findReceiverChainKey
      inner.senderRatchetKey = .ok none := hFindNone
  obtain ⟨remIk, _, mkGen, newPqrState, pqrKey, hVer, hRem, hSpqr', _, _, hBr⟩ :=
    Proofs.libsignal.RngG.R3.decryptW_ok_branch hdecW
  have hst_av := mem_availableStates_of_at? r ms₁ (at?_eq_some_of_getLocalState_some hst₀)
  cases hBr with
  | skipped _ hFind _ _ _ | existing _ _ _ _ hFind _ _ _ _ _ _ _ => rw [hFindNone'] at hFind; cases hFind
  | ratchet ck ck_adv _ r1 _ _ hDh hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    let rngBytes := HMAC.keyToBytes32 rc
    have hrng_len : rngBytes.length = 32 := by simp [rngBytes, HMAC.keyToBytes32]
    have hDh' : Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interp') inner.senderRatchetKey
        (RpkCli.pinCoins (some rngBytes)))
        (Proofs.libsignal.RngG.R3.ratchetStateOf g_rw.sess.state) = (.ok ck, r1) := by
      dsimp [g_rw, promGhost]; rwa [pinCoins_keyToBytes32 rc]
    let ts := (runTraceMoves r ms₁).length + 2
    obtain ⟨hver₀, hctr₀⟩ := msg_ver_ctr_of_rep hrel₀_sess ht_rep₁ hparse₀ htry hVer
    obtain ⟨seed_ratch, c', _, _, _, hRkSwap, hcons₀, hMacBytes₁, _⟩ :=
      TR.PureRecvEval.pureRatchetDH_step_core hext'.1 hwf rfl
        (by simpa only [List.append_nil] using hmp₁) hst₀ hrel₀_sess hks₀ ht_rep₁ hparse₀
        htry hctr₀ hrng_len hRem hFindNone' hDh' hNotLt hJump hAdv hNext hSet hMkGen hMac hSpqr'
    obtain ⟨hfind₀, hlow₀⟩ := hRkSwap msg₀.ratchetKey rfl
    let k_own : _root_.DY.Bytes :=
      ({ st := st₀.spqr, msg := msg₀.pqRatchet } : _root_.DY.Spqr.RecvKey.SubF _root_.DY.Bytes).pack
    have hk_own : k_own ∈ ownKeys r (runTraceMoves r ms₁) st₀ msg₀ :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hst_av, beq_self_eq_true _⟩)
    have hMacBytes : gamma interp' S g₁ (computeMac (trMsgKeys k_own seed_ratch).macKey
        st₀.peerIk st₀.myIk msg₀.wire) = gamma interp' S g₁ msg₀.mac :=
      hMacBytes₁.symm.trans (ht_rep₁.2.2.2 msg₀ hparse₀).2.1.symm
    have hacc_blk : ∃ e ∈ blk, eventKind e = .accept := ⟨.accept out, by simp [blk], rfl⟩
    have hcur_m := CREF.TR.rcvCurrentSnapshot_of_xplBlock hB₁ trivial trivial hacc_blk
    cases m with
    | decrypt p stateIdx msgIdx' pqIdx spqrMsgIdx wrapped =>
      have hp := hparty_eq p rfl; subst p
      simp only [Move.decryptMsgIdx?, Option.some.injEq] at hm_idx; subst hm_idx
      have hno_rng : ∀ e ∈ blk, eventKind e ≠ .rng := fun e he => by
        simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> intro h <;> cases h
      obtain ⟨st_m, t_m, msg_m, _, _, _, _, _, _, _, hst_m, hmsg_m, hparse_m, _, _, hfind_m, _⟩ :=
        noRatchet_of_matched hmatch_m hno_rng hacc_blk
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        matched_move_eqs hrole₁ hst_m hst₀ (by simpa using hcur_m) hcur₀ hmsg_m hget hparse_m hparse₀
      rw [hfind₀] at hfind_m; cases hfind_m
    | decryptSkipped p stateIdx msgIdx' skIdx pqIdx spqrMsgIdx wrapped =>
      have hp := hparty_eq p rfl; subst p
      simp only [Move.decryptMsgIdx?, Option.some.injEq] at hm_idx; subst hm_idx
      have hacc_vis : ∃ v ∈ (Move.decryptSkipped me stateIdx msgIdx' skIdx pqIdx spqrMsgIdx wrapped).vis
          (runTraceMoves r ms₁), v.kind = .accept :=
        let ⟨v, hv, hev⟩ := xpl_forall₂_mem_left hmatch_m (.accept out) (by simp); ⟨v, hv, hev.1.symm⟩
      obtain ⟨st_m, t_m, msg_m, seed_s, rIdx_s, srcIdx, _, _, pqSalt, _,
          hst_m, hmsg_m, hparse_m, _, hsk, _, _, _, hmac_eq, _, _, hfind_m⟩ :=
        skippedHit_of_decryptSkipped hacc_vis
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        matched_move_eqs hrole₁ hst_m hst₀ (by simpa using hcur_m) hcur₀ hmsg_m hget hparse_m hparse₀
      have hrc : recvChainFor st₀.toDRState msg₀.ratchetKey =
          some ((trDhRatchetState st₀ msg₀.ratchetKey ts).2, true) := by
        simp [recvChainFor, hfind₀, hlow₀, trDhRatchetState]
      obtain ⟨hf1, hf2, hf3, hf4⟩ := chainTrialCtx_fields hcons₀ hk_own
      exact hnc₁ (recvCollision_of_two_trials hparse₀
        (Stage1Wire.mem_whisperTrials_of_recvChainFor_fresh (interpretation := interp') (S := S)
          (g := g₁) hver₀ hst_av hrc)
        hf1 hf2 hf3 hf4 hMacBytes (a2b_consume_seed_hmac hcons₀)
        (mem_whisperTrials_of_skipped_at? (interp' := interp') (S := S) (g₁ := g₁)
          hver₀ hst_av hfind_m hsk rfl)
        rfl hmac_eq (a2b_skippedSeed_hmac hreach₁ hsk)
        (fun hsh => skipped_seed_shape_eq_false (ts := ts) hreach₁ hfresh₁ hme hst₀ hcur₀ hsk hcons₀ hsh.symm))
    | _ => cases hm_idx

end BridgeC

/-! ## Shared Reselection, Bridge-C Non-Collision, and `τ₂` Cut Pinning -/

theorem cBad_cli_reselect_full {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g₁ : Ghost} {ms₁ : List Move} {σ₁ : List MachineEvent}
    {wire msg coins pt : HwBytes} {t₁ : _root_.DY.Bytes}
    (ht₁ : t₁ ∈ recvRepresentations interp r S g₁ ms₁ msg)
    (hnot_exc : ¬ SignalMsgAcceptedOnlyViaCollisionMoves interp r S who ok g₁ ms₁ σ₁
      (.recv wire) [.rng coins, .accept pt] msg) :
    ∃ (τ₁' : List MachineEvent) (g' : Ghost) (ms' : List Move) (t' : _root_.DY.Bytes),
      ExplainsCli interp r S who ok σ₁ τ₁' g' ms' ∧
      ¬ ReadCollision interp r S g' ms' τ₁' ∧
      t' ∈ recvRepresentations interp r S g' ms' msg ∧
      ¬ RecvCollision interp r S g' ms' t' ∧
      ¬ ReselectCollision interp r S g' ms' t' ∧
      ¬ ((∃ t ∈ recvRepresentations interp r S g' ms' msg,
            ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁'
              (.recv wire) [.rng coins, .accept pt] t) ∧
          ∀ t ∈ recvRepresentations interp r S g' ms' msg,
            ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁'
              (.recv wire) [.rng coins, .accept pt] t →
            RecvCollision interp r S g' ms' t) := by
  refine Classical.byContradiction fun hno =>
    hnot_exc ⟨⟨t₁, ht₁⟩, fun τ₁' g' ms' hex' hnrc' => ?_⟩
  by_cases hac :
      (∃ t ∈ recvRepresentations interp r S g' ms' msg,
        ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁'
          (.recv wire) [.rng coins, .accept pt] t) ∧
      ∀ t ∈ recvRepresentations interp r S g' ms' msg,
        ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁'
          (.recv wire) [.rng coins, .accept pt] t →
        RecvCollision interp r S g' ms' t
  · exact Or.inr hac
  · refine Or.inl fun t' ht' => Classical.byContradiction fun hnc => ?_
    exact hno ⟨τ₁', g', ms', t', hex', hnrc', ht',
      fun hc => hnc (Or.inl hc), fun hrs => hnc (Or.inr hrs), hac⟩

theorem not_acceptCollision_of_bridgeC
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {τ₁' : List MachineEvent} {me : Participant}
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras}
    {g_sess : GhostState HwBytes} {wire msg pt : HwBytes} {inner : SignalMessage}
    {rc : BitVec 256} {g' : Ghost} {ms' : List Move}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hwf : ProtocolSetupWF r) (hwho : who[(callStarts τ₁').length]? = some me)
    (hrel : PureCRel (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok records sent accepted τ₁')
    (hc' : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok g' ms' τ₁')
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_sess wire msg pt inner rc)
    (hnac_cli : ¬ ((∃ t ∈ recvRepresentations (interpOfParams interp P) r
            (compSemOf (interpOfParams interp P) r) g' ms' msg,
          ModelAcceptsTermAfterAttackerSendsMoves (interpOfParams interp P) r
            (compSemOf (interpOfParams interp P) r) who ok g' ms' τ₁' (.recv wire)
            [.rng (CryptoGames.HMAC.keyToBytes32 rc), .accept pt] t) ∧
        ∀ t ∈ recvRepresentations (interpOfParams interp P) r
            (compSemOf (interpOfParams interp P) r) g' ms' msg,
          ModelAcceptsTermAfterAttackerSendsMoves (interpOfParams interp P) r
            (compSemOf (interpOfParams interp P) r) who ok g' ms' τ₁' (.recv wire)
            [.rng (CryptoGames.HMAC.keyToBytes32 rc), .accept pt] t →
          RecvCollision (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
            g' ms' t)) :
    ¬ AcceptCollision (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
        who ok g' ms' τ₁' (.recv wire)
        ((if pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_sess).state
            inner.senderRatchetKey then
          [MachineEvent.rng (CryptoGames.HMAC.keyToBytes32 rc)] else []) ++ [.accept pt]) msg := by
  let interp' := interpOfParams interp P
  let coins := keyToBytes32 rc
  have hcoins_len : coins.length = 32 := by simp [coins, keyToBytes32]
  have hcoins_ne : coins ≠ [] := by simp [coins, keyToBytes32]
  rintro ⟨⟨t₁, ht₁, hacc₁⟩, hall_col⟩
  apply hnac_cli
  refine ⟨⟨t₁, ht₁, _, coinSplit_tail_of_draw _ hcoins_ne, hacc₁⟩, fun t₂ ht₂ hacc_cli₂ => ?_⟩
  by_contra hncol₂
  have htwo := (acceptsViaCli_iff_two_mids (σ_rest := []) hcoins_len).mp hacc_cli₂
  cases hdraw : pureDrawsCoins (cryptoOf' interp') (pqSession x g_sess).state inner.senderRatchetKey
  · dsimp only [interp'] at hdraw
    simp only [hdraw, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hall_col
    rcases htwo with h0 | h32
    · exact hncol₂ (hall_col t₂ ht₂ h0)
    · exact hncol₂ (bridgeC_caseA hext hagree hwf hwho hrel hc' hbin hdraw ht₂ h32)
  · dsimp only [interp'] at hdraw
    simp only [hdraw, ↓reduceIte, List.cons_append, List.nil_append] at hall_col
    rcases htwo with h0 | h32
    · exact hncol₂ (bridgeC_caseB hext hagree hwf hwho hrel hc' hbin hdraw ht₂ h0)
    · exact hncol₂ (hall_col t₂ ht₂ h32)

private theorem clean_prefix_and_snoc_of_invisible {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {τ'_pre blk : List MachineEvent} {g' : Ghost} {ms'_pre pre post : List Move} {m : Move}
    (hc_ext : Clean interp' r S who ok g' (ms'_pre ++ (pre ++ m :: post)) (τ'_pre ++ blk))
    (hpre_len : τ'_pre.length = (runVis r ms'_pre).length)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms'_pre) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms'_pre)).1) post) :
    Clean interp' r S who ok g' (ms'_pre ++ pre) τ'_pre ∧
      Clean interp' r S who ok g' ((ms'_pre ++ pre) ++ [m]) (τ'_pre ++ blk) := by
  have hpre_vis := invisible_vis_nil pre _ hpre
  have hpost_vis := invisible_vis_nil post _ hpost
  have hvis_pre2 : runVis r (ms'_pre ++ pre) = runVis r ms'_pre := by
    rw [runVis_append, hpre_vis, List.append_nil]
  have hlen_pre2 : τ'_pre.length = (runVis r (ms'_pre ++ pre)).length :=
    hpre_len.trans (congrArg List.length hvis_pre2).symm
  have hc_ext' : Clean interp' r S who ok g' ((ms'_pre ++ pre) ++ (m :: post)) (τ'_pre ++ blk) := by
    rwa [List.append_assoc]
  have hvis_eq : runVis r ((ms'_pre ++ pre) ++ (m :: post)) =
      runVis r ((ms'_pre ++ pre) ++ [m]) := by
    change runVis r ((ms'_pre ++ pre) ++ ([m] ++ post)) = _
    rw [← List.append_assoc, runVis_append, runTrace_snoc, runTrace_append,
      hpost_vis, List.append_nil]
  have hlen_m : (τ'_pre ++ blk).length = (runVis r ((ms'_pre ++ pre) ++ [m])).length :=
    hc_ext'.1.1.2.2.2.2.2.length_eq.trans (congrArg List.length hvis_eq)
  have hc_ext''' : Clean interp' r S who ok g' (((ms'_pre ++ pre) ++ [m]) ++ post)
      ((τ'_pre ++ blk) ++ []) := by
    rw [List.append_nil]; simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc_ext
  exact ⟨clean_prefix hlen_pre2 hc_ext', clean_prefix hlen_m hc_ext'''⟩

private theorem session_cut_decrypt_info {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant}
    {τ'_pre τ₂ : List MachineEvent} {wire out coins : HwBytes}
    {g' : Ghost} {ms'_pre δ : List Move}
    (hcoins_len : coins.length = 32)
    (hB_blk : XplBlock interp' r S who g' ms'_pre δ τ'_pre (.recv wire :: τ₂))
    (hrng_cli : RngLengthsFaithfulCli interp' r S g' (ms'_pre ++ δ))
    (hcs₂ : CoinSplit [.rng coins, .accept out] τ₂)
    (hNoBobStart : ∀ (pre post : List Move) (b a : Participant)
        (kh : _root_.DY.Libsignal.PQXDH.BobKeyHandles) (regIdxA : Nat)
        (mh : _root_.DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat)
        (spqrMsgIdx : UInt32) (shown : Nat) (pieces : List HwBytes),
      δ = pre ++ Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown :: post →
      τ₂ = pieces.map .rng ++ [.accept out] →
      MovesFrom InvisibleNoEffect (runTraceMoves r ms'_pre) pre →
      List.Forall₂ (EventMatchesEntry interp' r S g') (.recv wire :: τ₂)
        ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).vis
          (runTraceMoves r (ms'_pre ++ pre))) → False) :
    ∃ pre m post msgIdx t_rep,
      δ = pre ++ m :: post ∧
      MovesFrom InvisibleNoEffect (runTraceMoves r ms'_pre) pre ∧
      MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms'_pre)).1) post ∧
      ((∃ q sIdx mIdx pqIdx spIdx w, m = .decrypt q sIdx mIdx pqIdx spIdx w) ∨
       (∃ q sIdx mIdx skIdx pqIdx spIdx w, m = .decryptSkipped q sIdx mIdx skIdx pqIdx spIdx w)) ∧
      (τ₂ = [.accept out] ∨ τ₂ = [.rng coins, .accept out]) ∧
      m.decryptMsgIdx? = some msgIdx ∧
      (runTraceMoves r (ms'_pre ++ pre)).getMessageSentAt msgIdx = some t_rep ∧
      rcvMoveTerm (runTraceMoves r (ms'_pre ++ pre)) m = some t_rep := by
  obtain ⟨pieces, hτ₂_eq⟩ : ∃ pieces : List HwBytes, τ₂ = pieces.map .rng ++ [.accept out] := by
    cases hcs₂ with
    | keep hne _ => exact absurd rfl (hne coins)
    | @split _ pieces _ τ_after _ _ hcs_after =>
      cases hcs_after with | keep _ hcs_nil => cases hcs_nil; exact ⟨pieces, rfl⟩
  have hhead : ∀ e ∈ (MachineEvent.recv wire :: τ₂).head?,
      eventKind e = .recv ∨ eventKind e = .pt := fun e he => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he; subst he; exact Or.inl rfl
  have htail : ∀ e ∈ (MachineEvent.recv wire :: τ₂).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := fun e he => by
    simp only [List.tail_cons, hτ₂_eq, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨_, _, rfl⟩ | rfl <;> simp [eventKind]
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, ha0, hm0⟩, hpost⟩ :=
    xpl_oneMove hB_blk hhead (List.cons_ne_nil _ _) htail
  have hrun_pre : (runMoves pre (runTraceMoves r ms'_pre)).1 = runTraceMoves r (ms'_pre ++ pre) :=
    (runTrace_append r ms'_pre pre).symm
  have ha := hrun_pre ▸ ha0
  have hm_vis : List.Forall₂ (EventMatchesEntry interp' r S g') (.recv wire :: τ₂)
      (m.vis (runTraceMoves r (ms'_pre ++ pre))) := hrun_pre ▸ hm0
  obtain ⟨v0, hv0, hv0k, _⟩ := xpl_head_entry hm_vis rfl
  have hrk := xpl_recvHeadKind m (runTraceMoves r (ms'_pre ++ pre)) hv0 hv0k
  obtain ⟨v_acc, hv_acc, hev_acc⟩ := xpl_forall₂_mem_left hm_vis (.accept out) (by simp [hτ₂_eq])
  have hv_acck : v_acc.kind = .accept := by rw [xpl_kind_of_matches hev_acc]; rfl
  have hm_dec : (∃ q sIdx mIdx pqIdx spIdx w, m = .decrypt q sIdx mIdx pqIdx spIdx w) ∨
      (∃ q sIdx mIdx skIdx pqIdx spIdx w, m = .decryptSkipped q sIdx mIdx skIdx pqIdx spIdx w) := by
    cases m with
    | aliceStart a _ _ _ _ _ =>
      rcases xpl_accept_by (p := a) _ _ hv_acc hv_acck (Or.inr rfl) with h | h <;> cases h
    | bobStart b pbk otpk pqpk msgIdx w spIdx opIdx =>
      exact (hNoBobStart pre post b pbk otpk pqpk msgIdx w spIdx opIdx pieces rfl hτ₂_eq hpre
        hm_vis).elim
    | decrypt q sIdx mIdx pqIdx spIdx w => exact Or.inl ⟨q, sIdx, mIdx, pqIdx, spIdx, w, rfl⟩
    | decryptSkipped q sIdx mIdx skIdx pqIdx spIdx w =>
      exact Or.inr ⟨q, sIdx, mIdx, skIdx, pqIdx, spIdx, w, rfl⟩
    | reject _ =>
      rcases xpl_accept_by (p := r.alice) _ _ hv_acc hv_acck (Or.inl rfl) with h | h <;> cases h
    | _ => exact False.elim hrk
  have hread : isReadMove m = true := by
    rcases hm_dec with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> rfl
  have hexp_nil : exposures (runTraceMoves r (ms'_pre ++ pre))
      (m.next (runTraceMoves r (ms'_pre ++ pre))) = [] := by
    cases hexp : exposures (runTraceMoves r (ms'_pre ++ pre))
        (m.next (runTraceMoves r (ms'_pre ++ pre))) with
    | nil => rfl
    | cons v_leak _ =>
      have hv_mem_exp : v_leak ∈ exposures (runTraceMoves r (ms'_pre ++ pre))
          (m.next (runTraceMoves r (ms'_pre ++ pre))) := by simp [hexp]
      obtain ⟨ev_l, hev_l_mem, hev_l_match⟩ := xpl_forall₂_mem_right hm_vis v_leak
        (by rw [xpl_vis_eq]; exact List.mem_append_right _ hv_mem_exp)
      have hev_lk : eventKind ev_l = .leak := by
        rw [← xpl_kind_of_matches hev_l_match]; exact xpl_exposures_kind hv_mem_exp
      rcases List.mem_cons.mp hev_l_mem with rfl | htl_mem
      · simp [eventKind] at hev_lk
      · exact ((htail ev_l htl_mem).2.2 hev_lk).elim
  have hrng_m : ∀ (v : VisEntry) (t : _root_.DY.Bytes),
      v ∈ m.vis (runTraceMoves r (ms'_pre ++ pre)) → v.kind = .rng → v.layout = .single →
      v.terms = [t] → (gamma interp' S g' t).length = 32 := by
    have hidx : (ms'_pre ++ (pre ++ m :: post))[(ms'_pre ++ pre).length]? = some m := by
      rw [← List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htake : (ms'_pre ++ (pre ++ m :: post)).take (ms'_pre ++ pre).length = ms'_pre ++ pre := by
      rw [← List.append_assoc, List.take_left]
    have h := hrng_cli (ms'_pre ++ pre).length m hidx; dsimp only at h; rw [htake] at h
    exact h (List.any_eq_true.mpr ⟨v0, hv0, by rw [hv0k]; rfl⟩)
  have hdich := (accepted_recv_blk_dichotomy_of_rngLengths
    hcoins_len hrng_m hread ha hexp_nil (.keep (fun _ h => by cases h) hcs₂) hm_vis).1
  have hτ₂_dich : τ₂ = [.accept out] ∨ τ₂ = [.rng coins, .accept out] :=
    hdich.imp (fun h => (List.cons.inj h).2) (fun h => (List.cons.inj h).2)
  obtain ⟨msgIdx, hm_idx, t_rep, hget_rep⟩ :
      ∃ msgIdx, m.decryptMsgIdx? = some msgIdx ∧
        ∃ t_rep, (runTraceMoves r (ms'_pre ++ pre)).getMessageSentAt msgIdx = some t_rep := by
    rcases hm_dec with ⟨q, sIdx, mIdx, pqIdx, spIdx, w, rfl⟩ |
        ⟨q, sIdx, mIdx, skIdx, pqIdx, spIdx, w, rfl⟩ <;>
    · cases hget : (runTraceMoves r (ms'_pre ++ pre)).getMessageSentAt mIdx with
      | some t_rep => exact ⟨mIdx, rfl, t_rep, hget⟩
      | none =>
        rw [Move.vis, hexp_nil, List.append_nil] at hv0
        simp [decVis, hget, rngEntry] at hv0
        rcases hv0 with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hv0k
  exact ⟨pre, m, post, msgIdx, t_rep, rfl, hpre, hpost, hm_dec, hτ₂_dich, hm_idx, hget_rep,
    rcvMoveTerm_of_decryptMsgIdx_some hm_idx hget_rep⟩

theorem session_cut_tau2_eq_mid
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {τ'_pre τ₂ : List MachineEvent} {me : Participant}
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras}
    {g_sess : GhostState HwBytes} {wire msg out : HwBytes} {inner : SignalMessage}
    {rc : BitVec 256} {g' : Ghost} {ms'_pre δ : List Move}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hwf : ProtocolSetupWF r) (hwho : who[(callStarts τ'_pre).length]? = some me)
    (hrel_pre : PureCRel (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok records sent accepted τ'_pre)
    (hc_ext : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok g' (ms'_pre ++ δ) (τ'_pre ++ (.recv wire :: τ₂)))
    (hB_blk : XplBlock (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who g' ms'_pre δ τ'_pre (.recv wire :: τ₂))
    (hrng_cli : RngLengthsFaithfulCli (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) g' (ms'_pre ++ δ))
    (hcs₂ : CoinSplit [.rng (CryptoGames.HMAC.keyToBytes32 rc), .accept out] τ₂)
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_sess wire msg out inner rc)
    (hNoBobStart : ∀ (pre post : List Move) (b a : Participant)
        (kh : _root_.DY.Libsignal.PQXDH.BobKeyHandles) (regIdxA : Nat)
        (mh : _root_.DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat)
        (spqrMsgIdx : UInt32) (shown : Nat) (pieces : List HwBytes),
      δ = pre ++ Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown :: post →
      τ₂ = pieces.map .rng ++ [.accept out] →
      MovesFrom InvisibleNoEffect (runTraceMoves r ms'_pre) pre →
      List.Forall₂ (EventMatchesEntry (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) g') (.recv wire :: τ₂)
        ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).vis
          (runTraceMoves r (ms'_pre ++ pre))) → False)
    (hCurNoCol : ∀ (pre post : List Move) (m : Move) (mid : List MachineEvent)
        (t_rep : _root_.DY.Bytes),
      (mid = [] ∨ mid = [.rng (CryptoGames.HMAC.keyToBytes32 rc)]) →
      δ = pre ++ m :: post → τ₂ = mid ++ [.accept out] →
      MovesFrom InvisibleNoEffect (runTraceMoves r ms'_pre) pre →
      MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms'_pre)).1) post →
      ((∃ q sIdx mIdx pqIdx spIdx w, m = .decrypt q sIdx mIdx pqIdx spIdx w) ∨
       (∃ q sIdx mIdx skIdx pqIdx spIdx w, m = .decryptSkipped q sIdx mIdx skIdx pqIdx spIdx w)) →
      rcvMoveTerm (runTraceMoves r (ms'_pre ++ pre)) m = some t_rep →
      t_rep ∈ recvRepresentations (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) g' (ms'_pre ++ pre) msg ∧
        ¬ RecvCollision (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) g' (ms'_pre ++ pre) t_rep) :
    τ₂ = (if pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_sess).state
            inner.senderRatchetKey then
          [MachineEvent.rng (CryptoGames.HMAC.keyToBytes32 rc)] else []) ++ [.accept out] := by
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  let coins := keyToBytes32 rc
  have hcoins_ne : coins ≠ [] := by simp [coins, keyToBytes32]
  obtain ⟨pre, m, post, msgIdx, t_rep, rfl, hpre, hpost, hm_dec, hτ₂_dich, hm_idx, hget_rep,
      hrcv_term⟩ :=
    session_cut_decrypt_info (by simp [keyToBytes32]) hB_blk hrng_cli hcs₂ hNoBobStart
  obtain ⟨hc_pre2, hc_m⟩ := clean_prefix_and_snoc_of_invisible hc_ext
    hB_blk.pre.2.2.2.2.2.length_eq hpre hpost
  have hget_ext :
      (runTraceMoves r ((ms'_pre ++ pre) ++ [].map .attackerSend)).getMessageSentAt msgIdx =
        some t_rep := by rw [List.map_nil, List.append_nil]; exact hget_rep
  rcases hτ₂_dich with rfl | rfl
  · obtain ⟨ht_rep, hnc_rep⟩ :=
      hCurNoCol pre post m [] t_rep (Or.inl rfl) rfl rfl hpre hpost hm_dec hrcv_term
    have hacc_via : ModelAcceptsTermAfterCoinSplit interp' r S who ok g' (ms'_pre ++ pre) τ'_pre
        (.recv wire) [.accept out] t_rep :=
      ⟨[], m, msgIdx, 0, out, g', (fun _ h => nomatch h), hm_idx, rfl, (fun _ _ => rfl), hget_ext,
        rfl, rfl, by simpa only [List.map_nil, List.append_nil, List.take_succ_cons, List.take_zero] using hc_m.1⟩
    cases hdraw : pureDrawsCoins (cryptoOf' interp') (pqSession x g_sess).state
        inner.senderRatchetKey
    · rfl
    · exact absurd (bridgeC_caseB hext hagree hwf hwho hrel_pre
        hc_pre2 hbin hdraw ht_rep hacc_via) hnc_rep
  · obtain ⟨ht_rep, hnc_rep⟩ :=
      hCurNoCol pre post m [.rng coins] t_rep (Or.inr rfl) rfl rfl hpre hpost hm_dec hrcv_term
    have hacc_via : ModelAcceptsTermAfterCoinSplit interp' r S who ok g' (ms'_pre ++ pre) τ'_pre
        (.recv wire) [.rng coins, .accept out] t_rep :=
      ⟨[], m, msgIdx, 1, out, g', (fun _ h => nomatch h), hm_idx, rfl, (fun _ _ => rfl), hget_ext,
        rfl, by simp [eventKind], by simpa only [List.map_nil, List.append_nil, List.take_succ_cons, List.take_zero] using hc_m.1⟩
    cases hdraw : pureDrawsCoins (cryptoOf' interp') (pqSession x g_sess).state
        inner.senderRatchetKey
    · exact absurd (bridgeC_caseA hext hagree hwf hwho hrel_pre
        hc_pre2 hbin hdraw ht_rep hacc_via) hnc_rep
    · rfl

end Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
