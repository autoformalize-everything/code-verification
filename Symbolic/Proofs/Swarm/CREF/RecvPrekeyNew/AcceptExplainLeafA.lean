/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKeyDefs
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
import Symbolic.Proofs.RngG.R3ModelInv
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.MacInv
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeel
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpqrRkForgedMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Trunc

/-!
# Forged Pre-Key Wire Representation Construction

Proves canonical X25519 key equivalence under `gamma` and constructs forged attacker-known pre-key
wire representations from an attacker-known receive seed.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Proofs.libsignal.RngG.CliPure.R3
open Proofs.libsignal.RngG.R3

open CryptoGames.LibsignalSession (ChainKey MessageKeyGenerator ReceiverChain PublicKey RatchetState
  Crypto Mut maxMessageKeys ShaCompress)
open CryptoVerification.SessionModel (chainStepN)
open CryptoVerification.SessionModel.AdvanceAndFrame
open LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec receiverChainToChainRec)

/-- Per-chain well-formedness: cached counters `Nodup`, each below the chain-key index. -/
@[expose] def ChainKeysWF (ch : ReceiverChain) : Prop :=
  (ch.messageKeys.map MessageKeyGenerator.counter).Nodup ∧
  ∀ k ∈ ch.messageKeys, ∃ ck, ch.chainKey = some ck ∧ k.counter < ck.index

/-- Model-level receiver-chain well-formedness: sender ratchet keys `Nodup`, every chain
`ChainKeysWF`. -/
@[expose] def ChainsWFm (cs : List ReceiverChain) : Prop :=
  (cs.map ReceiverChain.senderRatchetKey).Nodup ∧ ∀ ch ∈ cs, ChainKeysWF ch

/-- Record-level receiver-chain well-formedness on `RecordRec`. -/
@[expose] def RecordChainsWF3 (rec : DY.Libsignal.Rust.RecordRec) : Prop :=
  (rec.current.receiverChains.map DY.Libsignal.Rust.ChainRec.senderRatchetKey).Nodup ∧
  (∀ c ∈ rec.current.receiverChains, (c.messageKeys.map Prod.fst).Nodup) ∧
  ∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys, ∃ ck, c.chainKey = some ck ∧ k.1 < ck.1

private theorem advanceChain_keysWF (F : ShaCompress) (their : PublicKey)
    (c : BitVec 32) (n : Nat) (ck : ChainKey) (st : RatchetState) (ci : Nat) (ch : ReceiverChain)
    (hn : ck.index.toNat + n = c.toNat) (hci : st.findReceiverChainIndex their = some ci)
    (hch : st.receiverChains[ci]? = some ch)
    (hnd : (ch.messageKeys.map MessageKeyGenerator.counter).Nodup)
    (hlt : ∀ k ∈ ch.messageKeys, k.counter < ck.index) :
    ∃ mks' : List MessageKeyGenerator,
      (RatchetState.advanceChain F their c n ck).exec st = (.ok (chainStepN F n ck),
          { st with receiverChains := st.receiverChains.set ci { ch with messageKeys := mks' } }) ∧
      (mks'.map MessageKeyGenerator.counter).Nodup ∧ (∀ k ∈ mks', k.counter < c) := by
  induction n generalizing ck st ch with
  | zero =>
    refine ⟨ch.messageKeys, ?_, hnd, fun k hk =>
      BitVec.eq_of_toNat_eq (by omega) ▸ hlt k hk⟩
    simp only [RatchetState.advanceChain, exec_pure, chainStepN]
    rw [show { ch with messageKeys := ch.messageKeys } = ch from rfl,
        set_eq_self_of_getElem?_eq_some st.receiverChains ci ch hch]
  | succ m ih =>
    have hlt0 := index_lt_of_add_succ_eq ck c m hn
    have hnext := nextChainKey_eq_of_ne F ck (index_ne_allOnes_of_add_succ_eq ck c m hn)
    let keys := if maxMessageKeys < (ck.messageKeys F :: ch.messageKeys).length then
      (ck.messageKeys F :: ch.messageKeys).dropLast else (ck.messageKeys F :: ch.messageKeys)
    let ch₁ : ReceiverChain := { ch with messageKeys := keys }
    let st₁ : RatchetState := { st with receiverChains := st.receiverChains.set ci ch₁ }
    have hstore := storeSkippedKey_exec_some their (ck.messageKeys F) st ci ch hci hch
    have hci₁ : st₁.findReceiverChainIndex their = some ci := by
      rw [findReceiverChainIndex_set_thm st their ci ch₁ ⟨ch, hch, rfl⟩, hci]
    have hsub : keys.Sublist (ck.messageKeys F :: ch.messageKeys) := by
      dsimp only [keys]; split
      · exact List.dropLast_sublist _
      · exact List.Sublist.refl _
    have hndFull : ((ck.messageKeys F :: ch.messageKeys).map MessageKeyGenerator.counter).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hnd⟩
      obtain ⟨k, hk, hkc⟩ := List.mem_map.mp hmem
      have h := hlt k hk; rw [hkc] at h; exact absurd h (BitVec.lt_irrefl _)
    have hstepIdx : (step1 F ck).index.toNat = ck.index.toNat + 1 := by
      have := step1_index_toNat_add F ck c m hn; omega
    have hlt₁ : ∀ k ∈ ch₁.messageKeys, k.counter < (step1 F ck).index := fun k hk => by
      rcases List.mem_cons.mp (hsub.subset hk) with rfl | hold
      · rw [BitVec.lt_def, hstepIdx]; change ck.index.toNat < _; omega
      · have h1 := hlt k hold; rw [BitVec.lt_def] at h1 ⊢; omega
    obtain ⟨mks', hExec, hnd', hlt'⟩ := ih (step1 F ck) st₁ ch₁
      (step1_index_toNat_add F ck c m hn) hci₁
      (getElem?_set_eq_of_some st.receiverChains ci ch ch₁ hch) (hndFull.sublist (hsub.map _)) hlt₁
    refine ⟨mks', ?_, hnd', hlt'⟩
    simp only [RatchetState.advanceChain, hlt0, ↓reduceIte, exec_bind, hstore, exec_liftE, hnext]
    rw [hExec]; simp only [chainStepN, st₁, ch₁, set_set_eq]; rfl

private theorem chainsWFm_advance_set
    {F : ShaCompress} {their : PublicKey} {counter : BitVec 32}
    {ck ck_adv ck_next : ChainKey} {r1 r_adv r2 : RatchetState} (hNotLt : ¬ (counter < ck.index))
    (hAdv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r1 =
      (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv = (.ok (), r2))
    (hwf : ChainsWFm r1.receiverChains)
    (hbound : ∀ ch ∈ r1.receiverChains, ch.senderRatchetKey = their →
      ∀ k ∈ ch.messageKeys, k.counter < ck.index) :
    ChainsWFm r2.receiverChains := by
  obtain ⟨hLe, hNeAll, _, _, _, hNextIdx, ci, ch, _, hci, hch, hsrk, _, _⟩ :=
    advanceChain_setReceiverChainKey_ok_inv hNotLt hAdv hNext hSet
  have hchMem := mem_of_getElem?_some r1.receiverChains ci ch hch
  obtain ⟨mks', hExec, hnd', hlt'⟩ := advanceChain_keysWF F their counter
    (counter - ck.index).toNat ck r1 ci ch (index_toNat_add_sub_eq ck counter hLe) hci hch
    (hwf.2 ch hchMem).1 (hbound ch hchMem hsrk)
  rw [hExec] at hAdv; injection hAdv with _ hRadv
  let ch_mid : ReceiverChain := { ch with messageKeys := mks' }
  have hci_adv : r_adv.findReceiverChainIndex their = some ci := by
    rw [← hRadv, findReceiverChainIndex_set_thm r1 their ci ch_mid ⟨ch, hch, rfl⟩, hci]
  have hch_adv : r_adv.receiverChains[ci]? = some ch_mid :=
    hRadv ▸ getElem?_set_eq_of_some r1.receiverChains ci ch ch_mid hch
  rw [setReceiverChainKey_exec_some their ck_next r_adv ci ch_mid hci_adv hch_adv] at hSet
  injection hSet with _ hR2
  have hrcs : r2.receiverChains =
      r1.receiverChains.set ci { ch with chainKey := some ck_next, messageKeys := mks' } := by
    rw [← hR2, ← hRadv]; simp only [ch_mid, set_set_eq]
  rw [hrcs]
  refine ⟨?_, fun rc hrc => ?_⟩
  · change ((r1.receiverChains.set ci { ch with chainKey := some ck_next, messageKeys := mks' }).map
      ReceiverChain.senderRatchetKey).Nodup
    rw [map_set_of_eq ReceiverChain.senderRatchetKey r1.receiverChains ci
      { ch with chainKey := some ck_next, messageKeys := mks' } ⟨ch, hch, rfl⟩]
    exact hwf.1
  rcases mem_set_or r1.receiverChains ci _ rc hrc with rfl | hold
  · refine ⟨hnd', fun k hk => ⟨ck_next, rfl, ?_⟩⟩
    rw [hNextIdx]
    have hlt_k := hlt' k hk
    have hne : counter.toNat ≠ 2 ^ 32 - 1 := fun h =>
      hNeAll (BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_allOnes]))
    have hlt_all : counter.toNat < 2 ^ 32 := counter.isLt
    bv_omega
  · exact hwf.2 rc hold

theorem chainsWFm_existing
    {F : ShaCompress} {their : PublicKey} {counter : BitVec 32}
    {ck ck_adv ck_next : ChainKey} {r0 r_adv r2 : RatchetState}
    (hFind : r0.findReceiverChainKey their = .ok (some ck)) (hNotLt : ¬ (counter < ck.index))
    (hAdv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r0 =
      (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv = (.ok (), r2))
    (hwf : ChainsWFm r0.receiverChains) :
    ChainsWFm r2.receiverChains := by
  obtain ⟨ci, rc, _, hrc, hsrk', hrck⟩ := findReceiverChainKey_ok_some r0 their ck hFind
  have hrcMem := mem_of_getElem?_some r0.receiverChains ci rc hrc
  refine chainsWFm_advance_set hNotLt hAdv hNext hSet hwf fun ch hch hsrk k hk => ?_
  have hchEq : ch = rc := List.inj_on_of_nodup_map hwf.1 hch hrcMem (hsrk.trans hsrk'.symm)
  subst hchEq
  obtain ⟨ck', hck', hlt⟩ := (hwf.2 ch hch).2 k hk
  cases Option.some.inj (hrck.symm.trans hck'); exact hlt

theorem chainsWFm_ratchet
    {C : Crypto} {their : PublicKey} {coins : BitVec 256} {counter : BitVec 32}
    {ck ck_adv ck_next : ChainKey} {r0 r1 r_adv r2 : RatchetState}
    (hFind : r0.findReceiverChainKey their = .ok none)
    (hDh : Mut.exec (RatchetState.dhRatchetStep C their coins) r0 = (.ok ck, r1))
    (hNotLt : ¬ (counter < ck.index))
    (hAdv : Mut.exec (RatchetState.advanceChain C.F their counter (counter - ck.index).toNat ck) r1 =
      (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey C.F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv = (.ok (), r2))
    (hwf : ChainsWFm r0.receiverChains) :
    ChainsWFm r2.receiverChains := by
  obtain ⟨_, _, _, _, _, _, _, hR1⟩ := dhRatchetStep_ok_inv hDh
  have hnone := findReceiverChainKey_ok_none r0 their hFind
  have hnotin : ∀ ch ∈ r0.receiverChains, ch.senderRatchetKey ≠ their := fun ch hch heq => by
    have hall := List.findIdx?_eq_none_iff.mp hnone ch hch; simp [heq] at hall
  let newCh : ReceiverChain := ⟨their, some ck, []⟩
  have hsub : (RatchetState.evictReceiverChains (r0.receiverChains ++ [newCh])).Sublist
      (r0.receiverChains ++ [newCh]) := List.drop_sublist _ _
  have hwfApp : ChainsWFm (r0.receiverChains ++ [newCh]) := by
    refine ⟨?_, fun ch hch => ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hwf.1, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp ha
      exact hnotin ch hch (hab.trans hb)
    · rcases List.mem_append.mp hch with hold | hnew
      · exact hwf.2 ch hold
      · rw [List.mem_singleton.mp hnew]; exact ⟨List.nodup_nil, fun _ hk => nomatch hk⟩
  have hwf1 : ChainsWFm r1.receiverChains :=
    hR1 ▸ ⟨hwfApp.1.sublist (hsub.map _), fun ch hch => hwfApp.2 ch (hsub.subset hch)⟩
  refine chainsWFm_advance_set hNotLt hAdv hNext hSet hwf1 fun ch hch hsrk k hk => ?_
  rw [hR1] at hch
  rcases List.mem_append.mp (hsub.subset hch) with hold | hnew
  · exact absurd hsrk (hnotin ch hold)
  · rw [List.mem_singleton.mp hnew] at hk; cases hk

theorem chainsWFm_of_recordChainsWF3
    {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    (hwf : RecordChainsWF3 (sessionToRecordRec s)) :
    ChainsWFm s.state.receiverChains := by
  obtain ⟨h1, h2, h3⟩ := hwf
  simp only [sessionToRecordRec, sessionToSessionRec, List.map_map, List.forall_mem_map] at h1 h2 h3
  refine ⟨(show ((s.state.receiverChains.map ReceiverChain.senderRatchetKey).map
      PublicKey.serialize).Nodup by
      simpa [receiverChainToChainRec, List.map_map, Function.comp_def] using h1).of_map _,
    fun ch hch => ⟨by simpa [receiverChainToChainRec, List.map_map, Function.comp_def] using h2 ch hch,
      fun k hk => ?_⟩⟩
  obtain ⟨ckr, hckr, hlt⟩ := h3 ch hch (k.counter, k.seed)
    (by simp only [receiverChainToChainRec]; exact List.mem_map_of_mem hk)
  simp only [receiverChainToChainRec, Option.map_eq_some_iff] at hckr
  obtain ⟨ck, hck, rfl⟩ := hckr
  exact ⟨ck, hck, hlt⟩

theorem recordChainsWF3_of_chainsWFm
    {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    (hwf : ChainsWFm s.state.receiverChains) :
    RecordChainsWF3 (sessionToRecordRec s) := by
  obtain ⟨h1, h2⟩ := hwf
  have hinj : Function.Injective PublicKey.serialize := fun _ _ h =>
    publicKey_ext_bytes_toList (by simpa [PublicKey.serialize] using h)
  simp only [RecordChainsWF3, sessionToRecordRec, sessionToSessionRec, List.map_map,
    List.forall_mem_map]
  refine ⟨by simpa [receiverChainToChainRec, List.map_map, Function.comp_def] using h1.map hinj,
    fun ch hch => by simpa [receiverChainToChainRec, List.map_map, Function.comp_def] using (h2 ch hch).1,
    fun ch hch kr hkr => ?_⟩
  simp only [receiverChainToChainRec, List.mem_map] at hkr
  obtain ⟨k, hk, rfl⟩ := hkr
  obtain ⟨ck, hck, hlt⟩ := (h2 ch hch).2 k hk
  exact ⟨(ck.index, CryptoGames.HMAC.keyToBytes32 ck.key), by simp [receiverChainToChainRec, hck], hlt⟩

end Proofs.libsignal.RngG.CliPure.R3

namespace Symbolic.Swarm.CREF.CliPureRcv.TRPure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
cref_open
cref_open_tr

theorem knows_setupPublic (r₀ : ProtocolSetup) (hNe : r₀.alice ≠ r₀.bob) (ms : List Move)
    (i : Nat) (hi : i = 0 ∨ i = 2) :
    (setupPublic r₀ i).AttackerKnows (runTraceMoves r₀ ms) := by
  apply setupSent_known
  let f (T : ExecTrace) : List DY.Bytes := (newIndices Trace.nil T).filterMap fun k => T.getMessageSentAt k
  have happ : ∀ {E : Type} [ExecTraceTypes.Has E] (T : ExecTrace) (e : E), f (T.append e) = f T ++
      (match ((T.append e).at? T.length : Option Network.ExecEntryT) with
       | none => [] | some entry => [entry.msg]) := fun {E _} T e => by
    have hpre : List.filterMap (fun k => (T.append e).getMessageSentAt k) (newIndices Trace.nil T) = f T :=
      List.filterMap_congr fun k hk => by
        have hlt : k < T.length := by simp [newIndices, DY.Trace.length_eq_1] at hk; omega
        simp only [DY.Trace.getMessageSentAt_eq_1, at?_append_of_lt T e hlt]
    dsimp only [f]
    rw [newIndices_nil_append, List.filterMap_append, hpre, List.filterMap_cons, List.filterMap_nil,
      DY.Trace.getMessageSentAt_eq_1]
    cases ((T.append e).at? T.length : Option Network.ExecEntryT) <;> simp [f]
  have hnet (T : ExecTrace) (b : DY.Bytes) : f (T.append (b1_NetE b)) = f T ++ [b] := by
    rw [happ, at?_append_eq T (b1_NetE b) rfl]
  have hnon {E : Type} [ExecTraceTypes.Has E] (T : ExecTrace) (e : E)
      (h : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option Network.ExecEntryT) = none) :
      f (T.append e) = f T := by
    rw [happ, at?_append_eq_of_proj T e rfl none h, List.append_nil]
  have hnil : f Trace.nil = [] := by simp [f, newIndices, DY.Trace.length_eq_1]
  have hsent : setupSent r₀ = f (if r₀.withOpk then b1_setupTr5 r₀.alice r₀.bob else b1_setupTr4 r₀.alice r₀.bob) := by
    rw [setupSent, b1_setupTrace_eq r₀ hNe]
  rw [setupPublic, hsent]
  rcases hi with rfl | rfl <;> cases r₀.withOpk <;>
    simp only [↓reduceIte, Bool.false_eq_true, b1_setupTr5, b1_setupTr4, b1_setupTr3, b1_setupTr2,
      b1_setupTr1, hnet, hnon _ (b1_RndE _) rfl, hnon _ (b1_EvE _) rfl, hnon _ (b1_StE _ _) rfl,
      hnil, List.nil_append, List.cons_append]
  all_goals first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

end Symbolic.Swarm.CREF.CliPureRcv.TRPure

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.TR hiding at?_append_of_lt
open Symbolic.Swarm.CREF.CliPureRcv.TRPure
cref_open
cref_open_tr
open DY DY.Libsignal DY.Libsignal.TripleRatchet DY.Libsignal.HwEvents DY.Libsignal.Rust
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames CryptoGames.HKDF CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin (Role)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Proofs.libsignal.Hooks2 (cryptoOf')
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

theorem getElem?_receiverChains_inj_of_nodup
    {rcs : List ReceiverChain} (hnodup : (rcs.map ReceiverChain.senderRatchetKey).Nodup)
    {i j : Nat} {rc₁ rc₂ : ReceiverChain} {pk : PublicKey}
    (h1 : rcs[i]? = some rc₁) (h2 : rcs[j]? = some rc₂)
    (hk1 : rc₁.senderRatchetKey = pk) (hk2 : rc₂.senderRatchetKey = pk) : i = j := by
  have hm1 : (rcs.map ReceiverChain.senderRatchetKey)[i]? = some pk := by rw [List.getElem?_map, h1]; exact congrArg some hk1
  have hm2 : (rcs.map ReceiverChain.senderRatchetKey)[j]? = some pk := by rw [List.getElem?_map, h2]; exact congrArg some hk2
  rw [List.getElem?_eq_getElem (by simpa using (List.getElem?_eq_some_iff.mp h1).1)] at hm1
  rw [List.getElem?_eq_getElem (by simpa using (List.getElem?_eq_some_iff.mp h2).1)] at hm2
  exact (List.Nodup.getElem_inj_iff hnodup).mp (Option.some.inj (hm1.trans hm2.symm))

theorem evalRecvWireWithCoinsW_noRatchet_inv
    (interpretation : ExternInterpretation) (body : HwBytes) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey) (newPqrState : HwBytes)
    (pqrKey : HKDF.Salt) (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey) (hck : rc.chainKey = some ck)
    (hstep_idx : ck.index ≤ m.counter)
    (hnodup : (g_rw.sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup)
    (hrecv_spqr : (spqrModelOf interpretation).recv g_rw.sess.state.pqRatchetState m.pqRatchet =
      .ok (newPqrState, pqrKey))
    (heval : PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation) (spqrModelOf interpretation) g_rw
      (purePinCoins none) = some (r.state, r.message)) :
    ∃ (role : Role) (remIk : IdentityKey) (ck_adv ck_next : ChainKey)
      (r_adv r2 : RatchetState) (mkGen : MessageKeyGenerator) (st' : SessionState (List (BitVec 8))),
      Role.ofWho g_rw.who = some role ∧ g_rw.sess.state.version.toNat = m.messageVersion.toNat ∧
      g_rw.sess.state.remoteIdentity = some remIk ∧
      (ratchetStateOf g_rw.sess.state).findReceiverChainKey m.senderRatchetKey = .ok (some ck) ∧
      ¬ (m.counter < ck.index) ∧
      (m.counter - ck.index).toNat ≤ (ratchetStateOf g_rw.sess.state).maxForwardJumps ∧
      Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F m.senderRatchetKey m.counter
        (m.counter - ck.index).toNat ck) (ratchetStateOf g_rw.sess.state) = (.ok ck_adv, r_adv) ∧
      ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next ∧
      Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck_next) r_adv = (.ok (), r2) ∧
      mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F ∧
      m.verifyMacWithAddresses (cryptoOf' interpretation).F (PureRecvEval.pureSerializeRole role.peer role)
        remIk g_rw.sess.state.localIdentity (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true ∧
      (Proofs.libsignal.SR.interpW interpretation).dec
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some r.message ∧
      st' = { g_rw.sess.state with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
        receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false } ∧
      r.state = CryptoVerification.E2E.Record.encodeRecord
        ⟨some { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }⟩ := by
  obtain ⟨role, remIk, r2, mkGen, st', hRole, hVer, hRem, hDec, hSt', hRec, hBr⟩ :=
    evalRecvWireWithCoinsW_ok_branch_g1 interpretation body r g_rw m newPqrState pqrKey
      hwire htry hrecv_spqr heval
  cases hBr with
  | ratchet _ _ _ _ _ hFind _ _ _ _ _ _ _ =>
    have hci := findReceiverChainKey_ok_none _ _ hFind
    unfold RatchetState.findReceiverChainIndex at hci
    have hF := (List.findIdx?_eq_none_iff.mp hci) rc (List.mem_of_getElem? hrc); simp [hrc_key] at hF
  | skipped ck' hFind hLt _ _ =>
    obtain ⟨ci', rc', _, hrc', hsrk', hck'⟩ := findReceiverChainKey_ok_some _ _ _ hFind
    obtain rfl := getElem?_receiverChains_inj_of_nodup hnodup hrc' hrc hsrk' hrc_key
    cases Option.some.inj (hrc'.symm.trans hrc); cases Option.some.inj (hck'.symm.trans hck)
    exact absurd hLt (BitVec.not_lt.mpr hstep_idx)
  | existing ck' ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    obtain ⟨ci', rc', _, hrc', hsrk', hck'⟩ := findReceiverChainKey_ok_some _ _ _ hFind
    obtain rfl := getElem?_receiverChains_inj_of_nodup hnodup hrc' hrc hsrk' hrc_key
    cases Option.some.inj (hrc'.symm.trans hrc); cases Option.some.inj (hck'.symm.trans hck)
    exact ⟨role, remIk, ck_adv, ck_next, r_adv, r2, mkGen, st', hRole, hVer, hRem, hFind, hNotLt,
      hJump, hAdv, hNext, hSet, hMkGen, hMac, hDec, hSt', hRec⟩

theorem nodup_and_lt_of_existing_tr {F : ShaCompress} {their : PublicKey} {counter : BitVec 32}
    {ck ck_adv ck_next : ChainKey} {r_adv r2 : RatchetState} {s s' : Session (List (BitVec 8))}
    (hFind : (ratchetStateOf s.state).findReceiverChainKey their = .ok (some ck))
    (hNotLt : ¬ (counter < ck.index))
    (hAdv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck)
      (ratchetStateOf s.state) = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv = (.ok (), r2))
    (hs' : s'.state.receiverChains = r2.receiverChains) (hwf : RecordChainsWF3 (sessionToRecordRec s)) :
    RecordChainsWF3 (sessionToRecordRec s') := by
  apply recordChainsWF3_of_chainsWFm; rw [hs']
  exact chainsWFm_existing hFind hNotLt hAdv hNext hSet (chainsWFm_of_recordChainsWF3 hwf)

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure

namespace Symbolic.Swarm.CREF

open DY.Libsignal.Refinement (torsionShift)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg trMsgKeys computeMac hmac
  hkdfBlock1 hkdfBlock3 lit messageVersion)
open DY.Libsignal.PQXDH (errToOption serializedIk)
open Symbolic.Swarm.CREF.MacInv
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Swarm.CREF.TR.G1.Spine

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

private theorem leaf_eq_of_uOf_eq_canonical {A B : HwBytes} (hA : A.length = 32) (hB : B.length = 32)
    (hAc : DY.X25519.leValue (A.map BitVec.toNat) < DY.X25519.p25519)
    (hBc : DY.X25519.leValue (B.map BitVec.toNat) < DY.X25519.p25519)
    (hu : x25519UCoord A = x25519UCoord B) : A = B := by
  have hp := TR.p25519_lt
  unfold x25519UCoord DY.X25519.uCoord at hu
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hAc hp), Nat.mod_eq_of_lt (Nat.lt_trans hBc hp),
    Nat.mod_eq_of_lt hAc, Nat.mod_eq_of_lt hBc] at hu
  rw [← TR.RecvRep.leBytes_leValue A, ← TR.RecvRep.leBytes_leValue B, hA, hB, hu]

private theorem leaf_torsionShift_length (i : ExternInterpretation) (point : HwBytes) (t : Fin 8) :
    (torsionShift i point t).length = point.length := by
  unfold torsionShift
  split
  · rfl
  · rename_i h
    have : point.length = 32 := (by simpa using h : ¬t = 0 ∧ point.length = 32).2
    split <;> first | rfl | (split <;> first | rfl | omega)

/-- `gamma` commutes with `normalizeX25519Key` on an honest X25519 public key whose wire bytes are
canonical and torsion-free. -/
theorem leaf_gamma_x25519Key_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold i) (hPubCanon : X25519PubCanonical i)
    (hRej : DY.Libsignal.PQXDH.Refinement.X25519TorsionShiftsRejected i) (ek sk : DY.Bytes)
    (hkey : DY.X25519.normalizeX25519Key ek = DY.DiffieHellman.dhPk sk)
    (hek_canon : DY.X25519.leValue ((gamma i S g ek).map BitVec.toNat) < DY.X25519.p25519)
    (hek_tf : DY.Libsignal.PQXDH.Refinement.X25519TorsionFree (gamma i S g ek)) :
    gamma i S g (DY.X25519.normalizeX25519Key ek) = gamma i S g ek := by
  unfold DY.X25519.normalizeX25519Key at hkey ⊢
  rcases hview : ek.view? DY.X25519.Variant.SubF with _ | x
  · rfl
  simp only [hview] at hkey ⊢
  have hpack : x.pack = ek := by simpa [hview] using DY.Bytes.pack_view? DY.X25519.Variant.SubF ek
  have hgamma_ek : gamma i S g ek =
      variantBytes (torsionShift i (gamma i S g x.key) x.torsion) x.variation := by
    rw [← hpack]; unfold gamma gamma'
    rw [DY.Bytes.rec_eq (concretizeVariant i) (concretizeAll i S g)]; rfl
  have hl_key : (gamma i S g x.key).length = 32 := by
    rw [hkey, TR.gamma_dhPk]; exact hEq.x25519_public_key_length (clamp (gamma i S g sk))
  have hk_canon : DY.X25519.leValue ((gamma i S g x.key).map BitVec.toNat) < DY.X25519.p25519 := by
    rw [hkey, TR.gamma_dhPk]; exact hPubCanon (clamp (gamma i S g sk))
  have hs := TR.variantBytes_spec _ (by rw [leaf_torsionShift_length i _ x.torsion, hl_key]) x.variation
  have hu_eq : x25519UCoord (gamma i S g ek) = x25519UCoord (gamma i S g x.key) := by
    by_contra hne
    have hu_ek_ts : x25519UCoord (gamma i S g ek) =
        x25519UCoord (torsionShift i (gamma i S g x.key) x.torsion) := hgamma_ek ▸ hs.2
    unfold x25519UCoord at hu_ek_ts hne
    rw [hkey, TR.gamma_dhPk] at hu_ek_ts hne
    exact hRej (clamp (gamma i S g sk)) x.torsion (gamma i S g ek) (hgamma_ek ▸ hs.1)
      hu_ek_ts hne hek_tf
  exact (leaf_eq_of_uOf_eq_canonical (hgamma_ek ▸ hs.1) hl_key hek_canon hk_canon hu_eq).symm

theorem leaf_isCanonicalKey_litOf (bs : HwBytes)
    (hnotlow : DY.X25519.isLowOrderKey (bs.map BitVec.toNat) = false) :
    PQXDH.isCanonicalKey (litOf bs) = true := by
  unfold PQXDH.isCanonicalKey PQXDH.x25519LowOrder DY.X25519.normalizeX25519Key
  have hv : (litOf bs).view? DY.X25519.Variant.SubF = none := DY.BytesView.view?_pack_eq_none _ _
  simp only [hv, Option.isNone_none, Bool.true_and, Bool.not_eq_true']
  change (match DY.Literal.bytesToLiteral
      (DY.Literal.literalToBytes (Bytes := DY.Bytes) ⟨(bs.map UInt8.ofBitVec).toArray⟩) with
    | some b => DY.X25519.isLowOrderKey (b.data.toList.map UInt8.toNat)
    | none => false) = false
  rw [DY.Literal.bytesToLiteral_literalToBytes]
  simpa [Function.comp_def] using hnotlow

theorem leaf_forged_exactRep_of_ek
    {interpretation : ExternInterpretation} {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms : List Move} {acc : List MachineEvent}
    {b ct_wire pt : HwBytes} {p : PreKeyFields} {x' : PreKeyRep} {msg' : TRSignalMsg}
    {salt' seed' : DY.Bytes} (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    (hmp : MatchedPrefix interpretation r S who g ms acc) (hp : parsePreKeyWire b = some p)
    (hnk : ¬ KyberMismatchOn interpretation r S g p x')
    (hct_wire : p.kyberCiphertext = some (kyberKey ct_wire))
    (hct_len : ct_wire.length = 1568)
    (hopk_ok : p.preKeyId = none ∨ (r.withOpk = true ∧ p.preKeyId = some r.opkId))
    (hx' : x' ∈ preKeyRepresentations interpretation r S g ms b)
    (hparse : parseTrSignalMsg x'.msg = some msg')
    (hbss : TR.bobSaltSeed r p x' = some (salt', seed'))
    (hlow' : TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    (hctr'_le : msg'.counter.toNat ≤ TripleRatchet.maxForwardJumps)
    (hmac_T_gamma : gamma interpretation S g
      (TripleRatchet.computeMac (TripleRatchet.trMsgKeys salt' seed').macKey
        (PQXDH.serializedIk (setupPublic r 0))
        (PQXDH.serializedIk (setupPublic r 2)) msg'.wire) =
      gamma interpretation S g msg'.mac)
    (hdec_wire : interpretation DY.Libsignal.Refinement.aesCbcDecryptSymbol
      [gamma interpretation S g msg'.ciphertext,
       gamma interpretation S g (TripleRatchet.trMsgKeys salt' seed').cipherKey,
       (gamma interpretation S g (TripleRatchet.trMsgKeys salt' seed').iv).take 16] = some pt)
    (hpq_ne : gamma interpretation S g msg'.pqRatchet ≠ [])
    {ek_x salt seed : DY.Bytes} (hek_x_ak : ek_x.AttackerKnows (runTraceMoves r ms))
    (hek_x_gam : gamma interpretation S g ek_x = gamma interpretation S g x'.ek)
    (hek_x_can : PQXDH.isCanonicalKey ek_x = true)
    (hbss₀ : TR.bobSaltSeed r p { ek := ek_x, ct := x'.ct, msg := x'.msg } = some (salt, seed))
    (hseed_x_ak : seed.AttackerKnows (runTraceMoves r ms)) :
    ∃ (x : PreKeyRep) (msg : TRSignalMsg) (salt seed pqSalt m : DY.Bytes), x.ct = x'.ct ∧
      x ∈ preKeyRepresentations interpretation r S g ms b ∧
      PQXDH.isCanonicalKey x.ek = true ∧
      parseTrSignalMsg x.msg = some msg ∧
      TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
      TR.bobSaltSeed r p x = some (salt, seed) ∧
      pqSalt.AttackerKnows (runTraceMoves r ms) ∧
      msg.mac = TripleRatchet.computeMac (TripleRatchet.trMsgKeys pqSalt seed).macKey
        (PQXDH.serializedIk (setupPublic r 0))
        (PQXDH.serializedIk (setupPublic r 2)) msg.wire ∧
      PQXDH.errToOption (DY.SymEnc.symDec (TripleRatchet.trMsgKeys pqSalt seed).cipherKey
        (TripleRatchet.trMsgKeys pqSalt seed).iv msg.ciphertext) = some m ∧
      gamma interpretation S g m = pt := by
  let tr := runTraceMoves r ms
  have ⟨_, hct_ak, hmsg_ak, ⟨p₁, hp₁, hbase₁, hkyb₁, hmsgb₁, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
    p₀, hp₀, ⟨msg₀, hparse₀, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩⟩ := hx'
  cases hp.symm.trans hp₁
  cases hp.symm.trans hp₀
  cases hparse.symm.trans hparse₀
  let x₀ : PreKeyRep := { ek := ek_x, ct := x'.ct, msg := x'.msg }
  have hx₀ : x₀ ∈ preKeyRepresentations interpretation r S g ms b :=
    ⟨hek_x_ak, hct_ak, hmsg_ak,
      ⟨p, hp, by simpa [x₀, hek_x_gam] using hbase₁, hkyb₁, hmsgb₁, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
      p, hp, ⟨msg', hparse, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩⟩
  have hopk_used : p.preKeyId = none ∨ (r.withOpk = true ∧ false = false ∧ p.preKeyId = some r.opkId) :=
    hopk_ok.imp id fun ⟨h1, h2⟩ => ⟨h1, rfl, h2⟩
  obtain ⟨_, hseed'_gam, _⟩ := TR.bobSaltSeed_gamma interpretation hEq r hwf S g hmp.1 false b p hp
    ct_wire hct_wire hct_len hopk_used (by omega) (hpq₀ ▸ hpq_ne) ms x' hnk hx' msg' salt' seed' hparse hbss
  obtain ⟨_, hseed_gam, _⟩ := TR.bobSaltSeed_gamma interpretation hEq r hwf S g hmp.1 false b p hp
    ct_wire hct_wire hct_len hopk_used (by omega) (hpq₀ ▸ hpq_ne) ms x₀
    (by simpa [KyberMismatchOn, x₀] using hnk) hx₀ msg' salt seed hparse hbss₀
  let pqSalt := litOf (gamma interpretation S g salt')
  let m := litOf pt
  let ct_term := DY.SymEnc.symEnc (TripleRatchet.trMsgKeys pqSalt seed).cipherKey
    (TripleRatchet.trMsgKeys pqSalt seed).iv m
  have hpqSalt_ak : pqSalt.AttackerKnows tr := TR.RecvRep.knows_litOf _ _
  obtain ⟨hck_gam, hmk_gam, hiv_gam⟩ := gamma_trMsgKeys_eq_of_gamma_eq interpretation S g
    (TR.RecvRep.gamma_litOf interpretation S g _) (hseed_gam.trans hseed'_gam.symm)
  have hprk_kn := ak_hmac hpqSalt_ak hseed_x_ak
  have hck_kn : (TripleRatchet.trMsgKeys pqSalt seed).cipherKey.AttackerKnows tr :=
    ak_hkdfBlock1 hprk_kn (ak_lit _)
  have hmk_kn : (TripleRatchet.trMsgKeys pqSalt seed).macKey.AttackerKnows tr :=
    ak_hkdfBlock2 hprk_kn (ak_lit _)
  have hiv_kn : (TripleRatchet.trMsgKeys pqSalt seed).iv.AttackerKnows tr :=
    ak_hmac hprk_kn (ak_concat hmk_kn (ak_concat (ak_lit _) (ak_lit _)))
  have hct_kn := DY.SymEnc.attacker_knows_symEnc _ _ _ tr hck_kn hiv_kn (TR.RecvRep.knows_litOf pt _)
  obtain ⟨v₀, pc₀, ev₀, hwire₀_eq, _⟩ := parseTrSignalMsg_eq_some_inv hparse
  have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args v₀ msg'.ratchetKey msg'.counter pc₀
    msg'.ciphertext msg'.pqRatchet ev₀ tr
    (hwire₀_eq ▸ (TR.attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hmsg_ak hparse).2)
  have hck_len : (gamma interpretation S g (TripleRatchet.trMsgKeys salt' seed').cipherKey).length = 32 := by
    unfold TripleRatchet.trMsgKeys hkdfBlock1 hmac
    rw [gamma_kdfExtract_tr]; exact TR.length_hmacWith _ _ _
  have hiv_len : ((gamma interpretation S g (TripleRatchet.trMsgKeys salt' seed').iv).take 16).length = 16 := by
    have h32 : (gamma interpretation S g (TripleRatchet.trMsgKeys salt' seed').iv).length = 32 := by
      unfold TripleRatchet.trMsgKeys hkdfBlock3 hmac
      rw [gamma_kdfExtract_tr]; exact TR.length_hmacWith _ _ _
    rw [List.length_take, h32]; decide
  have hct_gam : gamma interpretation S g ct_term = p.inner.ciphertext := by
    rw [← hct₀]; dsimp only [ct_term, m]
    rw [gamma_symEnc_tr, TR.RecvRep.gamma_litOf, hck_gam, hiv_gam,
      hEq.aes_cbc_encrypt_of_decrypt _ _ _ _ hck_len hiv_len hdec_wire, Option.getD_some]
  obtain ⟨v, _, hwire_kn, hwire_take, _, _, hforged⟩ :=
    CliPure.TR.RecvDecStep.exists_trWire_rep_with_pqTerm interpretation r S g ms p.message p.inner
      (CliPure.rpk_parsePreKeyWire_inv hp).2.2 msg'.ratchetKey ct_term msg'.pqRatchet
      hargs₀.1 hct_kn hargs₀.2.2 hrk₀ hct_gam
  let wire_forged := DY.TrWire.trWireMsg (UInt8.ofNat p.inner.messageVersion.toNat)
    msg'.ratchetKey (UInt32.ofNat p.inner.counter.toNat) (UInt32.ofNat p.inner.previousCounter.toNat)
    ct_term msg'.pqRatchet v
  let mac_forged := TripleRatchet.computeMac (TripleRatchet.trMsgKeys pqSalt seed).macKey
    (PQXDH.serializedIk (setupPublic r 0)) (PQXDH.serializedIk (setupPublic r 2)) wire_forged
  have hmac_kn : mac_forged.AttackerKnows tr :=
    Trunc.attacker_knows_trunc8 _ _ (ak_hmac hmk_kn
      (ak_concat (ak_concat (ak_lit _) (setupPublic_0_attackerKnows r hwf.1 ms))
        (ak_concat (ak_concat (ak_lit _)
          (CliPureRcv.TRPure.knows_setupPublic r hwf.1 ms 2 (Or.inr rfl))) hwire_kn)))
  have hmac_gam : gamma interpretation S g mac_forged = p.message.drop (p.message.length - 8) := by
    rw [← hm₀, ← hmac_T_gamma]
    dsimp only [mac_forged]
    unfold TripleRatchet.computeMac TripleRatchet.hmac
    rw [TR.gamma_trunc8, TR.gamma_trunc8, gamma_kdfExtract_tr, gamma_kdfExtract_tr,
      TR.gamma_concat, TR.gamma_concat, TR.gamma_concat, TR.gamma_concat,
      hmk_gam, hwire_take.trans hw₀.symm]
  have hmac_spqr : spqrHeaded mac_forged = false := by
    dsimp only [mac_forged, TripleRatchet.computeMac, DY.Trunc.trunc8, DY.Trunc.CanTrunc8.trunc8, spqrHeaded]
    simp only [DY.Bytes.view?_pack_cross]; rfl
  obtain ⟨ht_kn, ht_gam, hparse_f, hver_f, _, hctr_f, _, _, _⟩ :=
    hforged mac_forged hmac_kn (length_computeMac_tr _ _ _ _) hmac_gam hmac_spqr
  let msg_f : TRSignalMsg :=
    { wire := wire_forged, mac := mac_forged, version := UInt8.ofNat p.inner.messageVersion.toNat % 16,
      ratchetKey := msg'.ratchetKey, counter := UInt32.ofNat p.inner.counter.toNat,
      ciphertext := ct_term, pqRatchet := msg'.pqRatchet }
  let x : PreKeyRep := { ek := ek_x, ct := x'.ct, msg := Concat.concat wire_forged mac_forged }
  have hbss_x : TR.bobSaltSeed r p x = some (salt, seed) := by
    rw [← hbss₀]; unfold TR.bobSaltSeed
    change (TR.bobKeys r p x₀ >>= fun keys => parseTrSignalMsg x.msg >>= fun msg =>
      TripleRatchet.consumeMessageKey (TR.bobChain r keys msg) msg.counter >>= fun (_, _) => _) = _
    rw [hparse_f, hparse]
    have hctr_eq : UInt32.ofNat p.inner.counter.toNat = msg'.counter :=
      UInt32.ext (hctr_f.trans hcnt₀.symm)
    simp only [Bind.bind, Option.bind, TR.bobChain, hctr_eq]; rfl
  refine ⟨x, msg_f, salt, seed, pqSalt, m, rfl,
    ⟨hek_x_ak, hct_ak, ht_kn,
      ⟨p, hp, by simpa [x, hek_x_gam] using hbase₁, hkyb₁, ht_gam.symm, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
      p, hp, ⟨msg_f, hparse_f, hwire_take, hmac_gam, hmac_spqr, hct_gam, hrk₀, hpq₀, hctr_f, hver_f⟩⟩,
    hek_x_can, hparse_f, hlow', hbss_x, hpqSalt_ak, rfl, ?_, TR.RecvRep.gamma_litOf interpretation S g pt⟩
  dsimp only [msg_f, ct_term]; rw [DY.SymEnc.symDec_symEnc]; rfl

end Symbolic.Swarm.CREF
