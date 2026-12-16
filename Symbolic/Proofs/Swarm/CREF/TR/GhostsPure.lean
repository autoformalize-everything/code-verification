/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import Mathlib.Data.List.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import VCVio.Prelude.Core

/-!
# Pure Triple-Ratchet Ghost, Prefix, and Session-State Definitions

Machine-free prefix-matching algebra, `gamma` address-independence predicates, and Triple Ratchet
session-state relations (`sessionOf`, `StateRel`, `TRKeyShape`, `IkShape`, `TRNsBound`) over the
composed model (`DY.Libsignal.Composed`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.Stage1Trials

open DY DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.PQXDH (HandshakeKeys pqxdhKdf pqxdhIkm agree errToOption serializedIk)
open DY.Libsignal.TripleRatchet (messageVersion recvChainFor findRecvChain consumeMessageKey
  skippedSeeds computeMac RecvChain createChain TRState DRState TRSignalMsg parseTrSignalMsg
  trMsgKeys TREvent SessionInfo recvHalfStep x25519LowOrder)
open DY.Trace (EventLoggedAt_implies_i_le_length EventLoggedAt_eq_getEventAt)
open DY.X25519 (leValue p25519 isLowOrderKey)
open DY.Spqr (spqrRecv spqrInit)

section
variable {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {g : Ghost}

/-! ## `trialTerms` and `MacTagForgeryOrCollision` -/

theorem trialTerms_seed_some (salts : List DY.Bytes) (msg : TRSignalMsg) (ctx : TrialCtx)
    (seed : DY.Bytes) (h : ctx.seed? = some seed) :
    trialTerms salts msg ctx = ctx.extra ++ salts.flatMap fun salt =>
        let mk := trMsgKeys salt seed
        [mk.cipherKey, mk.macKey, mk.iv, computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire] ++
        (DY.SymEnc.symDec mk.cipherKey mk.iv msg.ciphertext).toList := by
  simp [trialTerms, h]

section MacTag
variable {known : DY.Bytes → Prop} {honest : List DY.Bytes} {msg : TRSignalMsg}
  {ctxs : List TrialCtx}

/-- Cross-seed `computeMac`-term MAC-collision introduction for `MacTagForgeryOrCollision`. -/
theorem MacTagForgeryOrCollision.of_crossSeedTerm {ctx ctx₀ : TrialCtx}
    {seed k seed₀ peerIk₀ myIk₀ salt₀ w : DY.Bytes}
    (hctx : ctx ∈ ctxs) (hseed : ctx.seed? = some seed) (hk : k ∈ ctx.ownSalts)
    (hmac : gamma interpretation S g (computeMac (trMsgKeys k seed).macKey ctx.peerIk ctx.myIk msg.wire) =
      gamma interpretation S g msg.mac)
    (hctx₀ : ctx₀ ∈ ctxs) (hseed₀ : ctx₀.seed? = some seed₀)
    (hseed_ne : gamma interpretation S g seed ≠ gamma interpretation S g seed₀)
    (hmac_term : msg.mac = computeMac (trMsgKeys salt₀ seed₀).macKey peerIk₀ myIk₀ w)
    (hwire : gamma interpretation S g w = gamma interpretation S g msg.wire) :
    MacTagForgeryOrCollision interpretation S g known honest msg ctxs :=
  Or.inr ⟨ctx, hctx, seed, hseed, k, hk, hmac,
    ctx₀, hctx₀, seed₀, hseed₀, hseed_ne, Or.inr ⟨peerIk₀, myIk₀, salt₀, w, hmac_term, hwire⟩⟩

/-- Specialization of `MacTagForgeryOrCollision.of_crossSeedTerm` when `w = msg.wire`. -/
theorem MacTagForgeryOrCollision.of_crossSeedTerm_exact {ctx ctx₀ : TrialCtx}
    {seed k seed₀ peerIk₀ myIk₀ salt₀ : DY.Bytes}
    (hctx : ctx ∈ ctxs) (hseed : ctx.seed? = some seed) (hk : k ∈ ctx.ownSalts)
    (hmac : gamma interpretation S g (computeMac (trMsgKeys k seed).macKey ctx.peerIk ctx.myIk msg.wire) =
      gamma interpretation S g msg.mac)
    (hctx₀ : ctx₀ ∈ ctxs) (hseed₀ : ctx₀.seed? = some seed₀)
    (hseed_ne : gamma interpretation S g seed ≠ gamma interpretation S g seed₀)
    (hmac_term : msg.mac = computeMac (trMsgKeys salt₀ seed₀).macKey peerIk₀ myIk₀ msg.wire) :
    MacTagForgeryOrCollision interpretation S g known honest msg ctxs :=
  MacTagForgeryOrCollision.of_crossSeedTerm hctx hseed hk hmac hctx₀ hseed₀ hseed_ne hmac_term rfl

/-- Under `¬ MacTagForgeryOrCollision`, a matching MAC on an unknown seed `seed` yields an honest salt. -/
theorem exists_honestSalt_of_not_ownSaltMacCollision {ctx : TrialCtx} {seed k : DY.Bytes}
    (hctx : ctx ∈ ctxs) (hseed : ctx.seed? = some seed) (hk : k ∈ ctx.ownSalts) (hunk : ¬ known seed)
    (hmac : gamma interpretation S g (computeMac (trMsgKeys k seed).macKey ctx.peerIk ctx.myIk msg.wire) =
      gamma interpretation S g msg.mac)
    (hnot : ¬ MacTagForgeryOrCollision interpretation S g known honest msg ctxs) :
    ∃ salt ∈ honest,
      gamma interpretation S g (trMsgKeys salt seed).cipherKey =
        gamma interpretation S g (trMsgKeys k seed).cipherKey ∧
      gamma interpretation S g (trMsgKeys salt seed).macKey =
        gamma interpretation S g (trMsgKeys k seed).macKey ∧
      gamma interpretation S g (trMsgKeys salt seed).iv =
        gamma interpretation S g (trMsgKeys k seed).iv := by
  by_contra hall
  refine hnot (Or.inl ⟨ctx, hctx, seed, hseed, k, hk, hmac, hunk, fun salt hsalt heq => ?_⟩)
  injection heq with hc hrest; injection hrest with hm hi; exact hall ⟨salt, hsalt, hc, hm, hi⟩

/-- Monotonicity of `MacTagForgeryOrCollision` under `ctxs₁ ⊆ ctxs₂` and antitone `known`. -/
theorem MacTagForgeryOrCollision.mono_ctxs {known₁ known₂ : DY.Bytes → Prop}
    {ctxs₁ ctxs₂ : List TrialCtx} (hctxs : ctxs₁ ⊆ ctxs₂) (hknown : ∀ u, known₂ u → known₁ u)
    (h : MacTagForgeryOrCollision interpretation S g known₁ honest msg ctxs₁) :
    MacTagForgeryOrCollision interpretation S g known₂ honest msg ctxs₂ := by
  rcases h with ⟨ctx, hctx, seed, hseed, k, hk, hmac, hunk, hne⟩ |
                ⟨ctx, hctx, seed, hseed, k, hk, hmac, ctx₀, hctx₀, seed₀, hseed₀, hγne, hbr₀⟩
  · exact Or.inl ⟨ctx, hctxs hctx, seed, hseed, k, hk, hmac, fun hk₂ => hunk (hknown seed hk₂), hne⟩
  · exact Or.inr ⟨ctx, hctxs hctx, seed, hseed, k, hk, hmac, ctx₀, hctxs hctx₀, seed₀, hseed₀, hγne, hbr₀⟩

/-- Ghost-congruence (`gamma` transfer) for `MacTagForgeryOrCollision`. -/
theorem MacTagForgeryOrCollision.congr_gamma {g₁ g₂ : Ghost}
    (hmac_msg : gamma interpretation S g₁ msg.mac = gamma interpretation S g₂ msg.mac)
    (hwire_msg : gamma interpretation S g₁ msg.wire = gamma interpretation S g₂ msg.wire)
    (hseed_eq : ∀ ctx ∈ ctxs, ∀ seed, ctx.seed? = some seed →
      gamma interpretation S g₁ seed = gamma interpretation S g₂ seed)
    (hkeys_eq : ∀ ctx ∈ ctxs, ∀ seed, ctx.seed? = some seed → ∀ s ∈ ctx.ownSalts ++ honest,
      let mk := trMsgKeys s seed
      gamma interpretation S g₁ mk.cipherKey = gamma interpretation S g₂ mk.cipherKey ∧
      gamma interpretation S g₁ mk.macKey = gamma interpretation S g₂ mk.macKey ∧
      gamma interpretation S g₁ mk.iv = gamma interpretation S g₂ mk.iv ∧
      gamma interpretation S g₁ (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) =
        gamma interpretation S g₂ (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire))
    (hterm_wire : ∀ peerIk₀ myIk₀ salt₀ seed₀ w,
      msg.mac = computeMac (trMsgKeys salt₀ seed₀).macKey peerIk₀ myIk₀ w →
      gamma interpretation S g₁ w = gamma interpretation S g₂ w)
    (h : MacTagForgeryOrCollision interpretation S g₁ known honest msg ctxs) :
    MacTagForgeryOrCollision interpretation S g₂ known honest msg ctxs := by
  rcases h with ⟨ctx, hctx, seed, hseed, k, hk, hmac, hunk, hne⟩ |
                ⟨ctx, hctx, seed, hseed, k, hk, hmac, ctx₀, hctx₀, seed₀, hseed₀, hγne, hbr₀⟩
  · obtain ⟨hk_c, hk_m, hk_i, hk_cmac⟩ := hkeys_eq ctx hctx seed hseed k (List.mem_append_left _ hk)
    refine Or.inl ⟨ctx, hctx, seed, hseed, k, hk, by rw [← hk_cmac, hmac, hmac_msg], hunk,
      fun salt hsalt heq₂ => ?_⟩
    obtain ⟨hs_c, hs_m, hs_i, _⟩ := hkeys_eq ctx hctx seed hseed salt (List.mem_append_right _ hsalt)
    exact hne salt hsalt (by rwa [hs_c, hs_m, hs_i, hk_c, hk_m, hk_i])
  · obtain ⟨_, _, _, hk_cmac⟩ := hkeys_eq ctx hctx seed hseed k (List.mem_append_left _ hk)
    refine Or.inr ⟨ctx, hctx, seed, hseed, k, hk, by rw [← hk_cmac, hmac, hmac_msg], ctx₀, hctx₀,
      seed₀, hseed₀, by rwa [← hseed_eq ctx hctx seed hseed, ← hseed_eq ctx₀ hctx₀ seed₀ hseed₀], ?_⟩
    rcases hbr₀ with ⟨salt₀, hsalt₀, hmac₀⟩ | ⟨peerIk₀, myIk₀, salt₀, w, hterm, hwire⟩
    · obtain ⟨_, _, _, hs₀⟩ := hkeys_eq ctx₀ hctx₀ seed₀ hseed₀ salt₀ hsalt₀
      exact Or.inl ⟨salt₀, hsalt₀, by rw [← hs₀, hmac₀, hmac_msg]⟩
    · exact Or.inr ⟨peerIk₀, myIk₀, salt₀, w, hterm,
        by rw [← hterm_wire peerIk₀ myIk₀ salt₀ seed₀ w hterm, hwire, hwire_msg]⟩

end MacTag

/-! ## `whisperTrials` Membership and Congruence -/

section Whisper
variable {tr : ExecTrace} {salts : List DY.Bytes} {msg : TRSignalMsg} {st : TRState}

private theorem mem_whisperTrials_chain {c : RecvChain} (hver : msg.version = messageVersion)
    (hst : st ∈ availableStates r tr)
    (hc : (c ∈ st.toDRState.recv ∧
        gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey) ∨
      recvChainFor st.toDRState msg.ratchetKey = some (c, true)) :
    (match consumeMessageKey c msg.counter with
      | some (seed, c') =>
        ({ peerIk := st.peerIk, myIk := st.myIk,
           extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
           ownSalts := ownKeys r tr st msg, seed? := some seed } : TrialCtx)
      | none =>
        ({ peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
           ownSalts := [], seed? := none } : TrialCtx)) ∈
      whisperTrials interpretation r S g tr msg := by
  unfold whisperTrials; simp only [hver, ↓reduceIte]
  have hc' : c ∈ (st.toDRState.recv.filter fun c =>
      decide (gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey)) ++
      (match findRecvChain st.recv msg.ratchetKey, recvHalfStep st.toDRState msg.ratchetKey with
       | none, some (_, c) => [c] | _, _ => []) := by
    rcases hc with ⟨hmem, hγ⟩ | hrc
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, decide_eq_true hγ⟩)
    · unfold recvChainFor at hrc; unfold recvHalfStep
      cases h1 : findRecvChain st.recv msg.ratchetKey <;>
        cases h2 : x25519LowOrder msg.ratchetKey <;> simp [h1, h2] at hrc ⊢
      exact Or.inr hrc.symm
  exact List.mem_flatMap.mpr ⟨st, hst, List.mem_append_left _
    (List.mem_map.mpr ⟨c, hc', by cases consumeMessageKey c msg.counter <;> rfl⟩)⟩

private theorem chain_cond_of_recvChainFor {c : RecvChain} {fresh : Bool}
    (hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, fresh)) :
    (c ∈ st.toDRState.recv ∧
        gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey) ∨
      recvChainFor st.toDRState msg.ratchetKey = some (c, true) := by
  cases fresh
  · unfold recvChainFor at hrc
    cases hfind : findRecvChain st.toDRState.recv msg.ratchetKey with
    | some c₀ =>
      rw [hfind] at hrc; cases hrc; unfold findRecvChain at hfind
      have hbeq := List.find?_some hfind
      exact Or.inl ⟨List.mem_of_find?_eq_some hfind, congrArg (gamma interpretation S g) (eq_of_beq hbeq)⟩
    | none =>
      rw [hfind] at hrc; dsimp only at hrc
      by_cases hlo : x25519LowOrder msg.ratchetKey <;> simp [hlo] at hrc
  · exact Or.inr hrc

theorem whisperTrials_mem_of_byteChain_some {c c' : RecvChain} {seed : DY.Bytes}
    (hver : msg.version = messageVersion) (hst : st ∈ availableStates r tr) (hc : c ∈ st.toDRState.recv)
    (hγ : gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey)
    (hcmk : consumeMessageKey c msg.counter = some (seed, c')) :
    ({ peerIk := st.peerIk, myIk := st.myIk,
       extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
       ownSalts := ownKeys r tr st msg, seed? := some seed } : TrialCtx) ∈
      whisperTrials interpretation r S g tr msg := by
  simpa [hcmk] using mem_whisperTrials_chain hver hst (Or.inl ⟨hc, hγ⟩)

theorem whisperTrials_mem_of_recvChainFor_none {c : RecvChain} {fresh : Bool}
    (hver : msg.version = messageVersion) (hst : st ∈ availableStates r tr)
    (hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, fresh))
    (hcmk : consumeMessageKey c msg.counter = none) :
    ({ peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
       ownSalts := [], seed? := none } : TrialCtx) ∈
      whisperTrials interpretation r S g tr msg := by
  simpa [hcmk] using mem_whisperTrials_chain hver hst (chain_cond_of_recvChainFor hrc)

theorem whisperTrials_mem_of_recvChainFor_some {c c' : RecvChain} {seed : DY.Bytes} {fresh : Bool}
    (hver : msg.version = messageVersion) (hst : st ∈ availableStates r tr)
    (hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, fresh))
    (hcmk : consumeMessageKey c msg.counter = some (seed, c')) :
    ({ peerIk := st.peerIk, myIk := st.myIk,
       extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
       ownSalts := ownKeys r tr st msg, seed? := some seed } : TrialCtx) ∈
      whisperTrials interpretation r S g tr msg := by
  simpa [hcmk] using mem_whisperTrials_chain hver hst (chain_cond_of_recvChainFor hrc)

theorem whisperTrials_mem_of_skippedKeyStored {s : SessionInfo} {pk seed : DY.Bytes}
    {rIdx src idx : Nat} (hver : msg.version = messageVersion) (hst : st ∈ availableStates r tr)
    (hfind : (findRecvChain st.toDRState.recv pk).isSome = true)
    (hev : tr.EventLoggedAt (TREvent.SkippedKeyStored s pk msg.counter seed rIdx src) idx)
    (hγ : gamma interpretation S g pk = gamma interpretation S g msg.ratchetKey) :
    ({ peerIk := st.peerIk, myIk := st.myIk, extra := [],
       ownSalts := if st.sessionInfo s.me = s then ownKeys r tr st msg else [],
       seed? := some seed } : TrialCtx) ∈
      whisperTrials interpretation r S g tr msg := by
  have hlt := EventLoggedAt_implies_i_le_length _ idx tr hev
  have hget : tr.getEventAt TREvent idx = some (TREvent.SkippedKeyStored s pk msg.counter seed rIdx src) := by
    rwa [← EventLoggedAt_eq_getEventAt]
  unfold whisperTrials; simp only [hver, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨st, hst, List.mem_append_right _
    (List.mem_filterMap.mpr ⟨idx, List.mem_range.mpr hlt, by simp [hget, hfind, hγ]⟩)⟩

theorem whisperTrials_mem_of_skippedKeyStored_owner {s : SessionInfo} {pk seed : DY.Bytes}
    {rIdx src idx : Nat} (hver : msg.version = messageVersion) (hst : st ∈ availableStates r tr)
    (hfind : (findRecvChain st.toDRState.recv pk).isSome = true) (howner : ∃ p, st.sessionInfo p = s)
    (hev : tr.EventLoggedAt (TREvent.SkippedKeyStored s pk msg.counter seed rIdx src) idx)
    (hγ : gamma interpretation S g pk = gamma interpretation S g msg.ratchetKey) :
    ({ peerIk := st.peerIk, myIk := st.myIk, extra := [],
       ownSalts := ownKeys r tr st msg, seed? := some seed } : TrialCtx) ∈
      whisperTrials interpretation r S g tr msg := by
  have hsinfo : st.sessionInfo s.me = s := let ⟨_, h⟩ := howner; h ▸ rfl
  simpa only [hsinfo, ↓reduceIte] using whisperTrials_mem_of_skippedKeyStored hver hst hfind hev hγ

theorem chainKey_mem_whisperTrialTerms_of_recvChainFor {c : RecvChain} {fresh : Bool}
    (hver : msg.version = messageVersion) (hst : st ∈ availableStates r tr)
    (hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, fresh)) :
    c.chainKey ∈ (whisperTrials interpretation r S g tr msg).flatMap (trialTerms salts msg) := by
  cases hcmk : consumeMessageKey c msg.counter with
  | none => exact List.mem_flatMap.mpr ⟨_, whisperTrials_mem_of_recvChainFor_none hver hst hrc hcmk,
      List.mem_append_left _ (List.mem_singleton.mpr rfl)⟩
  | some sc => exact List.mem_flatMap.mpr ⟨_, whisperTrials_mem_of_recvChainFor_some hver hst hrc hcmk,
      List.mem_append_left _ (by simp)⟩

private theorem computeMac_mem_flatMap_trialTerms {ctxs : List TrialCtx} {ctx : TrialCtx}
    {peerIk myIk seed salt : DY.Bytes} (hctx : ctx ∈ ctxs) (hp : ctx.peerIk = peerIk)
    (hm : ctx.myIk = myIk) (hseed : ctx.seed? = some seed) (hsalt : salt ∈ salts) :
    computeMac (trMsgKeys salt seed).macKey peerIk myIk msg.wire ∈ ctxs.flatMap (trialTerms salts msg) := by
  rw [← hp, ← hm]
  exact List.mem_flatMap.mpr ⟨ctx, hctx, by
    rw [trialTerms_seed_some salts msg ctx seed hseed]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨salt, hsalt, by simp⟩)⟩

theorem computeMac_mem_whisperTrialTerms_of_recvChainFor {c c' : RecvChain}
    {seed salt : DY.Bytes} {fresh : Bool} (hver : msg.version = messageVersion)
    (hst : st ∈ availableStates r tr) (hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, fresh))
    (hcmk : consumeMessageKey c msg.counter = some (seed, c')) (hsalt : salt ∈ salts) :
    computeMac (trMsgKeys salt seed).macKey st.peerIk st.myIk msg.wire ∈
      (whisperTrials interpretation r S g tr msg).flatMap (trialTerms salts msg) :=
  computeMac_mem_flatMap_trialTerms (whisperTrials_mem_of_recvChainFor_some hver hst hrc hcmk) rfl rfl rfl hsalt

theorem computeMac_mem_whisperTrialTerms_of_byteChain {c c' : RecvChain} {seed salt : DY.Bytes}
    (hver : msg.version = messageVersion) (hst : st ∈ availableStates r tr) (hc : c ∈ st.toDRState.recv)
    (hγ : gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey)
    (hcmk : consumeMessageKey c msg.counter = some (seed, c')) (hsalt : salt ∈ salts) :
    computeMac (trMsgKeys salt seed).macKey st.peerIk st.myIk msg.wire ∈
      (whisperTrials interpretation r S g tr msg).flatMap (trialTerms salts msg) :=
  computeMac_mem_flatMap_trialTerms (whisperTrials_mem_of_byteChain_some hver hst hc hγ hcmk) rfl rfl rfl hsalt

theorem computeMac_mem_whisperTrialTerms_of_skippedKeyStored {s : SessionInfo}
    {pk seed salt : DY.Bytes} {rIdx src idx : Nat} (hver : msg.version = messageVersion)
    (hst : st ∈ availableStates r tr) (hfind : (findRecvChain st.toDRState.recv pk).isSome = true)
    (hev : tr.EventLoggedAt (TREvent.SkippedKeyStored s pk msg.counter seed rIdx src) idx)
    (hγ : gamma interpretation S g pk = gamma interpretation S g msg.ratchetKey) (hsalt : salt ∈ salts) :
    computeMac (trMsgKeys salt seed).macKey st.peerIk st.myIk msg.wire ∈
      (whisperTrials interpretation r S g tr msg).flatMap (trialTerms salts msg) :=
  computeMac_mem_flatMap_trialTerms (whisperTrials_mem_of_skippedKeyStored hver hst hfind hev hγ) rfl rfl rfl hsalt

theorem whisperTrials_congr_gamma {g₁ g₂ : Ghost}
    (hrk_msg : gamma interpretation S g₁ msg.ratchetKey = gamma interpretation S g₂ msg.ratchetKey)
    (hrk_recv : ∀ st ∈ availableStates r tr, ∀ c ∈ st.toDRState.recv,
      gamma interpretation S g₁ c.ratchetKey = gamma interpretation S g₂ c.ratchetKey)
    (hrk_skip : ∀ idx < tr.length, ∀ s pk n seed rIdx src,
      tr.getEventAt TREvent idx = some (TREvent.SkippedKeyStored s pk n seed rIdx src) →
      gamma interpretation S g₁ pk = gamma interpretation S g₂ pk) :
    whisperTrials interpretation r S g₁ tr msg = whisperTrials interpretation r S g₂ tr msg := by
  unfold whisperTrials; split; swap; · rfl
  refine List.flatMap_congr fun st hst => ?_; dsimp only; congr 1
  · congr 2; exact List.filter_congr fun c hc => by rw [hrk_recv st hst c hc, hrk_msg]
  · refine List.filterMap_congr fun idx hidx => ?_
    cases hget : tr.getEventAt TREvent idx with
    | none => rfl
    | some ev => cases ev with
      | SkippedKeyStored s pk n seed rIdx src =>
        dsimp only; rw [hrk_skip idx (List.mem_range.mp hidx) s pk n seed rIdx src hget, hrk_msg]
      | _ => rfl

end Whisper

/-! ## `bobTrials`, `MemoCollisionOn`, and `RecvCollision` -/

@[expose] def bobOpk? (r : ProtocolSetup) (p : PreKeyFields) : Option (Option DY.Bytes) :=
  match p.preKeyId with
  | none => some none
  | some id => if r.withOpk && id == r.opkId then some (some (setupSecret r 6)) else none

@[expose] def bobHandshakeKeys (r : ProtocolSetup) (opk : Option DY.Bytes) (x : PreKeyRep) : HandshakeKeys :=
  let ikA := setupPublic r 0; let spk := setupSecret r 2; let pqsk := setupSecret r 4
  let ss := (errToOption (DY.PQKem.kemDecap pqsk x.ct)).getD (DY.PQKem.kemRejKey pqsk x.ct)
  pqxdhKdf (pqxdhIkm (agree ikA spk) (agree x.ek (setupSecret r 1)) (agree x.ek spk) (opk.map (agree x.ek ·)) ss)

@[expose] def bobInitChain (r : ProtocolSetup) (keys : HandshakeKeys) (msg : TRSignalMsg) : RecvChain :=
  { ratchetKey := msg.ratchetKey,
    chainKey := (createChain keys.rk msg.ratchetKey (setupSecret r 2)).2, index := 0, rIdx := 2 }

@[expose] def bobTrialGuard (r : ProtocolSetup) (tr : ExecTrace) (p : PreKeyFields) (x : PreKeyRep)
    (msg : TRSignalMsg) (opk : Option DY.Bytes) : Bool :=
  let ekBytes := ((p.baseKey.take 33).drop 1).map BitVec.toNat
  let rkBytes := p.inner.senderRatchetKey.bytes.toList.map BitVec.toNat
  decide (leValue ekBytes < p25519) && !isLowOrderKey ekBytes &&
    !PQXDH.x25519LowOrder x.ek && decide (msg.version = messageVersion) &&
    !isLowOrderKey rkBytes && !x25519LowOrder msg.ratchetKey &&
    opk.all fun s => !PQXDH.opkUsedB tr r.bob (DY.DiffieHellman.dhPk s)

theorem bobTrials_some_some {tr : ExecTrace} {p : PreKeyFields} {x : PreKeyRep} {msg : TRSignalMsg}
    {opk : Option DY.Bytes} {seed : DY.Bytes} {c' : RecvChain} (hopk : bobOpk? r p = some opk)
    (hguard : bobTrialGuard r tr p x msg opk = true)
    (hcmk : consumeMessageKey (bobInitChain r (bobHandshakeKeys r opk x) msg) msg.counter = some (seed, c')) :
    let keys := bobHandshakeKeys r opk x; let c := bobInitChain r keys msg
    let own := ((spqrRecv (spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A)
      msg.pqRatchet (preKeySpqrIndex p)).map (·.2)).toList
    bobTrials r tr p x msg =
      [{ peerIk := serializedIk (setupPublic r 0), myIk := serializedIk (setupPublic r 2),
         extra := [keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
         ownSalts := own, seed? := some seed }] := by
  unfold bobTrials ProtocolSetup.ikAPubTerm ProtocolSetup.ikBPubTerm
    ProtocolSetup.spkSecTerm ProtocolSetup.ikBSecTerm ProtocolSetup.pqskSecTerm ProtocolSetup.opkSecTerm
  change (match bobOpk? r p with
    | none => [] | some opk => if !(bobTrialGuard r tr p x msg opk) then [] else _) = _
  rw [hopk]; dsimp only; rw [hguard]; unfold bobInitChain bobHandshakeKeys at hcmk
  dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmk ⊢; rw [hcmk]; rfl

theorem computeMac_mem_bobTrialTerms {tr : ExecTrace} {salts : List DY.Bytes} {p : PreKeyFields}
    {x : PreKeyRep} {msg : TRSignalMsg} {opk : Option DY.Bytes} {seed salt : DY.Bytes}
    {c' : RecvChain} (hopk : bobOpk? r p = some opk) (hguard : bobTrialGuard r tr p x msg opk = true)
    (hcmk : consumeMessageKey (bobInitChain r (bobHandshakeKeys r opk x) msg) msg.counter = some (seed, c'))
    (hsalt : salt ∈ salts) :
    computeMac (trMsgKeys salt seed).macKey
        (serializedIk (setupPublic r 0)) (serializedIk (setupPublic r 2)) msg.wire ∈
      (bobTrials r tr p x msg).flatMap (trialTerms salts msg) := by
  rw [bobTrials_some_some hopk hguard hcmk]
  exact computeMac_mem_flatMap_trialTerms (List.mem_singleton.mpr rfl) rfl rfl rfl hsalt

theorem MemoCollisionOn.mono_quiet {known₁ known₂ : DY.Bytes → Prop} {tr₁ tr₂ : ExecTrace}
    {vis₁ vis₂ : List VisEntry} {newTerms₁ newTerms₂ newPts : List DY.Bytes}
    (hnew : newTerms₁ ⊆ newTerms₂) (hpref : prefixTerms r tr₁ vis₁ ⊆ prefixTerms r tr₂ vis₂)
    (hpts : plaintextTerms vis₁ = plaintextTerms vis₂) (hknown : ∀ u, known₂ u → known₁ u)
    (h : MemoCollisionOn interpretation r S g known₁ tr₁ vis₁ newTerms₁ newPts) :
    MemoCollisionOn interpretation r S g known₂ tr₂ vis₂ newTerms₂ newPts := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hsh, hinj, hpt₁, hpt₂, hbytes⟩ := h
  refine ⟨x₁, let ⟨t, ht, h⟩ := List.mem_flatMap.mp hx₁; List.mem_flatMap.mpr ⟨t, hnew ht, h⟩,
    x₂, (List.mem_append.mp hx₂).elim
      (fun hp => let ⟨t, ht, h⟩ := List.mem_flatMap.mp hp; List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, hpref ht, h⟩))
      (fun hn => let ⟨t, ht, h⟩ := List.mem_flatMap.mp hn; List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, hnew ht, h⟩)),
    hsh, hinj,
    fun hm => let ⟨a, b, c⟩ := hpt₁ (hpts ▸ hm); ⟨hpts ▸ a, b, fun hk => c (hknown _ hk)⟩,
    fun hm => let ⟨a, b, c⟩ := hpt₂ (hpts ▸ hm); ⟨hpts ▸ a, b, fun hk => c (hknown _ hk)⟩, hbytes⟩

theorem RecvCollision.of_ownSaltMacCollision {ms : List Move} {t : DY.Bytes} {msg : TRSignalMsg}
    (hparse : parseTrSignalMsg t = some msg)
    (hown : MacTagForgeryOrCollision interpretation S g
      (fun u => u.AttackerKnows (runTraceMoves r ms)) (honestSalts r ms) msg
      (whisperTrials interpretation r S g (runTraceMoves r ms) msg)) :
    RecvCollision interpretation r S g ms t := by
  unfold RecvCollision; simp [hparse, hown]

end

end Symbolic.Swarm.Stage1Trials

namespace Symbolic.Swarm.CREF.Stage1Wire

open DY DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.Stage1Trials

/-! ## Receiver-Trial Decomposition -/

theorem sinfo_me (st : DRState) (p : Participant) : (st.sessionInfo p).me = p := rfl

/-- `TrialCtx` built for a receive chain `c` of state `st` at `counter` in `whisperTrials`. -/
@[expose] def chainTrialCtx (st : TRState) (own : List DY.Bytes) (c : RecvChain)
    (counter : UInt32) : TrialCtx :=
  match consumeMessageKey c counter with
  | none => { peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey], ownSalts := [], seed? := none }
  | some (seed, c') =>
    { peerIk := st.peerIk, myIk := st.myIk,
      extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c counter, ownSalts := own, seed? := some seed }

/-- `TrialCtx` built for a cached `SkippedKeyStored` seed in `whisperTrials`. -/
@[expose] def skippedTrialCtx (st : TRState) (own : List DY.Bytes) (s : SessionInfo)
    (seed : DY.Bytes) : TrialCtx :=
  { peerIk := st.peerIk, myIk := st.myIk, extra := [],
    ownSalts := if st.sessionInfo s.me = s then own else [], seed? := some seed }

/-- Every stored receive chain `c ∈ st.toDRState.recv` whose `ratchetKey` matches `msg.ratchetKey`
in bytes contributes `chainTrialCtx` to `whisperTrials`. -/
theorem mem_whisperTrials_of_recv_chain {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {msg : TRSignalMsg} {st : TRState}
    {c : RecvChain} (hver : msg.version = messageVersion) (hst : st ∈ availableStates r tr)
    (hc : c ∈ st.toDRState.recv)
    (hγ : gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey) :
    chainTrialCtx st (ownKeys r tr st msg) c msg.counter ∈
      whisperTrials interpretation r S g tr msg := by
  simp only [whisperTrials, hver, ↓reduceIte, List.mem_flatMap]
  exact ⟨st, hst, List.mem_append_left _ (List.mem_map.mpr
    ⟨c, List.mem_append_left _ (List.mem_filter.mpr ⟨hc, decide_eq_true hγ⟩), rfl⟩)⟩

/-- A fresh DH-ratchet chain (`recvChainFor st.toDRState msg.ratchetKey = some (c, true)`)
contributes `chainTrialCtx` to `whisperTrials`. -/
theorem mem_whisperTrials_of_recvChainFor_fresh {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {msg : TRSignalMsg} {st : TRState} {c : RecvChain} (hver : msg.version = messageVersion)
    (hst : st ∈ availableStates r tr)
    (hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, true)) :
    chainTrialCtx st (ownKeys r tr st msg) c msg.counter ∈
      whisperTrials interpretation r S g tr msg := by
  unfold chainTrialCtx
  cases hcmk : consumeMessageKey c msg.counter with
  | none => exact whisperTrials_mem_of_recvChainFor_none hver hst hrc hcmk
  | some sc => exact whisperTrials_mem_of_recvChainFor_some hver hst hrc hcmk

/-- Every `TREvent.SkippedKeyStored` on `tr` matching `msg.ratchetKey` and `msg.counter`
contributes `skippedTrialCtx` to `whisperTrials`. -/
theorem mem_whisperTrials_of_skippedKeyStored {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {msg : TRSignalMsg} {st : TRState} {i : Nat} {s : SessionInfo} {pk seed : DY.Bytes}
    {n : UInt32} {rIdx srcIdx : Nat} (hver : msg.version = messageVersion)
    (hst : st ∈ availableStates r tr) (hfind : (findRecvChain st.toDRState.recv pk).isSome = true)
    (_hi : i < tr.length)
    (hev : tr.getEventAt TREvent i = some (.SkippedKeyStored s pk n seed rIdx srcIdx))
    (hγ : gamma interpretation S g pk = gamma interpretation S g msg.ratchetKey)
    (hn : n = msg.counter) :
    skippedTrialCtx st (ownKeys r tr st msg) s seed ∈
      whisperTrials interpretation r S g tr msg := by
  subst hn
  exact whisperTrials_mem_of_skippedKeyStored hver hst hfind
    ((DY.Trace.EventLoggedAt_eq_getEventAt _ i tr).mpr hev) hγ

/-- Per-salt `cipherKey`, `macKey`, `iv`, and `computeMac` belong to `trialTerms salts msg ctx`. -/
theorem keyTerms_sub_trialTerms {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    {seed salt : DY.Bytes} (hseed : ctx.seed? = some seed) (hsalt : salt ∈ salts) :
    let mk := trMsgKeys salt seed
    mk.cipherKey ∈ trialTerms salts msg ctx ∧ mk.macKey ∈ trialTerms salts msg ctx ∧
    mk.iv ∈ trialTerms salts msg ctx ∧
    computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire ∈ trialTerms salts msg ctx := by
  have hsub : ∀ u ∈ let mk := trMsgKeys salt seed
      [mk.cipherKey, mk.macKey, mk.iv, computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire],
      u ∈ trialTerms salts msg ctx := fun u hu => by
    rw [trialTerms_seed_some salts msg ctx seed hseed]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨salt, hsalt, List.mem_append_left _ hu⟩)
  exact ⟨hsub _ (by simp), hsub _ (by simp), hsub _ (by simp), hsub _ (by simp)⟩

/-- When `msg.ratchetKey` is not in `st.toDRState.recv` and is not low-order,
`(createChain st.rk msg.ratchetKey st.dhs).2` belongs to the expanded `whisperTrials` terms. -/
theorem createChain_snd_mem_whisperTrials_terms (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (salts : List DY.Bytes) (st : TRState) (msg : TRSignalMsg) (hver : msg.version = messageVersion)
    (hst : st ∈ availableStates r tr)
    (hfind : findRecvChain st.toDRState.recv msg.ratchetKey = none)
    (hlow : x25519LowOrder msg.ratchetKey = false) :
    (createChain st.rk msg.ratchetKey st.dhs).2 ∈
      (whisperTrials interpretation r S g tr msg).flatMap (trialTerms salts msg) :=
  chainKey_mem_whisperTrialTerms_of_recvChainFor hver hst (fresh := true)
    (c := { ratchetKey := msg.ratchetKey
            chainKey := (createChain st.rk msg.ratchetKey st.dhs).2
            index := 0, rIdx := st.rIdx + 2 })
    (by simp [recvChainFor, hfind, hlow])

/-! ## Collision and Forgery Bridges -/

/-- Cross-seed syntactic `computeMac` collision injects into `MacTagForgeryOrCollision`. -/
theorem ownSaltMacCollision_of_cross_seed_term {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop} {honest : List DY.Bytes}
    {msg : TRSignalMsg} {ctxs : List TrialCtx} {ctx ctx₀ : TrialCtx}
    {seed k seed₀ peerIk₀ myIk₀ salt₀ w : DY.Bytes} (hctx : ctx ∈ ctxs)
    (hseed : ctx.seed? = some seed) (hk : k ∈ ctx.ownSalts)
    (hmac : gamma interpretation S g (computeMac (trMsgKeys k seed).macKey ctx.peerIk ctx.myIk msg.wire) =
      gamma interpretation S g msg.mac)
    (hctx₀ : ctx₀ ∈ ctxs) (hseed₀ : ctx₀.seed? = some seed₀)
    (hne : gamma interpretation S g seed ≠ gamma interpretation S g seed₀)
    (heq_mac : msg.mac = computeMac (trMsgKeys salt₀ seed₀).macKey peerIk₀ myIk₀ w)
    (heq_wire : gamma interpretation S g w = gamma interpretation S g msg.wire) :
    MacTagForgeryOrCollision interpretation S g known honest msg ctxs :=
  MacTagForgeryOrCollision.of_crossSeedTerm hctx hseed hk hmac hctx₀ hseed₀ hne heq_mac heq_wire

/-- `MemoCollisionOn` on a subset of trial terms yields `RecvCollision`. -/
theorem recvCollision_of_memoCollisionOn_sub {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {t : DY.Bytes}
    {msg : TRSignalMsg} {ns : List DY.Bytes} (hparse : parseTrSignalMsg t = some msg)
    (hsub : ∀ u ∈ ns, u ∈ t :: (whisperTrials interpretation r S g (runTraceMoves r ms) msg).flatMap
      (trialTerms (honestSalts r ms) msg))
    (hcol : MemoCollisionOn interpretation r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
      (runTraceMoves r ms) (runVis r ms) ns []) :
    RecvCollision interpretation r S g ms t := by
  unfold RecvCollision; rw [hparse]
  exact .inl (MemoCollisionOn.mono_quiet hsub (List.Subset.refl _) rfl (fun _ => id) hcol)

/-- `MacTagForgeryOrCollision` on `whisperTrials` yields `RecvCollision`. -/
theorem recvCollision_of_ownSaltMacCollision {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {t : DY.Bytes}
    {msg : TRSignalMsg} (hparse : parseTrSignalMsg t = some msg)
    (hown : MacTagForgeryOrCollision interpretation S g
      (fun u => u.AttackerKnows (runTraceMoves r ms)) (honestSalts r ms) msg
      (whisperTrials interpretation r S g (runTraceMoves r ms) msg)) :
    RecvCollision interpretation r S g ms t :=
  RecvCollision.of_ownSaltMacCollision hparse hown

/-! ## Peer, State, and Move-Explanation Faithfulness -/

theorem peerOk_of_not_start (r : ProtocolSetup) {m : Move}
    (ha : ∀ a b idIdx regB h shown, m ≠ .aliceStart a b idIdx regB h shown)
    (hb : ∀ b a kh regA mh pqIdx spqrIdx shown, m ≠ .bobStart b a kh regA mh pqIdx spqrIdx shown) :
    m.MatchesSetupPeer r := by
  cases m with
  | aliceStart a b idIdx regB h shown => exact absurd rfl (ha a b idIdx regB h shown)
  | bobStart b a kh regA mh pqIdx spqrIdx shown => exact absurd rfl (hb b a kh regA mh pqIdx spqrIdx shown)
  | _ => trivial

theorem stateFaithful_snoc_of_stateLoad_none {r : ProtocolSetup} {ms : List Move} {m : Move}
    (hsf : StateFaithful r ms) (hnone : m.stateLoad? = none) : StateFaithful r (ms ++ [m]) :=
  CREF.stateFaithful_snoc_of_isCurrentSnapshot hsf fun _ _ _ hm => by rw [hnone] at hm; cases hm

theorem stateFaithful_snoc_of_isCurrentSnapshot {r : ProtocolSetup} {ms : List Move} {m : Move}
    (hsf : StateFaithful r ms) (hcur : ∀ p k b, m.stateLoad? = some (p, k, b) →
      isCurrentSnapshot (runTraceMoves r ms) k = true) : StateFaithful r (ms ++ [m]) :=
  CREF.stateFaithful_snoc_of_isCurrentSnapshot hsf hcur

theorem callCount_of_forall₂_eventMatchesEntry {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {τ : List MachineEvent}
    {vis : List VisEntry} (h : List.Forall₂ (EventMatchesEntry interpretation r S g) τ vis) :
    callCount vis = (callStarts τ).length :=
  CREF.callCount_eq_callStarts_length h

theorem roleFaithful_snoc {r : ProtocolSetup} {who : List Participant} {ms : List Move} {m : Move}
    (hrf : RoleFaithful r who ms) (hm : ∀ p, m.party? = some p → who[callCount (runVis r ms)]? = some p) :
    RoleFaithful r who (ms ++ [m]) := by
  cases hp : m.party? with
  | none => exact CREF.roleFaithful_snoc_none hrf hp
  | some p => exact CREF.roleFaithful_snoc_party hrf hp (hm p hp)

theorem pathFaithful_snoc_of_prekeyPath_none {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {m : Move}
    {τ₁ : List MachineEvent} (hpf : PathFaithful interpretation r S g ms τ₁)
    (hno : m.prekeyPath? = none) : PathFaithful interpretation r S g (ms ++ [m]) τ₁ :=
  CREF.pathFaithful_snoc_none hpf hno

theorem pathFaithful_append_pt {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {acc blk : List MachineEvent}
    {pt : HwBytes} (hcs : callStarts blk = [.pt pt])
    (hpf : PathFaithful interpretation r S g ms acc) :
    PathFaithful interpretation r S g ms (acc ++ blk) := fun i m promote b pf hi hpath hcall hp => by
  rw [CREF.callStarts_append, hcs] at hcall
  by_cases hk : callCount (runVis r (ms.take i)) < (callStarts acc).length
  · rw [List.getElem?_append_left hk] at hcall; exact hpf i m promote b pf hi hpath hcall hp
  · have hk_lt := (List.getElem?_eq_some_iff.mp hcall).1
    simp only [List.length_append, List.length_singleton] at hk_lt
    have hk_eq : callCount (runVis r (ms.take i)) = (callStarts acc).length := by omega
    rw [hk_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hcall
    cases hcall

theorem outcomeFaithful_snoc {r : ProtocolSetup} {ok : Nat → Bool} {ms : List Move} {m : Move}
    (hof : OutcomeFaithful r ok ms) (hrej : ∀ ds, m = .reject ds → ok (callCount (runVis r ms)) = false)
    (had : (eventIdx isAliceDone (runTraceMoves r ms) (m.next (runTraceMoves r ms))).isSome →
      ok (callCount (runVis r ms)) = true) : OutcomeFaithful r ok (ms ++ [m]) :=
  CREF.outcomeFaithful_append hof fun j _ hj => by
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; simpa using ⟨hrej, had⟩
    | succ _ => simp at hj

theorem recvRepresentations_mono_append {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms Δ : List Move} {b : HwBytes} {t : DY.Bytes}
    (ht : t ∈ recvRepresentations interpretation r S g ms b) :
    t ∈ recvRepresentations interpretation r S g (ms ++ Δ) b :=
  CREF.recvRepresentations_append_subset interpretation r S g ms Δ b ht

theorem preKeyRepresentations_mono_append {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms Δ : List Move} {b : HwBytes}
    {x : PreKeyRep} (hx : x ∈ preKeyRepresentations interpretation r S g ms b) :
    x ∈ preKeyRepresentations interpretation r S g (ms ++ Δ) b :=
  CREF.preKeyRepresentations_append_subset interpretation r S g ms Δ b hx

theorem readFaithful_append_no_recv {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms Δ : List Move} {acc blk : List MachineEvent}
    (hlen : acc.length = (runVis r ms).length)
    (hno : ∀ v ∈ (runMoves Δ (runTraceMoves r ms)).2, v.kind ≠ .recv)
    (hrf : ReadFaithful interpretation r S g ms acc) :
    ReadFaithful interpretation r S g (ms ++ Δ) (acc ++ blk) :=
  CREF.readFaithful_append hlen hrf fun ev hev hk => absurd hk (hno ev.2 (List.of_mem_zip hev).2)

end Symbolic.Swarm.CREF.Stage1Wire

namespace Symbolic.Swarm.CREF.TR

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

abbrev spqrNode := opaqueNode

/-! ## `ModelTraces` Append Algebra and `MatchedPrefix` Extension -/

theorem runMoves_append (ms₁ ms₂ : List Move) (tr : ExecTrace) : runMoves (ms₁ ++ ms₂) tr =
      ((runMoves ms₂ (runMoves ms₁ tr).1).1, (runMoves ms₁ tr).2 ++ (runMoves ms₂ (runMoves ms₁ tr).1).2) := by
  induction ms₁ generalizing tr with
  | nil => simp [runMoves]
  | cons m ms₁ ih =>
    simp only [List.cons_append, runMoves, ih, List.append_assoc]

theorem runTrace_append (r₀ : ProtocolSetup) (ms₁ ms₂ : List Move) :
    runTraceMoves r₀ (ms₁ ++ ms₂) = (runMoves ms₂ (runTraceMoves r₀ ms₁)).1 := by
  unfold runTraceMoves
  rw [← List.cons_append, runMoves_append]

theorem runVis_append (r₀ : ProtocolSetup) (ms₁ ms₂ : List Move) :
    runVis r₀ (ms₁ ++ ms₂) = runVis r₀ ms₁ ++ (runMoves ms₂ (runTraceMoves r₀ ms₁)).2 := by
  unfold runVis runTraceMoves
  rw [← List.cons_append, runMoves_append]

theorem runTrace_snoc (r₀ : ProtocolSetup) (ms : List Move) (m : Move) :
    runTraceMoves r₀ (ms ++ [m]) = m.next (runTraceMoves r₀ ms) := by
  rw [runTrace_append]
  rfl

theorem runVis_snoc (r₀ : ProtocolSetup) (ms : List Move) (m : Move) :
    runVis r₀ (ms ++ [m]) = runVis r₀ ms ++ m.vis (runTraceMoves r₀ ms) := by
  rw [runVis_append]
  simp [runMoves]

/-- Extending Stage-1 `MatchedPrefix` by a single move `m` whose `m.vis` entries match `evs`. -/
theorem matchedPrefix_snoc {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move} {m : Move}
    {τ evs : List MachineEvent} (hmp : MatchedPrefix interpretation r₀ S who g ms τ) (hrun : ModelRun r₀ (ms ++ [m]))
    (hrole : RoleFaithful r₀ who (ms ++ [m])) (hpath : PathFaithful interpretation r₀ S g (ms ++ [m]) (τ ++ evs))
    (hread : ReadFaithful interpretation r₀ S g (ms ++ [m]) (τ ++ evs))
    (hevs : List.Forall₂ (EventMatchesEntry interpretation r₀ S g) evs (m.vis (runTraceMoves r₀ ms))) :
    MatchedPrefix interpretation r₀ S who g (ms ++ [m]) (τ ++ evs) := by
  refine ⟨hmp.1, hrun, hrole, hpath, hread, ?_⟩
  rw [runVis_snoc]
  exact List.rel_append hmp.2.2.2.2.2 hevs

/-- Extending Stage-1 `MatchedPrefix` by a non-call, non-recv environment move (`attackerSend`,
`compromise*`, `expose*`) whose `m.vis` entries have `kind ≠ .recv`, `kind ≠ .pt`. -/
theorem matchedPrefix_snoc_env {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move} {m : Move}
    {τ evs : List MachineEvent} (hmp : MatchedPrefix interpretation r₀ S who g ms τ) (hrun : ModelRun r₀ (ms ++ [m]))
    (hparty : m.party? = none) (hpath_none : m.prekeyPath? = none)
    (hnocs : ∀ ev ∈ evs, eventKind ev ≠ .recv ∧ eventKind ev ≠ .pt)
    (hnorecv : ∀ v ∈ m.vis (runTraceMoves r₀ ms), v.kind ≠ .recv)
    (hevs : List.Forall₂ (EventMatchesEntry interpretation r₀ S g) evs (m.vis (runTraceMoves r₀ ms))) :
    MatchedPrefix interpretation r₀ S who g (ms ++ [m]) (τ ++ evs) := by
  have hrole : RoleFaithful r₀ who (ms ++ [m]) :=
    Stage1Wire.roleFaithful_snoc hmp.2.2.1 (fun p hp => by rw [hparty] at hp; cases hp)
  have hcs_nil : callStarts evs = [] := by
    unfold callStarts
    refine List.filter_eq_nil_iff.mpr fun ev hev => ?_
    obtain ⟨hnr, hnp⟩ := hnocs ev hev
    cases hk : eventKind ev <;> simp_all
  have hpath_τ : PathFaithful interpretation r₀ S g (ms ++ [m]) (τ ++ evs) := by
    have hp1 := Stage1Wire.pathFaithful_snoc_of_prekeyPath_none hmp.2.2.2.1 hpath_none
    intro i m' promote b p hi hpr hcs hp
    have hcs' : (callStarts τ)[callCount (runVis r₀ ((ms ++ [m]).take i))]? = some (.recv b) := by
      have happ : callStarts (τ ++ evs) = callStarts τ ++ callStarts evs := by
        unfold callStarts; exact List.filter_append ..
      rw [happ, hcs_nil, List.append_nil] at hcs
      exact hcs
    exact hp1 i m' promote b p hi hpr hcs' hp
  have hread : ReadFaithful interpretation r₀ S g (ms ++ [m]) (τ ++ evs) :=
    Stage1Wire.readFaithful_append_no_recv hmp.2.2.2.2.2.length_eq
      (by simpa [runMoves] using hnorecv)
      hmp.2.2.2.2.1
  exact matchedPrefix_snoc hmp hrun hrole hpath_τ hread hevs

attribute [local irreducible]  node opaqueNode spqrKeyNode

/-! ## Triple Ratchet State and Record Relations -/

open DY.Libsignal.TripleRatchet

abbrev serializedKey (b : HwBytes) : HwBytes := ecKey b

@[expose] def sessionOf (interpretation : ExternInterpretation) (gam : DY.Bytes → HwBytes) (st : TRState) :
    SessionRec :=
  let sk := clamp (gam st.dhs)
  { sessionVersion := 4
    localIdentityPublic := serializedKey ((gam st.myIk).drop 1)
    remoteIdentityPublic := serializedKey ((gam st.peerIk).drop 1)
    rootKey := gam st.rk
    previousCounter := st.pn.toBitVec
    senderChain := some
      { senderRatchetKey := serializedKey ((interpretation
          DY.Libsignal.Refinement.x25519PublicKeySymbol [sk]).getD [])
        senderRatchetKeyPrivate := sk
        chainKey := some (st.ns.toBitVec, gam st.cks)
        messageKeys := [] }
    receiverChains := st.recv.map fun c =>
      { senderRatchetKey := serializedKey (gam c.ratchetKey)
        senderRatchetKeyPrivate := []
        chainKey := some (c.index.toBitVec, gam c.chainKey)
        messageKeys := [] }
    pendingPreKey := none
    pendingKyberPreKey := none
    remoteRegistrationId := 0
    localRegistrationId := 0
    aliceBaseKey := []
    pqRatchetState := gam st.spqr }

@[expose] def eraseUnmodelled (s : SessionRec) : SessionRec :=
  { s with
    aliceBaseKey := []
    remoteRegistrationId := 0
    localRegistrationId := 0
    pendingPreKey := none
    pendingKyberPreKey := none }

@[expose] def eraseSkipped (s : SessionRec) : SessionRec :=
  { s with receiverChains := s.receiverChains.map fun c => { c with messageKeys := [] } }

@[expose] def StateRel (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (st : TRState)
    (rec : RecordRec) : Prop :=
  rec.previous = [] ∧
    eraseSkipped (eraseUnmodelled rec.current) = sessionOf interpretation (gamma interpretation S g) st

@[expose] def sentBodies (acc : List MachineEvent) : List HwBytes :=
  acc.filterMap fun
    | .send m => sentBody m
    | _ => none

@[simp] theorem sentBodies_nil : sentBodies [] = [] := rfl

@[simp] theorem sentBodies_append (a b : List MachineEvent) : sentBodies (a ++ b) = sentBodies a ++ sentBodies b := by
  simp [sentBodies, List.filterMap_append]

structure TRKeyShape (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (st : TRState) : Prop where
  dhs_len : (gamma interpretation S g st.dhs).length = 32
  cks_len : (gamma interpretation S g st.cks).length = 32
  myIk_ser : serializedKey ((gamma interpretation S g st.myIk).drop 1) = gamma interpretation S g st.myIk
  peerIk_ser : serializedKey ((gamma interpretation S g st.peerIk).drop 1) = gamma interpretation S g st.peerIk

@[expose] def IkShape (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) : Prop :=
  (pubBytes interpretation (secretBytes r₀ 0)).length = 32 ∧
  (pubBytes interpretation (secretBytes r₀ 2)).length = 32

@[expose] def TRNsBound (r₀ : ProtocolSetup) (ms : List Move) (sent : List HwBytes) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState),
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 = some st →
    st.ns.toNat ≤ sent.length

end Symbolic.Swarm.CREF.TR
