/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkSpine
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv

/-!
# Receiving-Chain and Skipped-Seed Root Linkage

Proves `recvLinkStored_of_reachable` and `recvLinkSkipped_of_reachable`: on any reachable trace
`T`, every receive chain `c ∈ st.recv` of a stored `TRState` and every logged `SkippedKeyStored`
seed derives via `chainKeyAt` from a `RecvRoot T pk R` witness (either a stored state's
`createChain` output, Bob's initial `createChain` output from `BobDoneKeys`, or Alice's initial
chain key from `AliceDoneKeys`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open DY DY.Comparse DY.DiffieHellman DY.Libsignal.TripleRatchet Symbolic.Swarm.CREF.TR
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain findRecvChain
  setRecvChain consumeMessageKey chainKeyAt kdfCk createChain)
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles PreKeyMsgHandles)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompPresPQXDH
open Symbolic.Swarm.COMPOSED.CompInv (SpqrInv spqrInv_of_reachable)
open Symbolic.Swarm.CREF.TR.G1 (chainKeyAt_add consumeMessageKey_eq_spine)
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## Monotonicity of `AliceDoneKeys`, `BobDoneKeys`, `RecvRoot`, and `SpineLinkInv` -/

theorem AliceDoneKeys.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {keys : HandshakeKeys}
    (h : AliceDoneKeys tr keys) : AliceDoneKeys tr' keys := by
  obtain ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, j, hev⟩ := h
  exact ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, j, eventLoggedAt_mono hle hev⟩

theorem BobDoneKeys.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {keys : HandshakeKeys}
    (h : BobDoneKeys tr keys) : BobDoneKeys tr' keys := by
  obtain ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, j, hev⟩ := h
  exact ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, j, eventLoggedAt_mono hle hev⟩

theorem RecvRoot.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {pk R : DY.Bytes}
    (h : RecvRoot tr pk R) : RecvRoot tr' pk R := by
  rcases h with ⟨p, st₀, i₀, hst, hR⟩ | ⟨keys, t, b, idx, hbob, hspk, hR⟩ | ⟨keys, halice, hR⟩
  · exact .inl ⟨p, st₀, i₀, trStateStoredAt_mono hle hst, hR⟩
  · exact .inr (.inl ⟨keys, t, b, idx, hbob.mono hle, pqxdhStoredAt_mono hle hspk, hR⟩)
  · exact .inr (.inr ⟨keys, halice.mono hle, hR⟩)

@[expose] def ChainLink (tr : ExecTrace) (c : RecvChain) : Prop :=
  ∃ (R : DY.Bytes) (j : Nat), c.chainKey = chainKeyAt R j ∧ RecvRoot tr c.ratchetKey R

theorem ChainLink.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {c : RecvChain}
    (hc : ChainLink tr c) : ChainLink tr' c :=
  let ⟨R, j, hck, hroot⟩ := hc; ⟨R, j, hck, hroot.mono hle⟩

theorem ChainLink.advance {tr : ExecTrace} {c : RecvChain} (hc : ChainLink tr c)
    (d : Nat) (idx' : UInt32) :
    ChainLink tr { c with chainKey := chainKeyAt c.chainKey d, index := idx' } := by
  obtain ⟨R, j, hck, hroot⟩ := hc
  exact ⟨R, j + d, by dsimp only; rw [hck, chainKeyAt_add], hroot⟩

theorem ChainLink.kdfCk_fst {tr : ExecTrace} {c : RecvChain} (hc : ChainLink tr c) (idx' : UInt32) :
    ChainLink tr { c with chainKey := (kdfCk c.chainKey).1, index := idx' } :=
  hc.advance 1 idx'

@[expose] def StLink (tr : ExecTrace) (st : TRState) : Prop := ∀ c ∈ st.recv, ChainLink tr c

theorem StLink.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {st : TRState} (hst : StLink tr st) :
    StLink tr' st :=
  fun c hc => (hst c hc).mono hle

private theorem stLink_setRecvChain {tr : ExecTrace} {st : TRState} {c : RecvChain} {spqr' : DY.Bytes}
    (hst : StLink tr st) (hc : ChainLink tr c) :
    StLink tr { st with recv := setRecvChain st.recv c, spqr := spqr' } := by
  intro c0 hc0; unfold setRecvChain at hc0; rw [List.mem_map] at hc0
  obtain ⟨c1, hc1, rfl⟩ := hc0
  by_cases hk : (c1.ratchetKey == c.ratchetKey) = true
  · simp only [hk, ↓reduceIte]; exact hc
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact hst c1 hc1

@[expose] def SeedLink (tr : ExecTrace) (seed : DY.Bytes) : Prop :=
  ∃ (pk' R : DY.Bytes) (j : Nat), seed = (kdfCk (chainKeyAt R j)).2 ∧ RecvRoot tr pk' R

theorem SeedLink.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {seed : DY.Bytes}
    (hs : SeedLink tr seed) : SeedLink tr' seed :=
  let ⟨pk', R, j, hseed, hroot⟩ := hs; ⟨pk', R, j, hseed, hroot.mono hle⟩

@[expose] def SpineLinkInv (tr : ExecTrace) : Prop := RecvLinkStored tr ∧ RecvLinkSkipped tr

private theorem spineLinkInv_append_other {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] {e : E}
    (h : SpineLinkInv tr)
    (hdr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl) :
    SpineLinkInv (tr.append e) :=
  let hle := Trace.append_le tr e
  ⟨fun hs c hc => ChainLink.mono hle (h.1 (trStateStoredAt_append_other hst hs) c hc),
   fun hev => SeedLink.mono hle (h.2 (eventLoggedAt_append_other hdr hev))⟩

private theorem spineLinkInv_append_ev {tr : ExecTrace} (ev : TREvent)
    (hev : ∀ s pk n seed rIdx src, ev = .SkippedKeyStored s pk n seed rIdx src → SeedLink tr seed)
    (h : SpineLinkInv tr) : SpineLinkInv (tr.append (TREvE ev)) := by
  have hle := Trace.append_le tr (TREvE ev)
  refine ⟨fun hs c hc => ChainLink.mono hle (h.1 (trStateStoredAt_append_other rfl hs) c hc), fun hevl => ?_⟩
  rcases eventLoggedAt_append_same hevl with ⟨_, hevl⟩ | ⟨_, hp⟩
  · exact SeedLink.mono hle (h.2 hevl)
  · exact SeedLink.mono hle (hev _ _ _ _ _ _ hp)

private theorem spineLinkInv_append_st {tr : ExecTrace} (p : Participant) {st : TRState}
    (hst : StLink tr st) (h : SpineLinkInv tr) : SpineLinkInv (tr.append (TRStE p st)) := by
  have hle := Trace.append_le tr (TRStE p st)
  refine ⟨fun hs c hc => ?_, fun hevl => SeedLink.mono hle (h.2 (eventLoggedAt_append_other rfl hevl))⟩
  rcases trStateStoredAt_append_same hs with ⟨_, hs⟩ | ⟨_, rfl, rfl⟩
  · exact ChainLink.mono hle (h.1 hs c hc)
  · exact ChainLink.mono hle (hst c hc)

private theorem spineLinkInv_append_nonSkip {tr : ExecTrace} (ev : TREvent)
    (hne : ∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src)
    (h : SpineLinkInv tr) : SpineLinkInv (tr.append (TREvE ev)) :=
  spineLinkInv_append_ev ev (fun s pk n seed rIdx src heq => absurd heq (hne s pk n seed rIdx src)) h

private theorem spineLinkInv_logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat)
    (k : Nat) (c : RecvChain) (n : UInt32) (tr : ExecTrace)
    (hc : ChainLink tr c) (hJ : SpineLinkInv tr) :
    SpineLinkInv ((DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src c.chainKey n k).run tr).2.val :=
  logSkippedKeys_preserves
    (P := fun t ck => ∃ R j, ck = chainKeyAt R j ∧ RecvRoot t c.ratchetKey R)
    (fun hle ⟨R, j, hck, hr⟩ => ⟨R, j, hck, hr.mono hle⟩)
    (fun ⟨R, j, hck, hr⟩ => ⟨R, j + 1, by rw [hck, ← chainKeyAt_succ_eq_kdfCk_fst], hr⟩)
    (fun ⟨R, j, hck, hr⟩ hI => spineLinkInv_append_ev _
      (fun _ _ _ _ _ _ h => by cases h; exact ⟨c.ratchetKey, R, j, by rw [hck], hr⟩) hI)
    s pk rIdx src k c.chainKey n tr hc hJ

/-! ## Transition Preservation and Reachability -/

private theorem spineLinkInv_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles) (tr : ExecTrace) (hJ : SpineLinkInv tr) :
    SpineLinkInv ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val := by
  refine preserves_aliceStart_at a b idStateIdx regIdxB bh hJ (spineLinkInv_append_other hJ)
    fun ikA ikB _ spk pqpk opk _ _ _ _ _ hle68 _ _ => ?_
  let hs := CompTrace.aliceOut tr ikA ikB spk pqpk opk
  let tr5 := ((((tr.append (RndE 32)).append (RndE 32)).append (RndE 32)).append (NetE hs.ek)).append (NetE hs.ct)
  refine spineLinkInv_append_st a (fun c hc => ?_)
    (spineLinkInv_append_other (spineLinkInv_append_nonSkip _ (by intros; rintro ⟨⟩)
      (spineLinkInv_append_other (spineLinkInv_append_other (spineLinkInv_append_other
        (spineLinkInv_append_other (spineLinkInv_append_other (spineLinkInv_append_other hJ))))))))
  have halice : AliceDoneKeys _ hs.keys :=
    ⟨a, b, hs.ikA, hs.ikB, hs.spk, hs.pqpk, hs.opk, hs.ek, hs.ct, tr5.length,
     eventLoggedAt_mono hle68 (eventLoggedAt_here tr5 _)⟩
  dsimp only [aliceInitSt] at hc; rw [List.mem_singleton] at hc; subst hc
  exact ⟨hs.keys.ck, 0, rfl, .inr (.inr ⟨hs.keys, halice, rfl⟩)⟩

private theorem spineLinkInv_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (tr : ExecTrace)
    (hreach : ReachableTrace tr) (hJ : SpineLinkInv tr) :
    SpineLinkInv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val := by
  have hinv := spqrInv_of_reachable _ hreach
  refine preserves_bobStart_at b a kh regIdxA mh pqIdx spqrMsgIdx hJ
    (spineLinkInv_append_other ·) (fun _ _ _ _ _ => spineLinkInv_append_other)
    (fun _ _ => spineLinkInv_append_other) (fun _ _ hne => spineLinkInv_append_nonSkip _ hne)
    (fun _ _ => spineLinkInv_append_other)
    fun sB sS sQ o ikA ek ct keys _ msg _ c' _ _ _ _ tr_pre
      hspk _ _ _ hCons _ _ _ _ _ hle14 hle04 hle47 _ hJ4 => ?_
  obtain ⟨t_sS, rfl, _, _, _⟩ := hinv.stOK b { kind := .signedPrekey, sk := sS } kh.spk hspk
  let st := CompInv.CompPresBob.bobRatchetedSt a (dhPk sB) ikA keys (randTerm t_sS 32)
    msg.ratchetKey (CompKeyInversion.rnd tr.length 32)
  let c := CompInv.CompPresBob.bobRatchetedChain keys msg.ratchetKey (randTerm t_sS 32)
  have hc4 : ChainLink _ c :=
    ⟨(createChain keys.rk msg.ratchetKey (randTerm t_sS 32)).2, 0, rfl,
     .inr (.inl ⟨keys, t_sS, b, kh.spk,
       ⟨b, a, dhPk sB, ikA, dhPk (randTerm t_sS 32), PQKem.kemPk sQ, o.map dhPk, ek, ct, tr_pre.length,
        eventLoggedAt_mono hle14 (eventLoggedAt_here tr_pre _)⟩,
       pqxdhStoredAt_mono hle04 hspk, rfl⟩)⟩
  refine ⟨spineLinkInv_logSkippedKeys _ _ _ _ _ c c.index _ hc4 hJ4, fun hJ7 => ?_⟩
  have hc7 := hc4.mono hle47
  have hc'7 := (consumeMessageKey_eq_spine hCons).2.symm ▸
    hc7.advance (msg.counter.toNat - c.index.toNat + 1) (msg.counter + 1)
  refine spineLinkInv_append_st b (stLink_setRecvChain (fun c0 hc0 => ?_) hc'7) hJ7
  dsimp [st, CompInv.CompPresBob.bobRatchetedSt] at hc0
  rw [List.mem_singleton] at hc0; subst hc0; exact hc7

private theorem spineLinkInv_messageDecrypt (me : Participant) (stH msgH pqIdx : Nat)
    (spqrMsgIdx : UInt32) (tr : ExecTrace) (hJ : SpineLinkInv tr) :
    SpineLinkInv ((DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val := by
  refine preserves_messageDecrypt_at me stH msgH pqIdx spqrMsgIdx hJ
    (spineLinkInv_append_other ·) (fun _ _ _ _ _ _ => spineLinkInv_append_other)
    (fun _ _ hne => spineLinkInv_append_nonSkip _ hne)
    fun st0 st c c' _ msg _ _ _ _ _ _ tr_t hst0 _ _ hspec hCons _ _ hle_t _ _ hle_t7 _ hJt => ?_
  have hst0_t : StLink tr_t st0 := StLink.mono hle_t (hJ.1 hst0)
  have ⟨hst_t, hc_t⟩ : StLink tr_t st ∧ ChainLink tr_t c := by
    rcases hspec with ⟨_, rfl, hfind⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨hst0_t, hst0_t c (List.mem_of_find?_eq_some hfind)⟩
    · have hc_new : ChainLink tr_t (dhRatchetNextChain st0 msg.ratchetKey) :=
        ⟨(createChain st0.rk msg.ratchetKey st0.dhs).2, 0, rfl,
         .inl ⟨me, st0, stH, trStateStoredAt_mono hle_t hst0, rfl⟩⟩
      refine ⟨fun c0 hc0 => ?_, hc_new⟩
      have hmem := List.mem_of_mem_drop hc0
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl <;> [exact hst0_t c0 hmem; exact hc_new]
  refine ⟨spineLinkInv_logSkippedKeys _ _ _ _ _ c c.index _ hc_t hJt, fun hJ7 => ?_⟩
  have hc'7 := (consumeMessageKey_eq_spine hCons).2.symm ▸
    (hc_t.mono hle_t7).advance (msg.counter.toNat - c.index.toNat + 1) (msg.counter + 1)
  exact spineLinkInv_append_st me (stLink_setRecvChain (hst_t.mono hle_t7) hc'7) hJ7

theorem spineLinkInv_reachable {T : ExecTrace} (hT : ReachableTrace T) : SpineLinkInv T :=
  reachability_of_steps SpineLinkInv
    ⟨fun h => by simp [TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h,
     fun h => by simp [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.length_eq_1] at h⟩
    (fun _ _ => spineLinkInv_append_other) (fun _ _ => spineLinkInv_append_other)
    (fun _ _ => spineLinkInv_append_other) (fun _ _ _ => spineLinkInv_append_other)
    (fun _ _ _ hne => spineLinkInv_append_nonSkip _ hne)
    (fun a b idH regB bh tr _ => spineLinkInv_aliceStart a b idH regB bh tr)
    (fun b a kh regA mh pq sp tr hR => spineLinkInv_bobStart b a kh regA mh pq sp tr hR)
    (fun me stH coins pq tr _ _ hJ => preserves_messageEncrypt_at me stH coins pq hJ
      (fun _ _ => spineLinkInv_append_other) (fun _ _ _ => spineLinkInv_append_other)
      (fun _ _ hne => spineLinkInv_append_nonSkip _ hne)
      fun st _ hst _ hle03 hle35 hJ5 => spineLinkInv_append_other (spineLinkInv_append_st me
        (fun c hc => ChainLink.mono (Trace.le_trans _ _ _ hle03 hle35) (hJ.1 hst c hc)) hJ5))
    (fun me stH msgH pq sp tr _ _ => spineLinkInv_messageDecrypt me stH msgH pq sp tr)
    (fun me stH msgH evH pq sp tr _ _ hJ => preserves_messageDecryptSkipped_at me stH msgH evH pq sp hJ
      (fun _ _ _ _ _ => spineLinkInv_append_other)
      (fun _ _ hne => spineLinkInv_append_nonSkip _ hne)
      fun st _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ hle04 hJ4 => spineLinkInv_append_st me
        (fun c hc => ChainLink.mono hle04 (hJ.1 hst c hc)) hJ4)
    hT

/-- Every receive chain `c ∈ st.recv` of a stored `TRState` on a reachable trace `T` has
`c.chainKey = chainKeyAt R j` with `RecvRoot T c.ratchetKey R`. -/
theorem recvLinkStored_of_reachable {T : ExecTrace} (hT : ReachableTrace T) : RecvLinkStored T :=
  (spineLinkInv_reachable hT).1

/-- Every `SkippedKeyStored` seed on a reachable trace `T` has `seed = (kdfCk (chainKeyAt R j)).2`
with `RecvRoot T pk' R`. -/
theorem recvLinkSkipped_of_reachable {T : ExecTrace} (hT : ReachableTrace T) : RecvLinkSkipped T :=
  (spineLinkInv_reachable hT).2

end Symbolic.Swarm.CREF.TR.G1.Spine
