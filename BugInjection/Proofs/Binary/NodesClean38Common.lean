/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
public import BugInjection.Proofs.Spec.Common443.CompRPlantWire
public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval

/-!
# Shared Clean-38 / PreKey3Call / Swap16 Disproof Engine (`NodesClean38Common.lean`)

Factors Clean-38 `NoBareRand16`, `gamma_clean38_encMsg_fields`,
`not_memoCollisionOnKeygen_clean38_swap16`, `not_nextEventCollidesKeygen_honestRecv38`, and
high-bit `specHalfKeygen_of_highBit38` across `SmallSubgroup`, `ZeroBaseKeyPqxdh`, `N03`, `N05`,
`N22`, and `N39`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Binary.NodesClean38Common

open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire preKeySpqrIndex)
open DY.Libsignal.TripleRatchet (TRState)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Ghost Step VisEntry ecKey eventIdx gamma gamma' isAliceDone kyberCoinEntries kyberKey opaqueNode
   pubBytes randTerm rngEntry variantBytes)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg ExternContractsHoldKeygen KeygenBoot KeygenSetup KeygenSetupWF MemoCollisionOnKeygen
   NextEventCollidesKeygen PreKeyRepKg RealPrimsMatchKg activeBobBaseKeyKg bobPqskTerm?
   bobTrialsKeygen keygenIkSec keygenLrKyberSeed keygenSpkSec nextBobBaseKeyKg plaintextTermsKg
   realOpaqueSem runTraceN setupTraceN spqrHeadedKg)
open Symbolic.BugInjection
  (KeygenFitsPinned PQXDHSpqrSetup cliCompShapeKeygen cliCompShapeRealSpec)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0 compKyberE0)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers listCovers_mono noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift

private theorem hmacSha256Fast_length (k m : HwBytes) : (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast ByteSpecs.hmacWith
  simp only [forceListBV8_eq, id_eq,
    Symbolic.BugInjection.Proofs.Common443.CompRTag.sha256With_length]

theorem extraLeavesDisjointBool_dup_left {cs extraCs : List CandEntry}
    {anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (h : extraLeavesDisjointBool (cs ++ extraCs) anchorSfxs extraLeaves = true) :
    extraLeavesDisjointBool (cs ++ (cs ++ extraCs)) anchorSfxs extraLeaves = true := by
  unfold extraLeavesDisjointBool at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨fun e he c hc => (List.mem_append.mp hc).elim
    (fun h => h1 e he c (List.mem_append_left _ h)) (h1 e he c), h2⟩, h3⟩, h4⟩,
    fun c hc => (List.mem_append.mp hc).elim (fun h => h5 c (List.mem_append_left _ h)) (h5 c)⟩

theorem checkNoCollision38Kg_elim {extraCs : List CandEntry} {ks : KeygenSetup}
    (h : checkNoCollision38Kg extraCs ks = true) :
    noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true ∧
    extraLeavesDisjointBool (allDagCands38 ++ (allDagCands38 ++ extraCs))
      anchorSfxs38 (extraSetupLeavesKg ks) = true := by
  unfold checkNoCollision38Kg at h
  rw [buildDagAndAnchor38Fast_eq] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, extraLeavesDisjointBool_dup_left h.2⟩

private theorem mem_trieBucket_insert_mono {α : Type} :
    ∀ (t : Trie α) (h k : Nat) (x y : α),
      y ∈ trieBucket t k → y ∈ trieBucket (trieInsert t h x) k
  | .leaf _, _, _, _, _, hy => List.mem_cons_of_mem _ hy
  | .branch lo hi, h, k, x, y, hy => by
    cases hbit : Nat.beq (h % 2) 0 <;> cases kbit : Nat.beq (k % 2) 0 <;>
      simp only [trieInsert, trieBucket, hbit, kbit, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    · exact mem_trieBucket_insert_mono hi (h / 2) (k / 2) x y hy
    · exact hy
    · exact hy
    · exact mem_trieBucket_insert_mono lo (h / 2) (k / 2) x y hy

private theorem mem_trieBucket_foldl_mono {α : Type} (keyFn : α → Nat) :
    ∀ (xs : List α) (mt : Trie α) (k : Nat) {c : α},
      c ∈ trieBucket mt k →
      c ∈ trieBucket (xs.foldl (fun acc x => trieInsert acc (keyFn x) x) mt) k
  | [], _, _, _, hc => hc
  | x :: xs, mt, k, _, hc =>
    mem_trieBucket_foldl_mono keyFn xs _ k (mem_trieBucket_insert_mono mt (keyFn x) k x _ hc)

theorem noCandCollisionHsBool_prefix_nil
    {base extra proxyCs : List CandEntry} {sfxs : List HwBytes}
    (h : noCandCollisionHsBool (base ++ extra) proxyCs sfxs = true) :
    noCandCollisionHsBool (base ++ []) proxyCs sfxs = true := by
  unfold noCandCollisionHsBool at h ⊢
  simp only [withForcedList_eq, forceTrieOnce_eq, List.reverse_nil, List.nil_append,
    List.append_nil, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun c₁ hc₁ => h1 c₁ (List.mem_append_left _ hc₁), fun c₁ hc₁ c₂ hc₂ => ?_⟩
  have hfold :
      (proxyCs ++ (base ++ extra)).foldl
        (fun mt c => trieInsert mt (firstTwoBytesKey c.bytes) c) (emptyTrie 8) =
      extra.foldl (fun mt c => trieInsert mt (firstTwoBytesKey c.bytes) c)
        ((proxyCs ++ base).foldl
          (fun mt c => trieInsert mt (firstTwoBytesKey c.bytes) c) (emptyTrie 8)) := by
    rw [← List.append_assoc, List.foldl_append]
  have hc₂' := mem_trieBucket_foldl_mono (fun c => firstTwoBytesKey c.bytes)
    extra _ (firstTwoBytesKey c₁.bytes) hc₂
  rw [← hfold] at hc₂'
  exact h2 c₁ (List.mem_append_left _ hc₁) c₂ hc₂'

theorem noBareRand16_clean38_core {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let pq := tr₂.length + 2
    NoBareRand16 interp ks g o.ek ∧ NoBareRand16 interp ks g o.ct ∧
    NoBareRand16 interp ks g o.keys.rk ∧ NoBareRand16 interp ks g o.keys.ck ∧
    NoBareRand16 interp ks g o.keys.pqr ∧ NoBareRand16 interp ks g stA.myIk ∧
    NoBareRand16 interp ks g stA.peerIk ∧ NoBareRand16 interp ks g stA.rk ∧
    NoBareRand16 interp ks g stA.dhs ∧ NoBareRand16 interp ks g stA.cks ∧
    NoBareRand16 interp ks g stA.sid ∧ NoBareRand16 interp ks g stA.spqr ∧
    NoBareRand16 interp ks g (encSt tr₂ stA 64).cks ∧
    NoBareRand16 interp ks g (encSt tr₂ stA 64).spqr ∧
    NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (randTerm tr₂.length 32) := by
  intro tr₁ tr₂ o stA pq
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have nr0 : NoBareRand16 interp ks g (randTerm 0 32) := .rand 0 32 (by omega)
  have nr5 : NoBareRand16 interp ks g (randTerm 5 32) := .rand 5 32 (by omega)
  have nr10 : NoBareRand16 interp ks g (randTerm 10 32) := .rand 10 32 (by omega)
  have nrEk : NoBareRand16 interp ks g (randTerm tr₁.length 32) := .rand _ 32 (by omega)
  have nrE0 : NoBareRand16 interp ks g (randTerm (tr₁.length + 1) 32) := .rand _ 32 (by omega)
  have nrDhs : NoBareRand16 interp ks g (randTerm (tr₁.length + 2) 32) := .rand _ 32 (by omega)
  have nrPt : NoBareRand16 interp ks g (randTerm tr₂.length 32) := .rand _ 32 (by omega)
  have nrC : NoBareRand16 interp ks g (randTerm (tr₂.length + 1) 64) := .rand _ 64 (by omega)
  have nKeys := noBareRand16_pqxdhKdf (noBareRand16_pqxdhIkm (d4 := none)
    (noBareRand16_agree_dhPk nr10 nr0) (noBareRand16_agree_dhPk nr5 nrEk)
    (noBareRand16_agree_dhPk nr10 nrEk) (fun _ h => nomatch h) (.kemSS .kemPk_rand16 nrE0))
  have nMyIk : NoBareRand16 interp ks g stA.myIk := noBareRand16_serializedIk (.dhPk nr0)
  have nPeerIk : NoBareRand16 interp ks g stA.peerIk := noBareRand16_serializedIk (.dhPk nr5)
  have nCh := noBareRand16_kdfRk nKeys.1 (noBareRand16_agree_dhPk nr10 nrDhs)
  have nSpqr0 : NoBareRand16 interp ks g stA.spqr := .spqrInit nKeys.2.2 (.lit _)
  have nCk := noBareRand16_kdfCk nCh.2
  have nEncSalt : NoBareRand16 interp ks g (encSalt tr₂ stA 64 pq) := by
    rw [encSalt_self]
    change NoBareRand16 interp ks g (DY.Spqr.spqrSend (DY.Spqr.spqrInit o.keys.pqr _) _).2.1
    rw [spqrSend_spqrInit_key]
    exact .spqrChainKey nKeys.2.2 (.lit _) (.lit _)
  have nMk := noBareRand16_trMsgKeys nEncSalt nCk.2
  have nWire : NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) :=
    .trWire _ _ _ _ (.dhPk nrDhs) (.sym nMk.1 nMk.2.2 nrPt) (.spqrSendMsg nSpqr0 nrC)
  have nMac : NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) :=
    noBareRand16_computeMac nMk.2.1 nMyIk nPeerIk nWire
  exact ⟨.dhPk nrEk, .kemEncap .kemPk_rand16 nrE0, nKeys.1, nKeys.2.1, nKeys.2.2,
    nMyIk, nPeerIk, nCh.1, nrDhs, nCh.2, .concat (.dhPk nrDhs) nKeys.1, nSpqr0,
    nCk.1, .spqrSendState nSpqr0 nrC, nWire, nMac, .concat nWire nMac, nrPt⟩

private theorem noBareRand16_concatPrefixes {interp : ExternInterpretation}
    {ks : KeygenSetup} {g : Ghost} :
    ∀ {ps : List Bytes} {tail : Bytes},
      (∀ p ∈ ps, NoBareRand16 interp ks g p) → NoBareRand16 interp ks g tail →
      NoBareRand16 interp ks g (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by rw [concatPrefixes_nil]; exact ht
  | p :: ps, _, hps, ht => by
    rw [concatPrefixes_cons]
    exact .concat (hps p List.mem_cons_self)
      (noBareRand16_concatPrefixes (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

private theorem noBareRand16_trStateProxyRoots_clean38 {interp : ExternInterpretation}
    {ks : KeygenSetup} {g : Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let sts : List (DY.PersistentLocalState.LocalState TRState) :=
      [⟨"alice", canonicalStA tr₁⟩, ⟨"alice", encSt tr₂ (canonicalStA tr₁) 64⟩]
    (∀ ls ∈ sts, ∀ p ∈ trStateProxyRoots ls, NoBareRand16 interp ks g p) ∧
    (∀ ls ∈ sts,
      NoBareRand16 interp ks g (stateAnchorPair ls).1 ∧
      NoBareRand16 interp ks g (stateAnchorPair ls).2) := by
  intro tr₁ tr₂ sts
  obtain ⟨_, _, _, nCk0, _, nMyIk, nPeerIk, nStARk, nDhs, nCks0, nSid, nSpqr0,
    nCks1, nSpqr1, _, _, _, _⟩ :=
    noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  have hbool : ∀ b, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      NoBareRand16 interp ks g p := fun b p hp => by
    obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hp
    subst hp
    exact .lit ba
  have hnat : ∀ n, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n,
      NoBareRand16 interp ks g p := by
    intro n
    induction n with
    | zero => intro p hp; rw [slowNat_serialize_zero] at hp; exact hbool false p hp
    | succ n ih =>
      intro p hp
      rw [slowNat_serialize_succ] at hp
      exact (List.mem_append.mp hp).elim (hbool true p) (ih p)
  have hu32 : ∀ u : UInt32,
      ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize u,
      NoBareRand16 interp ks g p := fun u p hp => by
    obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton u
    rw [hser, List.mem_singleton] at hp
    subst hp
    exact .lit ba
  have nEmpty : NoBareRand16 interp ks g (_root_.Comparse.BytesLike.empty (Bytes := Bytes)) :=
    .lit .empty
  have nPk10 : NoBareRand16 interp ks g (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
    .dhPk (.rand 10 32 (by omega))
  have nTail : NoBareRand16 interp ks g (recvTailTerm (recvChain1 tr₁)) :=
    noBareRand16_concatPrefixes
      (fun p hp => (List.mem_append.mp hp).elim (hu32 _ p) (hnat _ p)) nEmpty
  have nStr : ∀ s : String,
      ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize s,
      NoBareRand16 interp ks g p := fun s p hp => by
    rw [slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hn | rfl
    · exact hnat _ p hn
    · exact .lit _
  have hst_one : ∀ (st : TRState),
      st.myIk = (canonicalStA tr₁).myIk → st.peerIk = (canonicalStA tr₁).peerIk →
      st.rk = (canonicalStA tr₁).rk → st.dhs = (canonicalStA tr₁).dhs →
      st.sid = (canonicalStA tr₁).sid → st.recv = [recvChain1 tr₁] →
      NoBareRand16 interp ks g st.cks → NoBareRand16 interp ks g st.spqr →
      ∀ p ∈ trStateProxyRoots ⟨"alice", st⟩, NoBareRand16 interp ks g p := by
    intro st h1 h2 h3 h4 h5 h6 hcks hspqr p hp
    unfold trStateProxyRoots at hp
    dsimp only [stateAnchorPair] at hp
    rw [h1, h2, h3, h4, h5, h6] at hp
    simp only [List.getLast?_singleton, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.flatMap_cons, List.flatMap_nil, List.append_nil, or_assoc] at hp
    rcases hp with h | h | h | h | rfl | rfl | rfl | rfl | rfl | h | h | rfl | h |
      rfl | rfl | rfl | rfl | rfl | rfl | h | h <;>
      first | exact hbool true _ h | exact hbool false _ h | exact nStr _ _ h |
        exact nMyIk | exact nPeerIk | exact nStARk | exact nDhs | exact hcks |
        exact hu32 _ _ h | exact nSid | exact hnat _ _ h | exact hspqr |
        exact nEmpty | exact nCk0 | exact nTail | exact nPk10
  refine ⟨fun ls hls p hp => ?_, fun ls hls => ?_⟩
  · simp only [sts, List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · exact hst_one (canonicalStA tr₁) rfl rfl rfl rfl rfl rfl nCks0 nSpqr0 p hp
    · exact hst_one (encSt tr₂ (canonicalStA tr₁) 64) rfl rfl rfl rfl rfl rfl nCks1 nSpqr1 p hp
  · simp only [sts, List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl <;> exact ⟨nCk0, nTail⟩

private theorem visClean38_step0_filter_nil {ks : KeygenSetup}
    (k : DY.Libsignal.Composed.Refinement.VisEventKind)
    (hk_recv : (.recv == k) = false) (hk_rng : (.rng == k) = false)
    (e0 : VisEntry) (he0 : e0.kind = .recv) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    ((e0 :: (rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
      [{ rngEntry (randTerm 36 32) with anchor := eventIdx isAliceDone tr₁ tr₂ }])).filter
      (·.kind == k)) = [] := by
  intro tr₁ tr₂
  rw [List.filter_eq_nil_iff]
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv'
  · simp [he0, hk_recv]
  · rcases List.mem_append.mp hv' with hv1' | hv2'
    · rcases List.mem_cons.mp hv1' with rfl | hkc
      · simp [rngEntry, hk_rng]
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc
        simp [hk_rng]
    · simp only [List.mem_singleton] at hv2'
      subst hv2'
      simp [rngEntry, hk_rng]

/-- Generic `MemoCollisionOnKeygen` refutation on the Clean-38 prefix (`ssClean38`, `visClean38`)
under `swap16Sem` / `swap16Ghost` for any custom `shapeFn`, `newCand`, and `newTerms`. -/
theorem not_memoCollisionOnKeygen_clean38_swap16
    {interp : ExternInterpretation} {ks : KeygenSetup}
    {shapeFn : Nat → Bytes} {newCand : List CandEntry} {newTerms : List Bytes}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0)
    (hPinsSwap : RealCoins38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
      (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64)
    (hshape_le : ∀ c ∈ allDagCands38, c.shapeTag ≠ 0 →
      shapeFn38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
        (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64 c.shapeTag = shapeFn c.shapeTag)
    (hnb_new : ∀ t ∈ newTerms, NoBareRand16 interp ks (cleanGhost38Kg ks) t)
    (hcov_new : ∀ t ∈ newTerms,
      ListCovers ([randTerm (step0Clean38.next (setupTraceN ks)).length 32] ++ [])
        shapeFn newCand
        (gamma' interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks)) t).memo)
    (hb_nc : noCandCollisionHsBool newCand allDagCands38 anchorSfxs38 = true)
    (hextra : extraLeavesDisjointBool (allDagCands38 ++ newCand)
      anchorSfxs38 (extraSetupLeavesKg ks) = true) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp) (cleanGhost38Kg ks)
        (fun u => u.AttackerKnows (runTraceN ks ssClean38)) (runTraceN ks ssClean38)
        (visClean38 (setupTraceN ks)) newTerms [] := by
  let tr₁ := setupTraceN ks
  let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let g := cleanGhost38Kg ks
  let Ssw := swap16Sem interp ks
  let gsw := swap16Ghost g
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB := by
    simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh]
  have h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraSetupLeavesKg ks := by
    simp [extraSetupLeavesKg, hnB]
  have hSpqrSwap := realSpqrSemantics_swap16Sem interp ks
  obtain ⟨nEk, nCt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nOut, nPt⟩ :=
    noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨hnb_roots, hnb_anc⟩ :=
    noBareRand16_trStateProxyRoots_clean38 (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  have hProxyAll38 := listCovers_proxyRoots38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
  have hProxyAll : ListCovers ([randTerm tr₂.length 32] ++ []) shapeFn allDagCands38
      ((proxyRoots38 tr₁ tr₂ 64).flatMap fun t => (gamma' interp Ssw gsw t).memo) := fun e he => by
    obtain ⟨c, hm, h1, h2, h3, h4⟩ := hProxyAll38 e he
    exact ⟨c, hm, h1, h2, fun hnz => (h3 hnz).trans (hshape_le c hm hnz), h4⟩
  have hProxySub : ListCovers ([randTerm tr₂.length 32] ++ []) shapeFn allDagCands38
      (([o.ek, o.ct, encOut tr₂ stA 64 45] ++
        ([⟨"alice", stA⟩, ⟨"alice", encSt tr₂ stA 64⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
        [randTerm tr₂.length 32]).flatMap fun t => (gamma' interp Ssw gsw t).memo) := fun e he => by
    obtain ⟨t, ht, hmt⟩ := List.mem_flatMap.mp he
    refine hProxyAll e (List.mem_flatMap.mpr ⟨t, ?_, hmt⟩)
    rcases List.mem_append.mp ht with ht12 | ht3
    · rcases List.mem_append.mp ht12 with ht1 | ht2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1
        rcases ht1 with rfl | rfl | rfl
        · dsimp only [proxyRoots38, o, tr₁]; simp
        · dsimp only [proxyRoots38, o, tr₁]; simp
        · rw [h45]; dsimp only [proxyRoots38, stA, tr₁, tr₂]; simp
      · obtain ⟨ls, hls, hpls⟩ := List.mem_flatMap.mp ht2
        exact trStateProxyRoots_sub_proxyRoots38 tr₁ tr₂ 64 hls t hpls
    · rw [List.mem_singleton] at ht3
      subst ht3
      dsimp only [proxyRoots38, tr₁, tr₂]
      simp
  have hSends : ((visClean38 tr₁).filter (·.kind == .send)).flatMap (·.terms) =
      [o.ek, o.ct, encOut tr₂ stA 64 45] := by
    unfold visClean38
    rw [stepView_step0Clean38 hA hB hnA hnB, stepView_step1Clean38 hA hB hnA hnB,
      List.filter_append, visClean38_step0_filter_nil .send rfl rfl _ rfl, List.nil_append]
    rfl
  have hPts : plaintextTermsKg (visClean38 tr₁) = [randTerm tr₂.length 32] := by
    unfold plaintextTermsKg visClean38
    rw [stepView_step0Clean38 hA hB hnA hnB, stepView_step1Clean38 hA hB hnA hnB,
      List.filter_append, visClean38_step0_filter_nil .pt rfl rfl _ rfl, List.nil_append, hlen2]
    rfl
  refine not_memoCollisionOnKeygen_of_candHsBool_swap16 (newPts := [])
    h16 h16_in (storedStatesN_clean38 hA hB hnA hnB) hSends hPts
    hnb_new (listCovers_flatMap_of_forall hcov_new)
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact nEk
      · exact nCt
      · rw [h45]; exact nOut)
    (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact nPt)
    hnb_roots hnb_anc ?_ hProxySub
    (anchors_mem_anchorSfxs38 hc hreal hSpqrSwap hPinsSwap) hb_nc hextra
  intro i ls hget
  rcases pqxdhState_clean38_cases hA hB hnA hnB i ls hget with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨.rand 0 32 (by omega), fun e he =>
      hProxyAll e (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, he⟩)⟩
  · exact Or.inl ⟨.rand 5 32 (by omega), fun e he =>
      hProxyAll e (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, he⟩)⟩
  · exact Or.inl ⟨.rand 10 32 (by omega), fun e he =>
      hProxyAll e (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, he⟩)⟩
  · exact Or.inr ⟨Or.inr rfl, 16, 64, by decide, rfl, h16 ▸ h16_in⟩
  · refine Or.inr ⟨Or.inl rfl, 22, 32, by decide, rfl, ?_⟩
    have h22 : g.σ 22 32 = keygenSpkSec ks.coinsA := by
      simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh, hnB]
    rw [h22]; simp [extraSetupLeavesKg, hnB]
  · refine Or.inr ⟨Or.inl rfl, 28, 64, by decide, rfl, ?_⟩
    have h28 : g.σ 28 64 = keygenLrKyberSeed ks.coinsA := by
      simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh, hnB]
    rw [h28]; simp [extraSetupLeavesKg, hnB]

/-- Shared `gamma` evaluations for Clean-38 `encOut` / `encParsedMsg` fields under `realOpaqueSem`. -/
theorem gamma_clean38_encMsg_fields
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) (hw : SameSetupAsHB w)
    (hPinsSwap : RealCoins38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
      (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64) :
    let tr₁ := setupTraceN ks; let tr₂ := step0Clean38.next tr₁
    let o := canonicalOut tr₁; let stA := canonicalStA tr₁
    let g := cleanGhost38Kg ks; let S := realOpaqueSem interp
    gamma interp S g o.ek = pkEkVal38 ∧
    gamma interp S g o.ct = compKyberCt0 ∧
    gamma interp S g (encWire tr₂ stA 64 45) = sentWireInnerBytes ∧
    gamma interp S g (encMac tr₂ stA 64 45) = encMacFast ∧
    gamma interp S g (encOut tr₂ stA 64 45) = encOutVal38 ∧
    pubBytes interp (keygenIkSec ks.coinsA) = pk0Val38 ∧
    gamma interp S g (encCiphertext tr₂ stA 64 45) = encCipFast ∧
    gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) = pkDhsFast ∧
    gamma interp S g (encPqMsg tr₂ stA 64) = spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes := by
  intro tr₁ tr₂ o stA g S
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB := by
    simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh]
  let Ssw := swap16Sem interp ks
  let gsw := swap16Ghost g
  have hSpqrSwap := realSpqrSemantics_swap16Sem interp ks
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, dPkDhs, _, _, _, _, _, _, _, _, _, _, _, dSpqr0,
    _, _, _, dAkCk, _, dAkIv, _, dEncMac, dEncOut, _⟩ :=
    inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
  obtain ⟨nEk, nCt, _, _, nPqr, _, _, _, nDhs, nCks0, _, nSpqr0, _, _, nWire, nMac, nOut, nPt⟩ :=
    noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨hγ_ek_sw, hγ_ct_sw⟩ := gamma_o_ek_ct_real hreal hPinsSwap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gamma_swap16_eq h16 nEk, hγ_ek_sw, pkEkVal38_eq]
  · rw [gamma_swap16_eq h16 nCt, hγ_ct_sw]
  · rw [gamma_swap16_eq h16 (h45 ▸ nWire), h45]; exact hPinsSwap.hencWire
  · rw [gamma_swap16_eq h16 (h45 ▸ nMac), h45]; exact dEncMac.1
  · rw [gamma_swap16_eq h16 (h45 ▸ nOut), encOutVal38_eq, h45]; exact dEncOut.1
  · rw [hcompat.2.2.2.2.2.2.2.2.1.trans hw.haliceId]
    unfold pubBytes
    rw [interp_x25519Pub_real hreal hbAliceId_len32]
    exact pk0Val38_eq.symm
  · have hNB_salt : NoBareRand16 interp ks g (encSalt tr₂ stA 64 45) := by
      dsimp only [stA, canonicalStA]
      rw [h45, encSalt_iniAliceStartState_eq_spqrChainKey]
      exact .spqrChainKey nPqr (.lit _) (.lit _)
    have hNB_mk := noBareRand16_trMsgKeys hNB_salt (noBareRand16_kdfCk nCks0).2
    have hNB_cip : NoBareRand16 interp ks g (encCiphertext tr₂ stA 64 45) :=
      .sym hNB_mk.1 hNB_mk.2.2 nPt
    rw [gamma_swap16_eq h16 hNB_cip, h45]
    have hk32 : (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).cipherKey).length = 32 := by
      rw [dAkCk.1]; exact hmacSha256Fast_length _ _
    have hiv16 : 16 ≤ (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).iv).length := by
      rw [dAkIv.1]; change 16 ≤ (hkdfBlock3Fast _ _).length; unfold hkdfBlock3Fast
      rw [forceListBV8_eq]
      have := hmacSha256Fast_length Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast
        (hkdfBlock2Fast Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast
          whisperMsgKeysBytes ++ (whisperMsgKeysBytes ++ [3#8]))
      omega
    change gamma interp Ssw gsw
      (DY.SymEnc.symEnc (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).cipherKey
        (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).iv (randTerm tr₂.length 32)) = _
    rw [gamma_symEnc_real Ssw gsw hreal hk32 hiv16, dAkCk.1, dAkIv.1, hPinsSwap.hpt]; rfl
  · rw [gamma_swap16_eq h16 (.dhPk nDhs)]; exact dPkDhs.1
  · have hNB_pq : NoBareRand16 interp ks g (encPqMsg tr₂ stA 64) :=
      .spqrSendMsg nSpqr0 (.rand _ 64 (by omega))
    rw [gamma_swap16_eq h16 hNB_pq]
    have hfuel : spqrSendFuelOk defaultKyberFuel (gamma interp Ssw gsw stA.spqr)
        (gamma interp Ssw gsw (randTerm (tr₂.length + 1) 64)) = true := by
      rw [dSpqr0.1, hPinsSwap.hcoins]; exact spqr0_cB_fuelOk
    have hsm := congrArg (·.bytes) (gamma'_spqrSendMsg_real interp gsw hSpqrSwap hfuel)
    dsimp only [opaqueNode, gsw, tr₂, tr₁] at hsm
    rw [← gamma, ← gamma, ← gamma, dSpqr0.1, hPinsSwap.hcoins] at hsm; exact hsm

/-- Boolean checker for honest Clean-38 Call-2 `bob recv` (shared by `N22`, `N39`). -/
@[expose] def checkHonestRecv38Kg (evRecvKg : RunEvent) : Bool :=
  cmdEq evRecvKg.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (evRecvKg.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire evRecvKg.input, parsePreKeyWire sentWireFast with
  | some p, some q₀ =>
    (p.version == 4) && (p.signedPreKeyId == 1#32) && (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) && (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVal38) && (p.kyberCiphertext == some (kyberKey compKyberCt0)) &&
    (p.inner.ciphertext == q₀.inner.ciphertext) &&
    (p.inner.senderRatchetKey == q₀.inner.senderRatchetKey) &&
    (p.inner.counter == q₀.inner.counter) && (p.inner.messageVersion == q₀.inner.messageVersion) &&
    (p.inner.pqRatchet == q₀.inner.pqRatchet) && (p.message == encOutVal38) &&
    ((preKeySpqrIndex p == 0) || (preKeySpqrIndex p == 1))
  | _, _ => false

theorem checkHonestRecv38Kg_kpk {ev2Kg : RunEvent} (hrecv : checkHonestRecv38Kg ev2Kg = true) :
    ∃ p, parsePreKeyWire ev2Kg.input = some p ∧ p.kyberPreKeyId = some 1#32 ∧
      p.kyberCiphertext = some (kyberKey compKyberCt0) := by
  unfold checkHonestRecv38Kg at hrecv
  simp only [Bool.and_eq_true] at hrecv
  rcases hp : parsePreKeyWire ev2Kg.input with _ | p
  · rw [hp] at hrecv; cases hrecv.2
  rcases hq : parsePreKeyWire sentWireFast with _ | q₀
  · rw [hp, hq] at hrecv; cases hrecv.2
  rw [hp, hq] at hrecv
  simp only [Bool.and_eq_true, beq_iff_eq] at hrecv
  exact ⟨p, rfl, hrecv.2.1.1.1.1.1.1.1.1.1.1.1.2, hrecv.2.1.1.1.1.1.1.1.2⟩

private theorem clean38_take_drop_eq {msg wireB macB : HwBytes}
    (hpm_eq : msg = wireB ++ macB) (hmac_len : macB.length = 8) :
    msg.take (msg.length - 8) = wireB ∧ msg.drop (msg.length - 8) = macB := by
  rw [hpm_eq, List.length_append, hmac_len, Nat.add_sub_cancel]
  exact ⟨List.take_left' rfl, List.drop_left' rfl⟩

/-- Reusable Call-2 `not_nextEventCollidesKeygen` for honest Clean-38 `bob recv` (`N22`, `N39`). -/
theorem not_nextEventCollidesKeygen_honestRecv38
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {ev0Kg ev1Kg ev2Kg : RunEvent}
    {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB) (hw : SameSetupAsHB w)
    (hpre : CleanPrefix38EventsKg ks w ev0Kg ev1Kg)
    (hrecv : checkHonestRecv38Kg ev2Kg = true)
    (hcol : checkNoCollision38Kg [] ks = true)
    (hex : DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
      CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp) gN ssN visN
      ([CliEventKg.run ev0Kg] ++ [CliEventKg.run ev1Kg])) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
        gN ssN visN ([CliEventKg.run ev0Kg] ++ [CliEventKg.run ev1Kg]) ev2Kg := by
  unfold checkHonestRecv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire ev2Kg.input with _ | p; · rw [hp] at hmatch; cases hmatch
  rcases hq₀ : parsePreKeyWire sentWireFast with _ | q₀; · rw [hp, hq₀] at hmatch; cases hmatch
  rw [hp, hq₀] at hmatch; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
    hver_i⟩, hpq_i⟩, hpm⟩, hspqrIdx⟩ := hmatch
  obtain ⟨hq_ct, hq_rk, hq_cnt, hq_ver, hq_pq⟩ := sentWireFast_inner_eq hq₀
  rcases hinp : ev2Kg.input with _ | ⟨tag, body⟩; · rw [hinp] at hp; cases hp
  have htag : tag ≠ wireWhisperTag := by rw [hinp] at hRecvHead; simpa using hRecvHead
  have hp' : parsePreKeyWire (tag :: body) = some p := hinp ▸ hp
  have hnotAct : ¬ DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg
      (activeBobBaseKeyKg ks ([.run ev0Kg] ++ [.run ev1Kg])) p := by
    have hbobBk : activeBobBaseKeyKg ks ([.run ev0Kg] ++ [.run ev1Kg]) = none := by
      unfold activeBobBaseKeyKg nextBobBaseKeyKg
      simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
      rw [hpre.2.2.2.1, hpre.2.1,
        hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rfl
    rw [hbobBk]; rintro ⟨h, _⟩; cases h
  have hA : ks.alice = "alice" := hcompat.1; have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hBob := extractBobPub_of_partyPublicMatches hc hcompat hex.1.2
  have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat hw hBob
  obtain ⟨hCleanExp, hCleanNoRC⟩ := cleanPrefix38Kg_explains hc hreal hwf hex.1 hcompat hw hpre
  let tr₁ := setupTraceN ks; let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁; let stA := canonicalStA tr₁
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nOut, _⟩ :=
    noBareRand16_clean38_core (interp := interp) (ks := ks) (g := cleanGhost38Kg ks) hA hB hnA hnB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, dEncOut, _⟩ :=
    inDag_core38 (newPts := []) hc hreal (realSpqrSemantics_swap16Sem interp ks) hPinsSwap
  have hNoBob := not_bobStartCollidesKeygen_clean38_of_encWire hc hreal hcompat hw hBob
    hopk hkpkId hspqrIdx (parseTrSignalMsg_encOut tr₂ stA 64 45) rfl rfl rfl rfl (h45 ▸ nOut)
    (by rw [List.append_nil, h45]; exact dEncOut.2) hcol
  obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
  obtain ⟨hγ_ek, hγ_ct, hγ_wire, hγ_mac, hγ_out, hpubA, hγ_cip, hγ_rk, hγ_pq⟩ :=
    gamma_clean38_encMsg_fields hc hreal hcompat hw hPinsSwap
  have hpm_eq : p.message = sentWireInnerBytes ++ encMacFast := hpm.trans encOutVal38_eq
  have hmac_len : encMacFast.length = 8 := by
    unfold encMacFast Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encHmacFast
    rw [List.length_take, hmacSha256Fast_length]; decide
  obtain ⟨htake, hdrop⟩ := clean38_take_drop_eq hpm_eq hmac_len
  have hrk_eq : p.inner.senderRatchetKey.bytes.toList = pkDhsFast := by rw [hrk_i, hq_rk]
  have hcnt_eq : p.inner.counter.toNat = 0 := by rw [hcnt_i, hq_cnt]
  have hver_eq : p.inner.messageVersion.toNat = 4 := by rw [hver_i, hq_ver]
  have hRep : (⟨o.ek, o.ct, encOut tr₂ stA 64 45⟩ : PreKeyRepKg) ∈
      DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
        interp ks (realOpaqueSem interp) (cleanGhost38Kg ks) (runTraceN ks ssClean38) (tag :: body) := by
    refine ⟨hk_ek, hk_ct, hk_encOut, ⟨p, hp', hbk.trans (congrArg ecKey hγ_ek.symm),
      hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm), hpm.trans hγ_out.symm,
      hver, hspkId, ⟨1#32, hkpkId, by decide, by change 1 ≤ ks.nB + 1; omega⟩,
      hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp', hopk⟩⟩,
      p, hp', _, parseTrSignalMsg_encOut tr₂ stA 64 45,
      htake ▸ hγ_wire, hdrop ▸ hγ_mac, ?_,
      hγ_cip.trans (hct_i.trans hq_ct).symm, hγ_rk.trans hrk_eq.symm,
      hγ_pq.trans (hpq_i.trans hq_pq).symm, hcnt_eq.symm, hver_eq.symm⟩
    change spqrHeadedKg (({ input := _ } : DY.Trunc.Trunc8.SubF Bytes).pack) = false
    unfold spqrHeadedKg
    simp (disch := decide) only [view_pack_none, Option.isSome_none, Bool.or_self]
  exact not_nextEventCollidesKeygen_prekey_start hRecvCmd hinp htag hp' hnotAct
    (by rw [List.cons_append, List.nil_append]; exact hCleanExp)
    (by rw [List.cons_append, List.nil_append]; exact hCleanNoRC) hRep hNoBob

/-! ## High-Bit Variant-1 Clean-38 `SpecHalf` Kit (`SmallSubgroup`, `N03`) -/

/-- Bridges a forced `extraLeavesDisjointBool` certificate to `checkNoCollision38Kg`. -/
theorem checkNoCollision38Kg_of_forced {ks : KeygenSetup} {baseCs extraCs : List CandEntry}
    {ancSfxs : List HwBytes}
    (hBase : allDagCands38 = baseCs) (hAnc : anchorSfxs38 = ancSfxs)
    (hNoCand : noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true)
    (hExtra :
      (forceListBV8 ks.coinsA fun cA => forceListBV8 ks.coinsB fun cB =>
        extraLeavesDisjointBool (baseCs ++ extraCs) ancSfxs
          (extraSetupLeavesKg
            ⟨ks.alice, ks.bob, ks.aliceAddr, ks.bobAddr, ks.nA, ks.nB, cA, cB⟩)) = true) :
    checkNoCollision38Kg extraCs ks = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true]
  refine ⟨hNoCand, ?_⟩
  rw [hBase, hAnc]
  rw [forceListBV8_eq, forceListBV8_eq] at hExtra
  exact hExtra

/-- Boolean checker for high-bit (variant 1) Call-2 `bob recv` on Clean-38 (`SmallSubgroup`, `N03`). -/
@[expose] def checkHighBit38RecvKg (ekVar1Lit : HwBytes) (ev2Kg : RunEvent) : Bool :=
  cmdEq ev2Kg.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (ev2Kg.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire ev2Kg.input with
  | some p =>
    (p.version == 4) && (p.signedPreKeyId == 1#32) && (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) && (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey ekVar1Lit) &&
    !(decide (DY.X25519.leValue ((p.baseKey.take 33).drop 1 |>.map BitVec.toNat) < DY.X25519.p25519)) &&
    (p.kyberCiphertext == some (kyberKey compKyberCt0)) && (p.message == encOutVal38)
  | none => false

/-- Shared `spec_half_keygen` for high-bit variant-1 Clean-38 mutants (`SmallSubgroup`, `N03`). -/
theorem specHalfKeygen_of_highBit38 {elf : ElfImage} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {dirA dirB : DirectorySnapshot} {ev0Kg ev1Kg ev2Kg : RunEvent} {evs0 : List CliEvent}
    {ekVar1Lit : HwBytes}
    (hvar1 : variantBytes pkEkFast 1 = ekVar1Lit)
    (hcompat : KeygenCompatLegacy ks w dirA dirB) (hw : SameSetupAsHB w)
    (hevCompat : checkEventsCompat ks w [.run ev0Kg, .run ev1Kg, .run ev2Kg] evs0 = true)
    (hpre : checkCleanPrefix38EventsKg ks w ev0Kg ev1Kg = true)
    (hrecv : checkHighBit38RecvKg ekVar1Lit ev2Kg = true)
    (hcanCheck : checkInnerWireCanonicalAt 0 ev2Kg.input = true)
    (hnoCol : checkNoCollision38Kg
      [{ shapeTag := 0, ai := false, isPt := false, bytes := ekVar1Lit }] ks = true)
    (hspecReal : cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks dirA dirB elf)
      [.run ev0Kg, .run ev1Kg, .run ev2Kg] := by
  let extraCs : List CandEntry := [{ shapeTag := 0, ai := false, isPt := false, bytes := ekVar1Lit }]
  unfold checkHighBit38RecvKg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire ev2Kg.input with _ | p; · rw [hp] at hmatch; cases hmatch
  rw [hp] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hnotLtP⟩, hkc⟩, hpm⟩ := hmatch
  have hcan := (innerWireCanonical_of_check hcanCheck).2 p hp
  refine specHalfKeygen_of_preKey3Call hcompat hw hevCompat (cleanPrefix38EventsKg_of_check hpre)
    hRecvCmd hRecvHead hp hspecReal fun interp hc hreal hBob hPinsSwap => ?_
  let tr₁ := setupTraceN ks; let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁; let stA := canonicalStA tr₁
  let g := cleanGhost38Kg ks; let S := realOpaqueSem interp
  have hA : ks.alice = "alice" := hcompat.1; have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB := by
    simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, dEk, _, dKct, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, dEncOut, _⟩ :=
    inDag_core38 (newPts := []) hc hreal (realSpqrSemantics_swap16Sem interp ks) hPinsSwap
  obtain ⟨nEk, nCt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nOut, _⟩ :=
    noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨hb_nc, hextra⟩ := checkNoCollision38Kg_elim hnoCol
  let xEk : Bytes := DY.X25519.x25519TorsionVariant o.ek 1 0
  let x₀ : PreKeyRepKg := ⟨xEk, o.ct, encOut tr₂ stA 64 45⟩
  have hxEk_pack : xEk = ({ key := o.ek, variation := 1, torsion := 0 } :
      DY.X25519.Variant.SubF Bytes).pack := by
    change DY.X25519.x25519TorsionVariant (DY.DiffieHellman.dhPk _) 1 0 = _
    unfold DY.X25519.x25519TorsionVariant
    have h1 : ¬ ((1 : Fin 4) = 0) := by decide
    simp only [h1, false_and, ↓reduceIte, x25519Key_dhPk_eq]
    rfl
  have hNB_xEk : NoBareRand16 interp ks g xEk := by rw [hxEk_pack]; exact .variant 1 0 nEk
  have hsub : allDagCands38 ⊆ allDagCands38 ++ extraCs := List.subset_append_left _ _
  have dXEk := hxEk_pack ▸ inDag_variant0 (v := 1) (inDag_mono hsub dEk) hvar1
    (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨_, hγ_ct, _, _, hγ_out, hpubA, _, _, _⟩ :=
    gamma_clean38_encMsg_fields hc hreal hcompat hw hPinsSwap
  have hγ_xEk : gamma interp S g xEk = ekVar1Lit := (gamma_swap16_eq h16 hNB_xEk).trans dXEk.1
  refine ⟨x₀, ?_, ?_⟩
  · obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
    have hk_xEk := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.attackerKnows_torsionVariant_bridge
      1 0 _ o.ek hk_ek
    exact ⟨hk_xEk, hk_ct, hk_encOut,
      ⟨p, hp, hbk.trans (congrArg ecKey hγ_xEk.symm),
        hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm), hpm.trans hγ_out.symm,
        hver, hspkId, ⟨1#32, hkpkId, by decide, by change 1 ≤ ks.nB + 1; omega⟩,
        hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp, hopk⟩⟩,
      p, hp, faithfulInner_of_gamma_encOut_generic interp S g tr₂ stA 64 45 p rfl rfl
        (hγ_out.trans hpm.symm) hcan⟩
  · rintro (hkm | hbody)
    · have hge0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 := by
        rw [hlen1, gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
      exact not_kyberMismatchOnKeygen_compKyberRow0 hreal hkpkId rfl
        (hBob.hkemPk.trans hw.hkyberPk) (hBob.hkyberSk.trans hw.hkyberSk) hge0 hkm
    · dsimp only [x₀] at hbody
      have hparse_enc : DY.Libsignal.TripleRatchet.parseTrSignalMsg (encOut tr₂ stA 64 45) =
          some (encParsedMsg tr₂ stA 64 45) := parseTrSignalMsg_encOut tr₂ stA 64 45
      rw [hparse_enc] at hbody
      dsimp only at hbody
      unfold bobTrialsKeygen at hbody
      rw [hopk, hkpkId] at hbody
      have hpqsk1 : bobPqskTerm? ks 1#32 = some (randTerm 16 64) := by unfold bobPqskTerm?; simp
      dsimp only [Option.bind] at hbody
      rw [hpqsk1] at hbody
      dsimp only at hbody
      rw [decide_eq_false hnotLtP] at hbody
      simp only [Bool.false_and, Bool.not_false, ↓reduceIte] at hbody
      rcases hbody with hmemo | hmac
      · simp only [List.flatMap_nil, List.append_nil] at hmemo
        refine not_memoCollisionOnKeygen_clean38_swap16 hc hreal hA hB hnA hnB hPinsSwap
          (fun _ _ _ => rfl) ?_ ?_ hb_nc hextra hmemo
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hNB_xEk
          · exact nCt
          · rw [h45]; exact nOut
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · simpa using dXEk.2
          · simpa using listCovers_mono hsub dKct.2
          · rw [h45]; simpa using listCovers_mono hsub dEncOut.2
      · rcases hmac with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;> cases hc'

end BugInjection.Proofs.Binary.NodesClean38Common
