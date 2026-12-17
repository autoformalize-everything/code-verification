/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic

/-!
# Universal `+Δ` Shift `MemoCollisionOnKeygen` Refutation (`ShiftLiftMemo`)

Lifts ANY legacy `0-sorry` clean-prefix `¬ MemoCollisionOn` proof (whether certified by
`noCandCollisionHsBool` / `CandEntry` or by `RealDag` / `RealSafeMemo` / `SafeMemoR`) onto
`MemoCollisionOnKeygen` on `(realOpaqueSem interp, shiftGhost ks L₀ Δ g0)`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet (RecvChain TRState)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup Step VisEntry
   assumedInjective gamma gamma' node ofByteArray plaintextTerms prefixTerms principalTerms
   randTerm runSteps setupTrace storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen KeygenSetup MemoCollisionOnKeygen assumedInjectiveKg keygenLrKyberSeed
   keygenOtKyberSeed keygenSpkSec plaintextTermsKg prefixTermsKeygen principalTermsKeygen
   realOpaqueSem setupTraceN storedSecretsKg storedStatesN)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_lit_eq bool_serialize_singleton concatPrefixes_append_eq concatPrefixes_cons
   concatPrefixes_nil recvChain_serialize_eq recvList_serialize_cons recvList_serialize_nil
   serialize_local_pqxdh_eq_bridge serialize_local_tr_eq_bridge slowBytes_serialize_eq)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (at?_append_cases at?_append_of_lt proj_inj)
open Symbolic.Swarm.CREF.TR (StE setupTr1 setupTr2 setupTr3 setupTr4 setupTr5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (composedRec_concat composedRec_lit composedRec_rand)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (not_isSuffix_of_drop_check pred_bool_mem pred_concatPrefixes pred_slowNat_mem
   pred_slowString_mem pred_uint32_mem serialize_pqxdh_memo_all)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy appendGenPq appendGenSpk baseLen bridgeSem extraDelta
   gamma'_patchInterpForKeygen patchInterpForKeygen setupTr4_length setupTr5_length
   setupTraceNExplicit setupTraceN_eq_explicit setupTraceN_length_eq setupTrace_eq_explicit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 ShiftSafe dhNormalized_concat dhNormalized_lit
   dhNormalized_randTerm mapRandIdx_concat mapRandIdx_lit mapRandIdx_randTerm noOpaqueInDh_concat
   noOpaqueInDh_lit noOpaqueInDh_randTerm noRand11_17_concat noRand11_17_lit noRand11_17_randTerm
   shiftDRState shiftGhost shiftIdx shiftIdx_of_lt shiftRecvChain shiftTRState shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
  (NoDhFlipCore gamma'_concat gamma'_lit gamma'_memo_shiftTerm_strict gamma'_randTerm
   gamma_shiftTerm noDhFlipSpec)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel shiftLocalPQXDH shiftLocalTR shiftTerm_attackerKnows
   shiftTraceRel_storedStates shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StrictShiftSafe assumedInjectiveKg_shiftTerm strictShiftSafe_concat
   strictShiftSafe_lit strictShiftSafe_randTerm strictShiftSafe_to_shiftSafe)

/-! ## 1. Kernel-Reducible Extra-Setup Leaf Disjointness Checkers -/

/-- Pure kernel-reducible UTF-8 encoding of `s` as `HwBytes` (avoids `@[extern]` `String.toUTF8`). -/
@[expose] def shiftUtf8HwBytes (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map UInt8.toBitVec

theorem ofByteArray_toUTF8_eq_shift (s : String) :
    ofByteArray s.toUTF8 = shiftUtf8HwBytes s := by
  unfold ofByteArray shiftUtf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

/-- Kernel-reducible participant name bytes appearing in `Comparse.serialize` of `PQXDHState`
records for `"alice"` or `"bob"`. -/
@[expose] def shiftPqxdhSerNameBytes : List HwBytes :=
  [shiftUtf8HwBytes "alice", shiftUtf8HwBytes "bob"]

theorem pqxdhSerNameBytes_eq_shift :
    CleanLift.pqxdhSerNameBytes = shiftPqxdhSerNameBytes := by
  unfold CleanLift.pqxdhSerNameBytes shiftPqxdhSerNameBytes
  rw [ofByteArray_toUTF8_eq_shift "alice", ofByteArray_toUTF8_eq_shift "bob"]

/-- Exact list of changed (`16`) and extra (`[L₀, L₀ + Δ)`) `PQXDHState` secret-key leaves in
`setupTraceN ks` relative to legacy `setupTrace r0` (`nA = 0`, `nB = if withOpk then 1 else 0`). -/
@[expose] def shiftExtraLeavesKg (ks : KeygenSetup) (withOpk : Bool) :
    List (Nat × Nat × HwBytes) :=
  if withOpk then
    [(16, 64, keygenLrKyberSeed ks.coinsB),
     (26, 64, keygenOtKyberSeed ks.coinsB 0),
     (32, 32, keygenSpkSec ks.coinsA),
     (38, 64, keygenLrKyberSeed ks.coinsA)]
  else
    [(16, 64, keygenLrKyberSeed ks.coinsB),
     (22, 32, keygenSpkSec ks.coinsA),
     (28, 64, keygenLrKyberSeed ks.coinsA)]

/-- Kernel-reducible extra-setup disjointness checker for `CandEntry`-based proofs. -/
@[expose] def shiftExtraLeavesDisjointBool (allCs : List CandEntry) (anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  (extraLeaves.all fun e =>
    allCs.all fun c => e.2.2 != c.bytes) &&
  (extraLeaves.all fun e =>
    anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ e.2.2.length) &&
        (e.2.2.drop (e.2.2.length - sfx.length) == sfx))) &&
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  (allCs.all fun c =>
    !c.ai ||
      ((extraLeaves.all fun e =>
          !(decide (e.2.2.length ≤ c.bytes.length) &&
            (c.bytes.drop (c.bytes.length - e.2.2.length) == e.2.2))) &&
       (anchorSfxs.all fun sfx =>
          !(decide (sfx.length ≤ c.bytes.length) &&
            (c.bytes.drop (c.bytes.length - sfx.length) == sfx))) &&
       (c.bytes.length != 1) &&
       (shiftPqxdhSerNameBytes.all fun lb => c.bytes != lb)))

/-- Kernel-reducible extra-setup disjointness checker for `RealDag` / `SafeMemo`-based proofs. -/
@[expose] def shiftExtraLeavesBytesDisjointBool (allBytes injBytes anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  (extraLeaves.all fun e =>
    allBytes.all fun b => e.2.2 != b) &&
  (extraLeaves.all fun e =>
    anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ e.2.2.length) &&
        (e.2.2.drop (e.2.2.length - sfx.length) == sfx))) &&
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  (injBytes.all fun b =>
    (extraLeaves.all fun e =>
        !(decide (e.2.2.length ≤ b.length) &&
          (b.drop (b.length - e.2.2.length) == e.2.2))) &&
     (anchorSfxs.all fun sfx =>
        !(decide (sfx.length ≤ b.length) &&
          (b.drop (b.length - sfx.length) == sfx))) &&
     (b.length != 1) &&
     (shiftPqxdhSerNameBytes.all fun lb => b != lb))

/-! ## 2. `NoDhFlip`, `ShiftMemoTermOk`, & `pred_trStateProxyRoots` -/

/-- No `Dh.SubF` subterm `{ pk := dhPk a, sk := b }` of `t` flips its canonical `≤` order under
`shiftTerm L₀ Δ`. -/
def NoDhFlip (L₀ Δ : Nat) (t : DY.Bytes) : Prop := NoDhFlipCore L₀ Δ t

private theorem noDhFlip_randTerm (L₀ Δ ts sz : Nat) : NoDhFlip L₀ Δ (randTerm ts sz) :=
  (iff_of_eq (composedRec_rand (noDhFlipSpec L₀ Δ).toComposedRecSpec ⟨ts, sz⟩)).mpr trivial

private theorem noDhFlip_lit (L₀ Δ : Nat) (b : ByteArray) :
    NoDhFlip L₀ Δ (DY.Literal.literalToBytes b) :=
  (iff_of_eq (composedRec_lit (noDhFlipSpec L₀ Δ).toComposedRecSpec { lit := b })).mpr trivial

private theorem noDhFlip_concat {L₀ Δ : Nat} {l r : DY.Bytes} :
    NoDhFlip L₀ Δ (DY.Concat.concat l r) ↔ NoDhFlip L₀ Δ l ∧ NoDhFlip L₀ Δ r :=
  iff_of_eq (composedRec_concat (noDhFlipSpec L₀ Δ).toComposedRecSpec l r)

theorem pred_trStateProxyRoots {P : DY.Bytes → Prop}
    (hLit : ∀ b, P (DY.Literal.literalToBytes b))
    (hConcat : ∀ {l r}, P l → P r → P (DY.Concat.concat l r))
    (ls : DY.PersistentLocalState.LocalState TRState)
    (hmyIk : P ls.state.myIk) (hpeerIk : P ls.state.peerIk) (hrk : P ls.state.rk)
    (hdhs : P ls.state.dhs) (hcks : P ls.state.cks) (hsid : P ls.state.sid)
    (hspqr : P ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv, P c.ratchetKey ∧ P c.chainKey) :
    ∀ r ∈ trStateProxyRoots ls, P r := by
  have htail : ∀ c : RecvChain, P (recvTailTerm c) := fun c =>
    pred_concatPrefixes hConcat
      (fun p hp => (List.mem_append.mp hp).elim (pred_uint32_mem hLit _) (pred_slowNat_mem hLit _))
      (hLit .empty)
  intro r hr; unfold trStateProxyRoots at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with ((((((((((hbt | hbf) | hp1) | hp2) | (rfl | rfl | rfl | rfl | rfl)) |
      hns) | hpn) | rfl) | hridx) | (rfl | rfl | rfl | rfl)) | ⟨c, hc, hrc⟩)
  · exact pred_bool_mem hLit true hbt
  · exact pred_bool_mem hLit false hbf
  · exact pred_slowString_mem hLit _ hp1
  · exact pred_slowString_mem hLit _ hp2
  · exact hmyIk
  · exact hpeerIk
  · exact hrk
  · exact hdhs
  · exact hcks
  · exact pred_uint32_mem hLit _ hns
  · exact pred_uint32_mem hLit _ hpn
  · exact hsid
  · exact pred_slowNat_mem hLit _ hridx
  · exact hspqr
  · exact hLit .empty
  · unfold stateAnchorPair
    cases hlast : ls.state.recv.getLast? with
    | none => exact hspqr
    | some cLast => exact (hrecv cLast (List.mem_of_getLast? hlast)).2
  · unfold stateAnchorPair
    cases hlast : ls.state.recv.getLast? with
    | none => exact hLit .empty
    | some cLast => exact htail cLast
  · rcases hrc with ((rfl | rfl) | hi) | hrn
    · exact (hrecv c hc).1
    · exact (hrecv c hc).2
    · exact pred_uint32_mem hLit _ hi
    · exact pred_slowNat_mem hLit _ hrn

/-- Combined structural precondition for exact M3-free `gamma'_memo_shiftTerm_noFlip`. -/
@[expose] def ShiftMemoTermOk (L₀ Δ : Nat) (t : DY.Bytes) : Prop :=
  DhNormalized t ∧ NoOpaqueInDh t ∧ NoDhFlip L₀ Δ t ∧ StrictShiftSafe t ∧ NoRand11_17 t

private theorem shiftMemoTermOk_lit (L₀ Δ : Nat) (b : ByteArray) :
    ShiftMemoTermOk L₀ Δ (DY.Literal.literalToBytes b) :=
  ⟨dhNormalized_lit b, noOpaqueInDh_lit b, noDhFlip_lit L₀ Δ b,
   strictShiftSafe_lit b, noRand11_17_lit b⟩

private theorem shiftMemoTermOk_randTerm_of_ok {L₀ Δ ts sz : Nat}
    (h : ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) :
    ShiftMemoTermOk L₀ Δ (randTerm ts sz) :=
  ⟨dhNormalized_randTerm ts sz, noOpaqueInDh_randTerm ts sz, noDhFlip_randTerm L₀ Δ ts sz,
   strictShiftSafe_randTerm (Or.inr h),
   (noRand11_17_randTerm ts sz).mpr fun ⟨h1, h2⟩ => h ⟨by rcases h1 with rfl | rfl <;> omega, h2⟩⟩

private theorem shiftMemoTermOk_concat {L₀ Δ : Nat} {l r : DY.Bytes}
    (hl : ShiftMemoTermOk L₀ Δ l) (hr : ShiftMemoTermOk L₀ Δ r) :
    ShiftMemoTermOk L₀ Δ (DY.Concat.concat l r) :=
  ⟨dhNormalized_concat.mpr ⟨hl.1, hr.1⟩, noOpaqueInDh_concat.mpr ⟨hl.2.1, hr.2.1⟩,
   noDhFlip_concat.mpr ⟨hl.2.2.1, hr.2.2.1⟩, strictShiftSafe_concat.mpr ⟨hl.2.2.2.1, hr.2.2.2.1⟩,
   noRand11_17_concat.mpr ⟨hl.2.2.2.2, hr.2.2.2.2⟩⟩

private theorem shiftMemoTermOk_serialize_pqxdh {L₀ Δ : Nat}
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hsk : ShiftMemoTermOk L₀ Δ ls.state.sk) :
    ShiftMemoTermOk L₀ Δ (DY.Comparse.serialize ls) := by
  rw [serialize_local_pqxdh_eq_bridge]
  refine pred_concatPrefixes shiftMemoTermOk_concat (fun p hp => ?_) hsk
  simp only [List.mem_append] at hp
  rcases hp with hs | hb1 | hb2
  · exact pred_slowString_mem (shiftMemoTermOk_lit L₀ Δ) _ hs
  · exact pred_bool_mem (shiftMemoTermOk_lit L₀ Δ) _ hb1
  · exact pred_bool_mem (shiftMemoTermOk_lit L₀ Δ) _ hb2

/-! ## 3. `Comparse.serialize`, `stateAnchorPair`, & `trStateProxyRoots` Commutation -/

private theorem shiftTerm_concatPrefixes (L₀ Δ : Nat) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      shiftTerm L₀ Δ (_root_.Comparse.concatPrefixes ps tail) =
        _root_.Comparse.concatPrefixes (ps.map (shiftTerm L₀ Δ)) (shiftTerm L₀ Δ tail)
  | [], _ => by rw [concatPrefixes_nil, List.map_nil, concatPrefixes_nil]
  | p :: ps, tail => by
    rw [concatPrefixes_cons, List.map_cons, concatPrefixes_cons]
    unfold shiftTerm; rw [mapRandIdx_concat]; exact congrArg _ (shiftTerm_concatPrefixes L₀ Δ ps tail)

private theorem map_id_of_eq {α : Type} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self, map_id_of_eq fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem shiftTerm_lit_eq (L₀ Δ : Nat) (b : ByteArray) :
    shiftTerm L₀ Δ (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b :=
  mapRandIdx_lit (shiftIdx L₀ Δ) { lit := b }

private theorem map_shiftTerm_bool (L₀ Δ : Nat) (b : Bool) :
    ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b).map
      (shiftTerm L₀ Δ) =
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b :=
  map_id_of_eq fun _ hp => pred_bool_mem (P := fun t => shiftTerm L₀ Δ t = t) (shiftTerm_lit_eq L₀ Δ) b hp

private theorem map_shiftTerm_slowNat (L₀ Δ : Nat) (n : Nat) :
    ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n).map
      (shiftTerm L₀ Δ) =
    (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n :=
  map_id_of_eq fun _ hp => pred_slowNat_mem (P := fun t => shiftTerm L₀ Δ t = t) (shiftTerm_lit_eq L₀ Δ) n hp

private theorem map_shiftTerm_uint32 (L₀ Δ : Nat) (x : UInt32) :
    ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x).map
      (shiftTerm L₀ Δ) =
    (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x :=
  map_id_of_eq fun _ hp => pred_uint32_mem (P := fun t => shiftTerm L₀ Δ t = t) (shiftTerm_lit_eq L₀ Δ) x hp

private theorem map_shiftTerm_slowString (L₀ Δ : Nat) (s : String) :
    ((_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s).map
      (shiftTerm L₀ Δ) =
    (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s :=
  map_id_of_eq fun _ hp => pred_slowString_mem (P := fun t => shiftTerm L₀ Δ t = t) (shiftTerm_lit_eq L₀ Δ) s hp

private theorem shiftTerm_empty (L₀ Δ : Nat) :
    shiftTerm L₀ Δ (_root_.Comparse.BytesLike.empty : DY.Bytes) = _root_.Comparse.BytesLike.empty :=
  shiftTerm_lit_eq L₀ Δ .empty

private theorem shiftTerm_recvTailTerm (L₀ Δ : Nat) (c : RecvChain) :
    shiftTerm L₀ Δ (recvTailTerm c) = recvTailTerm (shiftRecvChain L₀ Δ c) := by
  unfold recvTailTerm
  rw [shiftTerm_concatPrefixes, List.map_append, map_shiftTerm_uint32, map_shiftTerm_slowNat,
      shiftTerm_empty]; rfl

private theorem shiftTerm_serialize_pqxdh (L₀ Δ : Nat)
    (ls : DY.PersistentLocalState.LocalState PQXDHState) :
    shiftTerm L₀ Δ (DY.Comparse.serialize ls) = DY.Comparse.serialize (shiftLocalPQXDH L₀ Δ ls) := by
  rw [serialize_local_pqxdh_eq_bridge, serialize_local_pqxdh_eq_bridge, shiftTerm_concatPrefixes]
  simp only [List.map_append, map_shiftTerm_slowString, map_shiftTerm_bool, shiftLocalPQXDH]

theorem stateAnchorPair_shiftLocalTR (L₀ Δ : Nat)
    (ls : DY.PersistentLocalState.LocalState TRState) :
    stateAnchorPair (shiftLocalTR L₀ Δ ls) =
      (shiftTerm L₀ Δ (stateAnchorPair ls).1, shiftTerm L₀ Δ (stateAnchorPair ls).2) := by
  unfold stateAnchorPair; dsimp only [shiftLocalTR, shiftTRState, shiftDRState]
  rw [List.getLast?_map]
  cases ls.state.recv.getLast? <;>
    simp only [Option.map_none, Option.map_some, shiftTerm_empty, shiftRecvChain, shiftTerm_recvTailTerm]

theorem trStateProxyRoots_shiftLocalTR (L₀ Δ : Nat)
    (ls : DY.PersistentLocalState.LocalState TRState) :
    trStateProxyRoots (shiftLocalTR L₀ Δ ls) = (trStateProxyRoots ls).map (shiftTerm L₀ Δ) := by
  unfold trStateProxyRoots; rw [stateAnchorPair_shiftLocalTR]
  dsimp only [shiftLocalTR, shiftTRState, shiftDRState]
  simp only [List.map_append, map_shiftTerm_bool, map_shiftTerm_slowString,
    map_shiftTerm_uint32, map_shiftTerm_slowNat, List.map_cons, List.map_nil, shiftTerm_empty,
    List.map_flatMap, List.flatMap_map]
  congr 1

/-! ## 4. Exact M3-Free 2-Way `memo` Decomposition Under `NoDhFlip` -/

/-- Exact 2-way `memo` decomposition (M1 or M2, **zero M3**!) under `NoDhFlip L₀ Δ t`. -/
theorem gamma'_memo_shiftTerm_noFlip
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) (hfl : NoDhFlip L₀ Δ t)
    (hs : ShiftSafe interp ks g0 t) (hn11 : NoRand11_17 t) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
      (∃ y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo,
        z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
        DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
      z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) := fun z hz =>
  (gamma'_memo_shiftTerm_strict hLaws hL0 h11 h16 h17 hd hno hs hn11 z hz).elim Or.inl
    fun h => h.elim Or.inr fun ⟨hnf, _⟩ => False.elim (hnf hfl)

private theorem memo_concatPrefixes_sub (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes) (y : DY.Bytes × DY.Bytes × HwBytes),
      ((∃ p ∈ ps, y ∈ (gamma' interp S g p).memo) ∨ y ∈ (gamma' interp S g tail).memo) →
      y ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo
  | [], _, _, h => by rw [concatPrefixes_nil]; exact h.elim (fun ⟨_, hm, _⟩ => by cases hm) id
  | p :: ps, tail, y, h => by
    rw [concatPrefixes_cons]
    change y ∈ (gamma' interp S g (({ lhs := p, rhs := _root_.Comparse.concatPrefixes ps tail } :
      DY.Concat.Concat.SubF DY.Bytes).pack)).memo
    rw [gamma'_concat]
    simp only [node, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    right
    rcases h with ⟨q, hq, hy⟩ | hy
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl hy
      · exact Or.inr (memo_concatPrefixes_sub interp S g ps tail y (Or.inl ⟨q, hq', hy⟩))
    · exact Or.inr (memo_concatPrefixes_sub interp S g ps tail y (Or.inr hy))

private theorem memo_recvList_empty_sub (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) (y : DY.Bytes × DY.Bytes × HwBytes),
      y ∈ (gamma' interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes)).memo →
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hy => by rw [recvList_serialize_nil]; exact hy
  | _ :: cs, y, hy => by
    rw [recvList_serialize_cons]
    exact memo_concatPrefixes_sub interp S g _ _ y (Or.inr (memo_recvList_empty_sub interp S g cs y hy))

private theorem memo_recvList_mem_sub (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) {c : RecvChain}, c ∈ cs →
      ∀ {r : DY.Bytes},
        r ∈ [c.ratchetKey, c.chainKey] ++
            (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize c.index ++
            (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize c.rIdx →
        ∀ y ∈ (gamma' interp S g r).memo,
        y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
          (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hc, _, _, _, _ => by cases hc
  | _ :: cs, c, hc, r, hr, y, hy => by
    rw [recvList_serialize_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine memo_concatPrefixes_sub interp S g _ _ y (Or.inl ⟨r, ?_, hy⟩)
      rw [recvChain_serialize_eq, slowBytes_serialize_eq, slowBytes_serialize_eq]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto
    · exact memo_concatPrefixes_sub interp S g _ _ y
        (Or.inr (memo_recvList_mem_sub interp S g cs hc' hr y hy))

private theorem memo_recvList_getLast_tail_sub (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) {cLast : RecvChain}, cs.getLast? = some cLast →
      ∀ y ∈ (gamma' interp S g (recvTailTerm cLast)).memo,
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, h, _, _ => by cases h
  | [c], _, h, y, hy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h
    rw [recvList_serialize_cons, recvList_serialize_nil, recvChain_serialize_eq]
    have hsplit : _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize c.ratchetKey ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize c.chainKey ++
            ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize c.index ++
              (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize c.rIdx)))
        (DY.Literal.literalToBytes .empty) =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize c.ratchetKey ++
         (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize c.chainKey)
        (recvTailTerm c) := by
      rw [← List.append_assoc, ← concatPrefixes_append_eq]; rfl
    rw [hsplit]; exact memo_concatPrefixes_sub interp S g _ _ y (Or.inr hy)
  | _ :: d :: ds, _, h, y, hy => by
    rw [List.getLast?_cons_cons] at h; rw [recvList_serialize_cons]
    exact memo_concatPrefixes_sub interp S g _ _ y
      (Or.inr (memo_recvList_getLast_tail_sub interp S g (d :: ds) h y hy))

private theorem trStateProxyRoots_memo_sub_serialize (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState TRState) {r : DY.Bytes}
    (hr : r ∈ trStateProxyRoots ls) {y : DY.Bytes × DY.Bytes × HwBytes}
    (hy : y ∈ (gamma' interp S g r).memo) :
    y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo ∨
      (assumedInjective y.1 = false ∧ y.2.2.length = 1) := by
  have hbool : ∀ (b : Bool),
      r ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b →
      assumedInjective y.1 = false ∧ y.2.2.length = 1 := fun b hb => by
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hb; subst hb
    have hl : gamma' interp S g (DY.Literal.literalToBytes ba) =
        node (ofByteArray ba) (DY.Literal.literalToBytes ba) (DY.Literal.literalToBytes ba) [] :=
      gamma'_lit interp S g { lit := ba }
    rw [hl] at hy
    simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy
    exact ⟨ai_lit_eq ba, by simpa [ofByteArray] using hsz⟩
  have hser := serialize_local_tr_eq_bridge ls
  have hsub_head : ∀ {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize ls.participant ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize ls.state.peer ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.myIk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.peerIk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.rk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.dhs ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.cks ++
          ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize ls.state.ns ++
          ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize ls.state.pn ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.sid ++
          ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize ls.state.initiator ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize ls.state.rIdx ++
          (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.spqr))))))))))) →
      y ∈ (gamma' interp S g p).memo →
      y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo := fun hp hyp => by
    rw [hser]; exact memo_concatPrefixes_sub interp S g _ _ y (Or.inl ⟨_, hp, hyp⟩)
  have hsub_tail : y ∈ (gamma' interp S g
      ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize ls.state.recv)).memo →
      y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo := fun hyp => by
    rw [hser]; exact memo_concatPrefixes_sub interp S g _ _ y (Or.inr hyp)
  have hsb : ∀ b : DY.Bytes, b ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize b :=
    fun b => by rw [slowBytes_serialize_eq]; simp
  unfold trStateProxyRoots at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with ((((((((((hbt | hbf) | hp1) | hp2) | (rfl | rfl | rfl | rfl | rfl)) |
      hns) | hpn) | rfl) | hridx) | (rfl | rfl | rfl | rfl)) | ⟨c, hc, hrc⟩)
  · exact Or.inr (hbool true hbt)
  · exact Or.inr (hbool false hbf)
  · exact Or.inl (hsub_head (by simp [hp1]) hy)
  · exact Or.inl (hsub_head (by simp [hp2]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hns]) hy)
  · exact Or.inl (hsub_head (by simp [hpn]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hridx]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_tail (memo_recvList_empty_sub interp S g ls.state.recv y hy))
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none => rw [hlast] at hy; exact Or.inl (hsub_head (by simp [hsb]) hy)
    | some cLast =>
      rw [hlast] at hy
      exact Or.inl (hsub_tail (memo_recvList_mem_sub interp S g ls.state.recv
        (List.mem_of_getLast? hlast) (by simp) y hy))
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none => rw [hlast] at hy; exact Or.inl (hsub_tail (memo_recvList_empty_sub interp S g ls.state.recv y hy))
    | some cLast =>
      rw [hlast] at hy; exact Or.inl (hsub_tail (memo_recvList_getLast_tail_sub interp S g ls.state.recv hlast y hy))
  · exact Or.inl (hsub_tail (memo_recvList_mem_sub interp S g ls.state.recv hc (by simp; tauto) y hy))

/-! ## 5. Prefix Preservation & Automatic `storedSecretsKg` Decomposition -/

theorem le_runSteps : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], _ => DY.Trace.le_refl _
  | s :: ss, tr =>
    DY.Trace.le_trans _ _ _ (((DY.Libsignal.Composed.reachability.step s.toInput).2.run tr).2.property)
      (le_runSteps ss (s.next tr))

private theorem getLocalStateAt_of_le {S : Type}
    [DY.ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))]
    {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂) {i : Nat} (hlt : i < tr₁.length) :
    tr₂.getLocalStateAt S i = tr₁.getLocalStateAt S i := by
  unfold DY.ExecTrace.getLocalStateAt
  have hlt2 : i < tr₂.length := Nat.lt_of_lt_of_le hlt (DY.Trace.length_le tr₁ tr₂ hle)
  simp only [DY.Trace.at?, hlt, hlt2, ↓reduceDIte]
  rw [← DY.Trace.at_le tr₁ tr₂ i hlt hle]

private theorem at?_ge_len_m {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) {i : Nat}
    (h : tr.length ≤ i) : (tr.at? i : Option E) = none := by
  simp only [DY.Trace.at?, show ¬ i < tr.length by omega, ↓reduceDIte]

/-- From `setupTrace r0 ≤ tr0` and `(storedSecrets tr0).length = (storedSecrets (setupTrace r0)).length`,
no `PQXDHState` is stored at any index `i ≥ (setupTrace r0).length`. -/
theorem noPostPqSt_of_storedSecrets_len {r0 : ProtocolSetup} {tr0 : ExecTrace}
    (hpref : setupTrace r0 ≤ tr0)
    (hlen : (storedSecrets tr0).length = (storedSecrets (setupTrace r0)).length) :
    ∀ i, (setupTrace r0).length ≤ i → tr0.getLocalStateAt PQXDHState i = none := by
  intro i hi
  by_cases hlt : i < tr0.length
  · have hle := DY.Trace.length_le _ _ hpref
    have hrange : List.range tr0.length =
        List.range (setupTrace r0).length ++
        List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length) := by
      conv_lhs => rw [show tr0.length = (setupTrace r0).length + (tr0.length - (setupTrace r0).length) by omega]
      rw [List.range_add, List.range'_eq_map_range]
    have hsplit : storedSecrets tr0 =
        storedSecrets (setupTrace r0) ++
        (List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length)).filterMap
          (fun j => (tr0.getLocalStateAt PQXDHState j).map DY.Comparse.serialize) := by
      unfold storedSecrets; rw [hrange, List.filterMap_append]
      congr 1; exact List.filterMap_congr fun j hj => by
        rw [getLocalStateAt_of_le hpref (List.mem_range.mp hj)]
    have htail_nil :
        (List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length)).filterMap
          (fun j => (tr0.getLocalStateAt PQXDHState j).map DY.Comparse.serialize) = [] := by
      rw [hsplit, List.length_append] at hlen; exact List.eq_nil_of_length_eq_zero (by omega)
    cases hget : tr0.getLocalStateAt PQXDHState i with
    | none => rfl
    | some ls =>
      have hmem : DY.Comparse.serialize ls ∈
          (List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length)).filterMap
            (fun j => (tr0.getLocalStateAt PQXDHState j).map DY.Comparse.serialize) :=
        List.mem_filterMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hi, by omega⟩, by rw [hget]; rfl⟩
      rw [htail_nil] at hmem; cases hmem
  · unfold DY.ExecTrace.getLocalStateAt; rw [at?_ge_len_m tr0 (by omega)]; rfl

private theorem append_pqSt_pres {E : Type} [DY.ExecTraceTypes.Has E]
    {P : DY.PersistentLocalState.LocalState PQXDHState → Prop} {tr : ExecTrace} (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (htr : ∀ i ls, tr.getLocalStateAt PQXDHState i = some ls → P ls) :
    ∀ i ls, DY.ExecTrace.getLocalStateAt PQXDHState (tr.append e) i = some ls → P ls := by
  intro i ls hls; unfold DY.ExecTrace.getLocalStateAt at hls
  rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx0⟩ | ⟨_, hq⟩
  · exact htr i x.st (by simp [DY.ExecTrace.getLocalStateAt, hx0])
  · rw [hnone] at hq; cases hq

private theorem append_pqSt_st {P : DY.PersistentLocalState.LocalState PQXDHState → Prop}
    {tr : ExecTrace} (p : Participant) (st : PQXDHState)
    (htr : ∀ i ls, tr.getLocalStateAt PQXDHState i = some ls → P ls) (hp : P ⟨p, st⟩) :
    ∀ i ls, DY.ExecTrace.getLocalStateAt PQXDHState (tr.append (StE p st)) i = some ls → P ls := by
  intro i ls hls; unfold DY.ExecTrace.getLocalStateAt at hls
  rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx0⟩ | ⟨_, hq⟩
  · exact htr i x.st (by simp [DY.ExecTrace.getLocalStateAt, hx0])
  · rw [StE, proj_inj] at hq; injection hq with hq; subst hq; exact hp

private theorem setupTrace_pqSt_props (r0 : ProtocolSetup)
    (hA : r0.alice = "alice") (hB : r0.bob = "bob") :
    (setupTrace r0).length = baseLen r0.withOpk ∧
    (∀ i ls, (setupTrace r0).getLocalStateAt PQXDHState i = some ls →
      ls = ⟨"bob", { kind := .pqPrekey, sk := randTerm 16 64 }⟩ ∨
      ShiftMemoTermOk (baseLen r0.withOpk) (extraDelta r0.withOpk) ls.state.sk) := by
  have htr := setupTrace_eq_explicit r0 (by rw [hA, hB]; decide); rw [hA, hB] at htr
  refine ⟨by rw [htr]; cases r0.withOpk <;>
      simp only [Bool.false_eq_true, ↓reduceIte, baseLen, setupTr4_length, setupTr5_length], ?_⟩
  rw [htr]
  let P : DY.PersistentLocalState.LocalState PQXDHState → Prop := fun ls =>
    ls = ⟨"bob", { kind := .pqPrekey, sk := randTerm 16 64 }⟩ ∨
    ShiftMemoTermOk (baseLen r0.withOpk) (extraDelta r0.withOpk) ls.state.sk
  have hnil : ∀ i ls, DY.ExecTrace.getLocalStateAt PQXDHState (DY.Trace.nil : ExecTrace) i = some ls → P ls :=
    fun i ls h => by
      unfold DY.ExecTrace.getLocalStateAt at h
      rw [at?_ge_len_m _ (by rw [DY.Trace.length_eq_1]; omega)] at h; cases h
  have h1 : ∀ i ls, (setupTr1 "alice").getLocalStateAt PQXDHState i = some ls → P ls :=
    append_pqSt_st _ _ (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl hnil))))
      (Or.inr (shiftMemoTermOk_randTerm_of_ok (by decide)))
  have h2 : ∀ i ls, (setupTr2 "alice" "bob").getLocalStateAt PQXDHState i = some ls → P ls :=
    append_pqSt_st _ _ (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl h1))))
      (Or.inr (shiftMemoTermOk_randTerm_of_ok (by decide)))
  have h3 : ∀ i ls, (setupTr3 "alice" "bob").getLocalStateAt PQXDHState i = some ls → P ls :=
    append_pqSt_pres _ rfl (append_pqSt_pres _ rfl (append_pqSt_st _ _
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl h2)))
      (Or.inr (shiftMemoTermOk_randTerm_of_ok (by decide)))))
  have h4 : ∀ i ls, (setupTr4 "alice" "bob").getLocalStateAt PQXDHState i = some ls → P ls :=
    append_pqSt_pres _ rfl (append_pqSt_pres _ rfl (append_pqSt_st _ _
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl h3))) (Or.inl rfl)))
  cases hw : r0.withOpk
  · dsimp only [P] at h4; simp only [hw, Bool.false_eq_true, ↓reduceIte] at h4 ⊢; exact h4
  · dsimp only [P] at h4; simp only [hw, ↓reduceIte] at h4 ⊢
    exact append_pqSt_pres _ rfl (append_pqSt_st _ _
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl h4))
      (Or.inr (shiftMemoTermOk_randTerm_of_ok (by decide))))

private theorem appendGen6_pqSt_lt {E₁ E₂ E₃ E₅ E₆ : Type}
    [DY.ExecTraceTypes.Has E₁] [DY.ExecTraceTypes.Has E₂] [DY.ExecTraceTypes.Has E₃]
    [DY.ExecTraceTypes.Has E₅] [DY.ExecTraceTypes.Has E₆]
    (tr : ExecTrace) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) (p : Participant) (st : PQXDHState)
    (e₅ : E₅) (e₆ : E₆) {j : Nat} (hj : j < tr.length) :
    DY.ExecTrace.getLocalStateAt PQXDHState
      ((((((tr.append e₁).append e₂).append e₃).append (StE p st)).append e₅).append e₆) j =
    tr.getLocalStateAt PQXDHState j := by
  unfold DY.ExecTrace.getLocalStateAt
  iterate 5 rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
  rw [at?_append_of_lt _ _ hj]

private theorem appendGen6_pqSt_ge {E₁ E₂ E₃ E₅ E₆ : Type}
    [DY.ExecTraceTypes.Has E₁] [DY.ExecTraceTypes.Has E₂] [DY.ExecTraceTypes.Has E₃]
    [DY.ExecTraceTypes.Has E₅] [DY.ExecTraceTypes.Has E₆]
    (tr : ExecTrace) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) (p : Participant) (st : PQXDHState)
    (e₅ : E₅) (e₆ : E₆)
    (h1 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e₁ : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (h2 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e₂ : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (h3 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e₃ : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (h5 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e₅ : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (h6 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e₆ : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    {j : Nat} (hj : tr.length ≤ j) {ls : DY.PersistentLocalState.LocalState PQXDHState}
    (hls : DY.ExecTrace.getLocalStateAt PQXDHState
      ((((((tr.append e₁).append e₂).append e₃).append (StE p st)).append e₅).append e₆) j = some ls) :
    ls = ⟨p, st⟩ := by
  unfold DY.ExecTrace.getLocalStateAt at hls
  rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · rw [h6] at hq; cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · rw [h5] at hq; cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩
  · rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · rw [h3] at hq; cases hq
    rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · rw [h2] at hq; cases hq
    rcases at?_append_cases hx with ⟨hlt, _⟩ | ⟨_, hq⟩
    · omega
    · rw [h1] at hq; cases hq
  · rw [StE, proj_inj] at hq; injection hq with hq; subst hq; rfl

private theorem setupTraceN_pqSt_mid_props (ks : KeygenSetup) (withOpk : Bool)
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = if withOpk then 1 else 0) :
    (setupTraceN ks).length = baseLen withOpk + extraDelta withOpk ∧
    (∀ j ls, baseLen withOpk ≤ j → j < baseLen withOpk + extraDelta withOpk →
      (setupTraceN ks).getLocalStateAt PQXDHState j = some ls →
      (ls.participant = "alice" ∨ ls.participant = "bob") ∧
      ∃ ts sz, sz ≠ 0 ∧ baseLen withOpk ≤ ts ∧ ts < baseLen withOpk + extraDelta withOpk ∧
        ls.state.sk = randTerm ts sz ∧
        (ts, sz, ks.fresh ts sz) ∈ shiftExtraLeavesKg ks withOpk) := by
  have hNe : ks.alice ≠ ks.bob := by rw [hA, hB]; decide
  have hlenS : ∀ tr p ik, (appendGenSpk tr p ik).length = tr.length + 6 := fun _ _ _ => by
    simp [appendGenSpk, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlenP : ∀ tr p ik, (appendGenPq tr p ik).length = tr.length + 6 := fun _ _ _ => by
    simp [appendGenPq, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  refine ⟨setupTraceN_length_eq ks hNe hnA hnB, fun j ls hj1 hj2 hls => ?_⟩
  rw [setupTraceN_eq_explicit ks hNe hnA hnB, hA, hB] at hls
  cases withOpk with
  | false =>
    simp only [setupTraceNExplicit, baseLen, extraDelta, Bool.false_eq_true, ↓reduceIte] at hj1 hj2 hls ⊢
    let t1 := appendGenSpk (setupTr4 "alice" "bob") "alice" (randTerm 0 32)
    have ht1 : t1.length = 28 := by rw [hlenS, setupTr4_length]
    by_cases h28 : 28 ≤ j
    · have hls_eq := appendGen6_pqSt_ge t1 _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (by omega) hls
      rw [ht1] at hls_eq; subst hls_eq
      exact ⟨Or.inl rfl, 28, 64, by decide, by decide, by decide, rfl, by simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]⟩
    · change ExecTrace.getLocalStateAt PQXDHState (appendGenPq t1 "alice" (randTerm 0 32)) j = some ls at hls
      unfold appendGenPq at hls
      rw [appendGen6_pqSt_lt t1 _ _ _ _ _ _ _ (by omega)] at hls
      have hls_eq := appendGen6_pqSt_ge (setupTr4 "alice" "bob") _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
        (by rw [setupTr4_length]; omega) hls
      rw [setupTr4_length] at hls_eq; subst hls_eq
      exact ⟨Or.inl rfl, 22, 32, by decide, by decide, by decide, rfl, by simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]⟩
  | true =>
    simp only [setupTraceNExplicit, baseLen, extraDelta, ↓reduceIte] at hj1 hj2 hls ⊢
    let t1 := appendGenPq (setupTr5 "alice" "bob") "bob" (randTerm 5 32)
    let t2 := appendGenSpk t1 "alice" (randTerm 0 32)
    have ht1 : t1.length = 32 := by rw [hlenP, setupTr5_length]
    have ht2 : t2.length = 38 := by rw [hlenS, ht1]
    by_cases h38 : 38 ≤ j
    · have hls_eq := appendGen6_pqSt_ge t2 _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (by omega) hls
      rw [ht2] at hls_eq; subst hls_eq
      exact ⟨Or.inl rfl, 38, 64, by decide, by decide, by decide, rfl, by simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]⟩
    · change ExecTrace.getLocalStateAt PQXDHState (appendGenPq t2 "alice" (randTerm 0 32)) j = some ls at hls
      unfold appendGenPq at hls
      rw [appendGen6_pqSt_lt t2 _ _ _ _ _ _ _ (by omega)] at hls
      by_cases h32 : 32 ≤ j
      · have hls_eq := appendGen6_pqSt_ge t1 _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (by omega) hls
        rw [ht1] at hls_eq; subst hls_eq
        exact ⟨Or.inl rfl, 32, 32, by decide, by decide, by decide, rfl, by simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]⟩
      · unfold t2 appendGenSpk at hls
        rw [appendGen6_pqSt_lt t1 _ _ _ _ _ _ _ (by omega)] at hls
        have hls_eq := appendGen6_pqSt_ge (setupTr5 "alice" "bob") _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
          (by rw [setupTr5_length]; omega) hls
        rw [setupTr5_length] at hls_eq; subst hls_eq
        exact ⟨Or.inr rfl, 26, 64, by decide, by decide, by decide, rfl, by simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]⟩

/-- Decomposes every element of `storedSecretsKg trN` into either a shifted legacy `storedSecrets tr0`
entry with `ShiftMemoTermOk`, or one of the 3 or 4 changed/extra leaves in `shiftExtraLeavesKg`. -/
theorem storedSecretsKg_decomp {ks : KeygenSetup} {w : PQXDHSpqrSetup} {interp' : ExternInterpretation}
    {g0 : Ghost} {tr0 trN : ExecTrace}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = if w.withOpk then 1 else 0)
    (hpref0 : setupTrace (compRecordsReal interp' w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    {t : DY.Bytes} (ht : t ∈ storedSecretsKg trN) :
    (∃ t0 ∈ storedSecrets tr0,
      t = shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0 ∧
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t0) ∨
    (∃ ls : DY.PersistentLocalState.LocalState PQXDHState,
      t = DY.Comparse.serialize ls ∧
      (ls.participant = "alice" ∨ ls.participant = "bob") ∧
      ∃ ts sz, sz ≠ 0 ∧ ls.state.sk = randTerm ts sz ∧
        (ts, sz, (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0).σ ts sz) ∈
          shiftExtraLeavesKg ks w.withOpk) := by
  let r0 := compRecordsReal interp' w
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk; let gN := shiftGhost ks L₀ Δ g0
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  obtain ⟨hlen0, hsetup0⟩ := setupTrace_pqSt_props r0 rfl rfl
  obtain ⟨hlenN, hmidN⟩ := setupTraceN_pqSt_mid_props ks w.withOpk hA hB hnA hnB
  obtain ⟨j, hj_mem, hj_eq⟩ := List.mem_filterMap.mp (show t ∈ storedSecretsKg trN from ht)
  cases hgetN : trN.getLocalStateAt PQXDHState j with
  | none => rw [hgetN] at hj_eq; cases hj_eq
  | some lsN =>
    rw [hgetN, Option.map_some, Option.some.injEq] at hj_eq; subst hj_eq
    by_cases hlt1 : j < L₀
    · have hgetN' := hr.pqSt_eq j; rw [shiftIdx_of_lt hlt1, hgetN] at hgetN'
      cases hget0 : tr0.getLocalStateAt PQXDHState j with
      | none => rw [hget0] at hgetN'; cases hgetN'
      | some ls0 =>
        rw [hget0, Option.map_some, Option.some.injEq] at hgetN'
        have hgetS0 : (setupTrace r0).getLocalStateAt PQXDHState j = some ls0 := by
          rw [← getLocalStateAt_of_le hpref0 (by rw [hlen0]; exact hlt1)]; exact hget0
        rcases hsetup0 j ls0 hgetS0 with rfl | hok_sk
        · refine Or.inr ⟨lsN, rfl, by rw [hgetN']; exact Or.inr rfl, 16, 64, by decide, ?_, ?_⟩
          · rw [hgetN']; dsimp only [shiftLocalPQXDH]; unfold shiftTerm
            rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
          · have h16 : gN.σ 16 64 = keygenLrKyberSeed ks.coinsB := by
              simp [gN, shiftGhost, show (16 : Nat) < L₀ by omega, KeygenSetup.fresh]
            rw [h16]; cases w.withOpk <;> simp [shiftExtraLeavesKg]
        · exact Or.inl ⟨DY.Comparse.serialize ls0,
            List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (Nat.lt_of_lt_of_le hlt1 hr.len0_ge), by rw [hget0]; rfl⟩,
            by rw [hgetN', shiftTerm_serialize_pqxdh], shiftMemoTermOk_serialize_pqxdh ls0 hok_sk⟩
    · by_cases hlt2 : j < L₀ + Δ
      · have hgetSN : (setupTraceN ks).getLocalStateAt PQXDHState j = some lsN := by
          rw [← getLocalStateAt_of_le hprefN (by rw [hlenN]; exact hlt2)]; exact hgetN
        obtain ⟨hpart, ts, sz, hsz, hts1, hts2, hsk, hmem_ex⟩ := hmidN j lsN (by omega) hlt2 hgetSN
        refine Or.inr ⟨lsN, rfl, hpart, ts, sz, hsz, hsk, ?_⟩
        have hgN : gN.σ ts sz = ks.fresh ts sz := by
          simp only [gN, shiftGhost, show ¬ ts < L₀ by omega, show ts < L₀ + Δ from hts2, ↓reduceIte]
        rwa [hgN]
      · have hsh : shiftIdx L₀ Δ (j - Δ) = j := by
          unfold shiftIdx; simp only [show ¬ (j - Δ < L₀) by omega, ↓reduceIte]; omega
        have hgetN' := hr.pqSt_eq (j - Δ)
        rw [hsh, hgetN, hNoPost (j - Δ) (by omega)] at hgetN'; cases hgetN'

/-! ## 6. Universal `MemoCollisionOnKeygen` Refutation (Black-Box + `Bytes` + `CandEntry`) -/

/-- Abstract extra-setup leaf disjointness premise against legacy memo entries and anchor suffixes. -/
@[expose] def ExtraLeavesDisjoint
    (interp' : ExternInterpretation) (r0 : ProtocolSetup) (S0 : OpaqueSymbolSemantics) (g0 : Ghost)
    (tr0 : ExecTrace) (vis0 : List VisEntry) (newTerms0 : List DY.Bytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Prop :=
  let memo0 := fun t => (gamma' interp' S0 g0 t).memo
  let allMemo0 := ((prefixTerms r0 tr0 vis0).flatMap memo0) ++ (newTerms0.flatMap memo0)
  (∀ e ∈ extraLeaves, ∀ y ∈ allMemo0, e.2.2 ≠ y.2.2) ∧
  (∀ e ∈ extraLeaves, ∀ ls ∈ storedStates r0 tr0,
    ¬ List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
      gamma interp' S0 g0 (stateAnchorPair ls).2) e.2.2) ∧
  (∀ e₁ ∈ extraLeaves, ∀ e₂ ∈ extraLeaves,
    List.IsSuffix e₂.2.2 e₁.2.2 → e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2) ∧
  (∀ e ∈ extraLeaves, e.2.2.length ≠ 1 ∧ ∀ lb ∈ shiftPqxdhSerNameBytes, e.2.2 ≠ lb) ∧
  (∀ y ∈ newTerms0.flatMap memo0, assumedInjective y.1 = true →
    (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 y.2.2) ∧
    (∀ ls ∈ storedStates r0 tr0,
      ¬ List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
        gamma interp' S0 g0 (stateAnchorPair ls).2) y.2.2) ∧
    y.2.2.length ≠ 1 ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes, y.2.2 ≠ lb))

/-- Abstract disjointness premise for flipped `dhPk s` (`s ∈ dhKeys`) entries. -/
@[expose] def DhKeysDisjointCore (interp' : ExternInterpretation) (r0 : ProtocolSetup)
    (S0 : OpaqueSymbolSemantics) (g0 : Ghost) (tr0 : ExecTrace)
    (vis0 : List VisEntry) (newTerms0 : List DY.Bytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) (dhKeys : List DY.Bytes) : Prop :=
  (∀ s ∈ dhKeys, ∀ y ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
    (fun t => (gamma' interp' S0 g0 t).memo),
    gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) = y.2.2 →
    (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape = y.2.1) ∧
  (∀ s₁ ∈ dhKeys, ∀ s₂ ∈ dhKeys,
    gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₁) =
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₂) →
    (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₁)).shape =
      (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₂)).shape) ∧
  (∀ s ∈ dhKeys,
    (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 (gamma interp' S0 g0 (DY.DiffieHellman.dhPk s))) ∧
    (∀ ls ∈ storedStates r0 tr0,
      ¬ List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
        gamma interp' S0 g0 (stateAnchorPair ls).2)
        (gamma interp' S0 g0 (DY.DiffieHellman.dhPk s))) ∧
    (gamma interp' S0 g0 (DY.DiffieHellman.dhPk s)).length ≠ 1 ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes,
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) ≠ lb))

private theorem filter_vis_flatMap_shift (L₀ Δ : Nat)
    (k : DY.Libsignal.Composed.Refinement.VisEventKind) (vis0 : List VisEntry) :
    ((vis0.map (shiftVisEntry L₀ Δ)).filter (·.kind == k)).flatMap (·.terms) =
      ((vis0.filter (·.kind == k)).flatMap (·.terms)).map (shiftTerm L₀ Δ) := by
  induction vis0 with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.filter_cons, shiftVisEntry]
    by_cases hv : (v.kind == k) = true <;> simp [hv, ih]

/-- Parameterized core of `not_memoCollisionOnKeygen_of_shift` shared by both the `NoDhFlip`
path (`dhKeys := []`) and the `NoOrd` (`DhFlipKeysOk`) path. -/
theorem not_memoCollisionOnKeygen_of_shift_core
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 newPts0 dhKeys : List DY.Bytes} {P : DY.Bytes → Prop}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hP_dh : ∀ t0, P t0 → DhNormalized t0 ∧ StrictShiftSafe t0)
    (hP_memo : ∀ (_ : 18 ≤ baseLen w.withOpk)
        (_ : g0.σ 11 64 = fillFresh 11 64)
        (_ : g0.σ 16 64 = fillFresh 16 64)
        (_ : g0.σ 17 64 = fillFresh 17 64),
      ∀ t0, P t0 →
        ∀ z ∈ (gamma' interp (realOpaqueSem interp)
            (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
            (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0)).memo,
          (∃ y ∈ (gamma' interp (bridgeSem interp ks) g0 t0).memo,
            z = (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) y.1,
                 shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) y.2.1, y.2.2)) ∨
          z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨
          (∃ s ∈ dhKeys,
            z = (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) (DY.DiffieHellman.dhPk s),
                 shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)
                   (gamma' interp (bridgeSem interp ks) g0 (DY.DiffieHellman.dhPk s)).shape,
                 (gamma' interp (bridgeSem interp ks) g0 (DY.DiffieHellman.dhPk s)).bytes)))
    (hOkNew : ∀ t ∈ newTerms0, P t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), P t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, P r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0, P t)
    (hNoMemo0 : ¬ MemoCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0 newTerms0 newPts0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjointCore
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (fun u => u.AttackerKnows trN) trN
      (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newTerms0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newPts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) := by
  let interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
  let r0 := compRecordsReal interp' w
  let S0 := bridgeSem interp ks; let SN := realOpaqueSem interp
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  let gN := shiftGhost ks L₀ Δ g0; let extraLeaves := shiftExtraLeavesKg ks w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  have hA : ks.alice = "alice" := hcompat.1; have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hNeR : r0.alice ≠ r0.bob := by simp [r0, compRecordsReal]
  have hr0_rnd := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0 hNeR
  have hσ_eq : ∀ ts, (ts, 64) ∈ [(11, 64), (16, 64), (17, 64)] → g0.σ ts 64 = fillFresh ts 64 :=
    fun ts hts => by
      have h := hgs0.1 (ts, 64) (by
        rw [hr0_rnd]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
        rcases hts with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [r0, compRecordsReal])
      simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using h
  have h11 := hσ_eq 11 (by simp); have h16 := hσ_eq 16 (by simp); have h17 := hσ_eq 17 (by simp)
  have h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraLeaves := by
    dsimp only [extraLeaves, shiftExtraLeavesKg]; cases w.withOpk <;> simp
  have hpatch : ∀ u, gamma' interp S0 g0 u = gamma' interp' S0 g0 u := fun u =>
    (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 u).symm
  have hshift_memo : ∀ t0, P t0 →
      ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ t0)).memo,
        (∃ y ∈ (gamma' interp' S0 g0 t0).memo,
          z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2)) ∨
        (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ z = (randTerm ts sz, randTerm ts sz, bs)) ∨
        (∃ s ∈ dhKeys,
          z = (shiftTerm L₀ Δ (DY.DiffieHellman.dhPk s),
               shiftTerm L₀ Δ (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape,
               gamma interp' S0 g0 (DY.DiffieHellman.dhPk s))) := fun t0 hok z hz =>
    (hP_memo hL0 h11 h16 h17 t0 hok z hz).elim
      (fun ⟨y, hy, hzy⟩ => Or.inl ⟨y, hpatch t0 ▸ hy, hzy⟩) fun h => h.elim
      (fun hz16 => Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, hz16⟩))
      (fun ⟨s, hs, hzs⟩ => Or.inr (Or.inr ⟨s, hs, by
        unfold gamma; rw [← hpatch (DY.DiffieHellman.dhPk s)]; exact hzs⟩))
  have hshift_memo_noFlip : ∀ t0, ShiftMemoTermOk L₀ Δ t0 →
      ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ t0)).memo,
        (∃ y ∈ (gamma' interp' S0 g0 t0).memo,
          z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2)) ∨
        (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ z = (randTerm ts sz, randTerm ts sz, bs)) :=
    fun t0 hok z hz =>
      (gamma'_memo_shiftTerm_noFlip hc.1 hL0 h11 h16 h17 hok.1 hok.2.1 hok.2.2.1
          (strictShiftSafe_to_shiftSafe hok.2.2.2.1 interp ks g0) hok.2.2.2.2 z hz).imp
        (fun ⟨y, hy, hzy, _, _⟩ => ⟨y, hpatch t0 ▸ hy, hzy⟩)
        (fun hz16 => ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, hz16⟩)
  have hshift_gamma : ∀ t0, P t0 → gamma interp SN gN (shiftTerm L₀ Δ t0) = gamma interp' S0 g0 t0 :=
    fun t0 hok => by
      unfold gamma; rw [← hpatch t0]
      exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 (hP_dh t0 hok).1
        (strictShiftSafe_to_shiftSafe (hP_dh t0 hok).2 interp ks g0)
  have hsendsN := filter_vis_flatMap_shift L₀ Δ .send vis0
  have hptsN : plaintextTermsKg (vis0.map (shiftVisEntry L₀ Δ)) =
      (plaintextTerms vis0).map (shiftTerm L₀ Δ) := filter_vis_flatMap_shift L₀ Δ .pt vis0
  have hstsN : storedStatesN ks trN = (storedStates r0 tr0).map (shiftLocalTR L₀ Δ) :=
    shiftTraceRel_storedStates ks r0 hA hB hNeR hnA hnB hr
  obtain ⟨hExNeAll, hExAnc, hExPair, hExLit, hNewInjEx⟩ := hExDisj
  obtain ⟨hDhVsAll, hDhPair, hDhEx⟩ := hDhDisj
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hptsN, ← List.map_append] at hpt₁ hpt₂
  have hx₁_cls :
      (∃ y₁ ∈ newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo),
        x₁ = (shiftTerm L₀ Δ y₁.1, shiftTerm L₀ Δ y₁.2.1, y₁.2.2)) ∨
      (∃ ts₁ sz₁ bs₁, (ts₁, sz₁, bs₁) ∈ extraLeaves ∧ x₁ = (randTerm ts₁ sz₁, randTerm ts₁ sz₁, bs₁)) ∨
      (∃ s₁ ∈ dhKeys,
        x₁ = (shiftTerm L₀ Δ (DY.DiffieHellman.dhPk s₁),
              shiftTerm L₀ Δ (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₁)).shape,
              gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₁))) := by
    obtain ⟨t₁N, ht₁N, hmx₁⟩ := List.mem_flatMap.mp hx₁
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp ht₁N
    exact (hshift_memo t₁ (hOkNew t₁ ht₁) x₁ hmx₁).imp_left
      fun ⟨y₁, hy₁, heq₁⟩ => ⟨y₁, List.mem_flatMap.mpr ⟨t₁, ht₁, hy₁⟩, heq₁⟩
  let Bad₂ (b : HwBytes) : Prop :=
    (∃ e ∈ extraLeaves, List.IsSuffix e.2.2 b ∧ e.2.2.length < b.length) ∨
    (∃ ls ∈ storedStates r0 tr0,
      List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
        gamma interp' S0 g0 (stateAnchorPair ls).2) b) ∨
    (b.length = 1 ∨ b ∈ shiftPqxdhSerNameBytes)
  have hx₂_cls :
      (∃ y₂ ∈ ((prefixTerms r0 tr0 vis0).flatMap (fun t => (gamma' interp' S0 g0 t).memo)) ++
              (newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo)),
        x₂ = (shiftTerm L₀ Δ y₂.1, shiftTerm L₀ Δ y₂.2.1, y₂.2.2)) ∨
      (∃ ts₂ sz₂ bs₂, (ts₂, sz₂, bs₂) ∈ extraLeaves ∧ x₂ = (randTerm ts₂ sz₂, randTerm ts₂ sz₂, bs₂)) ∨
      (∃ s₂ ∈ dhKeys,
        x₂ = (shiftTerm L₀ Δ (DY.DiffieHellman.dhPk s₂),
              shiftTerm L₀ Δ (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₂)).shape,
              gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₂))) ∨
      (assumedInjective x₂.1 = false ∧ Bad₂ x₂.2.2) := by
    rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
      dsimp only [prefixTermsKeygen, principalTermsKeygen] at ht₂N
      rw [hsendsN, hstsN, hptsN] at ht₂N; simp only [List.mem_append, List.mem_map] at ht₂N
      rcases ht₂N with ((⟨t₂, hsend, rfl⟩ | ⟨lsN, ⟨ls, hls, rfl⟩, rfl⟩) | hsec) | ⟨t₂, hpt, rfl⟩
      · exact (hshift_memo t₂ (hOkSends t₂ hsend) x₂ hmx₂).imp
          (fun ⟨y₂, hy₂, heq₂⟩ => ⟨y₂, List.mem_append_left _
            (List.mem_flatMap.mpr ⟨t₂, by simp [prefixTerms, principalTerms, hsend], hy₂⟩), heq₂⟩)
          (fun h => h.imp_right Or.inl)
      · rcases serialize_localTR_memo interp SN gN (shiftLocalTR L₀ Δ ls) hmx₂ with
            ⟨rN, hrN, hmrN⟩ | ⟨hinj₂, hsuf₂⟩
        · rw [trStateProxyRoots_shiftLocalTR] at hrN
          obtain ⟨r0p, hr0p, rfl⟩ := List.mem_map.mp hrN
          rcases hshift_memo r0p (hOkSts ls hls r0p hr0p) x₂ hmrN with
              ⟨y₂, hy₂, heq₂⟩ | hex₂ | hdh₂
          · rcases trStateProxyRoots_memo_sub_serialize interp' S0 g0 ls hr0p hy₂ with
                hsub | ⟨hai, hlen1⟩
            · refine Or.inl ⟨y₂, List.mem_append_left _
                (List.mem_flatMap.mpr ⟨DY.Comparse.serialize ls, ?_, hsub⟩), heq₂⟩
              simp only [prefixTerms, principalTerms, List.mem_append, List.mem_map]
              exact Or.inl (Or.inl (Or.inr ⟨ls, hls, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr
                ⟨by rw [heq₂]; exact (assumedInjectiveKg_shiftTerm L₀ Δ y₂.1).trans hai,
                 Or.inr (Or.inr (Or.inl (heq₂ ▸ hlen1)))⟩))
          · exact Or.inr (Or.inl hex₂)
          · exact Or.inr (Or.inr (Or.inl hdh₂))
        · rw [stateAnchorPair_shiftLocalTR] at hsuf₂
          rw [hshift_gamma _ (hOkSts ls hls _ (by unfold trStateProxyRoots; simp)),
              hshift_gamma _ (hOkSts ls hls _ (by unfold trStateProxyRoots; simp))] at hsuf₂
          exact Or.inr (Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inl ⟨ls, hls, hsuf₂⟩)⟩))
      · rcases storedSecretsKg_decomp hA hB hnA hnB hpref0 hprefN hr hNoPost hsec with
            ⟨t0, ht0_sec, rfl, hok_t0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk_eq, hmem_ex⟩
        · exact (hshift_memo_noFlip t0 hok_t0 x₂ hmx₂).imp
            (fun ⟨y₂, hy₂, heq₂⟩ => ⟨y₂, List.mem_append_left _
              (List.mem_flatMap.mpr ⟨t0, by simp [prefixTerms, principalTerms, ht0_sec], hy₂⟩), heq₂⟩)
            Or.inl
        · rcases serialize_pqxdh_memo_all interp SN gN ls hpart hmx₂ with
              hmxsk | ⟨hinj₂, hsuf, hlt⟩ | ⟨hinj₂, hlit⟩
          · rw [hsk_eq, gamma'_randTerm] at hmxsk
            simp only [hsz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hmxsk
            exact Or.inr (Or.inl ⟨ts, sz, gN.σ ts sz, hmem_ex, hmxsk⟩)
          · have hγsk : gamma interp SN gN ls.state.sk = gN.σ ts sz := by
              rw [hsk_eq]; unfold gamma; rw [gamma'_randTerm]; simp [hsz, node]
            rw [hγsk] at hsuf hlt
            exact Or.inr (Or.inr (Or.inr ⟨hinj₂, Or.inl ⟨(ts, sz, gN.σ ts sz), hmem_ex, hsuf, hlt⟩⟩))
          · rw [pqxdhSerNameBytes_eq_shift] at hlit
            exact Or.inr (Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inr hlit)⟩))
      · exact (hshift_memo t₂ (hOkPts t₂ hpt) x₂ hmx₂).imp
          (fun ⟨y₂, hy₂, heq₂⟩ => ⟨y₂, List.mem_append_left _
            (List.mem_flatMap.mpr ⟨t₂, by simp [prefixTerms, hpt], hy₂⟩), heq₂⟩)
          (fun h => h.imp_right Or.inl)
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht₂N
      exact (hshift_memo t₂ (hOkNew t₂ ht₂) x₂ hmx₂).imp
        (fun ⟨y₂, hy₂, heq₂⟩ => ⟨y₂, List.mem_append_right _ (List.mem_flatMap.mpr ⟨t₂, ht₂, hy₂⟩), heq₂⟩)
        (fun h => h.imp_right Or.inl)
  have hbad_absurd : ∀ {b : HwBytes},
      ((∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 b) ∧
       (∀ ls ∈ storedStates r0 tr0,
         ¬ List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
           gamma interp' S0 g0 (stateAnchorPair ls).2) b) ∧
       b.length ≠ 1 ∧ (∀ lb ∈ shiftPqxdhSerNameBytes, b ≠ lb)) →
      b = x₂.2.2 → Bad₂ x₂.2.2 → False := fun ⟨hno_suf, hno_anc, hne1, hne_name⟩ hb hbad => by
    rcases hbad with ⟨e, he, hsuf, _⟩ | ⟨ls, hls, hsuf⟩ | hlen1 | hname
    · exact hno_suf e he (hb ▸ hsuf)
    · exact hno_anc ls hls (hb ▸ hsuf)
    · exact hne1 (hb ▸ hlen1)
    · exact hne_name x₂.2.2 hname hb
  rcases hx₁_cls with ⟨y₁, hy₁, rfl⟩ | ⟨ts₁, sz₁, bs₁, he₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩ | ⟨hinj₂, hbad₂⟩
    · refine hNoMemo0 ⟨y₁, hy₁, y₂, hy₂, fun h => hne_sh (congrArg (shiftTerm L₀ Δ) h), ?_, ?_, ?_, hbytes⟩
      · exact hinj.imp (fun h => by rwa [assumedInjectiveKg_shiftTerm] at h)
          (fun h => by rwa [assumedInjectiveKg_shiftTerm] at h)
      · intro hp1; obtain ⟨hnot2, hinj2, hnk2⟩ := hpt₁ (List.mem_map_of_mem hp1)
        exact ⟨fun hp2 => hnot2 (List.mem_map_of_mem hp2),
          by rwa [assumedInjectiveKg_shiftTerm] at hinj2,
          fun hk2 => hnk2 (shiftTerm_attackerKnows hr hk2)⟩
      · intro hp2; obtain ⟨hnot1, hinj1, hnk1⟩ := hpt₂ (List.mem_map_of_mem hp2)
        exact ⟨fun hp1 => hnot1 (List.mem_map_of_mem hp1),
          by rwa [assumedInjectiveKg_shiftTerm] at hinj1,
          fun hk1 => hnk1 (shiftTerm_attackerKnows hr hk1)⟩
    · exact hExNeAll (ts₂, sz₂, bs₂) he₂ y₁ (List.mem_append_right _ hy₁) hbytes.symm
    · exact hne_sh (congrArg (shiftTerm L₀ Δ)
        (hDhVsAll s₂ hs₂ y₁ (by rw [List.flatMap_append]; exact List.mem_append_right _ hy₁) hbytes.symm).symm)
    · have hinj₁ : assumedInjective y₁.1 = true :=
        hinj.elim (fun h1 => by rwa [assumedInjectiveKg_shiftTerm] at h1)
          (fun h2 => by change assumedInjective x₂.1 = true at h2; rw [hinj₂] at h2; cases h2)
      exact hbad_absurd (hNewInjEx y₁ hy₁ hinj₁) hbytes hbad₂
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩ | ⟨_, hbad₂⟩
    · exact hExNeAll (ts₁, sz₁, bs₁) he₁ y₂ hy₂ hbytes
    · obtain ⟨rfl, rfl, _⟩ := hExPair (ts₁, sz₁, bs₁) he₁ (ts₂, sz₂, bs₂) he₂ (by rw [hbytes])
      exact hne_sh rfl
    · exact (hDhEx s₂ hs₂).1 (ts₁, sz₁, bs₁) he₁ (by rw [hbytes])
    · rcases hbad₂ with ⟨e, he, hsuf, hlt⟩ | ⟨ls, hls, hsuf⟩ | hlen1 | hname
      · rw [← hbytes] at hsuf hlt
        obtain ⟨_, _, heq_bs⟩ := hExPair (ts₁, sz₁, bs₁) he₁ e he hsuf; rw [heq_bs] at hlt; omega
      · exact hExAnc (ts₁, sz₁, bs₁) he₁ ls hls (hbytes ▸ hsuf)
      · exact (hExLit (ts₁, sz₁, bs₁) he₁).1 (hbytes ▸ hlen1)
      · exact (hExLit (ts₁, sz₁, bs₁) he₁).2 x₂.2.2 hname hbytes
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩ | ⟨_, hbad₂⟩
    · exact hne_sh (congrArg (shiftTerm L₀ Δ)
        (hDhVsAll s₁ hs₁ y₂ (by rw [List.flatMap_append]; exact hy₂) hbytes))
    · exact (hDhEx s₁ hs₁).1 (ts₂, sz₂, bs₂) he₂ (by rw [← hbytes])
    · exact hne_sh (congrArg (shiftTerm L₀ Δ) (hDhPair s₁ hs₁ s₂ hs₂ hbytes))
    · exact hbad_absurd (hDhEx s₁ hs₁) hbytes hbad₂

/-- **Universal Black-Box `MemoCollisionOnKeygen` Refutation under `+Δ` Shift.** -/
theorem not_memoCollisionOnKeygen_of_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 newPts0 : List DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hOkNew : ∀ t ∈ newTerms0, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0,
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hNoMemo0 : ¬ MemoCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0 newTerms0 newPts0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk)) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (fun u => u.AttackerKnows trN) trN (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newTerms0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newPts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) :=
  not_memoCollisionOnKeygen_of_shift_core (dhKeys := [])
    (P := ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk))
    hc hcompat hgs0 hpref0 hprefN hr hNoPost (fun _ h => ⟨h.1, h.2.2.2.1⟩)
    (fun hL0 h11 h16 h17 _ hok z hz =>
      (gamma'_memo_shiftTerm_noFlip hc.1 hL0 h11 h16 h17 hok.1 hok.2.1 hok.2.2.1
        (strictShiftSafe_to_shiftSafe hok.2.2.2.1 interp ks g0) hok.2.2.2.2 z hz).imp
        (fun ⟨y, hy, hzy, _, _⟩ => ⟨y, hy, hzy⟩) Or.inl)
    hOkNew hOkSends hOkSts hOkPts hNoMemo0 hExDisj
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- **Turnkey `RealDag` / `SafeMemo` `ExtraLeavesDisjoint` Builder.** -/
theorem extraLeavesDisjoint_of_bytesBool
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 : List DY.Bytes}
    {allBytes injBytes anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (hNewCov : ∀ y ∈ newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo),
      y.2.2 ∈ allBytes ∧ (assumedInjective y.1 = true → y.2.2 ∈ injBytes))
    (hSendCov : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ∀ y ∈ (gamma' interp' S0 g0 t).memo, y.2.2 ∈ allBytes)
    (hStsCov : ∀ ls ∈ storedStates r0 tr0,
      (∀ p ∈ trStateProxyRoots ls, ∀ y ∈ (gamma' interp' S0 g0 p).memo, y.2.2 ∈ allBytes) ∧
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hSecCov : ∀ t ∈ storedSecrets tr0, ∀ y ∈ (gamma' interp' S0 g0 t).memo,
      y.2.2 ∈ allBytes ∨ ∃ sfx ∈ anchorSfxs, List.IsSuffix sfx y.2.2)
    (hPtsCov : ∀ t ∈ plaintextTerms vis0, ∀ y ∈ (gamma' interp' S0 g0 t).memo, y.2.2 ∈ allBytes)
    (hb : shiftExtraLeavesBytesDisjointBool allBytes injBytes anchorSfxs extraLeaves = true) :
    ExtraLeavesDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves := by
  unfold shiftExtraLeavesBytesDisjointBool at hb; simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨hExAll, hExAnc⟩, hExPair⟩, hExLit⟩, hInjEx⟩ := hb
  have h_ex_ne_b : ∀ e ∈ extraLeaves, ∀ b ∈ allBytes, e.2.2 ≠ b := fun e he b hb' =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) b hb')
  have h_ex_no_anc : ∀ e ∈ extraLeaves, ∀ sfx ∈ anchorSfxs, ¬ List.IsSuffix sfx e.2.2 :=
    fun e he sfx hsfx =>
      not_isSuffix_of_drop_check (List.all_eq_true.mp (List.all_eq_true.mp hExAnc e he) sfx hsfx)
  refine ⟨?_, fun e he ls hls => h_ex_no_anc e he _ (hStsCov ls hls).2, ?_, ?_, ?_⟩
  · intro e he y hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht; simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · exact h_ex_ne_b e he _ (hSendCov t hsend y hmy)
      · rcases serialize_localTR_memo interp' S0 g0 ls hmy with ⟨p, hp, hmp⟩ | ⟨_, hsfx⟩
        · exact h_ex_ne_b e he _ ((hStsCov ls hls).1 p hp y hmp)
        · exact fun heq => h_ex_no_anc e he _ (hStsCov ls hls).2 (heq ▸ hsfx)
      · exact (hSecCov t hsec y hmy).elim (h_ex_ne_b e he _)
          fun ⟨sfx, hsfx, hsub⟩ heq => h_ex_no_anc e he sfx hsfx (heq ▸ hsub)
      · exact h_ex_ne_b e he _ (hPtsCov t hpt y hmy)
    · exact h_ex_ne_b e he _ (hNewCov y hy_new).1
  · intro e₁ he₁ e₂ he₂ hsub
    rcases Bool.or_eq_true_iff.mp
        (List.all_eq_true.mp (List.all_eq_true.mp hExPair e₁ he₁) e₂ he₂) with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
    · exact absurd hsub (not_isSuffix_of_drop_check h)
  · intro e he
    have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hExLit e he)
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · intro y hy hinj
    have h1 := List.all_eq_true.mp hInjEx y.2.2 ((hNewCov y hy).2 hinj)
    simp only [Bool.and_eq_true] at h1
    exact ⟨fun e he => not_isSuffix_of_drop_check (List.all_eq_true.mp h1.1.1.1 e he),
      fun ls hls => not_isSuffix_of_drop_check (List.all_eq_true.mp h1.1.1.2 _ (hStsCov ls hls).2),
      bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
