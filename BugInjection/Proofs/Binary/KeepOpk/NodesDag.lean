/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug04.Witness
public import BugInjection.Proofs.Binary.NodesDagShiftKit
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.MemoCheck
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# M1/M2/M3 `SafeEntryKg` Engine for `KeepOpkCli` (`NodesDag.lean`)

Instantiates `NodesDagShiftKit` on the 200-node real-primitive `KeepOpk` DAG
(`dagSize`, `dagOp`, `dagBytesReal`) and re-uses the certified DAG walk from
`SyntheticKeepOpk.RecvNoCollision.MemoCheck`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesDag

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet (TRState RecvChain)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost VisEntry randTerm gamma gamma' pubBytes node assumedInjective)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen MemoCollisionOnKeygen keygenLrKyberSeed
   plaintextTermsKg prefixTermsKeygen realOpaqueSem)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli (keygenSetup)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_random ms_pack_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (serialize_local_pqxdh_eq_bridge)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse (w0)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace (storedSecretsOpk)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal (SafeMemo2R TermAtR)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData (dagOp dagSize)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDataReal
  (dagBytesReal dag_real_nodes_ok dag_real_no_collision dag_real_no_ai_0100)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (bridgeSem patchInterpForKeygen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (dhSkSubterms dhSkSubterms_rand shiftGhost shiftRecvChain shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (shiftLocalTR)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (shiftExtraLeavesKg trStateProxyRoots_shiftLocalTR)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady dhSkSubterms_concatPrefixes_nil shiftTermReady_bool_ser
   shiftTermReady_slowString_ser trStateProxyRoots_memo_sub_serialize_local)
open BugInjection.Proofs.Binary.NodesDagShiftKit
  (DagSafeEntryKg dagExtraDisjoint_of_bool dagSafeEntryKg_of_shiftTermReady
   dagSafeEntryKg_shiftLocalTR_of_sm2 extraLeavesDagDisjointBool gamma_stateAnchorPair_ends0100
   not_memoCollisionOnKeygen_of_dagSafeEntry serialize_pqxdh_extra_dagSafeEntry)

/-! ## 1. `KeepOpk`-Specific `dhSkSubterms_storedSecretsOpk` -/

theorem dhSkSubterms_storedSecretsOpk :
    ∀ t ∈ storedSecretsOpk, dhSkSubterms t = [] := by
  have hnil : ∀ {p}, ShiftTermReady (fun _ => False) p → dhSkSubterms p = [] := fun {p} hr => by
    cases h : dhSkSubterms p with
    | nil => rfl
    | cons x _ => exact False.elim (hr.2 x (by rw [h]; exact List.mem_cons_self))
  have hser_rand : ∀ (ls : DY.PersistentLocalState.LocalState PQXDHState) (ts sz : Nat),
      ls.state.sk = randTerm ts sz → dhSkSubterms (DY.Comparse.serialize ls) = [] := by
    intro ls ts sz hsk
    rw [serialize_local_pqxdh_eq_bridge]
    refine dhSkSubterms_concatPrefixes_nil _ (fun p hp => ?_) (hsk ▸ dhSkSubterms_rand ⟨ts, sz⟩)
    simp only [List.mem_append] at hp
    rcases hp with hs | hb1 | hb2
    · exact hnil (shiftTermReady_slowString_ser ls.participant p hs)
    · exact hnil (shiftTermReady_bool_ser ls.state.kind.toBits.1 p hb1)
    · exact hnil (shiftTermReady_bool_ser ls.state.kind.toBits.2 p hb2)
  intro t ht
  simp only [storedSecretsOpk, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact hser_rand _ 0 32 rfl
  · exact hser_rand _ 5 32 rfl
  · exact hser_rand _ 10 32 rfl
  · exact hser_rand _ 16 64 rfl
  · exact hser_rand _ 22 32 rfl

/-! ## 2. Kernel-Checked Extra-Leaf Disjointness & `SafeEntryKg` Instantiation -/

private theorem ko_extraLeaves_cert_forced :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsA
      fun cA =>
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsB
      fun cB =>
      extraLeavesDagDisjointBool dagSize dagBytesReal (fun id => (dagOp id).isAI)
        (shiftExtraLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩ true)) = true := by
  rfl_kernel

theorem ko_extraLeaves_ok :
    extraLeavesDagDisjointBool dagSize dagBytesReal (fun id => (dagOp id).isAI)
      (shiftExtraLeavesKg keygenSetup true) = true := by
  have h := ko_extraLeaves_cert_forced
  rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq] at h
  exact h

/-- 4-way shifted memo-entry safety invariant for `KeepOpkCli` (`L₀ = 26, Δ = 18`). -/
abbrev SafeEntryKg :=
  DagSafeEntryKg 26 18 dagSize (dagShape dagOp dagSize) dagBytesReal (fun id => (dagOp id).isAI)

theorem not_memoCollisionOnKeygen_of_safeEntryKg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry} {newTerms : List Bytes}
    (hExOk : extraLeavesDagDisjointBool dagSize dagBytesReal (fun id => (dagOp id).isAI)
      (shiftExtraLeavesKg keygenSetup true) = true)
    (hPref : ∀ t ∈ prefixTermsKeygen keygenSetup tr vis,
      ∀ z ∈ (gamma' interp S g t).memo,
        SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (plaintextTermsKg vis) z)
    (hNew : ∀ t ∈ newTerms,
      ∀ z ∈ (gamma' interp S g t).memo,
        SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (plaintextTermsKg vis) z) :
    ¬ MemoCollisionOnKeygen interp keygenSetup S g known tr vis newTerms [] := by
  refine not_memoCollisionOnKeygen_of_dagSafeEntry
    (dagExtraDisjoint_of_bool hExOk ?_ (fun hid hai => dag_real_no_ai_0100 hid hai)
      dag_real_no_collision) hPref hNew
  intro id hid hai
  have hn := dag_real_nodes_ok id hid
  unfold Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal.dagNodeRealFullOk at hn
  simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn
  exact hn.2.1

theorem safeEntryKg_of_shiftTermReady
    {interp : ExternInterpretation} {g0 : Ghost} {pts0 : List Bytes} {P : Bytes → Prop}
    {t0 : Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (hP_dag : ∀ b, P b → ∃ id < dagSize,
      dagShape dagOp dagSize id = dhPk b ∧
      pubBytes (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
        (gamma (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
          (bridgeSem interp keygenSetup) g0 b) = dagBytesReal id ∧
      (dagOp id).isAI = true)
    (hsm2 : SafeMemo2R (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 t0)
    (hrdy : ShiftTermReady P t0) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 g0)
        (shiftTerm 26 18 t0)).memo,
      SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (pts0.map (shiftTerm 26 18)) z :=
  dagSafeEntryKg_of_shiftTermReady hc (by decide) h11 h16 h17 (by simp [shiftExtraLeavesKg])
    hP_dag hsm2 hrdy

theorem serialize_pqxdh_extra_safeEntryKg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {extraLeaves : List (Nat × Nat × HwBytes)} {ptsN : List Bytes}
    {ls : DY.PersistentLocalState.LocalState PQXDHState} {ts sz : Nat}
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    (hsz : sz ≠ 0) (hsk : ls.state.sk = randTerm ts sz)
    (hmem : (ts, sz, g.σ ts sz) ∈ extraLeaves) :
    ∀ x ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo,
      SafeEntryKg extraLeaves ptsN x :=
  serialize_pqxdh_extra_dagSafeEntry hpart hsz hsk hmem

theorem dhPk_dag_hit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {ts s id : Nat}
    (hid : id < dagSize) (_hs : s < dagSize)
    (hpk_eq : dagOp id = .dhPk s) (_hr_eq : dagOp s = .rand ts 32)
    (ht : TermAtR interp dagSize dagOp dagBytesReal S g pts (dhPk (rnd ts 32)) id) :
    ∃ id' < dagSize,
      dagShape dagOp dagSize id' = dhPk (rnd ts 32) ∧
      pubBytes interp (gamma interp S g (rnd ts 32)) = dagBytesReal id' ∧
      (dagOp id').isAI = true := by
  have hg := ms_pack_dhPk interp S g ⟨rnd ts 32⟩
  change gamma' interp S g (dhPk (rnd ts 32)) = _ at hg
  have hpub : pubBytes interp (gamma interp S g (rnd ts 32)) = dagBytesReal id := by
    have h1 := ht.2.1; rw [hg] at h1; exact h1
  have hrnd : (gamma' interp S g (rnd ts 32)).shape = rnd ts 32 := by
    have hr := ms_pack_random interp S g ⟨ts, 32⟩
    change gamma' interp S g (rnd ts 32) = _ at hr
    rw [hr]
    simp [DY.Libsignal.Composed.Refinement.gRandom,
      DY.Libsignal.Composed.Refinement.concretizeRandom, node, rnd]
  have hsh : dagShape dagOp dagSize id = dhPk (rnd ts 32) := by
    have h2 := ht.2.2.1; rw [hg] at h2
    change dhPk (gamma' interp S g (rnd ts 32)).shape = dagShape dagOp dagSize id at h2
    rw [hrnd] at h2; exact h2.symm
  exact ⟨id, hid, hsh, hpub, by rw [hpk_eq]; rfl⟩

/-- Lift `SafeMemo2R` on `serialize ls` + `ShiftTermReady` on `trStateProxyRoots ls` to
`SafeEntryKg` on `serialize (shiftLocalTR 26 18 ls)`. -/
theorem safeEntryKg_shiftLocalTR_of_sm2
    {interp : ExternInterpretation} {g0 : Ghost} {pts0 : List Bytes} {P : Bytes → Prop}
    {ls : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hc : ExternContractsHoldKeygen interp)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (hP_dag : ∀ b, P b → ∃ id < dagSize,
      dagShape dagOp dagSize id = dhPk b ∧
      pubBytes (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
        (gamma (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
          (bridgeSem interp keygenSetup) g0 b) = dagBytesReal id ∧
      (dagOp id).isAI = true)
    (hser_sm2 : SafeMemo2R (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0
      (DY.Comparse.serialize ls))
    (hpr_rdy : ∀ u ∈ trStateProxyRoots ls, ShiftTermReady P u)
    (hlast : ls.state.recv.getLast? = some cLast) (hrIdx : 1 ≤ cLast.rIdx) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 g0)
        (DY.Comparse.serialize (shiftLocalTR 26 18 ls))).memo,
      SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (pts0.map (shiftTerm 26 18)) z :=
  dagSafeEntryKg_shiftLocalTR_of_sm2 hc (by decide) h11 h16 h17 (by simp [shiftExtraLeavesKg])
    hP_dag hser_sm2 hpr_rdy (gamma_stateAnchorPair_ends0100 hlast hrIdx)

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesDag
