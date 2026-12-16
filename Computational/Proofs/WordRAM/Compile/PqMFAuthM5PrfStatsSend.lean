/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Compile Stats, Op-Filter, & `RedQueriesIn` for Audit-M5 `ckSend` & `mkSend` (`PqMFAuthM5PrfStatsSend`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend

export Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base (compQueriesB)

abbrev queriesIn_of_compQueriesB :=
  @Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base.queriesIn_of_compQueriesB_prop

open CompCompileOpsOn (redOpsB)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (ckSendKindFinishCH
  ckSendKindHandleCH ckSendKindInitCH mkSendKindFinishCH mkSendKindHandleCH mkSendKindInitCH
  prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC
  compOpsB_shadowFstC compOpsB_shadowInitC)
open Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange tightWidths)
open Form1.Pqxdh.CanonCompInst (PrfMkTagMax)
open Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)
open PqAuthMFTable (pqAuthMFOpB)
open PqMFAuthM5Base (authPhaseB_liftM5Comp1 compNB_liftM5Comp1 compOpsB_liftM5Comp1 qin_liftM5Comp1
  qin_shadowArmC qin_shadowBindC qin_shadowFstC qin_shadowInitC queriesIn_of_compQueriesB_prop
  redQueriesIn_mono)
open PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC
  compNB_shadowInitC)
open PqMFNodesKeyInd (compNB)
open PqMFTightAuth (authPhaseB authPhaseB_dispatchAuthQ authPhaseB_shadowArmC authPhaseB_shadowBindC
  authPhaseB_shadowFstC authPhaseB_shadowInitC)
open PqQueriesInAuthPrf (qin_dispatchAuthQ)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag pqPrfMkIface)

local macro "krfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)

/-! ## §1. Boolean Tag Filters (`m5AuthPTagB`, `m5PrfMkTagB`) -/

@[expose] def m5AuthPTagB : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) | .inl (.sigVerify m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inl (.hkdfDerive96 m) => decide (m.val ≤ tightWidths.hkdf.val ∧ m.val ≤ 32768)
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => true
  | .inr (.spqrInitSend p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.spqrInitRecv p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ c.val ≤ tightWidths.spqrRecvC.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.deriveMsgKeys s) => decide (s.val ≤ tightWidths.dmk.val ∧ s.val ≤ 32768)
  | .inr (.aeadEnc a m c) =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val ∧ a.val ≤ 32768 ∧ m.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.aeadDec a c m) =>
      decide (a.val ≤ tightWidths.decA.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val ∧ a.val ≤ 32768 ∧ c.val ≤ 32768 ∧ m.val ≤ 32768)

@[expose] def m5PrfMkTagB : pqPrfMkIface.Tag → Bool
  | .inl t => m5AuthPTagB t
  | .inr s => decide (s.val ≤ 32768)

theorem m5AuthPTagB_inRange (t : AuthPTag) (h : m5AuthPTagB t = true) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t <;> cases t <;> simp only [m5AuthPTagB, AuthPTagInRange, decide_eq_true_eq] at h ⊢
  all_goals first | trivial | exact h.1 | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem m5PrfMkTagB_inRange (g : pqPrfMkIface.Tag) (h : m5PrfMkTagB g = true) :
    PrfMkTagInRange tightWidths g := by
  rcases g with t | _; · exact m5AuthPTagB_inRange t h
  · trivial

theorem m5PrfMkTagB_max32768 (g : pqPrfMkIface.Tag) (h : m5PrfMkTagB g = true) :
    PrfMkTagMax 32768 g := by
  rcases g with t | s
  · rcases t with t | t <;> cases t <;>
      simp only [m5PrfMkTagB, m5AuthPTagB, PrfMkTagMax,
        Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst.AuthPTagMax, decide_eq_true_eq] at h ⊢
    all_goals first | trivial | exact h.2 | exact ⟨h.2.2.1, h.2.2.2⟩ | exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simpa only [m5PrfMkTagB, PrfMkTagMax, decide_eq_true_eq] using h

local macro "send_pb_arm" l1:num s1:num q1:num lLift:num tl:ident : tactic => `(tactic|
  exact authPhaseB_shadowBindC (L1 := $l1) (S1 := $s1) (Q1 := $q1) (L2 := 40000) (S2 := 5) (Q2 := 5)
    (authPhaseB_liftM5Comp1 $tl (L := $lLift) (S := $s1) (Q := $q1) (Le := 200) (by krfl) (by krfl))
    (by krfl))

local macro "send_nb_arm" kLift:num tl:ident : tactic => `(tactic|
  exact compNB_shadowBindC (K1 := $kLift + 35) (K2 := 4000)
    (compNB_liftM5Comp1 $tl (K := $kLift) (Ke := 30) (by krfl) (by krfl)) (by krfl))

local macro "send_ops_arm" tl:ident : tactic => `(tactic|
  exact compOpsB_shadowBindC (compOpsB_liftM5Comp1 $tl pqAuthMFOpB (by krfl) (by krfl)) (by krfl))

local macro "mk_send_stats" pfx:ident prog:ident initH:ident hdlH:ident finH:ident
    kBig:num kLift:num lR:num l1:num lLift:num qR:num q1:num tl:ident : command => do
  let nInit := Lean.mkIdent (pfx.getId.appendAfter "_init_nb")
  let nFin := Lean.mkIdent (pfx.getId.appendAfter "_finish_nb")
  let nHdl := Lean.mkIdent (pfx.getId.appendAfter "_handle_nb")
  let pInit := Lean.mkIdent (pfx.getId.appendAfter "_init_pb")
  let pFin := Lean.mkIdent (pfx.getId.appendAfter "_finish_pb")
  let pHdl := Lean.mkIdent (pfx.getId.appendAfter "_handle_pb")
  let opsN := Lean.mkIdent (pfx.getId.appendAfter "_pqAuthMFOpB")
  `(section
    theorem $nInit (S : Setup) (b : QueryBudget) :
        compNB (1000 + 10 + 10) ($prog S b).init = true := by
      unfold $prog $initH; exact compNB_shadowInitC (by krfl) rfl
    theorem $nFin (S : Setup) (b : QueryBudget) :
        compNB (1500 + 10) ($prog S b).finish = true := by
      unfold $prog $finH; exact compNB_shadowFstC (by krfl)
    theorem $nHdl (S : Setup) (b : QueryBudget) :
        compNB (8 * 6000 + 4 * $kBig + 35) ($prog S b).handle = true := by
      unfold $prog $hdlH; dsimp only
      refine compNB_dispatchAuthQ 6000 $kBig rfl ?_ ?_ ?_ ?_
        (by send_nb_arm $kLift $tl) (by send_nb_arm $kLift $tl)
        (by send_nb_arm $kLift $tl) (by send_nb_arm $kLift $tl) ?_ ?_ ?_ ?_
      all_goals exact compNB_shadowArmC (K := 5980) (by krfl)
    theorem $pInit (S : Setup) (b : QueryBudget) :
        authPhaseB (20000 + 200 + 80) 20 20 ($prog S b).init = true := by
      unfold $prog $initH; exact authPhaseB_shadowInitC (by krfl) rfl
    theorem $pFin (S : Setup) (b : QueryBudget) :
        authPhaseB (30000 + 25) 10 15 ($prog S b).finish = true := by
      unfold $prog $finH; exact authPhaseB_shadowFstC (by krfl)
    theorem $pHdl (S : Setup) (b : QueryBudget) :
        authPhaseB (8 * 50000 + 2 * 550000 + 2 * $lR + 550)
          (8 * 15 + 2 * 50 + 2 * 80) (8 * 10 + 2 * 180 + 2 * $qR) ($prog S b).handle = true := by
      unfold $prog $hdlH; dsimp only
      refine authPhaseB_dispatchAuthQ 50000 15 10 550000 50 180 $lR 80 $qR rfl ?_ ?_ ?_ ?_
        (by send_pb_arm 509840 45 175 509630 $tl) (by send_pb_arm 509840 45 175 509630 $tl)
        (by send_pb_arm $l1 75 $q1 $lLift $tl) (by send_pb_arm $l1 75 $q1 $lLift $tl) ?_ ?_ ?_ ?_
      all_goals exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by krfl)
    theorem $opsN (S : Setup) (b : QueryBudget) : redOpsB pqAuthMFOpB ($prog S b) = true := by
      refine redOpsB_of_sites
        (by unfold $prog $initH; exact compOpsB_shadowInitC (by krfl) rfl) ?_
        (by unfold $prog $finH; exact compOpsB_shadowFstC (by krfl))
      unfold $prog $hdlH; dsimp only
      refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_
        (by send_ops_arm $tl) (by send_ops_arm $tl) (by send_ops_arm $tl) (by send_ops_arm $tl)
        ?_ ?_ ?_ ?_
      all_goals exact compOpsB_shadowArmC (by krfl)
    end)

local macro "send_qin_arm" tagB:ident hp:term:max tl:ident : tactic => `(tactic|
  exact qin_shadowBindC (qin_liftM5Comp1 $tl (queriesIn_of_compQueriesB_prop $tagB $hp _ (by krfl)))
    (queriesIn_of_compQueriesB_prop $tagB $hp _ (by krfl)))

local macro "close_send_qin" tagB:ident hp:term:max tl:ident : tactic => `(tactic| (
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_
    (by send_qin_arm $tagB $hp $tl) (by send_qin_arm $tagB $hp $tl)
    (by send_qin_arm $tagB $hp $tl) (by send_qin_arm $tagB $hp $tl)
    ?_ ?_ (qin_shadowArmC trivial) ?_
  all_goals exact qin_shadowArmC (queriesIn_of_compQueriesB_prop $tagB $hp _ (by krfl))))

/-! ## §2. `prfCkSend1KeyKindProgH` & `prfMkSend1KeyKindProgH` -/

mk_send_stats ckSendH prfCkSend1KeyKindProgH ckSendKindInitCH ckSendKindHandleCH ckSendKindFinishCH
  45000 40935 700000 659840 659630 260 255 tlAuthPrim

theorem ckSendH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthPTagInRange tightWidths) (prfCkSend1KeyKindProgH S b) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH]
    exact qin_shadowInitC (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _ (by krfl))
  · simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
    close_send_qin m5AuthPTagB m5AuthPTagB_inRange tlAuthPrim
  · simp only [prfCkSend1KeyKindProgH, ckSendKindFinishCH]
    exact qin_shadowFstC (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _ (by krfl))

mk_send_stats mkSendH prfMkSend1KeyKindProgH mkSendKindInitCH mkSendKindHandleCH mkSendKindFinishCH
  50000 45935 850000 809840 809630 300 295 tlPrfMk

theorem mkSendH_queriesB (S : Setup) (b : QueryBudget) :
    RedQueriesIn (fun g => m5PrfMkTagB g = true) (prfMkSend1KeyKindProgH S b) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH]
    exact qin_shadowInitC (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _ (by krfl))
  · simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
    close_send_qin m5PrfMkTagB (fun _ h => h) tlPrfMk
  · simp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH]
    exact qin_shadowFstC (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _ (by krfl))

theorem mkSendH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagInRange tightWidths) (prfMkSend1KeyKindProgH S b) :=
  redQueriesIn_mono m5PrfMkTagB_inRange (mkSendH_queriesB S b)

theorem mkSendH_max32768 (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagMax 32768) (prfMkSend1KeyKindProgH S b) :=
  redQueriesIn_mono m5PrfMkTagB_max32768 (mkSendH_queriesB S b)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
