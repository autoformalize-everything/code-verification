/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Compile Stats, Op-Filter, & `RedQueriesIn` for Audit-M5 `ckRecv` & `mkRecv` (`PqMFAuthM5PrfStatsSlot`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot

open CompCompileOpsOn (redOpsB)
open CompOpsBLemmas (compOpsB_iteD)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (prfCkRecv1KeyKindProgH
  prfCkRecvKindFinishCH prfCkRecvKindHandleCH prfCkRecvKindInitCH prfMkRecv1KeyKindProgH
  prfMkRecvKindFinishCH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC
  compOpsB_shadowFstC compOpsB_shadowInitC)
open Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange tightWidths)
open Form1.Pqxdh.CanonCompInst (PrfMkTagMax)
open Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)
open PqAuthMFTable (pqAuthMFOpB)
open PqMFAuthM5Base (authPhaseB_ite authPhaseB_liftM5Comp1 authPhaseB_liftM5PrimChal1 compNB_ite
  compNB_liftM5Comp1 compNB_liftM5PrimChal1 compOpsB_liftM5Comp1 compOpsB_liftM5PrimChal1
  qin_liftM5Comp1 qin_shadowArmC qin_shadowBindC qin_shadowFstC qin_shadowInitC
  queriesIn_of_compQueriesB_prop redQueriesIn_mono)
open PqMFAuthM5PrfStatsSend (m5AuthPTagB m5AuthPTagB_inRange m5PrfMkTagB m5PrfMkTagB_inRange
  m5PrfMkTagB_max32768)
open PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC
  compNB_shadowInitC)
open PqMFNodesKeyInd (compNB)
open PqMFTightAuth (authPhaseB authPhaseB_dispatchAuthQ authPhaseB_shadowArmC authPhaseB_shadowBindC
  authPhaseB_shadowFstC authPhaseB_shadowInitC)
open PqQueriesInAuthPrf (qin_dispatchAuthQ)
open _root_.SignalPqxdh (QueryBudget Setup)

local macro "krfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)

local macro "slot_pb_arm" fn:ident l1:num s1:num q1:num lLift:num tl:ident : tactic => `(tactic|
  exact authPhaseB_shadowBindC (L1 := $l1) (S1 := $s1) (Q1 := $q1) (L2 := 40000) (S2 := 5) (Q2 := 5)
    ($fn $tl (L := $lLift) (S := $s1) (Q := $q1) (Le := 200) (by krfl) (by krfl)) (by krfl))

local macro "slot_nb_arm" fn:ident tl:ident : tactic => `(tactic|
  exact compNB_shadowBindC (K1 := 47970) (K2 := 4000) ($fn $tl (K := 47935) (Ke := 30) (by krfl) (by krfl)) (by krfl))

local macro "slot_ops_arm" fn:ident tl:ident : tactic => `(tactic|
  exact compOpsB_shadowBindC ($fn $tl pqAuthMFOpB (by krfl) (by krfl)) (by krfl))

local macro "mk_slot_stats" pfx:ident prog:ident initH:ident hdlH:ident finH:ident
    liftNB:ident liftPB:ident liftOps:ident tl:ident : command => do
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
      unfold $prog; dsimp only; unfold $initH; exact compNB_shadowInitC (by krfl) rfl
    theorem $nFin (S : Setup) (b : QueryBudget) :
        compNB (200 + 10) ($prog S b).finish = true := by
      unfold $prog; dsimp only; unfold $finH; exact compNB_shadowFstC (by krfl)
    theorem $nHdl (S : Setup) (b : QueryBudget) :
        compNB (20 + 50 + (8 * 6000 + 4 * 52000 + 35) + 1) ($prog S b).handle = true := by
      unfold $prog; dsimp only; unfold $hdlH
      apply compNB_ite 20 50 (8 * 6000 + 4 * 52000 + 35)
      · krfl
      · krfl
      refine compNB_dispatchAuthQ 6000 52000 rfl ?_ ?_ ?_ ?_
        (by slot_nb_arm $liftNB $tl) (by slot_nb_arm $liftNB $tl)
        (by slot_nb_arm compNB_liftM5Comp1 $tl) (by slot_nb_arm compNB_liftM5Comp1 $tl) ?_ ?_ ?_ ?_
      all_goals exact compNB_shadowArmC (K := 5980) (by krfl)
    theorem $pInit (S : Setup) (b : QueryBudget) :
        authPhaseB (20000 + 200 + 80) 20 20 ($prog S b).init = true := by
      unfold $prog; dsimp only; unfold $initH; exact authPhaseB_shadowInitC (by krfl) rfl
    theorem $pFin (S : Setup) (b : QueryBudget) :
        authPhaseB (2000 + 25) 0 0 ($prog S b).finish = true := by
      unfold $prog; dsimp only; unfold $finH; exact authPhaseB_shadowFstC (by krfl)
    theorem $pHdl (S : Setup) (b : QueryBudget) :
        authPhaseB (100 + 500 + (8 * 50000 + 2 * 600000 + 2 * 850000 + 550) + 20)
          (0 + (8 * 15 + 2 * 50 + 2 * 90)) (0 + (8 * 10 + 2 * 180 + 2 * 280))
          ($prog S b).handle = true := by
      unfold $prog; dsimp only; unfold $hdlH
      refine authPhaseB_ite (Lc := 100) (Lt := 500) (St := 0) (Qt := 0)
        (Le := 8 * 50000 + 2 * 600000 + 2 * 850000 + 550)
        (Se := 8 * 15 + 2 * 50 + 2 * 90) (Qe := 8 * 10 + 2 * 180 + 2 * 280) (by krfl) (by krfl) ?_
      refine authPhaseB_dispatchAuthQ 50000 15 10 600000 50 180 850000 90 280 rfl ?_ ?_ ?_ ?_
        (by slot_pb_arm $liftPB 559840 45 175 559630 $tl)
        (by slot_pb_arm $liftPB 559840 45 175 559630 $tl)
        (by slot_pb_arm authPhaseB_liftM5Comp1 809840 85 275 809630 $tl)
        (by slot_pb_arm authPhaseB_liftM5Comp1 809840 85 275 809630 $tl) ?_ ?_ ?_ ?_
      all_goals exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by krfl)
    theorem $opsN (S : Setup) (b : QueryBudget) : redOpsB pqAuthMFOpB ($prog S b) = true := by
      refine redOpsB_of_sites
        (by unfold $prog; dsimp only; unfold $initH; exact compOpsB_shadowInitC (by krfl) rfl) ?_
        (by unfold $prog; dsimp only; unfold $finH; exact compOpsB_shadowFstC (by krfl))
      unfold $prog; dsimp only; unfold $hdlH
      refine compOpsB_iteD (by krfl) (by krfl) ?_
      refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_
        (by slot_ops_arm $liftOps $tl) (by slot_ops_arm $liftOps $tl)
        (by slot_ops_arm compOpsB_liftM5Comp1 $tl) (by slot_ops_arm compOpsB_liftM5Comp1 $tl) ?_ ?_ ?_ ?_
      all_goals exact compOpsB_shadowArmC (by krfl)
    end)

local macro "slot_qin_arm" tagB:term:max hp:term:max tl:term:max : tactic => `(tactic|
  exact qin_shadowBindC (qin_liftM5Comp1 $tl (queriesIn_of_compQueriesB_prop $tagB $hp _ (by krfl)))
    (queriesIn_of_compQueriesB_prop $tagB $hp _ (by krfl)))

local macro "close_slot_qin" tagB:term:max hp:term:max tl:term:max : tactic => `(tactic| (
  refine ⟨trivial, qin_dispatchAuthQ ?_ ?_ ?_ ?_
    (by slot_qin_arm $tagB $hp $tl) (by slot_qin_arm $tagB $hp $tl)
    (by slot_qin_arm $tagB $hp $tl) (by slot_qin_arm $tagB $hp $tl)
    ?_ ?_ (qin_shadowArmC trivial) ?_⟩
  all_goals exact qin_shadowArmC (queriesIn_of_compQueriesB_prop $tagB $hp _ (by krfl))))

mk_slot_stats ckRecvH prfCkRecv1KeyKindProgH prfCkRecvKindInitCH prfCkRecvKindHandleCH
  prfCkRecvKindFinishCH compNB_liftM5Comp1 authPhaseB_liftM5Comp1 compOpsB_liftM5Comp1 tlAuthPrim

theorem ckRecvH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthPTagInRange tightWidths) (prfCkRecv1KeyKindProgH S b) := by
  refine ⟨qin_shadowInitC (queriesIn_of_compQueriesB_prop m5AuthPTagB m5AuthPTagB_inRange _ (by krfl)),
    ?_, qin_shadowFstC trivial⟩
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
  close_slot_qin m5AuthPTagB m5AuthPTagB_inRange tlAuthPrim

mk_slot_stats mkRecvH prfMkRecv1KeyKindProgH prfMkRecvKindInitCH prfMkRecvKindHandleCH
  prfMkRecvKindFinishCH compNB_liftM5PrimChal1 authPhaseB_liftM5PrimChal1 compOpsB_liftM5PrimChal1
  tlPrfMk

private theorem mkRecvH_queriesB (S : Setup) (b : QueryBudget) :
    RedQueriesIn (fun g => m5PrfMkTagB g = true) (prfMkRecv1KeyKindProgH S b) := by
  refine ⟨qin_shadowInitC (queriesIn_of_compQueriesB_prop m5PrfMkTagB (fun _ h => h) _ (by krfl)),
    ?_, qin_shadowFstC trivial⟩
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
  close_slot_qin m5PrfMkTagB (fun _ h => h) tlPrfMk

theorem mkRecvH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagInRange tightWidths) (prfMkRecv1KeyKindProgH S b) :=
  redQueriesIn_mono m5PrfMkTagB_inRange (mkRecvH_queriesB S b)

theorem mkRecvH_max32768 (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagMax 32768) (prfMkRecv1KeyKindProgH S b) :=
  redQueriesIn_mono m5PrfMkTagB_max32768 (mkRecvH_queriesB S b)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
