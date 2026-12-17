/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHRefine
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase

/-!
# Closed Audit-M5 Word-RAM Certificates for All 4 PRF Arms (`AuthM5WPrfCert`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Closes **4 / 10** Audit-M5 Word-RAM arms (Phase 3B, Shard 2) with zero open hypotheses:
- `authM5CkSendCert_closed (S : Setup) : AuthM5CkSendCert S`
- `authM5CkRecvCert_closed (S : Setup) : AuthM5CkRecvCert S`
- `authM5MkSendCert_closed (S : Setup) : AuthM5MkSendCert S`
- `authM5MkRecvCert_closed (S : Setup) : AuthM5MkRecvCert S`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCert

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfEq
  (pqxdhAuth1KeyKind_mkRecv_bounded pqxdhAuth1KeyKind_mkSend_bounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
  (prfCkSend1KeyKindProg prfMkSend1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
  (prfCkSend1KeyKindProgH_q_prim prfMkSend1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine
  (prfCkSend1KeyKindProgH_elim prfMkSend1KeyKindProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (prfCkRecv1KeyKindProg prfMkRecv1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (prfCkRecv1KeyKindProgH prfMkRecv1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
  (prfCkRecv1KeyKindProgH_q_prim prfMkRecv1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHRefine
  (prfCkRecv1KeyKindProgH_elim prfMkRecv1KeyKindProgH_elim)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs
  (canonM5CkRecvR canonM5CkRecv_finish_queries_le canonM5CkRecv_handle_queries_le
   canonM5CkRecv_init_queries_zero canonM5CkRecv_redGenOK1HT
   canonM5CkSendR canonM5CkSend_finish_queries_le canonM5CkSend_handle_queries_le
   canonM5CkSend_init_queries_zero canonM5CkSend_redGenOK1HT
   canonM5MkRecvR canonM5MkRecv_finish_queries_le canonM5MkRecv_handle_queries_le
   canonM5MkRecv_init_queries_zero canonM5MkRecv_redGenOK1HT
   canonM5MkSendR canonM5MkSend_finish_queries_le canonM5MkSend_handle_queries_le
   canonM5MkSend_init_queries_zero canonM5MkSend_redGenOK1HT
   m5CkRecvNatRC m5CkRecvRed m5CkRecvRedOf m5CkRecvRed_of_ge64 m5CkRecvSplitNums m5CkRecvSplitOK
   m5CkRecv_fuels_ok m5CkRecv_rawStats m5CkRecv_tight
   m5CkSendNatRC m5CkSendRed m5CkSendRedOf m5CkSendRed_of_ge64 m5CkSendSplitNums m5CkSendSplitOK
   m5CkSend_fuels_ok m5CkSend_rawStats m5CkSend_tight
   m5MkRecvNatRC m5MkRecvRed m5MkRecvRedOf m5MkRecvRed_of_ge64 m5MkRecvSplitNums m5MkRecvSplitOK
   m5MkRecv_fuels_ok m5MkRecv_rawStats m5MkRecv_tight
   m5MkSendNatRC m5MkSendRed m5MkSendRedOf m5MkSendRed_of_ge64 m5MkSendSplitNums m5MkSendSplitOK
   m5MkSend_fuels_ok m5MkSend_rawStats m5MkSend_tight)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend (ckSendH_inRange mkSendH_inRange)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot (ckRecvH_inRange mkRecvH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5CkRecvCert AuthM5CkSendCert
  AuthM5MkRecvCert AuthM5MkSendCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (M5PrfArmPack ckFlavor mkFlavor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic (m5CkRecvStatic m5CkSendStatic
  m5MkRecvStatic m5MkRecv_wireRedR_queryCaps m5MkSendStatic m5MkSend_wireRedR_queryCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (m5CkRecvShape m5CkSendShape
  m5MkRecvShape m5MkSendShape)

private noncomputable def m5CkSendPack (S : Setup) : M5PrfArmPack ckFlavor S where
  P0 := prfCkSend1KeyKindProg S
  PH := prfCkSend1KeyKindProgH S
  sp := m5CkSendSplitNums S
  L1 := 42781; L2 := 3392551; L3 := 49526; W_sum := 225000000; Q_raw := 995; H_raw := 998
  hL1 := by decide
  hL2 := by decide
  hL3 := by decide
  hDesc := by decide
  red := m5CkSendRed S
  redOf b {_} hw n := m5CkSendRedOf S b hw n
  natRC b {_} hw n := m5CkSendNatRC S b hw n
  canonR := canonM5CkSendR S
  canonR_eq _ _ _ := rfl
  natRC_eq _ {_} _ _ := rfl
  redOf_eq _ {_} _ _ := rfl
  red_of_ge64 b {_} hw n := m5CkSendRed_of_ge64 S b hw n
  rawStats hs := m5CkSend_rawStats hs
  tight hs := m5CkSend_tight hs
  redGenOK b {_ _} hs := canonM5CkSend_redGenOK1HT S b hs
  fuels_ok b {_ _} hs := m5CkSend_fuels_ok S b hs
  hp_split_le b := (m5CkSendSplitOK S b).split_le
  init_queries_zero := canonM5CkSend_init_queries_zero S
  finish_queries_le := canonM5CkSend_finish_queries_le S
  handle_queries_le := canonM5CkSend_handle_queries_le S
  wireRedR_queryCaps := by
    intro _ _ _ hs _ hAdv _ x _ j
    exact M5PrfArmPack.ck_wireRedR_queryCaps hs (prfCkSend1KeyKindProgH S _)
      (prfCkSend1KeyKindProgH_q_prim S _) hAdv x j
  stat := m5CkSendStatic S
  shape := m5CkSendShape S

private noncomputable def m5CkRecvPack (S : Setup) : M5PrfArmPack ckFlavor S where
  P0 := prfCkRecv1KeyKindProg S
  PH := prfCkRecv1KeyKindProgH S
  sp := m5CkRecvSplitNums S
  L1 := 42781; L2 := 3813171; L3 := 14026; W_sum := 241000000; Q_raw := 1020; H_raw := 1023
  hL1 := by decide
  hL2 := by decide
  hL3 := by decide
  hDesc := by decide
  red := m5CkRecvRed S
  redOf b {_} hw n := m5CkRecvRedOf S b hw n
  natRC b {_} hw n := m5CkRecvNatRC S b hw n
  canonR := canonM5CkRecvR S
  canonR_eq _ _ _ := rfl
  natRC_eq _ {_} _ _ := rfl
  redOf_eq _ {_} _ _ := rfl
  red_of_ge64 b {_} hw n := m5CkRecvRed_of_ge64 S b hw n
  rawStats hs := m5CkRecv_rawStats hs
  tight hs := m5CkRecv_tight hs
  redGenOK b {_ _} hs := canonM5CkRecv_redGenOK1HT S b hs
  fuels_ok b {_ _} hs := m5CkRecv_fuels_ok S b hs
  hp_split_le b := (m5CkRecvSplitOK S b).split_le
  init_queries_zero := canonM5CkRecv_init_queries_zero S
  finish_queries_le := canonM5CkRecv_finish_queries_le S
  handle_queries_le := canonM5CkRecv_handle_queries_le S
  wireRedR_queryCaps := by
    intro _ _ _ hs _ hAdv _ x _ j
    exact M5PrfArmPack.ck_wireRedR_queryCaps hs (prfCkRecv1KeyKindProgH S _)
      (prfCkRecv1KeyKindProgH_q_prim S _) hAdv x j
  stat := m5CkRecvStatic S
  shape := m5CkRecvShape S

private noncomputable def m5MkSendPack (S : Setup) : M5PrfArmPack mkFlavor S where
  P0 := prfMkSend1KeyKindProg S
  PH := prfMkSend1KeyKindProgH S
  sp := m5MkSendSplitNums S
  L1 := 45781; L2 := 3914551; L3 := 52151; W_sum := 247000000; Q_raw := 1075; H_raw := 1078
  hL1 := by decide
  hL2 := by decide
  hL3 := by decide
  hDesc := by decide
  red := m5MkSendRed S
  redOf b {_} hw n := m5MkSendRedOf S b hw n
  natRC b {_} hw n := m5MkSendNatRC S b hw n
  canonR := canonM5MkSendR S
  canonR_eq _ _ _ := rfl
  natRC_eq _ {_} _ _ := rfl
  redOf_eq _ {_} _ _ := rfl
  red_of_ge64 b {_} hw n := m5MkSendRed_of_ge64 S b hw n
  rawStats hs := m5MkSend_rawStats hs
  tight hs := m5MkSend_tight hs
  redGenOK b {_ _} hs := canonM5MkSend_redGenOK1HT S b hs
  fuels_ok b {_ _} hs := m5MkSend_fuels_ok S b hs
  hp_split_le b := (m5MkSendSplitOK S b).split_le
  init_queries_zero := canonM5MkSend_init_queries_zero S
  finish_queries_le := canonM5MkSend_finish_queries_le S
  handle_queries_le := canonM5MkSend_handle_queries_le S
  wireRedR_queryCaps := by
    intro _ _ _ hs _ hAdv hOK u _ j; cases u; exact m5MkSend_wireRedR_queryCaps hs hAdv hOK j
  stat := m5MkSendStatic S
  shape := m5MkSendShape S

private noncomputable def m5MkRecvPack (S : Setup) : M5PrfArmPack mkFlavor S where
  P0 := prfMkRecv1KeyKindProg S
  PH := prfMkRecv1KeyKindProgH S
  sp := m5MkRecvSplitNums S
  L1 := 45781; L2 := 3988171; L3 := 14026; W_sum := 248500000; Q_raw := 1020; H_raw := 1023
  hL1 := by decide
  hL2 := by decide
  hL3 := by decide
  hDesc := by decide
  red := m5MkRecvRed S
  redOf b {_} hw n := m5MkRecvRedOf S b hw n
  natRC b {_} hw n := m5MkRecvNatRC S b hw n
  canonR := canonM5MkRecvR S
  canonR_eq _ _ _ := rfl
  natRC_eq _ {_} _ _ := rfl
  redOf_eq _ {_} _ _ := rfl
  red_of_ge64 b {_} hw n := m5MkRecvRed_of_ge64 S b hw n
  rawStats hs := m5MkRecv_rawStats hs
  tight hs := m5MkRecv_tight hs
  redGenOK b {_ _} hs := canonM5MkRecv_redGenOK1HT S b hs
  fuels_ok b {_ _} hs := m5MkRecv_fuels_ok S b hs
  hp_split_le b := (m5MkRecvSplitOK S b).split_le
  init_queries_zero := canonM5MkRecv_init_queries_zero S
  finish_queries_le := canonM5MkRecv_finish_queries_le S
  handle_queries_le := canonM5MkRecv_handle_queries_le S
  wireRedR_queryCaps := by
    intro _ _ _ hs _ hAdv hOK u _ j; cases u; exact m5MkRecv_wireRedR_queryCaps hs hAdv hOK j
  stat := m5MkRecvStatic S
  shape := m5MkRecvShape S

/-- **Closed Audit-M5 Arm 5 (`ckSend`)**: `prfCkSend1KeyKindProg` Word-RAM certificate
(`0` open hypotheses). -/
noncomputable def authM5CkSendCert_closed (S : Setup) : AuthM5CkSendCert S :=
  (m5CkSendPack S).toCkSendCert (ckSendH_inRange S) (prfCkSend1KeyKindProgH_q_prim S)
    (fun b P A a c => prfCkSend1KeyKindProgH_elim P S b (fun _ => A.1.run) a c) (fun _ _ => rfl)

/-- **Closed Audit-M5 Arm 6 (`ckRecv`)**: `prfCkRecv1KeyKindProg` Word-RAM certificate
(`0` open hypotheses). -/
noncomputable def authM5CkRecvCert_closed (S : Setup) : AuthM5CkRecvCert S :=
  (m5CkRecvPack S).toCkRecvCert (ckRecvH_inRange S) (prfCkRecv1KeyKindProgH_q_prim S)
    (fun b P A a c => prfCkRecv1KeyKindProgH_elim P S b (fun _ => A.1.run) a c) (fun _ _ => rfl)

/-- **Closed Audit-M5 Arm 7 (`mkSend`)**: `prfMkSend1KeyKindProg` Word-RAM certificate
(`0` open hypotheses). -/
noncomputable def authM5MkSendCert_closed (S : Setup) : AuthM5MkSendCert S :=
  (m5MkSendPack S).toMkSendCert (mkSendH_inRange S) (prfMkSend1KeyKindProgH_q_prim S)
    (fun b A => (pqxdhAuth1KeyKind_mkSend_bounded S b A).1)
    (fun b P A => prfMkSend1KeyKindProgH_elim P S b (fun _ => A.1.run)) (fun _ _ => rfl)

/-- **Closed Audit-M5 Arm 8 (`mkRecv`)**: `prfMkRecv1KeyKindProg` Word-RAM certificate
(`0` open hypotheses). -/
noncomputable def authM5MkRecvCert_closed (S : Setup) : AuthM5MkRecvCert S :=
  (m5MkRecvPack S).toMkRecvCert (mkRecvH_inRange S) (prfMkRecv1KeyKindProgH_q_prim S)
    (fun b A => (pqxdhAuth1KeyKind_mkRecv_bounded S b A).1)
    (fun b P A => prfMkRecv1KeyKindProgH_elim P S b (fun _ => A.1.run)) (fun _ _ => rfl)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCert
