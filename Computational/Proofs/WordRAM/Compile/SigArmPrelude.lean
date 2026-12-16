/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeDispatch  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRangeCut
-- proof-setup: allow-public-import (`sok_split` runs `sok_walk` and its lemmas at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeCutTac
import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit

/-!
# Shared setup for the `NatRange` `SOK` arms of the sig handler (`SigArmPrelude`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.SigArmPrelude

open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genIfHooks ofB)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pbW pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif Ty.maxW)
open Computational.Proofs.WordRAM.Compile.NatRangeDispatch (AOK tlSig_mapQuery_inl
  tlSig_mapQuery_inr_inl tlSig_mapQuery_inr_inr)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_of_aok)
open _root_.ReductionDsl (Ty Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqSigAndDdhIface PB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget)

structure SigArmHyp (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup)
    (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat) : Prop where
  hn : Nm < 2 ^ w
  hw1 : 1 < 2 ^ w
  hm : ∀ x B B', B ≤ B' → cap x B ≤ cap x B'
  hBp : Bp ≤ Bk
  hNp : Np ≤ Nk
  hδ : 67108864 ≤ δ
  hBk : Bk + δ + 100000 ≤ Bm
  hNk : Nk + δ + 100000 ≤ Nm
  hBN : 2048 * Bm ≤ Nm
  hBk0 : 65536 ≤ Bk
  hCM : ∀ t, Ty.maxW pbW t ≤ 65536 → Caps w t (Shp.unif cap Bm Nm t)
  hL : ∀ k, k ≤ Kio →
    MainSecurity.Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (k + 1))
  hKio : 100 * Bm ≤ Kio
  hBA : B_A ≤ Bk
  hBkNk : Bk ≤ Nk
  hNid : S.N_id ≤ Nk
  hNrecv : S.N_recv ≤ Nk
  hNopk : S.N_opk ≤ Nk
  hNnoopk : S.N_no_opk ≤ Nk
  hNso : S.N_send_opk ≤ Nk
  hNsno : S.N_send_no_opk ≤ Nk
  hkTotal : (keyIndKFuelsOfBudget S b).kTotal ≤ Nk
  hkOn : (keyIndKFuelsOfBudget S b).kOn ≤ Nk
  hkOff : (keyIndKFuelsOfBudget S b).kOff ≤ Nk
  hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ Nk
  hkAvl : (keyIndKFuelsOfBudget S b).kAvl ≤ Nk
  hAvlH : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap
    (keyIndKFuelsOfBudget S b).kAvl ≤ Nk
  hAvl512 : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap
    (keyIndKFuelsOfBudget S b).kAvl ≤ 512
  hbAvl : _root_.ReductionDsl.bits (keyIndKFuelsOfBudget S b).kAvl ≤ 256
  hbNp : _root_.ReductionDsl.bits Np ≤ Bk
  hbNk : _root_.ReductionDsl.bits Nk ≤ Bk

theorem bits32 : _root_.ReductionDsl.bits 32 = 6 := by decide
theorem bits1 : _root_.ReductionDsl.bits 1 = 1 := by decide
theorem bits2 : _root_.ReductionDsl.bits 2 = 2 := by decide
theorem bits4 : _root_.ReductionDsl.bits 4 = 3 := by decide
theorem bits8 : _root_.ReductionDsl.bits 8 = 4 := by decide
theorem bits16 : _root_.ReductionDsl.bits 16 = 5 := by decide
theorem bits64 : _root_.ReductionDsl.bits 64 = 7 := by decide
theorem bits96 : _root_.ReductionDsl.bits 96 = 7 := by decide
theorem bits128 : _root_.ReductionDsl.bits 128 = 8 := by decide
theorem bits160 : _root_.ReductionDsl.bits 160 = 8 := by decide
theorem bits192 : _root_.ReductionDsl.bits 192 = 8 := by decide
theorem bits224 : _root_.ReductionDsl.bits 224 = 8 := by decide
theorem bits256 : _root_.ReductionDsl.bits 256 = 9 := by decide
theorem bits512 : _root_.ReductionDsl.bits 512 = 10 := by decide
theorem bits33 : _root_.ReductionDsl.bits 33 = 6 := by decide
theorem bits1568 : _root_.ReductionDsl.bits 1568 = 11 := by decide
theorem bits1569 : _root_.ReductionDsl.bits 1569 = 11 := by decide
theorem sigF_len : SignalPqxdh.F_X25519.length = 32 := by decide
theorem fitB_unit' (x : Shp (S := pqAtomicSig) Ty.unit) : fitB Ty.unit x = 0 := rfl

theorem leaf_of_aok {w : Nat} {cap : pqAtomicSig.Base → Nat → Nat} {B_A : Nat}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqSigAndDdhIface}
    (hH : (pqOpHooks cap).Sound enc) (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound enc A)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {ε : AEnv Γ}
    {c : Comp pqAtomicOps pqSigAndDdhIface Γ t} {U : Shp t}
    (h : AOK w (pqOpHooks cap) (genIfHooks pqSigAndDdhIface cap B_A) ε c U) : SOK w enc A ε c U :=
  sok_of_aok _ _ hH hS hA h.1 h.2

macro "sig_uclose" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| (
  unif_close $cap ($h).hm ($h).hCM $Bm $Nm ($h).hL [fitB, Shp.unif, Shp.zero, Shp.max,
    List.length_replicate, ReductionDsl.Ty.ioCap, ReductionDsl.AtomicSort.ioCap,
    ReductionDsl.AtomicBaseUnif.cost, ReductionDsl.AtomicBaseUnif.sort, ofB,
    Computational.Proofs.SignalPqxdh.AtomicLift.embedTy, bits32, PNat.val_ofNat,
    MainSecurity.Fits, ReductionDsl.PTag.cod, ReductionDsl.PB, PNat.add_coe, PNat.one_coe,
    Nat.add_eq, Nat.succ_eq_add_one, sigF_len, fitB_unit', SignalPqxdh.Costed.PB, bits1, bits2,
    bits4, bits8, bits16, bits64, bits96, bits128, bits160, bits192, bits224, bits256, bits512,
    bits33, bits1568, bits1569]))

macro "sig_wleaf" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| (
  apply leaf_of_aok (hH := by assumption) (hS := by assumption) (hA := by assumption); unfold AOK
  try dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift1Key]
  repeat erw [tlSig_mapQuery_inr_inl]
  repeat erw [tlSig_mapQuery_inr_inr]
  repeat erw [tlSig_mapQuery_inl]
  natr_go3l
  sig_uclose $h $cap $Bm $Nm))

macro "sig_wleaf3" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| (
  apply leaf_of_aok (hH := by assumption) (hS := by assumption) (hA := by assumption); unfold AOK
  try dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift1Key]
  repeat erw [tlSig_mapQuery_inr_inl]
  repeat erw [tlSig_mapQuery_inr_inr]
  repeat erw [tlSig_mapQuery_inl]
  try natr_go3l
  try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
    Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.ren1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren2]
  try natr_go3l
  sig_uclose $h $cap $Bm $Nm))

macro "sig_sexpr" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| (
  try simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
    Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.ren1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1]
  try natr_go3l
  sig_uclose $h $cap $Bm $Nm))

end Computational.Proofs.WordRAM.Compile.SigArmPrelude
