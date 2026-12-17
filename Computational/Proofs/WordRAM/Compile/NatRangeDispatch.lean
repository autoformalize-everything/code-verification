/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeUnfold  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeUnifTac  -- proof-setup: allow-public-import

/-!
# Shared blocks for `NatRange` walks of the kind-split KeyInd handlers
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeDispatch

open Computational.Proofs.SignalPqxdh.AtomicLift (aiSigDdh embedVar mapKeyIndPrimTag tlSigDdhKeyInd)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv IfHooks OpHooks Shp aComp aExpr)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks_ansShp genIfHooks_smpShp)
open Computational.Proofs.WordRAM.Compile.NatRangeKeyInd (mapSampCast_sigDdh)
open Computational.Proofs.WordRAM.Compile.NatRangePq (isLenOp lenShp pqOpHooks_opIo pqOpHooks_opShp)
open Computational.Proofs.WordRAM.Compile.NatRangeUnfold (aComp_compRename aExpr_exprRename)
open _root_.ReductionDsl (Ty Comp pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAtomicOps)

theorem tlSig_mapQuery_inl {Γ : List (Ty pqAtomicSig)} (t : SignalPqxdh.LegacyCosted.PTag) (e) :
    tlSigDdhKeyInd.mapQuery (Γ := Γ) (Sum.inl t) e =
      mapKeyIndPrimTag (fun t' e' => Comp.query (I := aiSigDdh.toIface) (Sum.inl t') e') t e := rfl

theorem tlSig_mapQuery_inr_inl {Γ : List (Ty pqAtomicSig)} (m : ℕ+) (e) :
    tlSigDdhKeyInd.mapQuery (Γ := Γ)
      (@Sum.inr SignalPqxdh.LegacyCosted.PTag SignalPqxdh.LegacyCosted.sigAndDdhOracle.Tag
        (@Sum.inl ℕ+ Unit m)) e =
      Comp.query (I := aiSigDdh.toIface) (Sum.inr (Sum.inl m)) e := rfl

theorem tlSig_mapQuery_inr_inr {Γ : List (Ty pqAtomicSig)} (u) (e) :
    tlSigDdhKeyInd.mapQuery (Γ := Γ)
      (@Sum.inr SignalPqxdh.LegacyCosted.PTag SignalPqxdh.LegacyCosted.sigAndDdhOracle.Tag
        (@Sum.inr ℕ+ Unit u)) e =
      Comp.query (I := aiSigDdh.toIface) (Sum.inr (Sum.inr ())) e := rfl

@[expose] def AOK {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    (w : Nat) (H : OpHooks pqAtomicOps) (G : IfHooks I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ε : AEnv Γ) (c : Comp pqAtomicOps I Γ t)
    (U : Shp t) : Prop :=
  (aComp w H G ε c).2 ∧ Shp.Le t (aComp w H G ε c).1 U

macro "natr_go3l" : tactic => `(tactic| natr_unfold_local [aComp, aExpr,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ,
    Computational.Proofs.WordRAM.Compile.NatRangeUnfold.AEnv.ofFn,
    aComp_compRename, aExpr_exprRename, embedVar, mapSampCast_sigDdh,
    tlSig_mapQuery_inl, tlSig_mapQuery_inr_inl, tlSig_mapQuery_inr_inr,
    pqOpHooks_opShp, pqOpHooks_opIo, genIfHooks_smpShp, genIfHooks_ansShp, isLenOp, lenShp,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren2,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1,
    eq_self_iff_true, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, and_self,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.dom,
    _root_.ReductionDsl.AtomicPureOp.cost,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.step,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.refl])

end Computational.Proofs.WordRAM.Compile.NatRangeDispatch
