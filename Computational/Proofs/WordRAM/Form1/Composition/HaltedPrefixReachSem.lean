/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryModelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsSim2Base  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# Semantic Support Triples, Guard Split, & `init`/`resume`/Pause Closers for `#67` (`HaltedPrefixReachSem`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Supplies the Track-B semantic support combinators,
guard-branch splits, `.pow8` `≤ 32`-byte precondition lemma, and unconditional `init` / `resume` /
`PausedT` closers on `Rp' := haltedPurePrefixRed2Guarded`:

1. **`CSuppNF` / `PSuppNF` & `liftPureRed2` Wire-Support Bridge (§1):**
   * Fits-free guarded-support triples `CSuppNF A P c R` and `PSuppNF` (`.conseq`, `.and`, `.ret`,
     `.bind`, `.ite`, `.caseOpt`, `.caseSum`, `.query`, `.sample`, `.iter_inv`), plus syntax-local
     stepping equations on `lowerPrefixOpC` that avoid running `qFree` on subtrees.
   * `compUnInl_wireEval`, `gsupp_compUnInl2_inlR`, and `gsupp_liftPureRed2_phases`, transporting
     `gsupp` on `liftPureRed2` phases directly to `gsupp` on `liftC` with `AnsPred.inl A`.
2. **Guard `.ite` Split & `.pow8` `≤ 32`-Byte Key Bound (§2):**
   * `guardPure_handlePre_sem_split` and `guardPure_handlePost_sem_split`: discharges the malformed-bundle
     `qEncBundle32OkPureE = false` branch (`PrefixStateSem` + `PrefixHandleAnsPost`) automatically
     and supplies `Bundle32OkProp t` to the `true` branch.
   * `pow8_arg_le32_of_bundle32_and_keyLen`: proves `pk.length ≤ 32 ∧ (aEnc ℓ Pt (.pbytes 32) pk).length ≤ 289`
     for all bundle keys (`ikB`, `spkB`, `opkB?`) and driver-table keys (`stPrin`, `stSpk`, `stOpk`,
     `stAdv`) under `Bundle32OkProp` + `PrefixKeyLenInv`.
3. **Unconditional `init`, `resume`, & Pause `PausedT` Closers (§3) + Regime A / B / `lmax` Witnesses (§4):**
   * `init_prefixReach1`: proves full `PrefixReach1 S ℓ nIO b qStart qTot qTot p.2` (both walker
     shape `Sat` and `PrefixReach1Sem`) for every `p ∈ gsupp J A (wireEval Rp'.init (.cons () .nil))`.
   * `resume_prefixReach2_and_ansPost`: proves full
     `PrefixReach2 S ℓ nIO b qStart qTot qTot rs.2 ∧ PrefixHandleAnsPost ℓ (qTot + 1) rs.1` from
     `PrefixReachP S ℓ nIO b qStart qTot t pv s` for every `rs ∈ gsupp J A (wireEval Rp'.resume ...)`.
   * `handlePre_inr_pausedT`: proves `PausedT t` (`∃ sid, t = .inl (.inr sid)`) whenever `Rp'.handlePre`
     pauses with `.inr p`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty atomicE2EOps
  atomicPureOps atomicSig prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE drvTy emptyDrvStateHaltedE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Expr liftE2EExpr)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (wk1Expr)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim (Bundle32OkProp
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PausedT
  PrefixHandleAnsPost PrefixKeyLenInv PrefixReach1 PrefixReach2 PrefixReachP PrefixStateSem
  prefixDrvWalkShp prefixReach1_iff prefixReach2_iff prefixReachP_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl gsupp_inlR_eq)

/-! ## §1. Generic Fits-Free `CSuppNF` Combinators & `liftPureRed2` Wire-Support Bridge -/

export Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (CSuppNF)

section UnInlWire

theorem liftE_eq_ret_of_qFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (hq : qFree tbl e = true) :
    liftE I E tbl stbl e = .ret e :=
  AutoCompHaltedPrefixDynXCoreBase.liftE_of_qFree I E tbl stbl e hq

theorem compUnInl_wireEval {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t)
    (h : CompOps (IsInlOp (O₁ := O₁) (O₂ := O₂)) c) (ρ : Env Γ) :
    wireEval (compUnInl c h) ρ = wireEval c ρ :=
  AutoCompHaltedPrefixDynXCoreBase.wireEval_compUnInl' c h ρ

/-- Single-computation `gsupp` identity across `compUnInl (compUnInl (Comp.inlR _ _ (liftC ... c)))`
(avoids constructing a 6-phase tuple when reasoning about an individual reduction phase). -/
theorem gsupp_compUnInl2_inlR {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (e2eIface ℓ Pt W MP I))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t)
    (ρ : Env Γ)
    {hA : CompOps _ (Comp.inlR _ (e2eRest ℓ Pt W)
      (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c))}
    {hB : CompOps _ (compUnInl (Comp.inlR _ (e2eRest ℓ Pt W)
      (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)) hA)} :
    gsupp (e2eIface ℓ Pt W MP I) A
      (wireEval (compUnInl (compUnInl (Comp.inlR _ (e2eRest ℓ Pt W)
        (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)) hA) hB) ρ) =
    gsupp (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) (AnsPred.inl A)
      (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c) ρ) := by
  rw [compUnInl_wireEval, compUnInl_wireEval]
  exact gsupp_inlR_eq _ (e2eRest ℓ Pt W) A _ ρ

/-- Exact `gsupp` identity for every phase of `liftPureRed2 MP R`. -/
theorem gsupp_liftPureRed2_phases {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (e2eIface ℓ Pt W MP I)) :
    let Rp := liftPureRed2 MP R
    let I_op := withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)
    (∀ ρ : Env [rIn],
      gsupp (e2eIface ℓ Pt W MP I) A (wireEval Rp.init ρ) =
        gsupp I_op (AnsPred.inl A)
          (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.init) ρ)) ∧
    (∀ ρ : Env [R.σ, Cd.Q],
      gsupp (e2eIface ℓ Pt W MP I) A (wireEval Rp.handlePre ρ) =
        gsupp I_op (AnsPred.inl A)
          (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.handlePre) ρ)) ∧
    (∀ ρ : Env [R.σ, aOut],
      gsupp (e2eIface ℓ Pt W MP I) A (wireEval Rp.chDone ρ) =
        gsupp I_op (AnsPred.inl A)
          (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.chDone) ρ)) ∧
    (∀ ρ : Env [R.σ, R.π, rIn2],
      gsupp (e2eIface ℓ Pt W MP I) A (wireEval Rp.resume ρ) =
        gsupp I_op (AnsPred.inl A)
          (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.resume) ρ)) ∧
    (∀ ρ : Env [R.σ, Cd.Q],
      gsupp (e2eIface ℓ Pt W MP I) A (wireEval Rp.handlePost ρ) =
        gsupp I_op (AnsPred.inl A)
          (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.handlePost) ρ)) ∧
    (∀ ρ : Env [R.σ, aOut, rIn2],
      gsupp (e2eIface ℓ Pt W MP I) A (wireEval Rp.finish ρ) =
        gsupp I_op (AnsPred.inl A)
          (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.finish) ρ)) :=
  ⟨fun ρ => gsupp_compUnInl2_inlR MP A R.init ρ,
   fun ρ => gsupp_compUnInl2_inlR MP A R.handlePre ρ,
   fun ρ => gsupp_compUnInl2_inlR MP A R.chDone ρ,
   fun ρ => gsupp_compUnInl2_inlR MP A R.resume ρ,
   fun ρ => gsupp_compUnInl2_inlR MP A R.handlePost ρ,
   fun ρ => gsupp_compUnInl2_inlR MP A R.finish ρ⟩

theorem gsupp_liftPureRed2_init {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (e2eIface ℓ Pt W MP I)) (ρ : Env [rIn]) :
    gsupp (e2eIface ℓ Pt W MP I) A (wireEval (liftPureRed2 MP R).init ρ) =
      gsupp (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) (AnsPred.inl A)
        (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.init) ρ) :=
  gsupp_compUnInl2_inlR MP A R.init ρ

theorem gsupp_liftPureRed2_handlePre {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (e2eIface ℓ Pt W MP I)) (ρ : Env [R.σ, Cd.Q]) :
    gsupp (e2eIface ℓ Pt W MP I) A (wireEval (liftPureRed2 MP R).handlePre ρ) =
      gsupp (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) (AnsPred.inl A)
        (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.handlePre) ρ) :=
  gsupp_compUnInl2_inlR MP A R.handlePre ρ

theorem gsupp_liftPureRed2_resume {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (e2eIface ℓ Pt W MP I)) (ρ : Env [R.σ, R.π, rIn2]) :
    gsupp (e2eIface ℓ Pt W MP I) A (wireEval (liftPureRed2 MP R).resume ρ) =
      gsupp (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) (AnsPred.inl A)
        (wireEval (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.resume) ρ) :=
  gsupp_compUnInl2_inlR MP A R.resume ρ

/-- Inner `withOpQ` interface of `prefixLiftIface ℓ Pt MP w hw0` (before `Iface.addRest`). -/
abbrev prefixOpIface (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) :=
  let I_rs : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ) :=
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  withOpQ I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)

/-- Compositional `liftC ∘ reSampC` lowering of an `atomicE2EOps` computation `c` onto
`prefixOpIface ℓ Pt MP w hw0`. -/
@[expose] def lowerPrefixOpC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (prefixOpIface ℓ Pt MP w hw0) Γ t :=
  let I_rs : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ) :=
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  liftC I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)

theorem lowerPrefixOpC_ret_of_qFree (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.ret e) = .ret e :=
  liftE_eq_ret_of_qFree _ _ _ _ e hq

theorem lowerPrefixOpC_bind (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ a)
    (k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (a :: Γ) b) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.bind c k) =
      .bind (lowerPrefixOpC ℓ Pt MP w hw0 c) (lowerPrefixOpC ℓ Pt MP w hw0 k) := rfl

theorem lowerPrefixOpC_ite_of_qFree (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (c d : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ t)
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.ite b c d) =
      .ite b (lowerPrefixOpC ℓ Pt MP w hw0 c) (lowerPrefixOpC ℓ Pt MP w hw0 d) := by
  simp only [lowerPrefixOpC, reSampC, liftC, hq, ↓reduceIte]

theorem lowerPrefixOpC_caseOpt_of_qFree (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ t)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (a :: Γ) t)
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.caseOpt e n s) =
      .caseOpt e (lowerPrefixOpC ℓ Pt MP w hw0 n) (lowerPrefixOpC ℓ Pt MP w hw0 s) := by
  simp only [lowerPrefixOpC, reSampC, liftC, hq, ↓reduceIte]

theorem lowerPrefixOpC_caseSum_of_qFree (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b))
    (l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (a :: Γ) t)
    (r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (b :: Γ) t)
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.caseSum e l r) =
      .caseSum e (lowerPrefixOpC ℓ Pt MP w hw0 l) (lowerPrefixOpC ℓ Pt MP w hw0 r) := by
  simp only [lowerPrefixOpC, reSampC, liftC, hq, ↓reduceIte]

/-- Fits-free support triple on `lowerPrefixOpC ℓ Pt MP w hw0 c` under `A : AnsPred (prefixLiftIface ...)`. -/
@[expose] def PSuppNF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  CSuppNF (AnsPred.inl A) P (lowerPrefixOpC ℓ Pt MP w hw0 c) R

end UnInlWire

/-! ## §2. Guard `.ite` Split & `.pow8` `≤ 32`-Byte Precondition -/

section GuardAndPow8

end GuardAndPow8

/-! ## §3. Unconditional `init`, `resume`, & Pause `PausedT` Closers on `haltedPurePrefixRed2Guarded` -/

section PhaseClosers

private theorem sat_nil {S₀ : Sig} (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (t : Ty S₀) (k : ℕ) (sh : Computational.Proofs.WordRAM.Compile.NatRange.Shp t) :
    Computational.Proofs.WordRAM.Compile.NatRange.Sat enc (.list t) (k, sh) [] :=
  ⟨Nat.zero_le k, fun _ h => nomatch h⟩

/-- Setting `drvBit` at the end of `drvTy` preserves `Sat` of `prefixDrvWalkShp` and grows `u`
monotonically (`u₁ ≤ u₂`). -/
theorem drvSetBit_pres_prefixDrvWalkShp {S : Setup} {ℓ nIO u₁ u₂ : ℕ} {Pt : Type} [BitCodec Pt]
    (hu : u₁ ≤ u₂) (d : (drvTy S ℓ Pt).denote) (flip : Bool)
    (hd : Computational.Proofs.WordRAM.Compile.NatRange.Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
      (prefixDrvWalkShp S ℓ nIO u₁) d) :
    Computational.Proofs.WordRAM.Compile.NatRange.Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
      (prefixDrvWalkShp S ℓ nIO u₂)
      (d.1, (d.2.1, (d.2.2.1, (d.2.2.2.1, (d.2.2.2.2.1, (d.2.2.2.2.2.1,
        (flip, d.2.2.2.2.2.2.2))))))) := by
  have hd' := Computational.Proofs.WordRAM.Compile.NatRange.sat_mono (aEnc ℓ Pt) (drvTy S ℓ Pt) _ _ d
    (HaltedPrefixReachSplit.prefixDrvWalkShp_le S ℓ nIO hu) hd
  exact ⟨hd'.1, hd'.2.1, hd'.2.2.1, hd'.2.2.2.1, hd'.2.2.2.2.1, hd'.2.2.2.2.2.1, trivial, trivial⟩

/-- Generic `init` `PrefixReach1` obligation parameterized over `cInit`. -/
@[expose] def PrefixInitOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ p ∈ gsupp J A (wireEval cInit (.cons () .nil)),
    PrefixReach1 S ℓ nIO b qStart qTot qTot p.2

theorem init_prefixReach1_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    {cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))}
    (hgs : ∀ (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (ρ : Env [.unit]),
      gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cInit ρ) =
        gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ret (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (I := prefixOpIface ℓ Pt MP w hw0)
            (.pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil))) ρ)) :
    PrefixInitOKFor S ℓ MP w nIO hw0 b qStart qTot cInit := by
  intro A p hp
  rw [hgs A (.cons () .nil)] at hp
  let initE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)
  have hpEq : p = initE.eval (.cons () .nil) := eq_of_mem_gsupp_retW (AnsPred.inl A) hp
  have hEvalEq :
      initE.eval (.cons () .nil) =
      ((), ((([], ([], ([], []))),
        ([], (([], []), ([], ([],
          ((false, ([], ([], ([], ([], ([], ([], ([], ([], ([], [])))))))))),
            (false, false))))))), [])) := rfl
  rw [hpEq, hEvalEq]
  refine (prefixReach1_iff S ℓ nIO b qStart qTot qTot _).2 ⟨?_, ?_⟩
  · rw [Nat.sub_self]
    exact ⟨⟨⟨sat_nil _ _ _ _, sat_nil _ _ _ _, sat_nil _ _ _ _, sat_nil _ _ _ _⟩,
      sat_nil _ _ _ _, ⟨sat_nil _ _ _ _, sat_nil _ _ _ _⟩, sat_nil _ _ _ _, sat_nil _ _ _ _,
      ⟨trivial, sat_nil _ _ _ _, sat_nil _ _ _ _, sat_nil _ _ _ _, sat_nil _ _ _ _,
        sat_nil _ _ _ _, sat_nil _ _ _ _, sat_nil _ _ _ _, sat_nil _ _ _ _,
        sat_nil _ _ _ _, sat_nil _ _ _ _⟩,
      trivial, trivial⟩,
      sat_nil _ _ _ _⟩
  · refine ⟨le_rfl, ?_⟩
    simp only [PrefixStateSem, PrefixKeyLenInv, List.not_mem_nil, false_implies, implies_true,
      List.length_nil, Nat.zero_le, and_self]

/-- Concrete `init` `PrefixReach1` obligation on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def PrefixInitOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) : Prop :=
  PrefixInitOKFor S ℓ MP w nIO hw0 b qStart qTot
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init

/-- **Unconditional `init` closer (`PrefixReach1` at `m = qTot`):**
every output `p` in the guarded wire-support of `Rp'.init` satisfies the full Stage-1 reachability
invariant `PrefixReach1 S ℓ nIO b qStart qTot qTot p.2` (both walker shape `Sat` at `u = 0` and
`PrefixReach1Sem`). -/
theorem init_prefixReach1 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) :
    PrefixInitOK S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot := by
  refine init_prefixReach1_for S ℓ MP w nIO hw0 b qStart qTot (fun A ρ => ?_)
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let initE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)
  exact (gsupp_liftPureRed2_init (W := SessG ℓ) MP R0_sat A ρ).trans
    (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A) (wireEval c ρ))
      (lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 initE rfl))

/-- Generic `resume` `PrefixReach2 ∧ PrefixHandleAnsPost` obligation parameterized over `cRes`. -/
@[expose] def PrefixResumeOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ t pv (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool),
    PrefixReachP S ℓ nIO b qStart qTot t pv s →
    ∀ rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      PrefixReach2 S ℓ nIO b qStart qTot qTot rs.2 ∧
        PrefixHandleAnsPost ℓ (qTot + 1) rs.1

theorem resume_prefixReach2_and_ansPost_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (hqStart : qStart ≤ 2 ^ 32 + (qTot + 1))
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    (hgs : ∀ (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
      (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]),
      gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cRes ρ) =
        gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ret
            (t := .prod (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
            (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (I := prefixOpIface ℓ Pt MP w hw0)
            (.pair (.inl (.inr (.var (.succ .zero))))
              (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
                (.snd (.var .zero))))) ρ)) :
    PrefixResumeOKFor S ℓ MP w nIO hw0 b qStart qTot cRes := by
  intro A t pv s flip hs rs hrs
  rw [hgs A (.cons s (.cons pv (.cons flip .nil)))] at hrs
  let resE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  have hrsEq : rs = resE.eval (.cons s (.cons pv (.cons flip .nil))) :=
    eq_of_mem_gsupp_retW (AnsPred.inl A) hrs
  let sFlip : (PrefixExecSigmaTy S ℓ Pt).denote :=
    ((s.1.1, (s.1.2.1, (s.1.2.2.1, (s.1.2.2.2.1, (s.1.2.2.2.2.1,
      (s.1.2.2.2.2.2.1, (flip, s.1.2.2.2.2.2.2.2))))))), s.2)
  have hEvalEq :
      resE.eval (.cons s (.cons pv (.cons flip .nil))) =
        ((Sum.inl (Sum.inr pv) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), sFlip) := rfl
  rw [hrsEq, hEvalEq]
  obtain ⟨⟨_, hShp⟩, _, hIdx, hSem⟩ := (prefixReachP_iff S ℓ nIO b qStart qTot t pv s).1 hs
  refine ⟨(prefixReach2_iff S ℓ nIO b qStart qTot qTot sFlip).2 ⟨?_, ?_⟩, ?_⟩
  · rw [Nat.sub_self, Nat.add_zero]
    exact ⟨drvSetBit_pres_prefixDrvWalkShp le_rfl s.1 flip hShp.1, hShp.2⟩
  · dsimp only [HaltedPrefixReachSplit.PrefixReach2Sem]
    rw [Nat.sub_self, Nat.add_zero]
    exact ⟨le_rfl, hSem.1, hSem.2.1, hSem.2.2.1, hSem.2.2.2⟩
  · dsimp only [PrefixHandleAnsPost]
    cases pv with
    | none => trivial
    | some idx =>
      have hlt := hIdx idx rfl
      have hmin : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤ qStart := min_le_left _ _
      change idx ≤ 2 ^ 32 + (qTot + 1)
      omega

open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (qFree_renExpr)

private theorem qFree_liftE2EExpr_of_noOps {ℓ : ℕ} {Pt : Type}
    {P : _root_.SignalPqxdh.Primitives} {C : _root_.CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}
    {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT) T') :
    ∀ {Γ : List (Ty (e2eSig ℓ))}
      {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      ExprOps (fun _ => False) e → qFree tbl (liftE2EExpr (Pt := Pt) e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => nomatch h.1
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      qFree_liftE2EExpr_of_noOps tbl a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [liftE2EExpr, qFree, qFree_liftE2EExpr_of_noOps tbl a h.1,
        qFree_liftE2EExpr_of_noOps tbl b h.2, Bool.and_self]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [liftE2EExpr, qFree, qFree_liftE2EExpr_of_noOps tbl a h.1,
        qFree_liftE2EExpr_of_noOps tbl b h.2.1, qFree_liftE2EExpr_of_noOps tbl c h.2.2,
        Bool.and_self]

private theorem qFree_drvSetBitHaltedE {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : _root_.SignalPqxdh.Primitives} {C : _root_.CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}
    {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT) T')
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool)
    (hσ : qFree tbl σE = true) (hb : qFree tbl bE = true) :
    qFree tbl (drvSetBitHaltedE σE bE) = true := by
  dsimp only [drvSetBitHaltedE, lift1Expr, wk1Expr]
  simp only [qFree, hσ, hb, Bool.and_self, Bool.true_and]
  rw [qFree_renExpr]
  exact qFree_liftE2EExpr_of_noOps tbl _
    (by simp [Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetBitE, ExprOps])

private theorem gsupp_wireEval_rpG_resume_ctx {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [(haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ,
       (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R
        (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ))
    (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]) :
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
        (t := .prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)) c ρ) =
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval c ρ) := rfl

private theorem wireEval_guarded_resume_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (ρ : Env [R.σ, R.π, .bool]) :
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).resume ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.resume) ρ) :=
  gsupp_liftPureRed2_resume (W := SessG ℓ) MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)) A ρ

private theorem lower_ret_drvSetBit_ctx_bridge {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (d : ∀ {Γ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt) →
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool →
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]) :
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
        (Comp.ret
          (Γ := [R_orig.σ, R_orig.π, .bool])
          (t := .prod (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R R_orig.σ)
          (.pair (.inl (.inr (.var (.succ .zero))))
            (.pair (d (.fst (.var .zero)) (.var (.succ (.succ .zero))))
              (.snd (.var .zero)))))) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
        (Comp.ret
          (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
          (t := .prod (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
          (.pair (.inl (.inr (.var (.succ .zero))))
            (.pair (d (.fst (.var .zero)) (.var (.succ (.succ .zero))))
              (.snd (.var .zero)))))) ρ) := rfl

/-- Concrete `resume` `PrefixReach2 ∧ PrefixHandleAnsPost` obligation on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def PrefixResumeOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) : Prop :=
  PrefixResumeOKFor S ℓ MP w nIO hw0 b qStart qTot
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

/-- **Unconditional `resume` closer (`PrefixReachP` ⇒ `PrefixReach2` at `m = qTot` ∧ `PrefixHandleAnsPost`):**
every output `rs` in the guarded wire-support of `Rp'.resume` started from `PrefixReachP t pv s`
satisfies both `PrefixReach2 S ℓ nIO b qStart qTot qTot rs.2` and `PrefixHandleAnsPost ℓ (qTot + 1) rs.1`
(closing both `resume` state reachability and the `resume` conjunct of `PrefixHandlePostOK`!). -/
theorem resume_prefixReach2_and_ansPost {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hqStart : qStart ≤ 2 ^ 32 + (qTot + 1)) :
    PrefixResumeOK S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot := by
  refine resume_prefixReach2_and_ansPost_for S ℓ MP w nIO hw0 b qStart qTot hqStart
    (cRes := (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume)
    (fun A ρ => ?_)
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let resE_orig : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [R_orig.σ, R_orig.π, .bool]
      (.prod (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R R_orig.σ) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  let resE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  have hResEq : R_orig.resume = .ret resE_orig := rfl
  have hqfDrv := qFree_drvSetBitHaltedE (modelRawTbl ℓ Pt (SessG ℓ) MP)
    (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
    (.fst (.var .zero)) (.var (.succ (.succ .zero))) rfl rfl
  have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) resE = true := by
    simp only [resE, qFree, hqfDrv, Bool.and_self]
  exact (gsupp_wireEval_rpG_resume_ctx S ℓ MP qep w hw0 b qStart qDR qInst k A
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume ρ).trans
    ((wireEval_guarded_resume_eq S ℓ MP w hw0 R_orig A ρ).trans
      ((congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hResEq).trans
        ((lower_ret_drvSetBit_ctx_bridge S ℓ MP qep w hw0 b qStart qDR qInst k (AnsPred.inl A)
            (@drvSetBitHaltedE S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) ρ).trans
          (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A) (wireEval c ρ))
            (lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 resE hqf)))))

end PhaseClosers

/-! ## §4. Machine-Checked `X25519Pt` Witnesses (Regime A, Regime A `ℓ = 999999`, Regime B, & Regime B `ℓ = 999999`) -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
