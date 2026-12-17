/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.FsSim2Base

/-!
# Guarded 2-Stage Prefix `init` / `chDone` / `resume` Closers & Invariants (`HaltedPrefixGuardedInit`)

Untrusted, proofs only (`Computational/Proofs/`). Auxiliary state invariants (`PrefixDrKeyLen32`,
`PrefixKiRespStInv`, `PrefixPreInstLen`, `emptyPrefixState`, `drvFlipState`, `DrvFlipPres`,
`PrefixStdInv`) and concrete `init`, `chDone`, and `resume` `gsupp` + invariant-carrying closers
on `haltedPurePrefixRed2Guarded`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Env Expr TwoStageCostedReduction Ty atomicE2EOps atomicPureOps
  atomicSig e2eSessionTargetIface prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE drvTy emptyDrvStateHaltedE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Expr liftE2EExpr)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eKeyIndStateTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftRen liftTy renExpr wk1Expr)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
  (guardPurePrefixRed2 haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp
  (PrefixKeyLenAndClamps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PrefixInitOKFor
  PrefixResumeOKFor gsupp_liftPureRed2_init gsupp_liftPureRed2_resume init_prefixReach1
  lowerPrefixOpC lowerPrefixOpC_ret_of_qFree prefixOpIface resume_prefixReach2_and_ansPost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixKeyLenInv PrefixReach1 PrefixReach1Sem PrefixReach2 PrefixReach2Sem PrefixReachP
  PrefixStateSem prefixReach1_iff prefixReach2_iff prefixReachShp_le prefixStateSem_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)

local macro "PfxRed2" S:term:max ℓ:term:max Pt:term:max MP:term:max : term =>
  `(TwoStageCostedReduction
    (atomicE2EOps $ℓ ($MP).P ($MP).sp.C ($MP).sp.K ($MP).sp.decT ($MP).sp.encT)
    (e2eSessionTargetIface $ℓ $Pt) (bhTargetGameSpec $S $ℓ (BitVec 512))
    (e2eTargetGameCodec $S $ℓ $Pt) .unit .unit .bool (prefixCtxT (ℓ := $ℓ) (Pt := $Pt))
    .bool .bool)

local macro "PfxInitC" S:term:max ℓ:term:max Pt:term:max MP:term:max w:term:max hw0:term:max : term =>
  `(Comp (atomicPureOps $ℓ $Pt) (prefixLiftIface $ℓ $Pt $MP $w $hw0)
    [.unit] (.prod .unit (PrefixExecSigmaTy $S $ℓ $Pt)))

local macro "PfxResC" S:term:max ℓ:term:max Pt:term:max MP:term:max w:term:max hw0:term:max : term =>
  `(Comp (atomicPureOps $ℓ $Pt) (prefixLiftIface $ℓ $Pt $MP $w $hw0)
    [PrefixExecSigmaTy $S $ℓ $Pt, .opt .nat, .bool]
    (.prod (e2eTargetGameCodecSat $S $ℓ $Pt $w).R (PrefixExecSigmaTy $S $ℓ $Pt)))

section PhaseClosers

/-- Tight `≤ 32`-byte bound on `(rk, (ck, pk))` of a `DRKey` tuple. -/
@[expose] def PrefixDrKeyLen32 (dk : List UInt8 × (List UInt8 × List UInt8)) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- Secret-key and `DRKey` `≤ 32`-byte invariant on `drvSt`. -/
@[expose] def PrefixKiRespStInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 32) ∧
    (∀ b ∈ st.2.2.1, b.2.1.length ≤ 32) ∧
    (∀ s ∈ st.2.2.2.2.1,
      PrefixDrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      PrefixDrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
    (∀ r ∈ st.2.2.2.2.2.1,
      PrefixDrKeyLen32 r.2.2.2.2.2.2.2.1 ∧
      PrefixDrKeyLen32 r.2.2.2.2.2.2.2.2.1)

/-- Stage-1 pre-pause `insts` length invariant (`k < nInst → s.1.2.2.2.1.length ≤ k`). -/
@[expose] def PrefixPreInstLen {S : Setup} {ℓ : ℕ} {Pt : Type} (k nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  k < nInst → s.1.2.2.2.1.length ≤ k

/-- Concrete empty state produced by `emptyDrvStateHaltedE (.bool false)` paired with `[]`. -/
@[expose] def emptyPrefixState (S : Setup) (ℓ : ℕ) (Pt : Type) :
    (PrefixExecSigmaTy S ℓ Pt).denote :=
  ((([], ([], ([], []))),
    ([], (([], []), ([], ([],
      ((false, ([], ([], ([], ([], ([], ([], ([], ([], ([], [])))))))))),
        (false, false))))))), [])

/-- State update performed by `drvSetBitHaltedE (.fst .v0) .v2` in `resume`. -/
@[expose] def drvFlipState {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool) :
    (PrefixExecSigmaTy S ℓ Pt).denote :=
  ((s.1.1, (s.1.2.1, (s.1.2.2.1, (s.1.2.2.2.1, (s.1.2.2.2.2.1,
    (s.1.2.2.2.2.2.1, (flip, s.1.2.2.2.2.2.2.2))))))), s.2)

/-- Predicate asserting that a state invariant `R` is preserved when `resume` sets `drvBit := flip`. -/
@[expose] def DrvFlipPres {S : Setup} {ℓ : ℕ} {Pt : Type}
    (R : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  ∀ s flip, R s → R (drvFlipState s flip)

theorem prefixKeyLenAndClamps_of_stateSem {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart u : ℕ}
    {Pt : Type} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : PrefixStateSem S ℓ b qStart u s) :
    PrefixKeyLenAndClamps (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) s :=
  ⟨h.1, h.2.2.1⟩

theorem emptyPrefixState_kindGsInv (S : Setup) (ℓ : ℕ) (Pt : Type) :
    KindGsInv S ℓ (emptyPrefixState S ℓ Pt) :=
  fun _ hd => nomatch hd

theorem emptyPrefixState_preInstLen (S : Setup) (ℓ k nInst : ℕ) (Pt : Type) :
    PrefixPreInstLen k nInst (emptyPrefixState S ℓ Pt) :=
  fun _ => Nat.zero_le k

theorem emptyPrefixState_keyLenInv (S : Setup) (ℓ : ℕ) (Pt : Type) :
    PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (emptyPrefixState S ℓ Pt).1.2.2.2.2.2.1 := by
  simp only [emptyPrefixState, PrefixKeyLenInv, List.not_mem_nil, false_implies, implies_true,
    and_self]

theorem emptyPrefixState_kiRespStInv (S : Setup) (ℓ : ℕ) (Pt : Type) :
    PrefixKiRespStInv (S := S) (ℓ := ℓ) (Pt := Pt) (emptyPrefixState S ℓ Pt).1.2.2.2.2.2.1 := by
  simp only [emptyPrefixState, PrefixKiRespStInv, List.not_mem_nil, false_implies, implies_true,
    and_self]

theorem emptyPrefixState_keyLenAndClamps (S : Setup) (ℓ nInst : ℕ) (Pt : Type) :
    PrefixKeyLenAndClamps nInst (emptyPrefixState S ℓ Pt) :=
  ⟨emptyPrefixState_keyLenInv S ℓ Pt, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem DrvFlipPres.and {S : Setup} {ℓ : ℕ} {Pt : Type}
    {R₁ R₂ : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    (h₁ : DrvFlipPres R₁) (h₂ : DrvFlipPres R₂) :
    DrvFlipPres (fun s => R₁ s ∧ R₂ s) :=
  fun s flip h => ⟨h₁ s flip h.1, h₂ s flip h.2⟩

theorem drvFlipPres_kindGsInv (S : Setup) (ℓ : ℕ) {Pt : Type} :
    DrvFlipPres (KindGsInv S ℓ (Pt := Pt)) :=
  fun _ _ h => h

theorem drvFlipPres_drvSt {S : Setup} {ℓ : ℕ} {Pt : Type}
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) :
    DrvFlipPres (S := S) (ℓ := ℓ) (Pt := Pt) (fun s => R_st s.1.2.2.2.2.2.1) :=
  fun _ _ h => h

theorem drvFlipPres_keyLenAndClamps {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ) :
    DrvFlipPres (PrefixKeyLenAndClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst) :=
  fun _ _ h => h

/-- Combined standard global state invariant `KindGsInv S ℓ ∧ PrefixKeyLenAndClamps nInst ∧ R_st drvSt`. -/
@[expose] def PrefixStdInv (S : Setup) (ℓ nInst : ℕ) {Pt : Type}
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  KindGsInv S ℓ s ∧ PrefixKeyLenAndClamps nInst s ∧ R_st s.1.2.2.2.2.2.1

theorem emptyPrefixState_stdInv (S : Setup) (ℓ nInst : ℕ) {Pt : Type}
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (h0 : R_st (emptyPrefixState S ℓ Pt).1.2.2.2.2.2.1) :
    PrefixStdInv S ℓ nInst R_st (emptyPrefixState S ℓ Pt) :=
  ⟨emptyPrefixState_kindGsInv S ℓ Pt, emptyPrefixState_keyLenAndClamps S ℓ nInst Pt, h0⟩

theorem drvFlipPres_stdInv (S : Setup) (ℓ nInst : ℕ) {Pt : Type}
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) :
    DrvFlipPres (PrefixStdInv S ℓ nInst R_st) :=
  (drvFlipPres_kindGsInv S ℓ).and
    ((drvFlipPres_keyLenAndClamps nInst).and (drvFlipPres_drvSt R_st))

private theorem mem_gsupp_retW_iff {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T} (A : AnsPred I)
    {Γ : List (_root_.ReductionDsl.Ty S₀)} {t : _root_.ReductionDsl.Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) (x : t.denote) :
    x ∈ gsupp I A (wireEval (.ret e) ρ) ↔ x = e.eval ρ :=
  ⟨eq_of_mem_gsupp_retW A, fun h => by subst h; simp [wireEval, gsupp]⟩

/-- Generic `init` `gsupp` output-characterization predicate over `cInit`. -/
@[expose] def PrefixInitEqFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (cInit : PfxInitC S ℓ Pt MP w hw0) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ out ∈ gsupp J A (wireEval cInit (.cons () .nil)),
    out = ((), emptyPrefixState S ℓ Pt)

/-- Exact `↔` `init` `gsupp` characterization over `cInit`. -/
@[expose] def PrefixInitIffFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (cInit : PfxInitC S ℓ Pt MP w hw0) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ out,
    out ∈ gsupp J A (wireEval cInit (.cons () .nil)) ↔ out = ((), emptyPrefixState S ℓ Pt)

private theorem wireEval_guarded_init_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R : PfxRed2 S ℓ Pt MP) (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (ρ : Env [.unit]) :
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).init ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.init) ρ) :=
  gsupp_liftPureRed2_init (W := SessG ℓ) MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)) A ρ

private theorem lower_ret_init_ctx_bridge {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (d : ∀ {Γ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool →
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env [.unit]) :
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0 (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
      (Comp.ret (Γ := [.unit]) (t := .prod .unit R_orig.σ)
        (.pair .unit (.pair (d (.bool false)) .nil)))) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0 (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
      (Comp.ret (Γ := [.unit]) (t := .prod .unit (PrefixExecSigmaTy S ℓ Pt))
        (.pair .unit (.pair (d (.bool false)) .nil)))) ρ) := rfl

private theorem init_gsupp_iff_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {cInit : PfxInitC S ℓ Pt MP w hw0}
    (hgs : ∀ (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (ρ : Env [.unit]),
      gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cInit ρ) =
        gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ret (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (I := prefixOpIface ℓ Pt MP w hw0)
            (.pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil))) ρ)) :
    PrefixInitIffFor S ℓ MP w hw0 cInit := by
  intro A out; rw [hgs A (.cons () .nil)]
  let initE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)
  exact (mem_gsupp_retW_iff (AnsPred.inl A) initE (.cons () .nil) out)

private theorem prefixInitEqFor_of_iff {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {cInit : PfxInitC S ℓ Pt MP w hw0} (hIff : PrefixInitIffFor S ℓ MP w hw0 cInit) :
    PrefixInitEqFor S ℓ MP w hw0 cInit :=
  fun A out hout => (hIff A out).1 hout

@[expose] def GuardedPrefixInitIff {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) : Prop :=
  PrefixInitIffFor S ℓ MP w hw0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init

/-- Concrete `init` `gsupp` output-characterization on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixInitEq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) : Prop :=
  PrefixInitEqFor S ℓ MP w hw0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init

theorem guarded_init_gsupp_iff_empty {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    GuardedPrefixInitIff S ℓ MP qep w hw0 b qStart qDR qInst k := by
  refine init_gsupp_iff_for S ℓ MP w hw0 (fun A0 ρ => ?_)
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let initE_orig : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.unit] (.prod .unit R_orig.σ) :=
    .pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)
  let initE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)
  have hInitEq : R_orig.init = .ret initE_orig := rfl
  exact (wireEval_guarded_init_eq S ℓ MP w hw0 R_orig A0 ρ).trans
    ((congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A0)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hInitEq).trans
      ((lower_ret_init_ctx_bridge S ℓ MP qep w hw0 b qStart qDR qInst k (AnsPred.inl A0)
          (@emptyDrvStateHaltedE S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) ρ).trans
        (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A0) (wireEval c ρ))
          (lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 initE rfl))))

theorem guarded_init_gsupp_eq_empty {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    GuardedPrefixInitEq S ℓ MP qep w hw0 b qStart qDR qInst k :=
  prefixInitEqFor_of_iff S ℓ MP w hw0
    (guarded_init_gsupp_iff_empty S ℓ MP qep w hw0 b qStart qDR qInst k)

/-- Generic invariant-carrying `init` obligation over `cInit`. -/
@[expose] def PrefixInitInvOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cInit : PfxInitC S ℓ Pt MP w hw0) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ out ∈ gsupp J A (wireEval cInit (.cons () .nil)),
    PrefixReach1 S ℓ nIO b qStart qTot qTot out.2 ∧ R_all out.2 ∧ R_pre out.2

/-- Concrete invariant-carrying `init` obligation on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixInitInvOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  PrefixInitInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all R_pre
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init

private theorem init_reach1_with_inv_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    {R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop} {cInit : PfxInitC S ℓ Pt MP w hw0}
    (hR0 : R_all (emptyPrefixState S ℓ Pt)) (hPre0 : R_pre (emptyPrefixState S ℓ Pt))
    (hReach0 : PrefixInitOKFor S ℓ MP w nIO hw0 b qStart qTot cInit)
    (hEq0 : PrefixInitEqFor S ℓ MP w hw0 cInit) :
    PrefixInitInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all R_pre cInit := by
  intro A out hout
  have hReach := hReach0 A out hout
  have hEq := hEq0 A out hout
  rw [hEq] at hReach ⊢; exact ⟨hReach, hR0, hPre0⟩

/-- Invariant-carrying `init` closer on `haltedPurePrefixRed2Guarded`. -/
theorem guarded_init_reach1_with_inv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    {R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    (hR0 : R_all (emptyPrefixState S ℓ Pt))
    (hPre0 : R_pre (emptyPrefixState S ℓ Pt)) :
    GuardedPrefixInitInvOK S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot R_all R_pre :=
  init_reach1_with_inv_for S ℓ MP w nIO hw0 b qStart qTot hR0 hPre0
    (init_prefixReach1 S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot)
    (guarded_init_gsupp_eq_empty S ℓ MP qep w hw0 b qStart qDR qInst k)

/-- Stage-1 → Stage-2 `chDone` semantic transition (`PrefixReach1Sem m s → PrefixReach2Sem qTot s`). -/
theorem chDone_reach1Sem_to_reach2Sem {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {Pt : Type} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (_hm : m ≤ qTot) (hs : PrefixReach1Sem S ℓ b qStart qTot m s) :
    PrefixReach2Sem S ℓ b qStart qTot qTot s :=
  ⟨le_rfl, prefixStateSem_mono (by omega : qTot - m ≤ qTot + 1 + (qTot - qTot)) hs.2⟩

/-- Stage-1 → Stage-2 `chDone` full reachability transition (`PrefixReach1 m s → PrefixReach2 qTot s`). -/
theorem chDone_reach1_to_reach2 {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {Pt : Type} [BitCodec Pt] {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m ≤ qTot) (hs : PrefixReach1 S ℓ nIO b qStart qTot m s) :
    PrefixReach2 S ℓ nIO b qStart qTot qTot s := by
  obtain ⟨hShp, hSem⟩ := (prefixReach1_iff S ℓ nIO b qStart qTot m s).1 hs
  exact (prefixReach2_iff S ℓ nIO b qStart qTot qTot s).2
    ⟨sat_mono (aEnc ℓ Pt) _ _ _ s
       (prefixReachShp_le S ℓ nIO (by omega : qTot - m ≤ qTot + 1 + (qTot - qTot))) hShp,
     chDone_reach1Sem_to_reach2Sem hm hSem⟩

/-- Stage-1 → Stage-2 `chDone` invariant-carrying transition: preserves `R_all` on unchanged `s`. -/
theorem chDone_reach1_to_reach2_with_inv {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget}
    {qStart qTot m : ℕ} {Pt : Type} [BitCodec Pt]
    {R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m ≤ qTot)
    (hs : PrefixReach1 S ℓ nIO b qStart qTot m s ∧ R_all s ∧ R_pre s) :
    PrefixReach2 S ℓ nIO b qStart qTot qTot s ∧ R_all s :=
  ⟨chDone_reach1_to_reach2 hm hs.1, hs.2.1⟩

/-- Generic `resume` `gsupp` output-characterization predicate over `cRes`. -/
@[expose] def PrefixResumeEqFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (cRes : PfxResC S ℓ Pt MP w hw0) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (pv : Option ℕ) (flip : Bool),
    ∀ rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      rs = ((Sum.inl (Sum.inr pv) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote),
        drvFlipState s flip)

/-- Exact `↔` `resume` `gsupp` characterization over `cRes`. -/
@[expose] def PrefixResumeIffFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (cRes : PfxResC S ℓ Pt MP w hw0) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (pv : Option ℕ) (flip : Bool) rs,
    rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))) ↔
      rs = ((Sum.inl (Sum.inr pv) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote),
        drvFlipState s flip)

private theorem wireEval_guarded_resume_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R : PfxRed2 S ℓ Pt MP) (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (ρ : Env [R.σ, R.π, .bool]) :
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).resume ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.resume) ρ) :=
  gsupp_liftPureRed2_resume (W := SessG ℓ) MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)) A ρ

private theorem gsupp_wireEval_rpG_resume_ctx {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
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

private theorem lower_ret_drvSetBit_ctx_bridge {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (d : ∀ {Γ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt) →
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool →
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]) :
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0 (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
      (Comp.ret (Γ := [R_orig.σ, R_orig.π, .bool])
        (t := .prod (e2eTargetGameCodec S ℓ Pt).R R_orig.σ)
        (.pair (.inl (.inr (.var (.succ .zero))))
          (.pair (d (.fst (.var .zero)) (.var (.succ (.succ .zero))))
            (.snd (.var .zero)))))) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0 (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
      (Comp.ret (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
        (t := .prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
        (.pair (.inl (.inr (.var (.succ .zero))))
          (.pair (d (.fst (.var .zero)) (.var (.succ (.succ .zero))))
            (.snd (.var .zero)))))) ρ) := rfl

private theorem resume_gsupp_iff_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {cRes : PfxResC S ℓ Pt MP w hw0}
    (hgs : ∀ (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
      (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]),
      gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cRes ρ) =
        gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ret
            (t := .prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
            (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (I := prefixOpIface ℓ Pt MP w hw0)
            (.pair (.inl (.inr (.var (.succ .zero))))
              (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
                (.snd (.var .zero))))) ρ)) :
    PrefixResumeIffFor S ℓ MP w hw0 cRes := by
  intro A s pv flip rs; rw [hgs A (.cons s (.cons pv (.cons flip .nil)))]
  let resE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  exact mem_gsupp_retW_iff (AnsPred.inl A) resE (.cons s (.cons pv (.cons flip .nil))) rs

private theorem prefixResumeEqFor_of_iff {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {cRes : PfxResC S ℓ Pt MP w hw0} (hIff : PrefixResumeIffFor S ℓ MP w hw0 cRes) :
    PrefixResumeEqFor S ℓ MP w hw0 cRes :=
  fun A s pv flip rs hrs => (hIff A s pv flip rs).1 hrs

@[expose] def GuardedPrefixResumeIff {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) : Prop :=
  PrefixResumeIffFor S ℓ MP w hw0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

/-- Concrete `Rp'.resume` `gsupp` output-characterization on `haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixResumeEq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) : Prop :=
  PrefixResumeEqFor S ℓ MP w hw0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

theorem guarded_resume_gsupp_iff_flip {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    GuardedPrefixResumeIff S ℓ MP qep w hw0 b qStart qDR qInst k := by
  refine resume_gsupp_iff_for S ℓ MP w hw0 (fun A0 ρ => ?_)
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let resE_orig : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [R_orig.σ, R_orig.π, .bool] (.prod (e2eTargetGameCodec S ℓ Pt).R R_orig.σ) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  let resE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  have hResEq : R_orig.resume = .ret resE_orig := rfl
  have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) resE = true := by
    simp only [resE, drvSetBitHaltedE, drvSetBitE, lift1Expr, wk1Expr, renExpr, liftE2EExpr,
      liftRen, qFree, Bool.and_self]
  exact (gsupp_wireEval_rpG_resume_ctx S ℓ MP qep w hw0 b qStart qDR qInst k A0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume ρ).trans
    ((wireEval_guarded_resume_eq S ℓ MP w hw0 R_orig A0 ρ).trans
      ((congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A0)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hResEq).trans
        ((lower_ret_drvSetBit_ctx_bridge S ℓ MP qep w hw0 b qStart qDR qInst k (AnsPred.inl A0)
            (@drvSetBitHaltedE S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) ρ).trans
          (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A0) (wireEval c ρ))
            (lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 resE hqf)))))

/-- Concrete `Rp'.resume` `gsupp` closer on `haltedPurePrefixRed2Guarded`. -/
theorem guarded_resume_gsupp_eq_flip {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    GuardedPrefixResumeEq S ℓ MP qep w hw0 b qStart qDR qInst k :=
  prefixResumeEqFor_of_iff S ℓ MP w hw0
    (guarded_resume_gsupp_iff_flip S ℓ MP qep w hw0 b qStart qDR qInst k)

/-- Generic invariant-carrying `resume` (`t`-indexed) obligation over `cRes`. -/
@[expose] def PrefixResumeInvOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cRes : PfxResC S ℓ Pt MP w hw0) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ t pv (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool),
    PrefixReachP S ℓ nIO b qStart qTot t pv s ∧ R_all s →
    ∀ rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      (PrefixReach2 S ℓ nIO b qStart qTot qTot rs.2 ∧ R_all rs.2) ∧
        PrefixHandleAnsPost ℓ (qTot + 1) rs.1

/-- Generic invariant-carrying `resume` (`∃ t`-packaged) obligation over `cRes`. -/
@[expose] def PrefixResumeInvExOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cRes : PfxResC S ℓ Pt MP w hw0) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ pv (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool),
    ((∃ t₀, PrefixReachP S ℓ nIO b qStart qTot t₀ pv s) ∧ R_all s) →
    ∀ rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      (PrefixReach2 S ℓ nIO b qStart qTot qTot rs.2 ∧ R_all rs.2) ∧
        PrefixHandleAnsPost ℓ (qTot + 1) rs.1

/-- Concrete invariant-carrying `resume` (`t`-indexed) obligation on `Rp'`. -/
@[expose] def GuardedPrefixResumeInvOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  PrefixResumeInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

/-- Concrete invariant-carrying `resume` (`∃ t`-packaged) obligation on `Rp'`. -/
@[expose] def GuardedPrefixResumeInvExOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  PrefixResumeInvExOKFor S ℓ MP w nIO hw0 b qStart qTot R_all
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

private theorem resume_reach2_and_ansPost_with_inv_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    {R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop} {cRes : PfxResC S ℓ Pt MP w hw0}
    (hFlip : DrvFlipPres R_all)
    (hRes0 : PrefixResumeOKFor S ℓ MP w nIO hw0 b qStart qTot cRes)
    (hEq0 : PrefixResumeEqFor S ℓ MP w hw0 cRes) :
    PrefixResumeInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all cRes := by
  intro A t pv s flip hs rs hrs
  obtain ⟨hR2, hAns⟩ := hRes0 A t pv s flip hs.1 rs hrs
  have hEq := hEq0 A s pv flip rs hrs
  refine ⟨⟨hR2, ?_⟩, hAns⟩
  rw [hEq]; exact hFlip s flip hs.2

private theorem resume_reach2_and_ansPost_with_inv_ex_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    {R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop} {cRes : PfxResC S ℓ Pt MP w hw0}
    (hMain : PrefixResumeInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all cRes) :
    PrefixResumeInvExOKFor S ℓ MP w nIO hw0 b qStart qTot R_all cRes :=
  fun A pv s flip ⟨⟨t₀, ht₀⟩, hR⟩ rs hrs => hMain A t₀ pv s flip ⟨ht₀, hR⟩ rs hrs

/-- Invariant-carrying `resume` closer (`t`-indexed `PrefixReachP`) on `Rp'`. -/
theorem guarded_resume_reach2_and_ansPost_with_inv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hqStart : qStart ≤ 2 ^ 32 + (qTot + 1))
    {R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop} (hFlip : DrvFlipPres R_all) :
    GuardedPrefixResumeInvOK S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot R_all :=
  resume_reach2_and_ansPost_with_inv_for S ℓ MP w nIO hw0 b qStart qTot hFlip
    (resume_prefixReach2_and_ansPost S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot hqStart)
    (guarded_resume_gsupp_eq_flip S ℓ MP qep w hw0 b qStart qDR qInst k)

/-- Invariant-carrying `resume` closer (`∃ t`-packaged) on `Rp'`. -/
theorem guarded_resume_reach2_and_ansPost_with_inv_ex {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hqStart : qStart ≤ 2 ^ 32 + (qTot + 1))
    {R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop} (hFlip : DrvFlipPres R_all) :
    GuardedPrefixResumeInvExOK S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot R_all :=
  resume_reach2_and_ansPost_with_inv_ex_for S ℓ MP w nIO hw0 b qStart qTot
    (guarded_resume_reach2_and_ansPost_with_inv S ℓ MP qep w nIO hw0
      b qStart qDR qInst k qTot hqStart hFlip)

end PhaseClosers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
