/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import (redsHalted)
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind  -- proof-setup: allow-public-import (onlineClampedBudget)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem  -- proof-setup: allow-public-import (`RecvAnsWF`, `KindAnsSemSm` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core  -- proof-setup: allow-public-import (KindAnsSemH)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import (statements mention the residual's phase predicates)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst  -- proof-setup: allow-public-import (statements mention kindNatRC / kindInvN / kindReach / cInitK ...)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import (`stepGenC` walk vocabulary in exported statements)

/-!
# #66 P6 Obligations & Step Answer Parts (`HaltedKindP6Obligations`)

Untrusted, proofs only. Named standalone `Prop`s for the `HaltedKindRedCodeResidualWide`
conjuncts that `HaltedKindP6Close` takes as hypotheses, `KindP6Obligations`, and the
`KindAnsSemSm` / `KindStepAnsReachSem` answer-side step-walk lemmas (consolidated from
`HaltedKindStepAnsParts`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations

open scoped BigOperators
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMSnapshot RAMWordWindow ansBudgetSum stepFuel)
open _root_.ReductionDsl (Env Ty atomicSig e2eKeyIndTargetIface keyIndRdec)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup keyIndSpec)
open CryptoVerification.E2E (bhQueryKind e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs bhGame kindWire modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC
  haltedStepLocalSmGenC_cost haltedStepLocalSmGenC_eval haltedStepLocalSmGenC_queries
  haltedStepLocalSmGenC_size haltedStepLocalSmCost haltedStepLocalSmCost_le haltedStepLocalSmSize
  haltedStepLocalSmSize_le)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE finishStartSpkHaltedClampedE)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp numRegs wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (KindAnsSemSm KindReachSem
  RecvAnsWF appLiftPrep_inl_ansSem kindReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF KSuppNF
  KSuppNF.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (KindAnsSemH fsCtx stCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindStepRelCanon
  RAMPhaseMPrimCountAt mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (cFinK cInitK cStepKK
  kindF0 kindF1 kindNatRC wFinK wInitK wStepKK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindInvN kindQTot
  kindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach ghostSnapWFW_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (armCtx finRetE inlRetE
  prepE stOps stepCtx stepOutT topE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)

section P6Defs
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

set_option hygiene false in
local notation "qDR0" => ∑ i ∈ Finset.range qStart, qs i
set_option hygiene false in
local notation "qInst0" => Finset.sup (Finset.range qStart) qs
set_option hygiene false in
local notation "nIO0" => sessionIOBound ℓ qep n
set_option hygiene false in
local notation "MPa0" => mpArgsOfBundle MP
set_option hygiene false in
local notation "qTot0" => kindQTot b qStart qs
set_option hygiene false in
local notation "J0" => compKindIface S ℓ Pt MPa0 w (hwPos hWin)
set_option hygiene false in
local notation "Rk0" => haltedPureKindRedSat S ℓ MPa0 qep w hWin b qStart qDR0 qInst0
set_option hygiene false in
local notation "E0" => compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
set_option hygiene false in
local notation "EC0" => concreteExtCodeC (compKindSampCode S ℓ Pt MPa0 w (hwPos hWin)) qcs.qc
set_option hygiene false in
local notation "rc0" => kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
set_option hygiene false in
local notation "Inv0" => kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
set_option hygiene false in
local notation "Reach0" => kindReach S ℓ MP qep w n hWin b qStart qs
set_option hygiene false in
local notation "WChal0" => MPrimGA ℓ Pt + keyIndSpec S
set_option hygiene false in
local notation "ansChal0" => ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
set_option hygiene false in
local notation "Cd0" => e2eTargetGameCodecSat S ℓ Pt w
set_option hygiene false in
local notation "A170" => compKindAnsPred S ℓ Pt MPa0 w (hwPos hWin) (2 ^ 17)

@[expose] def KindInitDesSerOK : Prop :=
  let ws := kindWire S ℓ Pt
  DesSerOK J0 w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) (rc0).init
    (compilePhase w E0 EC0 (rc0).init (Rk0).init) (compLen E0 EC0 (Rk0).init)
    (35 * (Rk0).init.cost + (rc0).init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
    (.prod .unit (Rk0).σ) (.cons () .nil : Env [.unit]) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv0 qTot0 p.2 q.2)

@[expose] def KindFinDesSerOKG : Prop :=
  let ws := kindWire S ℓ Pt
  ∀ m snap s bOut, m ≤ qTot0 → Inv0 m snap s → Reach0 m s →
    DesSerOKG J0 w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A (rc0).fin
      (compilePhase w E0 EC0 (rc0).fin (Rk0).finish) (compLen E0 EC0 (Rk0).finish)
      (35 * (Rk0).finish.cost + (rc0).fin.xMax) snap (ws.cAOut.encode bOut) (Rk0).finish
      (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o)

@[expose] def kindRBase : OracleRAMTransducer :=
  withKindFuels (compileRedB 35 w E0 EC0 Rk0 rc0)
    [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b]

@[expose] def kindSR : ℕ :=
  2 * (modelRAMTime S ℓ qep b qStart qs nIO0 + modelRAMTimeByKind S ℓ qep b qStart qs nIO0) +
    nIO0 + 2

@[expose] def kindQBufOK : ℕ → List Bool → Prop := fun _ qbs =>
  match qbs with
  | false :: _ => True
  | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq

@[expose] def KindPhasesHaltInit : Prop :=
  let R_base := kindRBase S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let S_R := kindSR S ℓ qep n b qStart qs
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  RAMPhaseHaltsStepAt WChal0 w R_base.initP R_base.tInit R_base.tInit S_R ansChal0 memOK
      (fun _ snap₀ => ∃ s₀, Inv0 qTot0 snap₀ s₀ ∧ Reach0 qTot0 s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere WChal0 w (kindQBufOK S) R_base.initP R_base.tInit ansChal0
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimCountAt WChal0 w R_base.initP R_base.tInit (cInitK S ℓ MP qep b qStart qs) ansChal0
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt WChal0 w R_base.initP R_base.tInit (wInitK S ℓ MP qep b qStart qs) ansChal0
      (RAMSnapshot.empty numRegs) (BitCodec.encode ())

@[expose] def KindPhasesHaltStep : Prop :=
  let R_base := kindRBase S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let S_R := kindSR S ℓ qep n b qStart qs
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  ∀ m snap s (gq : (BhGA S ℓ).Domain),
    m < qTot0 → Inv0 (m + 1) snap s → Reach0 (m + 1) s →
    (BitCodec.encode gq).length ≤ nIO0 → memOK snap.touched →
    let tH := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
    let ki := bhQueryKind gq
    RAMPhaseHaltsStepAt WChal0 w R_base.handleP tH tH S_R ansChal0 memOK
      (fun outBits snap' =>
        outBits ≠ [] →
          (∃ ans : (BhGA S ℓ).Range gq,
            BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
              BitCodec.encode gq ++ outBits) ∧
          outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
          BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
          ∃ s', Inv0 m snap' s' ∧ Reach0 m s')
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere WChal0 w (kindQBufOK S) R_base.handleP tH ansChal0
      snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimCountAt WChal0 w R_base.handleP tH (cStepKK S ℓ MP qep b qStart qs ki) ansChal0
      snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimWordsAt WChal0 w R_base.handleP tH (wStepKK S ℓ MP qep n b qStart qs ki) ansChal0
      snap (BitCodec.encode gq)

@[expose] def KindPhasesHaltFin : Prop :=
  let R_base := kindRBase S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let S_R := kindSR S ℓ qep n b qStart qs
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  ∀ m snap s (b_out : Bool),
    m ≤ qTot0 → Inv0 m snap s → Reach0 m s → memOK snap.touched →
    RAMPhaseHaltsStepAt WChal0 w R_base.finishP R_base.tFin R_base.tFin S_R ansChal0 memOK
      (fun _ _ => True) snap (BitCodec.encode b_out) ∧
    RAMPhaseCanonQueriesWhere WChal0 w (kindQBufOK S) R_base.finishP R_base.tFin ansChal0
      snap (BitCodec.encode b_out) ∧
    RAMPhaseMPrimCountAt WChal0 w R_base.finishP R_base.tFin (cFinK S ℓ MP qep b qStart qs) ansChal0
      snap (BitCodec.encode b_out) ∧
    RAMPhaseMPrimWordsAt WChal0 w R_base.finishP R_base.tFin (wFinK S ℓ MP qep b qStart qs) ansChal0
      snap (BitCodec.encode b_out)

@[expose] def KindReachInitOK : Prop :=
  ∀ v ∈ gsupp J0 qcs.A (wireEval (Rk0).init (.cons () .nil)), Reach0 qTot0 v.2

@[expose] def KindReachStepOK : Prop :=
  ∀ m s, m < qTot0 → Reach0 (m + 1) s → ∀ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO0 →
    ∀ v ∈ gsupp J0 qcs.A (wireEval (Rk0).handle (.cons s (.cons ((Cd0).qenc t) .nil))), Reach0 m v.2

@[expose] def kindQh : ((e2eTargetGameCodec S ℓ Pt).Q).denote → Prop := fun q =>
  ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO0 ∧ (Cd0).qenc t = q

@[expose] def KindReachStepShp : Prop :=
  ∀ m, KSuppNF S ℓ MPa0 w (hwPos hWin) qcs.A
    (fun ρ => m < qTot0 ∧ KindReach S ℓ nIO0 b qStart qTot0 (m + 1) (ρ.get .zero) ∧
      kindQh S ℓ qep w n (ρ.get (.succ .zero)))
    (redsHalted (Pt := Pt) S ℓ (MPa0).P (MPa0).sp.C (MPa0).sp.K qep (MPa0).sp.decT (MPa0).sp.encT
      b qStart qDR0 qInst0).kindRed.handle
    (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO0 (qTot0 - m)) y.2)

@[expose] def KindReachStepSem : Prop :=
  ∀ m, KSuppNF S ℓ MPa0 w (hwPos hWin) qcs.A
    (fun ρ => m < qTot0 ∧ KindReachSem S ℓ b qStart qTot0 (m + 1) (ρ.get .zero) ∧
      kindQh S ℓ qep w n (ρ.get (.succ .zero)))
    (redsHalted (Pt := Pt) S ℓ (MPa0).P (MPa0).sp.C (MPa0).sp.K qep (MPa0).sp.decT (MPa0).sp.encT
      b qStart qDR0 qInst0).kindRed.handle
    (fun _ y => KindAnsSemH S ℓ qTot0 m y.1 ∧ KindReachSem S ℓ b qStart qTot0 m y.2)

@[expose] def KindFitsInit : Prop :=
  compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A (Rk0).init (.cons () .nil)

@[expose] def KindFitsStep : Prop :=
  ∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO0 →
    m < qTot0 → Inv0 (m + 1) snap s → Reach0 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A (Rk0).handle (.cons s (.cons ((Cd0).qenc t) .nil))

@[expose] def KindFitsFin : Prop :=
  ∀ m snap s bOut, m ≤ qTot0 → Inv0 m snap s → Reach0 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A (Rk0).finish (.cons s (.cons bOut .nil))

@[expose] def KindStepFuel : Prop :=
  let XS := exactX qcs.A E0 EC0 (Rk0).handle
  ∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO0 →
    m < qTot0 → Inv0 (m + 1) snap s → Reach0 (m + 1) s →
    (rc0).step.tPre + (35 * compCostAtL (Rk0).handle (.cons s (.cons ((Cd0).qenc t) .nil)) +
        XS (.cons s (.cons ((Cd0).qenc t) .nil))) + (rc0).step.tSuf + 1 ≤
      kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs t

@[expose] def KindStepDesSerOKG : Prop :=
  let ws := kindWire S ℓ Pt
  let XS := exactX qcs.A E0 EC0 (Rk0).handle
  ∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO0 →
    m < qTot0 → Inv0 (m + 1) snap s → Reach0 (m + 1) s →
    DesSerOKG J0 w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A (rc0).step
      (compilePhase w E0 EC0 (rc0).step (Rk0).handle) (compLen E0 EC0 (Rk0).handle)
      (35 * compCostAtL (Rk0).handle (.cons s (.cons ((Cd0).qenc t) .nil)) +
        XS (.cons s (.cons ((Cd0).qenc t) .nil)))
      snap (ws.game.encQ t) (Rk0).handle (.cons s (.cons ((Cd0).qenc t) .nil)) id
      (KindStepRelCanon S ℓ MPa0 w (hwPos hWin) Rk0 t (Inv0 m))

@[expose] def p6SmStep :
    HaltedLocalSmKindStepInst S ℓ Pt (MPa0).P (MPa0).sp.C (MPa0).sp.K (MPa0).sp.decT (MPa0).sp.encT
      (Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst.KemBridgeTrackInvLocal
        (MPa0).sp.C.F (MPa0).sp.K) :=
  { stepC := fun b qSt qI qep {_} σHE idxE sqE =>
      haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ (MPa0).P (MPa0).sp.C (MPa0).sp.K (MPa0).sp.decT
        (MPa0).sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE
    stepCost := haltedStepLocalSmCost ℓ
    stepSize := haltedStepLocalSmSize
    stepC_cost := fun b qSt qI qep {_} σHE idxE sqE =>
      haltedStepLocalSmGenC_cost (haltedDrStepOps (Pt := Pt) ℓ (MPa0).P (MPa0).sp.C (MPa0).sp.K (MPa0).sp.decT
        (MPa0).sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE
    stepC_size := fun b qSt qI qep {_} σHE idxE sqE =>
      haltedStepLocalSmGenC_size (haltedDrStepOps (Pt := Pt) ℓ (MPa0).P (MPa0).sp.C (MPa0).sp.K (MPa0).sp.decT
        (MPa0).sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE
    stepC_queries := fun b qSt qI qep {_} σHE idxE sqE w =>
      haltedStepLocalSmGenC_queries (haltedDrStepOps (Pt := Pt) ℓ (MPa0).P (MPa0).sp.C (MPa0).sp.K
        (MPa0).sp.decT (MPa0).sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE w
    stepCost_bound := fun b qSt qI qep => haltedStepLocalSmCost_le ℓ b qSt qI qep
    stepSize_bound := fun b qSt qDR qI qep => haltedStepLocalSmSize_le S ℓ b qSt qDR qI qep
    stepC_eval := fun b qSt qI qep {_} hInstLen hMeta hCorr hRev hPrin hSess hEp
        hTrLen hTrInv {_} σHE idxE sqE ρ i sq hσH hidx hsq =>
      haltedStepLocalSmGenC_eval (haltedDrStepOps (Pt := Pt) ℓ (MPa0).P (MPa0).sp.C (MPa0).sp.K
        (MPa0).sp.decT (MPa0).sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE ρ _ i sq
        hσH hidx hsq hInstLen hMeta hCorr hRev hPrin hSess hEp hTrLen
        (fun st hst =>
          ⟨(hTrInv st hst).1, (hTrInv st hst).2, (hTrInv st hst).3, (hTrInv st hst).4⟩) }

@[expose] def KindFinShp : Prop :=
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KESuppNF S ℓ MPa0 w (hwPos hWin) A170 (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot0 ∧
        KindReach S ℓ nIO0 b qStart qTot0 (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (MPa0).P) (C := (MPa0).sp.C)
        (K := (MPa0).sp.K) (decT := (MPa0).sp.decT) (encT := (MPa0).sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO0 (qTot0 - m)) y.2)

@[expose] def KindStepShp : Prop :=
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KSuppNF S ℓ MPa0 w (hwPos hWin) A170 (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => m < qTot0 ∧ KindReach S ℓ nIO0 b qStart qTot0 (m + 1) (ρ.get (.succ .zero)) ∧
        kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst0 qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO0 (qTot0 - m)) y.2)

@[expose] def KindFinSem : Prop :=
  ∀ m, (onlineClampedBudget b).q_total ≤ min b.q_on b.q_total →
    ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
    KESuppNF S ℓ MPa0 w (hwPos hWin) A170 (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot0 ∧
        KindReachSem S ℓ b qStart qTot0 (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (MPa0).P) (C := (MPa0).sp.C)
        (K := (MPa0).sp.K) (decT := (MPa0).sp.decT) (encT := (MPa0).sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReachSem S ℓ b qStart qTot0 m y.2)

@[expose] def KindStepSem : Prop :=
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KSuppNF S ℓ MPa0 w (hwPos hWin) A170 (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => m < qTot0 ∧ KindReachSem S ℓ b qStart qTot0 (m + 1) (ρ.get (.succ .zero)) ∧
        kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst0 qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindReachSem S ℓ b qStart qTot0 m y.2)

@[expose] def KindStepAnsSem : Prop :=
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KSuppNF S ℓ MPa0 w (hwPos hWin) A170 (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => m < qTot0 ∧ KindReachSem S ℓ b qStart qTot0 (m + 1) (ρ.get (.succ .zero)) ∧
        kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst0 qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindAnsSemSm ℓ qTot0 m y.1)

structure KindP6Obligations : Prop where
  fitsInit : KindFitsInit S ℓ MP qep w n hWin b qStart qs qcs
  fitsStep : KindFitsStep S ℓ MP qep w n hWin b qStart qs twoOps qcs
  fitsFin : KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs
  stepFuel : KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs
  initDS : KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs twoOps qcs
  finDS : KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs

/-! ## Step Answer-Side Parts (consolidated from `HaltedKindStepAnsParts`) -/

@[expose] def KindStepAnsReachSem : Prop :=
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KSuppNF S ℓ MPa0 w (hwPos hWin) A170 (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => m < qTot0 ∧ KindReachSem S ℓ b qStart qTot0 (m + 1) (ρ.get (.succ .zero)) ∧
        kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst0 qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindAnsSemSm ℓ qTot0 m y.1 ∧ KindReachSem S ℓ b qStart qTot0 m y.2)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
theorem p6SmStep_stepC_eq (bH : QueryBudget) (qSt qI qe : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE idxE sqE) :
    (p6SmStep S ℓ MP).stepC bH qSt qI qe (Γ := Γ) σE idxE sqE =
      haltedStepLocalSmGenC (stOps ℓ (mpArgsOfBundle MP)) (e2eKeyIndTargetIface S ℓ Pt) rfl bH qSt
        qI qe σE idxE sqE := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindStepSem_of_ansReach (h : KindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs) :
    KindStepSem S ℓ MP qep w n hWin b qStart qs :=
  fun m Γ' => (h m Γ').conseq (fun _ hp => hp) fun _ _ _ hy => hy.2

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindStepAnsSem_of_ansReach (h : KindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs) :
    KindStepAnsSem S ℓ MP qep w n hWin b qStart qs :=
  fun m Γ' => (h m Γ').conseq (fun _ hp => hp) fun _ _ _ hy => hy.1
end P6Defs

section StepAnsHelpers
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

theorem kindAnsSemSm_of_recvAnsWF {k qTot m : ℕ} (hk : k ≤ qTot - m)
    {a : (atomicSmRT ℓ Pt).denote} (h : RecvAnsWF (ℓ := ℓ) (Pt := Pt) k a) :
    KindAnsSemSm ℓ qTot m a := by
  refine ⟨fun t i mm ht => ?_, fun g hg => ghostSnapWFW_mono hk (h.2 g hg)⟩
  obtain ⟨h1, h2⟩ := h.1 t i mm ht
  exact ⟨Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_trans hk (Nat.sub_le _ _)) 1), h2⟩

omit [BitCodec Pt] in
theorem kindAnsSemSm_of_none {qTot m : ℕ} {a : (atomicSmRT ℓ Pt).denote}
    (h : a.2 = (none, none)) : KindAnsSemSm ℓ qTot m a := by
  obtain ⟨wi, r, g⟩ := a; cases h
  exact ⟨fun _ _ _ ht => (by cases ht), fun _ hg => (by cases hg)⟩

omit [BitCodec Pt] in
theorem stepAns_inl {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt qTot m : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop) :
    ∀ ans po top (ρ : Env (stepCtx S ℓ Pt Γ')), P ρ → top = (topE (MP := MP) Γ').eval ρ →
      po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ) → po = .inl ans →
      KindAnsSemSm ℓ qTot m ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).1 := by
  intro ans po top ρ _ _ hpo hinl
  rw [hinl] at hpo
  exact appLiftPrep_inl_ansSem (stOps ℓ MP) _ _ _ _ _ ans hpo.symm qTot m

omit [BitCodec Pt] in
theorem finRetE_eval_fst {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ')) :
    ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).1 = y.1 := rfl
end StepAnsHelpers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
