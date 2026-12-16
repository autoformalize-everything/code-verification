/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2

/-!
# Guarded 2-Stage Prefix `_of_sat` Lifts & `PrefixAnsOKWithInv` Combiners (`HaltedPrefixGuardedSat`)

Untrusted, proofs only (`Computational/Proofs/`). Invariant-enriched reachability predicates,
guarded `handlePre` / `handlePost` semantic obligations, and `PrefixAnsOKWithInv` /
`PrefixAnsOKWithInvEx` combiners.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat

open scoped BigOperators
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (Comp atomicPureOps prefixCtxT)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (bhAns_of_prefixHandleAnsPost
  prefixQTot two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
  (haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PrefixResumeOKFor
  resume_prefixReach2_and_ansPost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixReach1 PrefixReach1Sem PrefixReach2 PrefixReach2Sem PrefixReachP PrefixReachPSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)

local macro "PfxPreC" S:term:max ℓ:term:max Pt:term:max MP:term:max w:term:max hw0:term:max : term =>
  `(Comp (atomicPureOps $ℓ $Pt) (prefixLiftIface $ℓ $Pt $MP $w $hw0)
    [PrefixExecSigmaTy $S $ℓ $Pt, (e2eTargetGameCodecSat $S $ℓ $Pt $w).Q]
    (.sum (.prod (e2eTargetGameCodecSat $S $ℓ $Pt $w).R (PrefixExecSigmaTy $S $ℓ $Pt))
      (.prod (prefixCtxT (ℓ := $ℓ) (Pt := $Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy $S $ℓ $Pt)))))

local macro "PfxResC" S:term:max ℓ:term:max Pt:term:max MP:term:max w:term:max hw0:term:max : term =>
  `(Comp (atomicPureOps $ℓ $Pt) (prefixLiftIface $ℓ $Pt $MP $w $hw0)
    [PrefixExecSigmaTy $S $ℓ $Pt, .opt .nat, .bool]
    (.prod (e2eTargetGameCodecSat $S $ℓ $Pt $w).R (PrefixExecSigmaTy $S $ℓ $Pt)))

local macro "PfxPostC" S:term:max ℓ:term:max Pt:term:max MP:term:max w:term:max hw0:term:max : term =>
  `(Comp (atomicPureOps $ℓ $Pt) (prefixLiftIface $ℓ $Pt $MP $w $hw0)
    [PrefixExecSigmaTy $S $ℓ $Pt, (e2eTargetGameCodecSat $S $ℓ $Pt $w).Q]
    (.prod (e2eTargetGameCodecSat $S $ℓ $Pt $w).R (PrefixExecSigmaTy $S $ℓ $Pt)))

local macro "BhAnsOK" S:term:max ℓ:term:max Pt:term:max w:term:max t:term:max r:term:max : term =>
  `(ShortAnsAt (BhG $S $ℓ) (bhAnsBudgetTight $S $ℓ) $t
      ((e2eTargetGameCodecSat $S $ℓ $Pt $w).rdec $t $r) ∧
    BhAnsWordWFSat $w $S $ℓ $t ((e2eTargetGameCodecSat $S $ℓ $Pt $w).rdec $t $r))

section GuardLift

/-- Invariant-enriched Stage-1 reachability (`PrefixReach1 ∧ R_all ∧ R_pre`). -/
@[expose] def PrefixReach1Inv (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt]
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixReach1 S ℓ nIO b qStart qTot m s ∧ R_all s ∧ R_pre s

/-- Invariant-enriched `t`-indexed pause reachability (`PrefixReachP t pv s ∧ R_all s`). -/
@[expose] def PrefixReachPInv (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt]
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (t : (BhG S ℓ).Domain) (pv : Option ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixReachP S ℓ nIO b qStart qTot t pv s ∧ R_all s

/-- Invariant-enriched `∃ t`-packaged pause reachability (`(∃ t, PrefixReachP t pv s) ∧ R_all s`). -/
@[expose] def PrefixReachPInvEx (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt]
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (pv : Option ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  (∃ t, PrefixReachP S ℓ nIO b qStart qTot t pv s) ∧ R_all s

/-- Invariant-enriched Stage-2 reachability (`PrefixReach2 ∧ R_all`). -/
@[expose] def PrefixReach2Inv (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt]
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixReach2 S ℓ nIO b qStart qTot m s ∧ R_all s

/-- Guarded `handlePre` semantic obligation (`For`-style, NO `Bundle32OkProp t` assumption). -/
@[expose] def GuardedPreOnlySemFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cPre : PfxPreC S ℓ Pt MP w hw0) : Prop :=
  ∀ m (s : (PrefixExecSigmaTy S ℓ Pt).denote) t,
    m < qTot → PrefixReach1Inv S ℓ nIO b qStart qTot R_all R_pre (m + 1) s →
    (BitCodec.encode t).length ≤ nIO →
    ∀ res ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval cPre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      match res with
      | .inl rs => PrefixReach1Sem S ℓ b qStart qTot m rs.2 ∧ R_all rs.2 ∧ R_pre rs.2
      | .inr cp => PrefixReachPSem S ℓ b qStart qTot t cp.2.1 cp.2.2 ∧ R_all cp.2.2

/-- Guarded `handlePost` semantic obligation (`For`-style, NO `Bundle32OkProp t` assumption). -/
@[expose] def GuardedPostOnlySemFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cPost : PfxPostC S ℓ Pt MP w hw0) : Prop :=
  ∀ m (s : (PrefixExecSigmaTy S ℓ Pt).denote) t,
    m < qTot → PrefixReach2Inv S ℓ nIO b qStart qTot R_all (m + 1) s →
    (BitCodec.encode t).length ≤ nIO →
    ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧ R_all rs.2

/-- Concrete guarded `handlePre` semantic obligation on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPreOnlySem {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  GuardedPreOnlySemFor S ℓ MP w nIO hw0 A b qStart qTot R_all R_pre
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre

/-- Concrete guarded `handlePost` semantic obligation on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPostOnlySem {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  GuardedPostOnlySemFor S ℓ MP w nIO hw0 A b qStart qTot R_all
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost

/-- Guarded Stage-2 direct `ShortAnsAt ∧ BhAnsWordWFSat` obligation (`For`-style). -/
@[expose] def GuardedPostBhAnsFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cPost : PfxPostC S ℓ Pt MP w hw0) : Prop :=
  ∀ m (s : (PrefixExecSigmaTy S ℓ Pt).denote) t,
    m < qTot → PrefixReach2Inv S ℓ nIO b qStart qTot R_all (m + 1) s →
    (BitCodec.encode t).length ≤ nIO →
    ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      BhAnsOK S ℓ Pt w t rs.1

end GuardLift

/-! ## §3. Invariant-Carrying `PrefixAnsOKWithInv` & Combiners -/

section ReachAndAnsAssembly

local macro "PreAnsClause" S:term:max ℓ:term:max Pt:term:max MP:term:max qep:term:max
    w:term:max n:term:max hWin:term:max A:term:max b:term:max qStart:term:max qs:term:max
    R_all:term:max R_pre:term:max cPre:term:max : term =>
  `(∀ m (s : (PrefixExecSigmaTy $S $ℓ $Pt).denote) t,
    m < prefixQTot $b $qStart $qs →
    PrefixReach1Inv $S $ℓ (sessionIOBound $ℓ $qep $n) $b $qStart (prefixQTot $b $qStart $qs)
      $R_all $R_pre (m + 1) s →
    (BitCodec.encode t).length ≤ sessionIOBound $ℓ $qep $n →
    ∀ res ∈ gsupp (prefixLiftIface $ℓ $Pt $MP $w (hwPos $hWin)) $A
      (wireEval $cPre (.cons s (.cons ((e2eTargetGameCodecSat $S $ℓ $Pt $w).qenc t) .nil))),
      ∀ rs, res = .inl rs → BhAnsOK $S $ℓ $Pt $w t rs.1)

local macro "PostAnsClause" S:term:max ℓ:term:max Pt:term:max MP:term:max qep:term:max
    w:term:max n:term:max hWin:term:max A:term:max b:term:max qStart:term:max qs:term:max
    R_all:term:max cPost:term:max : term =>
  `(∀ m (s : (PrefixExecSigmaTy $S $ℓ $Pt).denote) t,
    m < prefixQTot $b $qStart $qs →
    PrefixReach2Inv $S $ℓ (sessionIOBound $ℓ $qep $n) $b $qStart (prefixQTot $b $qStart $qs)
      $R_all (m + 1) s →
    (BitCodec.encode t).length ≤ sessionIOBound $ℓ $qep $n →
    ∀ rs ∈ gsupp (prefixLiftIface $ℓ $Pt $MP $w (hwPos $hWin)) $A
      (wireEval $cPost (.cons s (.cons ((e2eTargetGameCodecSat $S $ℓ $Pt $w).qenc t) .nil))),
      BhAnsOK $S $ℓ $Pt $w t rs.1)

/-- Invariant-carrying 3-phase `post_honest_resp` (`t`-indexed `PrefixReachPInv`) (`For`-style). -/
@[expose] def PrefixAnsOKWithInvFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cPre : PfxPreC S ℓ Pt MP w (hwPos hWin))
    (cRes : PfxResC S ℓ Pt MP w (hwPos hWin))
    (cPost : PfxPostC S ℓ Pt MP w (hwPos hWin)) : Prop :=
  PreAnsClause S ℓ Pt MP qep w n hWin A b qStart qs R_all R_pre cPre ∧
  (∀ t pv (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool),
    PrefixReachPInv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs) R_all t pv s →
    ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
      (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      BhAnsOK S ℓ Pt w t rs.1) ∧
  PostAnsClause S ℓ Pt MP qep w n hWin A b qStart qs R_all cPost

/-- Invariant-carrying 3-phase `post_honest_resp` (`∃ t`-packaged `PrefixReachPInvEx`) (`For`-style). -/
@[expose] def PrefixAnsOKWithInvExFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cPre : PfxPreC S ℓ Pt MP w (hwPos hWin))
    (cRes : PfxResC S ℓ Pt MP w (hwPos hWin))
    (cPost : PfxPostC S ℓ Pt MP w (hwPos hWin)) : Prop :=
  PreAnsClause S ℓ Pt MP qep w n hWin A b qStart qs R_all R_pre cPre ∧
  (∀ t pv (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool),
    PrefixReachPInvEx S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs) R_all pv s →
    ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
      (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      BhAnsOK S ℓ Pt w t rs.1) ∧
  PostAnsClause S ℓ Pt MP qep w n hWin A b qStart qs R_all cPost

/-- Concrete `PrefixAnsOKWithInv` on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def PrefixAnsOKWithInv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
  PrefixAnsOKWithInvFor S ℓ MP qep w n hWin A b qStart qs R_all R_pre
    Rp'.handlePre Rp'.resume Rp'.handlePost

/-- Concrete `PrefixAnsOKWithInvEx` on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def PrefixAnsOKWithInvEx {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
  PrefixAnsOKWithInvExFor S ℓ MP qep w n hWin A b qStart qs R_all R_pre
    Rp'.handlePre Rp'.resume Rp'.handlePost

/-- Guarded Stage-1 `handlePre.inl` `PrefixHandleAnsPost` obligation (`For`-style). -/
@[expose] def GuardedPreAnsFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cPre : PfxPreC S ℓ Pt MP w hw0) : Prop :=
  ∀ m (s : (PrefixExecSigmaTy S ℓ Pt).denote) t,
    m < qTot → PrefixReach1Inv S ℓ nIO b qStart qTot R_all R_pre (m + 1) s →
    (BitCodec.encode t).length ≤ nIO →
    ∀ res ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval cPre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      ∀ rs, res = .inl rs → PrefixHandleAnsPost ℓ (qTot - m) rs.1

/-- Concrete guarded Stage-1 `handlePre.inl` `PrefixHandleAnsPost` obligation on `Rp'`. -/
@[expose] def GuardedPreAns {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  GuardedPreAnsFor S ℓ MP w nIO hw0 A b qStart qTot R_all R_pre
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre

/-- Concrete guarded Stage-2 `handlePost` `ShortAnsAt ∧ BhAnsWordWFSat` obligation on `Rp'`. -/
@[expose] def GuardedPostBhAns {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  GuardedPostBhAnsFor S ℓ MP w nIO hw0 A b qStart qTot R_all
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost

private theorem prefixAnsOKWithInv_and_ex_of_pre_and_postBhAns_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    {cPre : PfxPreC S ℓ Pt MP w (hwPos hWin)} {cRes : PfxResC S ℓ Pt MP w (hwPos hWin)}
    {cPost : PfxPostC S ℓ Pt MP w (hwPos hWin)}
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hPreAns : GuardedPreAnsFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
      b qStart (prefixQTot b qStart qs) R_all R_pre cPre)
    (hRes0 : PrefixResumeOKFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      b qStart (prefixQTot b qStart qs) cRes)
    (hPostBh : GuardedPostBhAnsFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
      b qStart (prefixQTot b qStart qs) R_all cPost) :
    PrefixAnsOKWithInvFor S ℓ MP qep w n hWin A b qStart qs R_all R_pre cPre cRes cPost ∧
      PrefixAnsOKWithInvExFor S ℓ MP qep w n hWin A b qStart qs R_all R_pre cPre cRes cPost := by
  have hq := two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  set qTot := prefixQTot b qStart qs
  have hq' : 2 * qTot + 4 < 2 ^ (w - 32) := hq
  have hPre := fun m s t hm hs ht res hres rs hrs =>
    bhAns_of_prefixHandleAnsPost S ℓ w (qTot - m) hWin (by omega) t rs.1
      (hPreAns m s t hm hs ht res hres rs hrs)
  refine ⟨⟨hPre, fun t pv s flip hs rs hrs =>
      bhAns_of_prefixHandleAnsPost S ℓ w (qTot + 1) hWin (by omega) t rs.1
        (hRes0 A t pv s flip hs.1 rs hrs).2, hPostBh⟩,
    ⟨hPre, fun t pv s flip ⟨⟨t₀, ht₀⟩, _⟩ rs hrs =>
      bhAns_of_prefixHandleAnsPost S ℓ w (qTot + 1) hWin (by omega) t rs.1
        (hRes0 A t₀ pv s flip ht₀ rs hrs).2, hPostBh⟩⟩

/-- Hybrid `PrefixAnsOKWithInv` & `PrefixAnsOKWithInvEx` combiner on `Rp'`. -/
theorem prefixAnsOKWithInv_and_ex_of_pre_and_postBhAns {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hqStart : qStart ≤ 2 ^ 32 + (prefixQTot b qStart qs + 1))
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hPreAns : GuardedPreAns S ℓ MP qep w (sessionIOBound ℓ qep n) (hwPos hWin) A
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
      (prefixQTot b qStart qs) R_all R_pre)
    (hPostBh : GuardedPostBhAns S ℓ MP qep w (sessionIOBound ℓ qep n) (hwPos hWin) A
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
      (prefixQTot b qStart qs) R_all) :
    PrefixAnsOKWithInv S ℓ MP qep w n hWin A b qStart qs k R_all R_pre ∧
      PrefixAnsOKWithInvEx S ℓ MP qep w n hWin A b qStart qs k R_all R_pre :=
  prefixAnsOKWithInv_and_ex_of_pre_and_postBhAns_for S ℓ MP qep w n hWin A b qStart qs
    R_all R_pre hW hPreAns
    (resume_prefixReach2_and_ansPost S ℓ MP qep w (sessionIOBound ℓ qep n) (hwPos hWin)
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
      k (prefixQTot b qStart qs) hqStart)
    hPostBh

end ReachAndAnsAssembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
