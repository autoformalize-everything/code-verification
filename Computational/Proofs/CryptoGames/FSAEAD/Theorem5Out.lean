/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.FSAEAD.HybridWithProofDefs
public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On -- proof-setup: allow-public-import

/-!
# ACD19 Theorem 5 Hops with General Output

Generalizes the `t = 0` chain-PRG hops and multi-slot OT-CCA bridges of `Theorem5On` from the fixed
win predicate `hOut la` to an arbitrary key-free output function `F : Bool → HState → Bool`, so
multi-session reductions can return the adversary's raw output bit (`advBit`).
-/

set_option autoImplicit false

namespace Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out

public section

open OracleComp OracleSpec
open MeasureTheory (Measure)
open _root_.CryptoGames (AEADScheme)
open _root_.CryptoGames.FSAEAD (RatchetAdversary)
open _root_.CryptoGames.FSAEAD.Thm5 (Params HState Slot SpecialOps
  hInit implWith multiImplWith hp DG isLookaheadHop otOpsWith
  hRunWith multiRunWith hybridA cumulativeChainPrgReduction multiSlotOtccaReduction
  multiOtBranch hybZero_eq_prgReal_out prgIdeal_eq_hybZero_succ_out
  multiOtBranch_true_eq_hybA_out multiOtBranch_false_eq_hRun_out)

variable {CK MK AD M C : Type} [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Output-parameterized hybrids -/

section Defs

variable (ideal : ℕ × AD → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

/-- Expresses `hOut la` as a function of the adversary output and final hybrid state. -/
@[expose] def hOutF (la : Bool) (a : Bool) (h : HState CK MK AD M C) : Bool :=
  if la then h.lf else (h.b == a || h.win)

/-- Output selector returning the adversary's `Bool` output directly. -/
@[expose] def advBit (a : Bool) (_h : HState CK MK AD M C) : Bool :=
  a

/-- Runs `implWith` from initial slot `sl` and applies output function `F`. -/
@[expose] def hRunOut {m : Type → Type} [Monad m] [MonadLiftT ProbComp m] (P : Params)
    (D : ℕ → ProbComp (CK × MK)) (ops : Option (SpecialOps AD M C m))
    (F : Bool → HState CK MK AD M C → Bool)
    (A : RatchetAdversary CK MK AD M C) (sl : Slot CK MK) : m Bool := do
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : m Bool)
  let z ← (simulateQ (implWith ideal ae G maxSkip P D ops) A).run (hInit b sl)
  pure (F z.1 z.2.1)

/-- Runs `multiImplWith` from initial slot `sl` and applies output function `F`. -/
@[expose] def multiRunOut {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (P : Params) (mSlot : ℕ) (D : ℕ → ProbComp (CK × MK))
    (ops : Option (SpecialOps AD M C m)) (F : Bool → HState CK MK AD M C → Bool)
    (A : RatchetAdversary CK MK AD M C) (sl : Slot CK MK) : m Bool := do
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : m Bool)
  let z ← (simulateQ (multiImplWith ideal ae G maxSkip P mSlot D ops) A).run (hInit b sl)
  pure (F z.1 z.2.1)

/-- `hybridA` with output `F`. -/
@[expose] def hybridAOut (k : ℕ) (la : Bool) (F : Bool → HState CK MK AD M C → Bool)
    (A : RatchetAdversary CK MK AD M C) : ProbComp Bool :=
  hRunOut ideal ae G maxSkip (hp k k la) (DG G) (none : Option (SpecialOps AD M C ProbComp)) F A
    .unknown

/-- `cumulativeChainPrgReduction` with output `F`. -/
@[expose] def cumulativeChainPrgReductionOut (j : ℕ) (F : Bool → HState CK MK AD M C → Bool)
    (A : RatchetAdversary CK MK AD M C) : PRGScheme.PRGAdversary (CK × MK) := fun mt =>
  hRunOut ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j)) (DG G)
    (none : Option (SpecialOps AD M C ProbComp)) F A (.mat (j / 2) mt)

/-- `multiSlotOtccaReduction` with output `F`. -/
@[expose] def multiSlotOtccaReductionOut (N : ℕ) (la : Bool) (F : Bool → HState CK MK AD M C → Bool)
    (A : RatchetAdversary CK MK AD M C) : AEADScheme.OTCCAAdversary (ℕ × AD) M C :=
  multiRunOut ideal ae G maxSkip (hp N 0 la) N (DG G) (some (otOpsWith ideal)) F A .unknown

/-- Predicate stating that `F` ignores the hybrid state's message-key list `keys`. -/
@[expose] def OutKeyFree (F : Bool → HState CK MK AD M C → Bool) : Prop :=
  ∀ (a : Bool) (h : HState CK MK AD M C) (ks : List MK), F a { h with keys := ks } = F a h

theorem outKeyFree_advBit : OutKeyFree (advBit (CK := CK) (MK := MK) (AD := AD)
    (M := M) (C := C)) :=
  fun _ _ _ => rfl

end Defs

/-! ## Chain-PRG hops and multi-slot OT-CCA bridges -/

section BridgesOut

variable (ideal : (ℕ × AD) → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C)
  (G : ℕ → PRGScheme CK (CK × MK))
  (maxSkip : ℕ)
  (F : Bool → HState CK MK AD M C → Bool)

theorem hybZero_eq_prgRealOut (A : RatchetAdversary CK MK AD M C) (j : ℕ) :
    𝒟[hRunOut ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j)) (DG G)
        (none : Option (SpecialOps AD M C ProbComp)) F A .unknown] =
      𝒟[(G (j / 2)).prgRealExperiment (cumulativeChainPrgReductionOut ideal ae G maxSkip j F A)] :=
  hybZero_eq_prgReal_out ideal ae G maxSkip F A j

theorem prgIdeal_eq_hybZero_succOut (A : RatchetAdversary CK MK AD M C) (j : ℕ) :
    𝒟[PRGScheme.prgIdealExperiment (cumulativeChainPrgReductionOut ideal ae G maxSkip j F A)] =
      𝒟[hRunOut ideal ae G maxSkip (hp (j / 2 + 1) 0 (isLookaheadHop j)) (DG G)
          (none : Option (SpecialOps AD M C ProbComp)) F A .unknown] :=
  prgIdeal_eq_hybZero_succ_out ideal ae G maxSkip F A j

/-- In the ideal world (`b = true`), `multiSlotOtccaReductionOut` has the same distribution as `hybridAOut … N la F A`. -/
theorem multiOtBranch_true_eq_hybAOut (N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C) :
    𝒟[multiOtBranch ideal ae true N (multiSlotOtccaReductionOut ideal ae G maxSkip N la F A)] =
      𝒟[hybridAOut ideal ae G maxSkip N la F A] :=
  multiOtBranch_true_eq_hybA_out ideal ae G maxSkip F N la A

/-- For key-free `F`, `multiSlotOtccaReductionOut` in the real world (`b = false`) matches `hRunOut` at `hp N 0 la`. -/
theorem multiOtBranch_false_eq_hRunOut (hF : OutKeyFree F) (N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C) :
    𝒟[multiOtBranch ideal ae false N (multiSlotOtccaReductionOut ideal ae G maxSkip N la F A)] =
      𝒟[hRunOut ideal ae G maxSkip (hp N 0 la) (DG G)
        (none : Option (SpecialOps AD M C ProbComp)) F A .unknown] :=
  multiOtBranch_false_eq_hRun_out ideal ae G maxSkip F hF N la A

end BridgesOut

end

end Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
