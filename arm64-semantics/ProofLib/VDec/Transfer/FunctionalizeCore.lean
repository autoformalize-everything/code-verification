/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.SimCore

/-!
# Architecture-Neutral Hybrid Functionalization over Mutable `MProg` (`VDec.Transfer.FunctionalizeCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Architecture-neutral core of `VDec.Transfer.Functionalize` (zero `AtomSep`/`SepProp`
  imports): embeds purely functional specifications and proofs directly inside `MProgOkW` and
  `MProgRefinesW` for any `W : VDecWorld` (`funcPure`, `MProgOkW.of_funcPure*`,
  `MProgOkW.of_evalMProgPure*`, `FunctionalizesState`, `funcStateStepW`, `ofStateW`,
  `FunctionalizesStruct`, `funcStructUpdateW*`, `evalMProgPure_forRangeM_byteLoop`,
  `funcByteLoopW*`, `funcSliceLoopW`, and `hybrid_*_transferW`).
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open AsmCore VDec.IR VDec.Extract VDec.High

/-! ## 1. Pure Function Embedding (`funcPure`) -/

/-- Embed any pure Lean function `f : α → β` into `MProg`. -/
@[expose] def funcPure {α β : Type} (f : α → β) (a : α) : MProg β :=
  .ret (f a)

/-- Lift a pure functional correctness theorem `∀ x, Pre x → Post (f x)` into `MProgOkW`. -/
theorem MProgOkW.of_funcPure {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α β : Type}
    {f : α → β} {a : α} {Pre : α → Prop} {Post : β → Prop}
    {rw : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hpre : Pre a)
    (hspec : ∀ x, Pre x → Post (f x))
    (hpost : Post (f a) →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (Q (f a) rw))) :
    MProgOkW W callees ro tailPost (funcPure f a) rw P Q :=
  MProgOkW.ret (hpost (hspec a hpre))

/-- Continuation form of `MProgOkW.of_funcPure`. -/
theorem MProgOkW.of_funcPure_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α β γ : Type}
    {f : α → β} {a : α} {k : β → MProg γ} {Pre : α → Prop} {Post : β → Prop}
    {rw : List RWRegion} {P : W.Prop_} {Q : γ → List RWRegion → W.Prop_}
    (hpre : Pre a)
    (hspec : ∀ x, Pre x → Post (f x))
    (hk : Post (f a) → MProgOkW W callees ro tailPost (k (f a)) rw P Q) :
    MProgOkW W callees ro tailPost ((funcPure f a).bind k) rw P Q := by
  simp only [funcPure, MProg.ret_bind]
  exact hk (hspec a hpre)

/-- Transfer a pure functional specification on `funcPure f a` through any `MProgRefinesW`. -/
theorem MProgOkW.of_funcPure_refines {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α β : Type}
    {f : α → β} {a : α} {pBin : MProg β} {Pre : α → Prop} {Post : β → Prop}
    {rw : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (href : MProgRefinesW W callees ro (funcPure f a) pBin)
    (hpre : Pre a)
    (hspec : ∀ x, Pre x → Post (f x))
    (hpost : Post (f a) →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (Q (f a) rw))) :
    MProgOkW W callees ro tailPost pBin rw P Q :=
  href tailPost rw P Q (MProgOkW.of_funcPure hpre hspec hpost)

/-! ## 2. Pure State-Transformer Embedding (`funcStateStepW`, `ofStateW`) -/

/-- Zero-separation-logic bind reduction for call-free `MProg` steps over any `W : VDecWorld`. -/
theorem MProgOkW.of_evalMProgPure_bind {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {α β : Type} :
    ∀ {p : MProg α} {k : α → MProg β} {rw rw' : List RWRegion} {a : α}
      {P : W.Prop_} {Q : β → List RWRegion → W.Prop_},
      evalMProgPure (sepRegionsToMem ro) p rw = some (a, rw') →
      MProgOkW W callees ro tailPost (k a) rw' P Q →
      MProgOkW W callees ro tailPost (p.bind k) rw P Q
  | .ret a0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      exact hk
  | .fail, _, _, _, _, _, _, heval, _ => by cases heval
  | .undef64 _, _, _, _, _, _, _, heval, _ => by cases heval
  | .readMem addr w k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hmem : readStateMem (sepRegionsToMem ro) rw addr w with
      | none => simp [hmem] at heval
      | some bs =>
          simp only [hmem] at heval
          exact MProgOkCoreW.readMem hmem (MProgOkW.of_evalMProgPure_bind heval hk)
  | .readMem16 addr k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hmem : readStateMem16 (sepRegionsToMem ro) rw addr with
      | none => simp [hmem] at heval
      | some bs =>
          simp only [hmem] at heval
          exact MProgOkCoreW.readMem16 hmem (MProgOkW.of_evalMProgPure_bind heval hk)
  | .readMem32 addr k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hmem : readStateMem32 (sepRegionsToMem ro) rw addr with
      | none => simp [hmem] at heval
      | some bs =>
          simp only [hmem] at heval
          exact MProgOkCoreW.readMem32 hmem (MProgOkW.of_evalMProgPure_bind heval hk)
  | .readMemN addr len k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hmem : readStateMemN (sepRegionsToMem ro) rw addr len with
      | none => simp [hmem] at heval
      | some bs =>
          simp only [hmem] at heval
          exact MProgOkCoreW.readMemN hmem (MProgOkW.of_evalMProgPure_bind heval hk)
  | .writeMem addr patch k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hwr : writeRWRegions rw addr patch with
      | none => simp [hwr] at heval
      | some rw1 =>
          simp only [hwr] at heval
          exact MProgOkCoreW.writeMem hwr (MProgOkW.of_evalMProgPure_bind heval hk)
  | .readAtomic addr w k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hal : w.isAligned addr with
      | false => simp [hal] at heval
      | true =>
          simp only [hal, ↓reduceIte] at heval
          cases hmem : readStateMem (sepRegionsToMem ro) rw addr w with
          | none => simp [hmem] at heval
          | some bs =>
              simp only [hmem] at heval
              exact MProgOkCoreW.readAtomic hal hmem (MProgOkW.of_evalMProgPure_bind heval hk)
  | .writeAtomic addr w patch k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hcond : (w.isAligned addr && patch.length == w.bytes) with
      | false => simp [hcond] at heval
      | true =>
          simp only [hcond, ↓reduceIte] at heval
          have hpair := Bool.and_eq_true_iff.mp hcond
          have hal : w.isAligned addr = true := hpair.1
          have hlen : patch.length = w.bytes := beq_iff_eq.mp hpair.2
          cases hwr : writeRWRegions rw addr patch with
          | none => simp [hwr] at heval
          | some rw1 =>
              simp only [hwr] at heval
              exact MProgOkCoreW.writeAtomic hal hlen hwr (MProgOkW.of_evalMProgPure_bind heval hk)
  | .atomicRmwOp op w addr val k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hal : w.isAligned addr with
      | false => simp [hal] at heval
      | true =>
          simp only [hal, ↓reduceIte] at heval
          cases hmem : readRWRegions rw addr w with
          | uninit => simp [hmem] at heval
          | miss => simp [hmem] at heval
          | hit oldBs =>
              simp only [hmem] at heval
              cases hwr : writeRWRegions rw addr (encodeAtomicRmwBytes op w oldBs (.i64 val)) with
              | none => simp [hwr] at heval
              | some rw1 =>
                  simp only [hwr] at heval
                  exact MProgOkCoreW.atomicRmwOp hal hmem hwr (MProgOkW.of_evalMProgPure_bind heval hk)
  | .casOp w addr cmp newVal k0, k, rw, rw', a, P, Q, heval, hk => by
      simp only [evalMProgPure] at heval
      cases hal : w.isAligned addr with
      | false => simp [hal] at heval
      | true =>
          simp only [hal, ↓reduceIte] at heval
          cases hmem : readRWRegions rw addr w with
          | uninit => simp [hmem] at heval
          | miss => simp [hmem] at heval
          | hit oldBs =>
              simp only [hmem] at heval
              cases hwr : writeRWRegions rw addr (encodeCasBytes w oldBs (.i64 cmp) (.i64 newVal)) with
              | none => simp [hwr] at heval
              | some rw1 =>
                  simp only [hwr] at heval
                  exact MProgOkCoreW.casOp hal hmem hwr (MProgOkW.of_evalMProgPure_bind heval hk)
  | .stxrOp _ _ _ _, _, _, _, _, _, _, heval, _ => by cases heval
  | .call _ _ _ _, _, _, _, _, _, _, heval, _ => by cases heval
  | .callIndirect _ _ _ _, _, _, _, _, _, _, heval, _ => by cases heval
  | .callIndirectSret _ _ _ _, _, _, _, _, _, _, heval, _ => by cases heval
  | .tailCall _ _, _, _, _, _, _, _, heval, _ => by cases heval
  | .tailCallIndirect _ _, _, _, _, _, _, _, heval, _ => by cases heval
  | .callNoRet _ _, _, _, _, _, _, _, heval, _ => by cases heval

/-- Standalone `MProgOkW` lifting from `evalMProgPure` over any `W : VDecWorld`. -/
theorem MProgOkW.of_evalMProgPure {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α : Type}
    {p : MProg α} {rw rw' : List RWRegion} {a : α} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (heval : evalMProgPure (sepRegionsToMem ro) p rw = some (a, rw'))
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q a rw'))) :
    MProgOkW W callees ro tailPost p rw P Q := by
  rw [← MProg.bind_ret p]
  exact MProgOkW.of_evalMProgPure_bind heval (MProgOkW.ret hpost)

/-- Predicate asserting that a call-free `MProg` computation `p` realizes the pure state
    transformer `f : List RWRegion → Option (α × List RWRegion)` under read-only memory `ro`. -/
@[expose] def FunctionalizesState {α : Type} (ro : List ReadRegion)
    (f : List RWRegion → Option (α × List RWRegion)) (p : MProg α) : Prop :=
  ∀ rw a rw', f rw = some (a, rw') → evalMProgPure ro p rw = some (a, rw')

/-- Continuation rule for a functionalized state step over any `W : VDecWorld`. -/
theorem funcStateStepW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α β : Type}
    {f : List RWRegion → Option (α × List RWRegion)}
    {p : MProg α} {k : α → MProg β}
    {rw rw' : List RWRegion} {a : α} {P : W.Prop_}
    {Q : β → List RWRegion → W.Prop_}
    (hfunc : FunctionalizesState (sepRegionsToMem ro) f p)
    (hf : f rw = some (a, rw'))
    (hk : MProgOkW W callees ro tailPost (k a) rw' P Q) :
    MProgOkW W callees ro tailPost (p.bind k) rw P Q :=
  MProgOkW.of_evalMProgPure_bind (hfunc rw a rw' hf) hk

/-- Standalone rule (`ofStateW`) lifting a pure state transformer into `MProgOkW`. -/
theorem ofStateW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α : Type}
    {f : List RWRegion → Option (α × List RWRegion)}
    {p : MProg α} {rw rw' : List RWRegion} {a : α} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hfunc : FunctionalizesState (sepRegionsToMem ro) f p)
    (hf : f rw = some (a, rw'))
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q a rw'))) :
    MProgOkW W callees ro tailPost p rw P Q :=
  MProgOkW.of_evalMProgPure (hfunc rw a rw' hf) hpost

/-- Lift a pure state-transformer specification into `MProgOkW` on `p.bind k`. -/
theorem funcStateStepW_spec {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α β : Type}
    {f : List RWRegion → Option (α × List RWRegion)}
    {p : MProg α} {k : α → MProg β}
    {Pre : List RWRegion → Prop} {Post : α → List RWRegion → Prop}
    {rw : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hfunc : FunctionalizesState (sepRegionsToMem ro) f p)
    (hpre : Pre rw)
    (hspec : ∀ rw0, Pre rw0 → ∃ a rw', f rw0 = some (a, rw') ∧ Post a rw')
    (hk : ∀ a rw', Post a rw' → MProgOkW W callees ro tailPost (k a) rw' P Q) :
    MProgOkW W callees ro tailPost (p.bind k) rw P Q := by
  obtain ⟨a, rw', hf, hpost⟩ := hspec rw hpre
  exact funcStateStepW hfunc hf (hk a rw' hpost)

/-! ## 3. Owned Struct Functionalization (`funcStructUpdateW`) -/

/-- Predicate asserting that a call-free `MProg` computation `p` updates a head `RWRegion` encoding
    `s : S` (via `c : StructCodec S`) in place to `(f s).1` and returns `(f s).2`, leaving all tail
    regions `rest` untouched. -/
@[expose] def FunctionalizesStruct {S α : Type} (ro : List ReadRegion)
    (c : StructCodec S) (base : BitVec 64) (Pre : S → Prop)
    (f : S → S × α) (p : MProg α) : Prop :=
  ∀ (s : S) (rest : List RWRegion), Pre s →
    evalMProgPure ro p ((base, c.encode s) :: rest) =
      some ((f s).2, (base, c.encode (f s).1) :: rest)

/-- Lift a pure functional struct correctness theorem into `MProgOkW` on a head `RWRegion`. -/
theorem funcStructUpdateW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {S α β : Type}
    {c : StructCodec S} {base : BitVec 64}
    {Pre : S → Prop} {Post : S × α → Prop}
    {f : S → S × α} {p : MProg α} {k : α → MProg β}
    {s : S} {rest : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hfunc : FunctionalizesStruct (sepRegionsToMem ro) c base Pre f p)
    (hspec : ∀ s0, Pre s0 → Post (f s0))
    (hpre : Pre s)
    (hk : Post (f s) →
      MProgOkW W callees ro tailPost (k (f s).2) ((base, c.encode (f s).1) :: rest) P Q) :
    MProgOkW W callees ro tailPost (p.bind k) ((base, c.encode s) :: rest) P Q :=
  MProgOkW.of_evalMProgPure_bind (hfunc s rest hpre) (hk (hspec s hpre))

/-- Standalone `MProgOkW` rule for `funcStructUpdateW` exposing `structOwnW W c base (f s).1`. -/
theorem funcStructUpdateW_standalone {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {S α : Type}
    {c : StructCodec S} {base : BitVec 64}
    {Pre : S → Prop} {Post : S × α → Prop}
    {f : S → S × α} {p : MProg α}
    {s : S} {rest : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hfunc : FunctionalizesStruct (sepRegionsToMem ro) c base Pre f p)
    (hspec : ∀ s0, Pre s0 → Post (f s0))
    (hpre : Pre s)
    (hpost : Post (f s) →
      W.Entails
        (W.sepConj (structOwnW W c base (f s).1)
          (W.sepConj (rwRegionsOwnW W rest) (W.sepConj (regionsOwnW W ro) P)))
        (W.bupd (Q (f s).2 ((base, c.encode (f s).1) :: rest)))) :
    MProgOkW W callees ro tailPost p ((base, c.encode s) :: rest) P Q := by
  refine MProgOkW.of_evalMProgPure (hfunc s rest hpre) ?_
  simp only [rwRegionsOwnW, W.sepConj_assoc]
  exact hpost (hspec s hpre)

/-- Specialization of `funcStructUpdateW` for in-place void (`Unit`-returning) struct transformers. -/
theorem funcStructUpdateW_void {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {S β : Type}
    {c : StructCodec S} {base : BitVec 64}
    {Pre Post : S → Prop} {f : S → S} {p : MProg Unit} {k : Unit → MProg β}
    {s : S} {rest : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hfunc : ∀ (s0 : S) (r : List RWRegion), Pre s0 →
      evalMProgPure (sepRegionsToMem ro) p ((base, c.encode s0) :: r) =
        some ((), (base, c.encode (f s0)) :: r))
    (hspec : ∀ s0, Pre s0 → Post (f s0))
    (hpre : Pre s)
    (hk : Post (f s) →
      MProgOkW W callees ro tailPost (k ()) ((base, c.encode (f s)) :: rest) P Q) :
    MProgOkW W callees ro tailPost (p.bind k) ((base, c.encode s) :: rest) P Q :=
  MProgOkW.of_evalMProgPure_bind (hfunc s rest hpre) (hk (hspec s hpre))

/-! ## 4. Byte-List & Typed-Slice Loop Functionalization (`funcByteLoopW`, `funcSliceLoopW`) -/

/-- Stepwise functionalization of an imperative `forRangeM` loop over `RWRegion.init base bs :: rest`
    into `VDec.High.forRangePure n stepPure bs`. -/
theorem evalMProgPure_forRangeM_byteLoop (ro : List ReadRegion)
    (base : BitVec 64) (rest : List RWRegion) (len : Nat)
    (stepM : Nat → Unit → MProg Unit) (stepPure : Nat → List (BitVec 8) → List (BitVec 8)) :
    ∀ (n : Nat) (bs : List (BitVec 8)),
      bs.length = len →
      (∀ i cur, i < n → cur.length = len →
        evalMProgPure ro (stepM i ()) (RWRegion.init base cur :: rest) =
          some ((), RWRegion.init base (stepPure i cur) :: rest) ∧
        (stepPure i cur).length = len) →
      evalMProgPure ro (forRangeM n stepM ()) (RWRegion.init base bs :: rest) =
        some ((), RWRegion.init base (forRangePure n stepPure bs) :: rest) ∧
      (forRangePure n stepPure bs).length = len
  | 0, bs, hlen, _ => ⟨rfl, hlen⟩
  | n + 1, bs, hlen, hstep => by
      have hsub : ∀ i cur, i < n → cur.length = len →
          evalMProgPure ro (stepM i ()) (RWRegion.init base cur :: rest) =
            some ((), RWRegion.init base (stepPure i cur) :: rest) ∧
          (stepPure i cur).length = len :=
        fun i cur hi hcur => hstep i cur (by omega) hcur
      obtain ⟨hprev, hlenPrev⟩ :=
        evalMProgPure_forRangeM_byteLoop ro base rest len stepM stepPure n bs hlen hsub
      obtain ⟨hlast, hlenLast⟩ := hstep n (forRangePure n stepPure bs) (by omega) hlenPrev
      refine ⟨?_, hlenLast⟩
      rw [forRangeM_succ_back, evalMProgPure_bind, hprev]
      simpa only [Option.bind_some, forRangePure_succ] using hlast

/-- Transfer any pure byte-list theorem directly into `MProgOkW` on a mutable loop. -/
theorem funcByteLoopW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α β : Type}
    {base : BitVec 64} {rest : List RWRegion}
    {f : List (BitVec 8) → List (BitVec 8)}
    {Pre Post : List (BitVec 8) → Prop}
    {p : MProg α} {k : α → MProg β} {a : α}
    {bs : List (BitVec 8)} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hmatch : ∀ bs0, Pre bs0 →
      evalMProgPure (sepRegionsToMem ro) p (RWRegion.init base bs0 :: rest) =
        some (a, RWRegion.init base (f bs0) :: rest))
    (hspec : ∀ bs0, Pre bs0 → Post (f bs0))
    (hpre : Pre bs)
    (hk : Post (f bs) →
      MProgOkW W callees ro tailPost (k a) (RWRegion.init base (f bs) :: rest) P Q) :
    MProgOkW W callees ro tailPost (p.bind k) (RWRegion.init base bs :: rest) P Q :=
  MProgOkW.of_evalMProgPure_bind (hmatch bs hpre) (hk (hspec bs hpre))

/-- Specialization of `funcByteLoopW` directly for `forRangeM n stepM ()`. -/
theorem funcByteLoopW_forRangeM {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {β : Type}
    {base : BitVec 64} {rest : List RWRegion} {n len : Nat}
    {stepM : Nat → Unit → MProg Unit}
    {stepPure : Nat → List (BitVec 8) → List (BitVec 8)}
    {Post : List (BitVec 8) → Prop} {k : Unit → MProg β}
    {bs : List (BitVec 8)} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hlen : bs.length = len)
    (hstep : ∀ i cur, i < n → cur.length = len →
      evalMProgPure (sepRegionsToMem ro) (stepM i ()) (RWRegion.init base cur :: rest) =
        some ((), RWRegion.init base (stepPure i cur) :: rest) ∧
      (stepPure i cur).length = len)
    (hspec : Post (forRangePure n stepPure bs))
    (hk : Post (forRangePure n stepPure bs) → (forRangePure n stepPure bs).length = len →
      MProgOkW W callees ro tailPost (k ())
        (RWRegion.init base (forRangePure n stepPure bs) :: rest) P Q) :
    MProgOkW W callees ro tailPost ((forRangeM n stepM ()).bind k)
      (RWRegion.init base bs :: rest) P Q := by
  obtain ⟨heval, hlen'⟩ :=
    evalMProgPure_forRangeM_byteLoop (sepRegionsToMem ro) base rest len stepM stepPure n bs
      hlen hstep
  exact MProgOkW.of_evalMProgPure_bind heval (hk hspec hlen')

/-- Typed `VDec.High.ByteSlice` loop functionalization preserving slice length `sl.len`. -/
theorem funcSliceLoopW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α β : Type}
    {sl : VDec.High.ByteSlice} {rest : List RWRegion}
    {f : List (BitVec 8) → List (BitVec 8)}
    {Pre Post : List (BitVec 8) → Prop}
    {p : MProg α} {k : α → MProg β} {a : α}
    {bs : List (BitVec 8)} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hlen : bs.length = sl.len)
    (hflen : ∀ bs0, bs0.length = sl.len → Pre bs0 → (f bs0).length = sl.len)
    (hmatch : ∀ bs0, bs0.length = sl.len → Pre bs0 →
      evalMProgPure (sepRegionsToMem ro) p (RWRegion.init sl.base bs0 :: rest) =
        some (a, RWRegion.init sl.base (f bs0) :: rest))
    (hspec : ∀ bs0, bs0.length = sl.len → Pre bs0 → Post (f bs0))
    (hpre : Pre bs)
    (hk : Post (f bs) → (f bs).length = sl.len →
      MProgOkW W callees ro tailPost (k a) (RWRegion.init sl.base (f bs) :: rest) P Q) :
    MProgOkW W callees ro tailPost (p.bind k) (RWRegion.init sl.base bs :: rest) P Q :=
  MProgOkW.of_evalMProgPure_bind (hmatch bs hlen hpre)
    (hk (hspec bs hlen hpre) (hflen bs hlen hpre))

/-! ## 5. Hybrid Block Composition (`hybrid_block_transferW`) -/

/-- Three-stage hybrid refinement congruence over any `W : VDecWorld`. -/
theorem hybrid_block_refinesW (W : VDecWorld) {α β γ : Type}
    (callees : CalleeEnvW W) (ro : List SepRegion)
    {preSrc preBin : MProg α}
    {innerSrc innerBin : α → MProg β}
    {postSrc postBin : α → β → MProg γ}
    (hpre : MProgRefinesW W callees ro preSrc preBin)
    (hinner : ∀ a, MProgRefinesW W callees ro (innerSrc a) (innerBin a))
    (hpost : ∀ a b, MProgRefinesW W callees ro (postSrc a b) (postBin a b)) :
    MProgRefinesW W callees ro
      (preSrc.bind (fun a => (innerSrc a).bind (postSrc a)))
      (preBin.bind (fun a => (innerBin a).bind (postBin a))) :=
  MProgRefinesW.bind hpre (fun a => MProgRefinesW.bind (hinner a) (hpost a))

/-- Hybrid verification & optimization-transfer rule over any `W : VDecWorld`. -/
theorem hybrid_block_transferW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α β γ : Type}
    {preM : MProg α}
    {innerSrc innerBin : α → MProg β}
    {fInner : α → List RWRegion → Option (β × List RWRegion)}
    {postM : α → β → MProg γ}
    {rw : List RWRegion} {P : W.Prop_}
    {Mid : α → List RWRegion → W.Prop_}
    {PreInner : α → List RWRegion → Prop}
    {PostInner : α → β → List RWRegion → Prop}
    {Q : γ → List RWRegion → W.Prop_}
    (hpreM : MProgOkW W callees ro tailPost preM rw P
      (fun a rw1 => W.sepConj (rwRegionsOwnW W rw1) (W.sepConj (regionsOwnW W ro)
        (W.sepConj (W.pure (PreInner a rw1)) (Mid a rw1)))))
    (hfunc : ∀ a, FunctionalizesState (sepRegionsToMem ro) (fInner a) (innerSrc a))
    (hspec : ∀ a rw1, PreInner a rw1 → ∃ b rw2, fInner a rw1 = some (b, rw2) ∧ PostInner a b rw2)
    (href : ∀ a, MProgRefinesW W callees ro (innerSrc a) (innerBin a))
    (hpostM : ∀ a b rw1 rw2, PostInner a b rw2 →
      MProgOkW W callees ro tailPost (postM a b) rw2 (Mid a rw1) Q) :
    MProgOkW W callees ro tailPost
      (preM.bind (fun a => (innerBin a).bind (postM a))) rw P Q := by
  refine MProgOkW.bind hpreM ?_
  intro a rw1
  apply MProgOkW.pure_left
  intro hPreA
  have hrefBind : MProgRefinesW W callees ro ((innerSrc a).bind (postM a))
      ((innerBin a).bind (postM a)) :=
    MProgRefinesW.bind (href a) (fun b => MProgRefinesW.refl W callees ro (postM a b))
  apply hrefBind
  exact funcStateStepW_spec (hfunc a) hPreA (hspec a)
    (fun b rw2 hPostB => hpostM a b rw1 rw2 hPostB)

/-- Hybrid block transfer specialized to an owned `StructCodec` inner transformer over `W : VDecWorld`. -/
theorem hybrid_struct_block_transferW {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {α S β γ : Type}
    {c : StructCodec S} {base : BitVec 64}
    {preM : MProg α}
    {innerSrc innerBin : α → MProg β}
    {fStruct : α → S → S × β}
    {postM : α → β → MProg γ}
    {rw : List RWRegion} {P : W.Prop_}
    {Mid : α → S → List RWRegion → W.Prop_}
    {PreS : α → S → Prop} {PostS : α → S × β → Prop}
    {Q : γ → List RWRegion → W.Prop_}
    (hpreM : MProgOkW W callees ro tailPost preM rw P
      (fun a rw1 => W.sepConj (rwRegionsOwnW W rw1) (W.sepConj (regionsOwnW W ro)
        (W.sepExists fun s => W.sepExists fun rest =>
          W.sepConj (W.pure (rw1 = (base, c.encode s) :: rest ∧ PreS a s)) (Mid a s rest)))))
    (hfunc : ∀ a, FunctionalizesStruct (sepRegionsToMem ro) c base (PreS a) (fStruct a)
      (innerSrc a))
    (hspec : ∀ a s, PreS a s → PostS a (fStruct a s))
    (href : ∀ a, MProgRefinesW W callees ro (innerSrc a) (innerBin a))
    (hpostM : ∀ a s rest, PostS a (fStruct a s) →
      MProgOkW W callees ro tailPost (postM a (fStruct a s).2)
        ((base, c.encode (fStruct a s).1) :: rest) (Mid a s rest) Q) :
    MProgOkW W callees ro tailPost
      (preM.bind (fun a => (innerBin a).bind (postM a))) rw P Q := by
  refine MProgOkW.bind hpreM ?_
  intro a rw1
  apply MProgOkW.exists_left; intro s
  apply MProgOkW.exists_left; intro rest
  apply MProgOkW.pure_left; intro ⟨hrw1, hPreA⟩
  subst hrw1
  have hrefBind : MProgRefinesW W callees ro ((innerSrc a).bind (postM a))
      ((innerBin a).bind (postM a)) :=
    MProgRefinesW.bind (href a) (fun b => MProgRefinesW.refl W callees ro (postM a b))
  apply hrefBind
  exact funcStructUpdateW (hfunc a) (hspec a) hPreA (hpostM a s rest)

/-- Hybrid block transfer specialized to a `ByteSlice` inner loop over `W : VDecWorld`. -/
theorem hybrid_slice_block_transferW {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {α β γ : Type}
    {sl : VDec.High.ByteSlice}
    {preM : MProg α}
    {innerSrc innerBin : α → MProg β}
    {retOf : α → β}
    {fBytes : α → List (BitVec 8) → List (BitVec 8)}
    {postM : α → β → MProg γ}
    {rw : List RWRegion} {P : W.Prop_}
    {Mid : α → List (BitVec 8) → List RWRegion → W.Prop_}
    {PreB PostB : α → List (BitVec 8) → Prop}
    {Q : γ → List RWRegion → W.Prop_}
    (hpreM : MProgOkW W callees ro tailPost preM rw P
      (fun a rw1 => W.sepConj (rwRegionsOwnW W rw1) (W.sepConj (regionsOwnW W ro)
        (W.sepExists fun bs => W.sepExists fun rest =>
          W.sepConj
            (W.pure (rw1 = RWRegion.init sl.base bs :: rest ∧ bs.length = sl.len ∧ PreB a bs))
            (Mid a bs rest)))))
    (hflen : ∀ a bs, bs.length = sl.len → PreB a bs → (fBytes a bs).length = sl.len)
    (hmatch : ∀ a bs rest, bs.length = sl.len → PreB a bs →
      evalMProgPure (sepRegionsToMem ro) (innerSrc a) (RWRegion.init sl.base bs :: rest) =
        some (retOf a, RWRegion.init sl.base (fBytes a bs) :: rest))
    (hspec : ∀ a bs, bs.length = sl.len → PreB a bs → PostB a (fBytes a bs))
    (href : ∀ a, MProgRefinesW W callees ro (innerSrc a) (innerBin a))
    (hpostM : ∀ a bs rest, PostB a (fBytes a bs) → (fBytes a bs).length = sl.len →
      MProgOkW W callees ro tailPost (postM a (retOf a))
        (RWRegion.init sl.base (fBytes a bs) :: rest) (Mid a bs rest) Q) :
    MProgOkW W callees ro tailPost
      (preM.bind (fun a => (innerBin a).bind (postM a))) rw P Q := by
  refine MProgOkW.bind hpreM ?_
  intro a rw1
  apply MProgOkW.exists_left; intro bs
  apply MProgOkW.exists_left; intro rest
  apply MProgOkW.pure_left; intro ⟨hrw1, hlen, hPreA⟩
  subst hrw1
  have hrefBind : MProgRefinesW W callees ro ((innerSrc a).bind (postM a))
      ((innerBin a).bind (postM a)) :=
    MProgRefinesW.bind (href a) (fun b => MProgRefinesW.refl W callees ro (postM a b))
  apply hrefBind
  exact funcSliceLoopW hlen (hflen a) (fun bs0 hl hp => hmatch a bs0 rest hl hp)
    (hspec a) hPreA (hpostM a bs rest)

end VDec.Transfer
