/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicSoundW
public import ProofLib.VDec.High.LensCore
public import ProofLib.VDec.High.Control

/-!
# Architecture-Neutral Mutable Imperative Combinators over `MProg` (`VDec.Transfer.ImperativeCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Architecture-neutral core of `VDec.Transfer.Imperative` (zero `AtomSep`/`SepProp`
  imports): provides typed memory operations (`readFieldM`, `writeFieldM`, `readElemM`,
  `writeElemM`, `readElem8M`/`writeElem8M`, `readElem32M`/`writeElem32M`,
  `readElem64M`/`writeElem64M`), structured imperative control flow (`whileM`, `whilePureCondM`,
  `whileStepM`, `forRangeFromM`, `forRangeM`, `repeatM`), structural algebra, and `MProgOkW`
  compositional, Hoare-logic, and framed call rules for any `W : VDecWorld`.
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open AsmCore VDec.IR VDec.Extract VDec.High

/-! ## Typed Mutable Memory Operations in `MProg` -/

/-- Read a typed scalar field described by `l` at `base + l.off` inside `MProg`. -/
@[expose] def readFieldM {α : Type} (l : FieldLens α) (base : BitVec 64) : MProg α :=
  (MProg.load (base + BitVec.ofNat 64 l.off) l.width).map l.decode

/-- Write a typed scalar field described by `l` at `base + l.off` inside `MProg`. -/
@[expose] def writeFieldM {α : Type} (l : FieldLens α) (base : BitVec 64) (v : α) : MProg Unit :=
  MProg.store (base + BitVec.ofNat 64 l.off) (l.encode v)

/-- Bounds-checked typed read of element `idx` from an inline array described by `arr` at
    `base + arr.baseOff + idx * arr.elemSize` inside `MProg`. -/
@[expose] def readElemM {α : Type} (arr : ArrayLens α) (base : BitVec 64) (idx : Nat) : MProg α :=
  if idx < arr.count then readFieldM (arr.elemAt idx) base else .fail

/-- Bounds-checked typed write of element `idx` into an inline array described by `arr` at
    `base + arr.baseOff + idx * arr.elemSize` inside `MProg`. -/
@[expose] def writeElemM {α : Type} (arr : ArrayLens α) (base : BitVec 64) (idx : Nat) (v : α) :
    MProg Unit :=
  if idx < arr.count then writeFieldM (arr.elemAt idx) base v else .fail

/-- Read an 8-bit element at index `i` from a contiguous buffer rooted at `base`. -/
@[expose] def readElem8M (base : BitVec 64) (i : Nat) : MProg (BitVec 8) :=
  readFieldM (FieldLens.u8 i) base

/-- Write an 8-bit element `v` at index `i` into a contiguous buffer rooted at `base`. -/
@[expose] def writeElem8M (base : BitVec 64) (i : Nat) (v : BitVec 8) : MProg Unit :=
  writeFieldM (FieldLens.u8 i) base v

/-- Read a little-endian 32-bit element at index `i` from a buffer rooted at `base`. -/
@[expose] def readElem32M (base : BitVec 64) (i : Nat) : MProg (BitVec 32) :=
  readFieldM (FieldLens.u32 (4 * i)) base

/-- Write a little-endian 32-bit element `v` at index `i` into a buffer rooted at `base`. -/
@[expose] def writeElem32M (base : BitVec 64) (i : Nat) (v : BitVec 32) : MProg Unit :=
  writeFieldM (FieldLens.u32 (4 * i)) base v

/-- Read a little-endian 64-bit element at index `i` from a buffer rooted at `base`. -/
@[expose] def readElem64M (base : BitVec 64) (i : Nat) : MProg (BitVec 64) :=
  readFieldM (FieldLens.u64 (8 * i)) base

/-- Write a little-endian 64-bit element `v` at index `i` into a buffer rooted at `base`. -/
@[expose] def writeElem64M (base : BitVec 64) (i : Nat) (v : BitVec 64) : MProg Unit :=
  writeFieldM (FieldLens.u64 (8 * i)) base v

/-- Read element `i` from a typed `ByteSlice`. -/
@[expose] def ByteSlice.readM (s : VDec.High.ByteSlice) (i : Nat) : MProg (BitVec 8) :=
  readElem8M s.base i

/-- Write element `i` into a typed `ByteSlice`. -/
@[expose] def ByteSlice.writeM (s : VDec.High.ByteSlice) (i : Nat) (v : BitVec 8) : MProg Unit :=
  writeElem8M s.base i v

/-- Read element `i` from a typed `U32Slice`. -/
@[expose] def U32Slice.readM (s : U32Slice) (i : Nat) : MProg (BitVec 32) :=
  readElem32M s.base i

/-- Write element `i` into a typed `U32Slice`. -/
@[expose] def U32Slice.writeM (s : U32Slice) (i : Nat) (v : BitVec 32) : MProg Unit :=
  writeElem32M s.base i v

/-- Read element `i` from a typed `U64Slice`. -/
@[expose] def U64Slice.readM (s : U64Slice) (i : Nat) : MProg (BitVec 64) :=
  readElem64M s.base i

/-- Write element `i` into a typed `U64Slice`. -/
@[expose] def U64Slice.writeM (s : U64Slice) (i : Nat) (v : BitVec 64) : MProg Unit :=
  writeElem64M s.base i v

theorem readFieldM_eq_readMem {α : Type} (l : FieldLens α) (base : BitVec 64) :
    readFieldM l base =
      .readMem (base + BitVec.ofNat 64 l.off) l.width (fun bs => .ret (l.decode bs)) := rfl

theorem writeFieldM_eq_writeMem {α : Type} (l : FieldLens α) (base : BitVec 64) (v : α) :
    writeFieldM l base v =
      .writeMem (base + BitVec.ofNat 64 l.off) (l.encode v) (.ret ()) := rfl

theorem evalMProgPure_readFieldM {α : Type} (l : FieldLens α)
    (ro : List ReadRegion) (rw : List RWRegion) (base : BitVec 64) :
    evalMProgPure ro (readFieldM l base) rw =
      (readFieldRW l ro rw base).map (fun v => (v, rw)) := by
  simp only [readFieldM, MProg.load, MProg.map, MProg.bind, evalMProgPure, readFieldRW]
  cases readStateMem ro rw (base + BitVec.ofNat 64 l.off) l.width <;> rfl

theorem evalMProgPure_writeFieldM {α : Type} (l : FieldLens α)
    (ro : List ReadRegion) (rw : List RWRegion) (base : BitVec 64) (v : α) :
    evalMProgPure ro (writeFieldM l base v) rw =
      (writeFieldRW l rw base v).map (fun rw' => ((), rw')) := by
  simp only [writeFieldM, MProg.store, evalMProgPure, writeFieldRW]
  cases writeRWRegions rw (base + BitVec.ofNat 64 l.off) (l.encode v) <;> rfl

theorem readElemM_of_lt {α : Type} (arr : ArrayLens α) (base : BitVec 64) {idx : Nat}
    (hidx : idx < arr.count) :
    readElemM arr base idx = readFieldM (arr.elemAt idx) base := by
  simp [readElemM, hidx]

theorem writeElemM_of_lt {α : Type} (arr : ArrayLens α) (base : BitVec 64) {idx : Nat} (v : α)
    (hidx : idx < arr.count) :
    writeElemM arr base idx v = writeFieldM (arr.elemAt idx) base v := by
  simp [writeElemM, hidx]

theorem readElemM_of_ge {α : Type} (arr : ArrayLens α) (base : BitVec 64) {idx : Nat}
    (hge : arr.count ≤ idx) :
    readElemM arr base idx = .fail := by
  simp [readElemM, Nat.not_lt.mpr hge]

theorem writeElemM_of_ge {α : Type} (arr : ArrayLens α) (base : BitVec 64) {idx : Nat} (v : α)
    (hge : arr.count ≤ idx) :
    writeElemM arr base idx v = .fail := by
  simp [writeElemM, Nat.not_lt.mpr hge]

theorem evalMProgPure_readElemM {α : Type} (arr : ArrayLens α)
    (ro : List ReadRegion) (rw : List RWRegion) (base : BitVec 64) (idx : Nat) :
    evalMProgPure ro (readElemM arr base idx) rw =
      (readElemRW arr ro rw base idx).map (fun v => (v, rw)) := by
  by_cases hidx : idx < arr.count
  · simp only [readElemM_of_lt arr base hidx, readElemRW_of_lt arr ro rw base hidx]
    exact evalMProgPure_readFieldM (arr.elemAt idx) ro rw base
  · have hge := Nat.le_of_not_lt hidx
    simp only [readElemM_of_ge arr base hge, readElemRW_of_ge arr ro rw base hge,
      evalMProgPure, Option.map_none]

theorem evalMProgPure_writeElemM {α : Type} (arr : ArrayLens α)
    (ro : List ReadRegion) (rw : List RWRegion) (base : BitVec 64) (idx : Nat) (v : α) :
    evalMProgPure ro (writeElemM arr base idx v) rw =
      (writeElemRW arr rw base idx v).map (fun rw' => ((), rw')) := by
  by_cases hidx : idx < arr.count
  · simp only [writeElemM_of_lt arr base v hidx, writeElemRW_of_lt arr rw base v hidx]
    exact evalMProgPure_writeFieldM (arr.elemAt idx) ro rw base v
  · have hge := Nat.le_of_not_lt hidx
    simp only [writeElemM_of_ge arr base v hge, writeElemRW_of_ge arr rw base v hge,
      evalMProgPure, Option.map_none]

/-! ## Structured Imperative Control Flow in `MProg` -/

/-- Effectful `while` loop bounded by explicit iteration `fuel`. Evaluates `cond s` at each step;
    returns `.fail` if `fuel` reaches `0` before termination. -/
@[expose] def whileM {σ : Type} (cond : σ → MProg Bool) (body : σ → MProg σ) :
    Nat → σ → MProg σ
  | 0, _ => .fail
  | fuel + 1, s =>
      (cond s).bind fun b =>
        if b then (body s).bind (whileM cond body fuel) else .ret s

/-- `while` loop with a pure boolean guard `cond : σ → Bool` and effectful body `body : σ → MProg σ`,
    bounded by explicit iteration `fuel`. -/
@[expose] def whilePureCondM {σ : Type} (cond : σ → Bool) (body : σ → MProg σ) :
    Nat → σ → MProg σ
  | 0, _ => .fail
  | fuel + 1, s =>
      if cond s then (body s).bind (whilePureCondM cond body fuel) else .ret s

/-- General fuel-bounded monadic structured loop whose effectful iteration `step` returns
    `.cont s'` to continue or `.done r` to exit with `r`. Supports multi-block, multi-exit,
    `break`/`continue`, and nested loops with calls, allocas, and typed lenses. -/
@[expose] def whileStepM {σ ρ : Type} (step : σ → MProg (VDec.High.LoopStep σ ρ)) :
    Nat → σ → MProg ρ
  | 0, _ => .fail
  | fuel + 1, s =>
      (step s).bind fun
        | .cont s' => whileStepM step fuel s'
        | .done r => .ret r

/-- Indexed imperative loop executing `body start`, `body (start + 1)`, ...,
    `body (start + count - 1)` in forward order. -/
@[expose] def forRangeFromM {σ : Type} (start : Nat) :
    Nat → (Nat → σ → MProg σ) → σ → MProg σ
  | 0, _, s => .ret s
  | count + 1, body, s => (body start s).bind (forRangeFromM (start + 1) count body)

/-- Indexed imperative loop executing `body 0`, `body 1`, ..., `body (n - 1)` in forward order. -/
@[expose] def forRangeM {σ : Type} (n : Nat) (body : Nat → σ → MProg σ) (s : σ) : MProg σ :=
  forRangeFromM 0 n body s

/-- Exact `k`-step sequential iteration of an effectful state transformer `step : σ → MProg σ`. -/
@[expose] def repeatM {σ : Type} : Nat → (σ → MProg σ) → σ → MProg σ
  | 0, _, s => .ret s
  | k + 1, step, s => (step s).bind (repeatM k step)

/-! ### Unfolding & Structural Algebra for Imperative Loops -/

@[simp] theorem whileM_zero {σ : Type} (cond : σ → MProg Bool) (body : σ → MProg σ) (s : σ) :
    whileM cond body 0 s = .fail := rfl

@[simp] theorem whileM_succ {σ : Type} (cond : σ → MProg Bool) (body : σ → MProg σ)
    (fuel : Nat) (s : σ) :
    whileM cond body (fuel + 1) s =
      (cond s).bind (fun b => if b then (body s).bind (whileM cond body fuel) else .ret s) := rfl

@[simp] theorem whilePureCondM_zero {σ : Type} (cond : σ → Bool) (body : σ → MProg σ) (s : σ) :
    whilePureCondM cond body 0 s = .fail := rfl

@[simp] theorem whilePureCondM_succ {σ : Type} (cond : σ → Bool) (body : σ → MProg σ)
    (fuel : Nat) (s : σ) :
    whilePureCondM cond body (fuel + 1) s =
      if cond s then (body s).bind (whilePureCondM cond body fuel) else .ret s := rfl

theorem whilePureCondM_eq_whileM {σ : Type} (cond : σ → Bool) (body : σ → MProg σ) :
    ∀ (fuel : Nat) (s : σ),
      whilePureCondM cond body fuel s = whileM (fun t => .ret (cond t)) body fuel s
  | 0, _ => rfl
  | fuel + 1, s => by
      simp only [whilePureCondM, whileM, MProg.ret_bind]
      cases cond s
      · rfl
      · simp only [↓reduceIte]
        congr 1
        funext s'
        exact whilePureCondM_eq_whileM cond body fuel s'

@[simp] theorem forRangeFromM_zero {σ : Type} (start : Nat) (body : Nat → σ → MProg σ) (s : σ) :
    forRangeFromM start 0 body s = .ret s := rfl

@[simp] theorem forRangeFromM_succ {σ : Type} (start count : Nat)
    (body : Nat → σ → MProg σ) (s : σ) :
    forRangeFromM start (count + 1) body s =
      (body start s).bind (forRangeFromM (start + 1) count body) := rfl

@[simp] theorem forRangeM_zero {σ : Type} (body : Nat → σ → MProg σ) (s : σ) :
    forRangeM 0 body s = .ret s := rfl

@[simp] theorem repeatM_zero {σ : Type} (step : σ → MProg σ) (s : σ) :
    repeatM 0 step s = .ret s := rfl

@[simp] theorem repeatM_succ {σ : Type} (k : Nat) (step : σ → MProg σ) (s : σ) :
    repeatM (k + 1) step s = (step s).bind (repeatM k step) := rfl

/-- Shifting the starting index of `forRangeFromM` is equivalent to shifting the body's index. -/
theorem forRangeFromM_shift {σ : Type} (a b : Nat) :
    ∀ (count : Nat) (body : Nat → σ → MProg σ) (s : σ),
      forRangeFromM (a + b) count body s =
        forRangeFromM a count (fun i t => body (i + b) t) s
  | 0, _, _ => rfl
  | count + 1, body, s => by
      simp only [forRangeFromM_succ]
      congr 1
      funext s'
      have h1 : a + b + 1 = (a + 1) + b := by omega
      rw [h1]
      exact forRangeFromM_shift (a + 1) b count body s'

/-- Splitting law for `forRangeFromM`: running `m + n` iterations from `start` equals running `m`
    iterations from `start` followed by `n` iterations from `start + m`. -/
theorem forRangeFromM_add {σ : Type} :
    ∀ (m n start : Nat) (body : Nat → σ → MProg σ) (s : σ),
      forRangeFromM start (m + n) body s =
        (forRangeFromM start m body s).bind (forRangeFromM (start + m) n body)
  | 0, n, start, body, s => by
      simp only [Nat.zero_add, Nat.add_zero, forRangeFromM_zero, MProg.ret_bind]
  | m + 1, n, start, body, s => by
      have h1 : m + 1 + n = (m + n) + 1 := by omega
      rw [h1, forRangeFromM_succ, forRangeFromM_succ, MProg.bind_assoc]
      congr 1
      funext s'
      have h2 : start + (m + 1) = (start + 1) + m := by omega
      rw [h2]
      exact forRangeFromM_add m n (start + 1) body s'

/-- Back-stepping equation for `forRangeFromM`: peeling off the final iteration `start + count`. -/
theorem forRangeFromM_succ_back {σ : Type} (start count : Nat)
    (body : Nat → σ → MProg σ) (s : σ) :
    forRangeFromM start (count + 1) body s =
      (forRangeFromM start count body s).bind (body (start + count)) := by
  rw [forRangeFromM_add count 1 start body s]
  congr 1
  funext s'
  simp only [forRangeFromM_succ]
  have hret : forRangeFromM (start + count + 1) 0 body = MProg.ret := by
    funext x
    rfl
  rw [hret, MProg.bind_ret]

/-- Back-stepping equation for `forRangeM`. -/
theorem forRangeM_succ_back {σ : Type} (n : Nat) (body : Nat → σ → MProg σ) (s : σ) :
    forRangeM (n + 1) body s = (forRangeM n body s).bind (body n) := by
  simpa only [forRangeM, Nat.zero_add] using forRangeFromM_succ_back 0 n body s

/-- Index-independent `forRangeFromM` reduces to `repeatM`. -/
theorem forRangeFromM_const {σ : Type} (step : σ → MProg σ) :
    ∀ (start count : Nat) (s : σ),
      forRangeFromM start count (fun _ t => step t) s = repeatM count step s
  | _, 0, _ => rfl
  | start, count + 1, s => by
      simp only [forRangeFromM_succ, repeatM_succ]
      congr 1
      funext s'
      exact forRangeFromM_const step (start + 1) count s'

/-- Splitting law for `repeatM`. -/
theorem repeatM_add {σ : Type} (m n : Nat) (step : σ → MProg σ) (s : σ) :
    repeatM (m + n) step s = (repeatM m step s).bind (repeatM n step) := by
  have h := forRangeFromM_add m n 0 (fun _ t => step t) s
  rw [forRangeFromM_const, forRangeFromM_const] at h
  have htail : forRangeFromM (0 + m) n (fun _ t => step t) = repeatM n step := by
    funext x
    exact forRangeFromM_const step (0 + m) n x
  rwa [htail] at h

/-- Exact `forRangeM` specialization of `forRangeFromM_add`. -/
theorem forRangeM_add {σ : Type} (m n : Nat) (body : Nat → σ → MProg σ) (s : σ) :
    forRangeM (m + n) body s = (forRangeM m body s).bind (forRangeFromM m n body) := by
  simpa only [forRangeM, Nat.zero_add] using forRangeFromM_add m n 0 body s

@[simp] theorem whileStepM_zero {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ)) (s : σ) :
    whileStepM step 0 s = .fail := rfl

@[simp] theorem whileStepM_succ {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ)) (fuel : Nat) (s : σ) :
    whileStepM step (fuel + 1) s =
      (step s).bind (fun
        | .cont s' => whileStepM step fuel s'
        | .done r => .ret r) := rfl

/-- Pointwise congruence between two `whileStepM` loops with equal step functions. -/
theorem whileStepM_congr {σ ρ : Type}
    (step₁ step₂ : σ → MProg (VDec.High.LoopStep σ ρ))
    (hstep : ∀ s, step₁ s = step₂ s) :
    ∀ (fuel : Nat) (s : σ),
      whileStepM step₁ fuel s = whileStepM step₂ fuel s
  | 0, _ => rfl
  | fuel + 1, s => by
      simp only [whileStepM_succ, hstep s]
      congr 1
      funext res
      cases res with
      | cont s' => exact whileStepM_congr step₁ step₂ hstep fuel s'
      | done _ => rfl

/-- Express `whilePureCondM` directly as an instance of `whileStepM`. -/
theorem whilePureCondM_eq_whileStepM {σ : Type} (cond : σ → Bool) (body : σ → MProg σ) :
    ∀ (fuel : Nat) (s : σ),
      whilePureCondM cond body fuel s =
        whileStepM (fun t =>
          if cond t then (body t).map VDec.High.LoopStep.cont else .ret (.done t)) fuel s
  | 0, _ => rfl
  | fuel + 1, s => by
      simp only [whilePureCondM_succ, whileStepM_succ]
      cases cond s with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, MProg.ret_bind]
      | true =>
          simp only [↓reduceIte, MProg.map, MProg.bind_assoc, MProg.ret_bind]
          congr 1
          funext s'
          exact whilePureCondM_eq_whileStepM cond body fuel s'

/-- Express `whileM` directly as an instance of `whileStepM`. -/
theorem whileM_eq_whileStepM {σ : Type} (cond : σ → MProg Bool) (body : σ → MProg σ) :
    ∀ (fuel : Nat) (s : σ),
      whileM cond body fuel s =
        whileStepM (fun t =>
          (cond t).bind fun b =>
            if b then (body t).map VDec.High.LoopStep.cont else .ret (.done t)) fuel s
  | 0, _ => rfl
  | fuel + 1, s => by
      simp only [whileM_succ, whileStepM_succ, MProg.bind_assoc]
      congr 1
      funext b
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, MProg.ret_bind]
      | true =>
          simp only [↓reduceIte, MProg.map, MProg.bind_assoc, MProg.ret_bind]
          congr 1
          funext s'
          exact whileM_eq_whileStepM cond body fuel s'

/-- Equality bridge connecting any 1-fuel-per-iteration recursive function `f : Nat → σ → MProg ρ`
    satisfying the `LoopStep` step equation to `whileStepM step`. -/
theorem whileStepM_eq_of_rec {σ ρ : Type}
    (f : Nat → σ → MProg ρ)
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (h0 : ∀ s, f 0 s = .fail)
    (hsucc : ∀ fuel s, f (fuel + 1) s =
      (step s).bind (fun
        | .cont s' => f fuel s'
        | .done r => .ret r)) :
    ∀ (fuel : Nat) (s : σ), f fuel s = whileStepM step fuel s
  | 0, s => h0 s
  | fuel + 1, s => by
      rw [hsucc, whileStepM_succ]
      congr 1
      funext res
      cases res with
      | cont s' => exact whileStepM_eq_of_rec f step h0 hsucc fuel s'
      | done _ => rfl

private theorem whileStepM_eq_of_rec_k_aux {σ ρ : Type}
    (f : Nat → σ → MProg ρ)
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (k : Nat)
    (hsmall : ∀ r, r < k → ∀ s, f r s = .fail)
    (hstep : ∀ fuel s, f (fuel + k) s =
      (step s).bind (fun
        | .cont s' => f fuel s'
        | .done r => .ret r)) :
    ∀ iters r, r < k → ∀ s, f (iters * k + r) s = whileStepM step iters s
  | 0, r, hr, s => by
      simp only [Nat.zero_mul, Nat.zero_add, whileStepM_zero]
      exact hsmall r hr s
  | iters + 1, r, hr, s => by
      have hmul : (iters + 1) * k + r = (iters * k + r) + k := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm]
      rw [hmul, hstep, whileStepM_succ]
      congr 1
      funext res
      cases res with
      | cont s' => exact whileStepM_eq_of_rec_k_aux f step k hsmall hstep iters r hr s'
      | done _ => rfl

/-- Equality bridge connecting any `k`-fuel-per-iteration recursive function `f : Nat → σ → MProg ρ`
    (`k > 0`) to `whileStepM step (fuel / k)`. -/
theorem whileStepM_eq_of_rec_k {σ ρ : Type}
    (f : Nat → σ → MProg ρ)
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (k : Nat) (hk : 0 < k)
    (hsmall : ∀ r, r < k → ∀ s, f r s = .fail)
    (hstep : ∀ fuel s, f (fuel + k) s =
      (step s).bind (fun
        | .cont s' => f fuel s'
        | .done r => .ret r))
    (fuel : Nat) (s : σ) :
    f fuel s = whileStepM step (fuel / k) s := by
  have hdiv : (fuel / k) * k + fuel % k = fuel := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod fuel k
  have h := whileStepM_eq_of_rec_k_aux f step k hsmall hstep
    (fuel / k) (fuel % k) (Nat.mod_lt fuel hk) s
  rwa [hdiv] at h

/-- Pure evaluation of `whileStepM` reduces directly to `VDec.High.whileStepFuel`. -/
theorem evalMProgPure_whileStepM {σ ρ : Type}
    (ro : List ReadRegion) (step : σ → MProg (VDec.High.LoopStep σ ρ)) :
    ∀ (fuel : Nat) (s : σ) (rw : List RWRegion),
      evalMProgPure ro (whileStepM step fuel s) rw =
        VDec.High.whileStepFuel
          (fun p : σ × List RWRegion =>
            (evalMProgPure ro (step p.1) p.2).map fun
              | (.cont s', rw') => .cont (s', rw')
              | (.done r, rw') => .done (r, rw'))
          fuel (s, rw)
  | 0, _, _ => rfl
  | fuel + 1, s, rw => by
      rw [whileStepM_succ, evalMProgPure_bind, VDec.High.whileStepFuel_succ]
      cases heval : evalMProgPure ro (step s) rw with
      | none => rfl
      | some res =>
          rcases res with ⟨ls, rw'⟩
          cases ls with
          | done r => rfl
          | cont s' =>
              simp only [Option.map_some, Option.bind_some]
              exact evalMProgPure_whileStepM ro step fuel s' rw'

end VDec.Transfer

/-! ## Architecture-Neutral Compositional Rules for `VDec.Extract.MProgOkW` -/

namespace VDec.Extract

open AsmCore AtomSep VDec.IR


/-- Constructor alias for `MProgOkW` on `.ret`. -/
theorem MProgOkW.ret {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {a : α} {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (h : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q a rw))) :
    MProgOkW W callees ro tailPost (.ret a) rw P Q tailReclaim :=
  MProgOkCoreW.ret h

/-- Constructor alias for `MProgOkW` on `.readMem`. -/
theorem MProgOkW.readMem {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} {bs : List (BitVec 8)}
    (hread : readStateMem (sepRegionsToMem ro) rw addr w = some bs)
    (hk : MProgOkW W callees ro tailPost (k bs) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem addr w k) rw P Q tailReclaim :=
  MProgOkCoreW.readMem hread hk

/-- Constructor alias for `MProgOkW` on `.writeMem`. -/
theorem MProgOkW.writeMem {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw rw' : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hwrite : writeRWRegions rw addr patch = some rw')
    (hk : MProgOkW W callees ro tailPost k rw' P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim :=
  MProgOkCoreW.writeMem hwrite hk

/-- Constructor alias for `MProgOkW` on `.call`. -/
theorem MProgOkW.call {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {spec : IRCallSpecW W} {R : W.Prop_}
    {rwOf : List Val → List RWRegion} {pOf : List Val → W.Prop_}
    (hcall : callees.hasCall sym spec)
    (hpre : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (W.sepConj (spec.pre args) R)))
    (hpost : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      W.Entails (W.sepConj (spec.post args rv) R)
        (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf rv)) (W.sepConj (regionsOwnW W ro) (pOf rv)))))
    (hk : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      MProgOkW W callees ro tailPost (k rv) (rwOf rv) (pOf rv) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.call sym args rc k) rw P Q tailReclaim :=
  MProgOkCoreW.call hcall hpre hpost hk

/-- Constructor alias for `MProgOkW` on `.bupd`. -/
theorem MProgOkW.bupd {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw rw' : List RWRegion} {P P' : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hupd : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P'))))
    (hk : MProgOkW W callees ro tailPost p rw' P' Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkCoreW.bupd hupd hk

/-- Constructor alias for `MProgOkW` on `.pure_left`. -/
theorem MProgOkW.pure_left {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {φ : Prop} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hk : φ → MProgOkW W callees ro tailPost p rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw (W.sepConj (W.pure φ) P) Q tailReclaim :=
  MProgOkCoreW.pure_left hk

/-- Constructor alias for `MProgOkW` on `.exists_left`. -/
theorem MProgOkW.exists_left {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α β : Type} {p : MProg α} {rw : List RWRegion} {Φ : β → W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hk : ∀ x : β, MProgOkW W callees ro tailPost p rw (Φ x) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw (W.sepExists Φ) Q tailReclaim :=
  MProgOkCoreW.exists_left hk

/-- Basic-update precondition consequence rule on the residual frame `P` for `MProgOkW`. -/
theorem MProgOkW.bupd_pre {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion}
    {P P' : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P (W.bupd P'))
    (hok : MProgOkW W callees ro tailPost p rw P' Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkCoreW.bupd
    (W.entails_trans
      (W.sepConj_mono_right (rwRegionsOwnW W rw)
        (W.entails_trans (W.sepConj_mono_right (regionsOwnW W ro) hpre)
          (W.bupd_frame_l (regionsOwnW W ro) P')))
      (W.bupd_frame_l (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P')))
    hok

/-- Precondition consequence rule on the residual frame `P` for `MProgOkW`. -/
theorem MProgOkW.conseq_pre {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion}
    {P P' : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P P')
    (hok : MProgOkW W callees ro tailPost p rw P' Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.bupd_pre (W.entails_trans hpre (W.bupd_intro P')) hok

/-- Alias for `MProgOkW.conseq_pre`. -/
theorem MProgOkW.mono_pre {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion}
    {P P' : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P P')
    (hok : MProgOkW W callees ro tailPost p rw P' Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.conseq_pre hpre hok

/-- Full precondition consequence rule over `rwRegionsOwnW W rw ∗ regionsOwnW W ro ∗ P`. -/
theorem MProgOkW.mono_pre_full {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw rw' : List RWRegion}
    {P P' : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P')))
    (hok : MProgOkW W callees ro tailPost p rw' P' Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkCoreW.bupd (W.entails_trans hpre (W.bupd_intro _)) hok

/-- Extract a pure fact `φ` entailed by `rwRegionsOwnW W rw ∗ regionsOwnW W ro ∗ P` without
    consuming any ownership. -/
theorem MProgOkW.assert_pure {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_} {φ : Prop}
    (hφ : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) (W.pure φ))
    (hok : φ → MProgOkW W callees ro tailPost p rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim := by
  refine MProgOkCoreW.bupd ?_ (MProgOkCoreW.pure_left hok)
  refine W.entails_trans (W.assert_pure_left hφ) ?_
  have hperm : W.sepConj (W.pure φ)
        (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) =
      W.sepConj (rwRegionsOwnW W rw)
        (W.sepConj (regionsOwnW W ro) (W.sepConj (W.pure φ) P)) := by
    rw [W.sepConj_left_comm (W.pure φ) (rwRegionsOwnW W rw),
        W.sepConj_left_comm (W.pure φ) (regionsOwnW W ro)]
  rw [hperm]
  exact W.bupd_intro _

/-- Full consequence rule for `MProgOkW` (strengthening `P`, weakening `Q` up to `W.bupd`, and
    weakening `tailPost`). -/
theorem MProgOkW.conseq {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tail1 tail2 : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion}
    {P1 P2 : W.Prop_} {Q1 Q2 : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P1 P2)
    (hpost : ∀ a rw', W.Entails (Q1 a rw') (W.bupd (Q2 a rw')))
    (htail : ∀ rv, W.Entails (tail1 rv) (tail2 rv))
    (hok : MProgOkW W callees ro tail1 p rw P2 Q1 tailReclaim) :
    MProgOkW W callees ro tail2 p rw P1 Q2 tailReclaim := by
  apply MProgOkW.conseq_pre hpre
  clear hpre P1
  induction hok with
  | ret h => exact .ret (W.entails_trans h (W.bupd_bind (hpost _ _)))
  | undef64 _ ih => exact .undef64 fun v => ih v hpost
  | readMem hr _ ih => exact .readMem hr (ih hpost)
  | readMemPtsTo hlen hpre' _ ih => exact .readMemPtsTo hlen hpre' (ih hpost)
  | readMem16 hr _ ih => exact .readMem16 hr (ih hpost)
  | readMem16PtsTo hlen hpre' _ ih => exact .readMem16PtsTo hlen hpre' (ih hpost)
  | readMem32 hr _ ih => exact .readMem32 hr (ih hpost)
  | readMem32PtsTo hlen hpre' _ ih => exact .readMem32PtsTo hlen hpre' (ih hpost)
  | readMemN hr _ ih => exact .readMemN hr (ih hpost)
  | readMemNPtsTo hlen hpre' _ ih => exact .readMemNPtsTo hlen hpre' (ih hpost)
  | writeMem hw _ ih => exact .writeMem hw (ih hpost)
  | readAtomic hal hr _ ih => exact .readAtomic hal hr (ih hpost)
  | writeAtomic hal hlen hw _ ih => exact .writeAtomic hal hlen hw (ih hpost)
  | atomicRmwOp hal hr hw _ ih => exact .atomicRmwOp hal hr hw (ih hpost)
  | casOp hal hr hw _ ih => exact .casOp hal hr hw (ih hpost)
  | stxrOp hal hlen hr hw hfuel _ _ ihS ihF =>
      exact .stxrOp hal hlen hr hw hfuel (ihS hpost) (fun hpos => ihF hpos hpost)
  | call hcall hpre' hpost' _ ih =>
      exact .call hcall hpre' hpost' fun rv hlen hvals => ih rv hlen hvals hpost
  | callIndirect hcall hsret hpre' hpost' _ ih =>
      exact .callIndirect hcall hsret hpre' hpost' fun rv hlen hvals => ih rv hlen hvals hpost
  | callIndirectSret hcall hsret hpre' hpost' _ ih =>
      exact .callIndirectSret hcall hsret hpre' hpost' fun rv hlen hvals => ih rv hlen hvals hpost
  | tailCall hcall hpre' hret =>
      exact .tailCall hcall hpre' fun rv => W.entails_trans (hret rv) (W.bupd_mono (htail rv))
  | tailCallIndirect hcall hsret hpre' hret =>
      exact .tailCallIndirect hcall hsret hpre' fun rv =>
        W.entails_trans (hret rv) (W.bupd_mono (htail rv))
  | callNoRet hcall hpre' hfalse =>
      exact .callNoRet hcall hpre' hfalse
  | bupd hupd _ ih => exact .bupd hupd (ih hpost)
  | pure_left _ ih => exact .pure_left fun hφ => ih hφ hpost
  | exists_left _ ih => exact .exists_left fun x => ih x hpost
  | materialize_uninit addr len _ ih =>
      exact .materialize_uninit addr len fun bs hbs => ih bs hbs hpost

/-- Postcondition monotonicity rule for `MProgOkW` (up to `W.bupd`). -/
theorem MProgOkW.mono_post {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion}
    {P : W.Prop_} {Q1 Q2 : α → List RWRegion → W.Prop_}
    (hpost : ∀ a rw', W.Entails (Q1 a rw') (W.bupd (Q2 a rw')))
    (hok : MProgOkW W callees ro tailPost p rw P Q1 tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q2 tailReclaim :=
  MProgOkW.conseq W.entails_refl hpost (fun _ => W.entails_refl) hok

/-- Monadic bind composition rule for `MProgOkW`. -/
theorem MProgOkW.bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α β : Type} {p : MProg α} {f : α → MProg β}
    {rw : List RWRegion} {P : W.Prop_}
    {Q1 : α → List RWRegion → W.Prop_} {Q2 : β → List RWRegion → W.Prop_}
    (hp : MProgOkW W callees ro tailPost p rw P
      (fun a rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) (Q1 a rw')))
      tailReclaim)
    (hk : ∀ a rw', MProgOkW W callees ro tailPost (f a) rw' (Q1 a rw') Q2 tailReclaim) :
    MProgOkW W callees ro tailPost (p.bind f) rw P Q2 tailReclaim := by
  generalize hQ :
    (fun a rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) (Q1 a rw'))) =
    Qmid at hp
  induction hp with
  | ret h =>
      subst hQ
      exact .bupd h (hk _ _)
  | undef64 _ ih => exact .undef64 fun v => ih v hQ
  | readMem hr _ ih => exact .readMem hr (ih hQ)
  | readMemPtsTo hlen hpre' _ ih => exact .readMemPtsTo hlen hpre' (ih hQ)
  | readMem16 hr _ ih => exact .readMem16 hr (ih hQ)
  | readMem16PtsTo hlen hpre' _ ih => exact .readMem16PtsTo hlen hpre' (ih hQ)
  | readMem32 hr _ ih => exact .readMem32 hr (ih hQ)
  | readMem32PtsTo hlen hpre' _ ih => exact .readMem32PtsTo hlen hpre' (ih hQ)
  | readMemN hr _ ih => exact .readMemN hr (ih hQ)
  | readMemNPtsTo hlen hpre' _ ih => exact .readMemNPtsTo hlen hpre' (ih hQ)
  | writeMem hw _ ih => exact .writeMem hw (ih hQ)
  | readAtomic hal hr _ ih => exact .readAtomic hal hr (ih hQ)
  | writeAtomic hal hlen hw _ ih => exact .writeAtomic hal hlen hw (ih hQ)
  | atomicRmwOp hal hr hw _ ih => exact .atomicRmwOp hal hr hw (ih hQ)
  | casOp hal hr hw _ ih => exact .casOp hal hr hw (ih hQ)
  | stxrOp hal hlen hr hw hfuel _ _ ihS ihF =>
      exact .stxrOp hal hlen hr hw hfuel (ihS hQ) (fun hpos => ihF hpos hQ)
  | call hcall hpre hpost _ ih =>
      exact .call hcall hpre hpost fun rv hlen hvals => ih rv hlen hvals hQ
  | callIndirect hcall hsret hpre hpost _ ih =>
      exact .callIndirect hcall hsret hpre hpost fun rv hlen hvals => ih rv hlen hvals hQ
  | callIndirectSret hcall hsret hpre hpost _ ih =>
      exact .callIndirectSret hcall hsret hpre hpost fun rv hlen hvals => ih rv hlen hvals hQ
  | tailCall hcall hpre hret => exact .tailCall hcall hpre hret
  | tailCallIndirect hcall hsret hpre hret => exact .tailCallIndirect hcall hsret hpre hret
  | callNoRet hcall hpre hfalse => exact .callNoRet hcall hpre hfalse
  | bupd hupd _ ih => exact .bupd hupd (ih hQ)
  | pure_left _ ih => exact .pure_left fun hφ => ih hφ hQ
  | exists_left _ ih => exact .exists_left fun x => ih x hQ
  | materialize_uninit addr len _ ih =>
      exact .materialize_uninit addr len fun bs hbs => ih bs hbs hQ

/-- Lift any successful call-free `evalMProgPure` run directly into `MProgOkW` over any
    `W : VDecWorld`. -/
theorem MProgOkW.of_evalMProgPure {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α}
    {rw rw' : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} {a : α}
    (heval : evalMProgPure (sepRegionsToMem ro) p rw = some (a, rw'))
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q a rw'))) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim := by
  induction p generalizing rw with
  | ret x =>
      simp only [evalMProgPure, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      exact .ret hpost
  | fail => simp [evalMProgPure] at heval
  | undef64 _ _ => simp [evalMProgPure] at heval
  | readMem addr w k ih =>
      simp only [evalMProgPure] at heval
      cases hr : readStateMem (sepRegionsToMem ro) rw addr w with
      | none => simp [hr] at heval
      | some bs =>
          simp only [hr] at heval
          exact .readMem hr (ih bs heval)
  | readMem16 addr k ih =>
      simp only [evalMProgPure] at heval
      cases hr : readStateMem16 (sepRegionsToMem ro) rw addr with
      | none => simp [hr] at heval
      | some bs =>
          simp only [hr] at heval
          exact .readMem16 hr (ih bs heval)
  | readMem32 addr k ih =>
      simp only [evalMProgPure] at heval
      cases hr : readStateMem32 (sepRegionsToMem ro) rw addr with
      | none => simp [hr] at heval
      | some bs =>
          simp only [hr] at heval
          exact .readMem32 hr (ih bs heval)
  | readMemN addr len k ih =>
      simp only [evalMProgPure] at heval
      cases hr : readStateMemN (sepRegionsToMem ro) rw addr len with
      | none => simp [hr] at heval
      | some bs =>
          simp only [hr] at heval
          exact .readMemN hr (ih bs heval)
  | writeMem addr patch k ih =>
      simp only [evalMProgPure] at heval
      cases hw : writeRWRegions rw addr patch with
      | none => simp [hw] at heval
      | some rwMid =>
          simp only [hw] at heval
          exact .writeMem hw (ih heval)
  | readAtomic addr w k ih =>
      simp only [evalMProgPure] at heval
      cases hal : w.isAligned addr with
      | false => simp [hal] at heval
      | true =>
          simp only [hal, ↓reduceIte] at heval
          cases hr : readStateMem (sepRegionsToMem ro) rw addr w with
          | none => simp [hr] at heval
          | some bs =>
              simp only [hr] at heval
              exact .readAtomic hal hr (ih bs heval)
  | writeAtomic addr w patch k ih =>
      simp only [evalMProgPure] at heval
      cases hcond : (w.isAligned addr && patch.length == w.bytes) with
      | false => simp [hcond] at heval
      | true =>
          simp only [hcond, ↓reduceIte] at heval
          have hpair := Bool.and_eq_true_iff.mp hcond
          have hal : w.isAligned addr = true := hpair.1
          have hlen : patch.length = w.bytes := beq_iff_eq.mp hpair.2
          cases hw : writeRWRegions rw addr patch with
          | none => simp [hw] at heval
          | some rw1 =>
              simp only [hw] at heval
              exact .writeAtomic hal hlen hw (ih heval)
  | atomicRmwOp op w addr val k ih =>
      simp only [evalMProgPure] at heval
      cases hal : w.isAligned addr with
      | false => simp [hal] at heval
      | true =>
          simp only [hal, ↓reduceIte] at heval
          cases hr : readRWRegions rw addr w with
          | uninit => simp [hr] at heval
          | miss => simp [hr] at heval
          | hit oldBs =>
              simp only [hr] at heval
              cases hw : writeRWRegions rw addr (encodeAtomicRmwBytes op w oldBs (.i64 val)) with
              | none => simp [hw] at heval
              | some rw1 =>
                  simp only [hw] at heval
                  exact .atomicRmwOp hal hr hw (ih oldBs heval)
  | casOp w addr cmp newVal k ih =>
      simp only [evalMProgPure] at heval
      cases hal : w.isAligned addr with
      | false => simp [hal] at heval
      | true =>
          simp only [hal, ↓reduceIte] at heval
          cases hr : readRWRegions rw addr w with
          | uninit => simp [hr] at heval
          | miss => simp [hr] at heval
          | hit oldBs =>
              simp only [hr] at heval
              cases hw : writeRWRegions rw addr (encodeCasBytes w oldBs (.i64 cmp) (.i64 newVal)) with
              | none => simp [hw] at heval
              | some rw1 =>
                  simp only [hw] at heval
                  exact .casOp hal hr hw (ih oldBs heval)
  | stxrOp _ _ _ _ _ => simp [evalMProgPure] at heval
  | call _ _ _ _ _ => simp [evalMProgPure] at heval
  | callIndirect _ _ _ _ _ => simp [evalMProgPure] at heval
  | callIndirectSret _ _ _ _ _ => simp [evalMProgPure] at heval
  | tailCall _ _ => simp [evalMProgPure] at heval
  | tailCallIndirect _ _ => simp [evalMProgPure] at heval
  | callNoRet _ _ => simp [evalMProgPure] at heval

end VDec.Extract

namespace VDec.Transfer

open AsmCore AtomSep VDec.IR VDec.Extract VDec.High

/-! ## Architecture-Neutral Hoare-Logic Rules over `VDec.Extract.MProgOkW` -/

/-! ### Typed Field & Slice Read/Write Rules (`VDecWorld`) -/

/-- General `MProgOkW` continuation rule for `readFieldM` via `VDec.High.readFieldRW`. -/
theorem MProgOkW.readFieldM_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {l : FieldLens α} {base : BitVec 64} {k : α → MProg β}
    {rw : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_} {v : α}
    (hread : readFieldRW l (sepRegionsToMem ro) rw base = some v)
    (hk : MProgOkW W callees ro tailPost (k v) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((Transfer.readFieldM l base).bind k) rw P Q tailReclaim := by
  simp only [Transfer.readFieldM, MProg.load, MProg.map, MProg.bind]
  unfold readFieldRW at hread
  cases hmem : readStateMem (sepRegionsToMem ro) rw (base + BitVec.ofNat 64 l.off) l.width with
  | none => simp [hmem] at hread
  | some bs =>
      simp only [hmem, Option.map_some, Option.some.injEq] at hread
      subst hread
      exact MProgOkW.readMem hmem hk

/-- Standalone `MProgOkW` rule for `readFieldM` via `VDec.High.readFieldRW`. -/
theorem MProgOkW.readFieldM {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {l : FieldLens α} {base : BitVec 64}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} {v : α}
    (hread : readFieldRW l (sepRegionsToMem ro) rw base = some v)
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q v rw))) :
    MProgOkW W callees ro tailPost (Transfer.readFieldM l base) rw P Q tailReclaim := by
  rw [← MProg.bind_ret (Transfer.readFieldM l base)]
  exact MProgOkW.readFieldM_bind hread (MProgOkW.ret hpost)

/-- Head-region `MProgOkW` continuation rule for `readFieldM`. -/
theorem MProgOkW.readFieldM_head_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {l : FieldLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {k : α → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_} {v : α}
    (hbnd : l.off + l.width.bytes ≤ obs.length)
    (hoff : l.off < 2 ^ 64)
    (hval : readOptField l obs = some v)
    (hk : MProgOkW W callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((Transfer.readFieldM l base).bind k) ((base, obs) :: rest)
      P Q tailReclaim := by
  have hread : readFieldRW l (sepRegionsToMem ro) ((base, obs) :: rest) base = some v := by
    rw [readFieldRW_head l (sepRegionsToMem ro) base obs rest hbnd hoff]
    exact hval
  exact MProgOkW.readFieldM_bind hread hk

/-- Head-region standalone `MProgOkW` rule for `readFieldM`. -/
theorem MProgOkW.readFieldM_head {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {l : FieldLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} {v : α}
    (hbnd : l.off + l.width.bytes ≤ obs.length)
    (hoff : l.off < 2 ^ 64)
    (hval : readOptField l obs = some v)
    (hpost : W.Entails
      (W.sepConj (rwRegionsOwnW W ((base, obs) :: rest)) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q v ((base, obs) :: rest)))) :
    MProgOkW W callees ro tailPost (Transfer.readFieldM l base) ((base, obs) :: rest)
      P Q tailReclaim := by
  rw [← MProg.bind_ret (Transfer.readFieldM l base)]
  exact MProgOkW.readFieldM_head_bind hbnd hoff hval (MProgOkW.ret hpost)

/-- General `MProgOkW` continuation rule for `writeFieldM` via `VDec.High.writeFieldRW`. -/
theorem MProgOkW.writeFieldM_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {l : FieldLens α} {base : BitVec 64} {v : α} {k : Unit → MProg β}
    {rw rw' : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hwrite : writeFieldRW l rw base v = some rw')
    (hk : MProgOkW W callees ro tailPost (k ()) rw' P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((Transfer.writeFieldM l base v).bind k) rw P Q tailReclaim := by
  simp only [Transfer.writeFieldM, MProg.store, MProg.bind]
  exact MProgOkW.writeMem hwrite hk

/-- Standalone `MProgOkW` rule for `writeFieldM` via `VDec.High.writeFieldRW`. -/
theorem MProgOkW.writeFieldM {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {l : FieldLens α} {base : BitVec 64} {v : α}
    {rw rw' : List RWRegion} {P : W.Prop_} {Q : Unit → List RWRegion → W.Prop_}
    (hwrite : writeFieldRW l rw base v = some rw')
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q () rw'))) :
    MProgOkW W callees ro tailPost (Transfer.writeFieldM l base v) rw P Q tailReclaim := by
  rw [← MProg.bind_ret (Transfer.writeFieldM l base v)]
  exact MProgOkW.writeFieldM_bind hwrite (MProgOkW.ret hpost)

/-- Head-region `MProgOkW` continuation rule for `writeFieldM`. -/
theorem MProgOkW.writeFieldM_head_bind {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α β : Type} {l : FieldLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {v : α} {k : Unit → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hbnd : l.off + l.width.bytes ≤ obs.length)
    (hoff : l.off < 2 ^ 64)
    (hk : MProgOkW W callees ro tailPost (k ())
      ((base, writeOptField l obs v) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((Transfer.writeFieldM l base v).bind k)
      ((base, obs) :: rest) P Q tailReclaim :=
  MProgOkW.writeFieldM_bind (writeFieldRW_head l base obs rest v hbnd hoff) hk

/-- Head-region standalone `MProgOkW` rule for `writeFieldM`. -/
theorem MProgOkW.writeFieldM_head {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {l : FieldLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {v : α}
    {P : W.Prop_} {Q : Unit → List RWRegion → W.Prop_}
    (hbnd : l.off + l.width.bytes ≤ obs.length)
    (hoff : l.off < 2 ^ 64)
    (hpost : W.Entails
      (W.sepConj (rwRegionsOwnW W ((base, writeOptField l obs v) :: rest))
        (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q () ((base, writeOptField l obs v) :: rest)))) :
    MProgOkW W callees ro tailPost (Transfer.writeFieldM l base v) ((base, obs) :: rest)
      P Q tailReclaim := by
  rw [← MProg.bind_ret (Transfer.writeFieldM l base v)]
  exact MProgOkW.writeFieldM_head_bind hbnd hoff (MProgOkW.ret hpost)

/-- General `MProgOkW` continuation rule for bounds-checked `ArrayLens` reads via `readElemRW`. -/
theorem MProgOkW.readElemM_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat} {k : α → MProg β}
    {rw : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_} {v : α}
    (hread : readElemRW arr (sepRegionsToMem ro) rw base idx = some v)
    (hk : MProgOkW W callees ro tailPost (k v) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((Transfer.readElemM arr base idx).bind k) rw P Q tailReclaim := by
  by_cases hidx : idx < arr.count
  · rw [readElemM_of_lt arr base hidx]
    rw [readElemRW_of_lt arr (sepRegionsToMem ro) rw base hidx] at hread
    exact MProgOkW.readFieldM_bind hread hk
  · rw [readElemRW_of_ge arr (sepRegionsToMem ro) rw base (Nat.le_of_not_lt hidx)] at hread
    cases hread

/-- Standalone `MProgOkW` Hoare rule for bounds-checked `ArrayLens` reads (`readElemM`). -/
theorem readElemM_okW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} {v : α}
    (hread : readElemRW arr (sepRegionsToMem ro) rw base idx = some v)
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q v rw))) :
    MProgOkW W callees ro tailPost (Transfer.readElemM arr base idx) rw P Q tailReclaim := by
  rw [← MProg.bind_ret (Transfer.readElemM arr base idx)]
  exact MProgOkW.readElemM_bind hread (MProgOkW.ret hpost)

/-- Alias for `readElemM_okW` matching `MProgOkW.readFieldM` dot-notation. -/
theorem MProgOkW.readElemM {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} {v : α}
    (hread : readElemRW arr (sepRegionsToMem ro) rw base idx = some v)
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q v rw))) :
    MProgOkW W callees ro tailPost (Transfer.readElemM arr base idx) rw P Q tailReclaim :=
  readElemM_okW hread hpost

/-- Head-region `MProgOkW` continuation rule for bounds-checked `ArrayLens` reads. -/
theorem MProgOkW.readElemM_head_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {arr : ArrayLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {idx : Nat} {k : α → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_} {v : α}
    (htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length)
    (htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64)
    (hval : readOptElem arr obs idx = some v)
    (hk : MProgOkW W callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((Transfer.readElemM arr base idx).bind k)
      ((base, obs) :: rest) P Q tailReclaim := by
  by_cases hidx : idx < arr.count
  · have hwithin := arr.elemAt_within_totalSpan hidx
    rw [readElemM_of_lt arr base hidx]
    simp only [readOptElem, hidx, ↓reduceIte] at hval
    exact MProgOkW.readFieldM_head_bind (Nat.le_trans hwithin htotal) (by omega) hval hk
  · simp only [readOptElem, hidx, ↓reduceIte] at hval
    cases hval

/-- Head-region standalone `MProgOkW` rule for bounds-checked `ArrayLens` reads. -/
theorem MProgOkW.readElemM_head {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {idx : Nat}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} {v : α}
    (htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length)
    (htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64)
    (hval : readOptElem arr obs idx = some v)
    (hpost : W.Entails
      (W.sepConj (rwRegionsOwnW W ((base, obs) :: rest)) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q v ((base, obs) :: rest)))) :
    MProgOkW W callees ro tailPost (Transfer.readElemM arr base idx) ((base, obs) :: rest)
      P Q tailReclaim := by
  rw [← MProg.bind_ret (Transfer.readElemM arr base idx)]
  exact MProgOkW.readElemM_head_bind htotal htotal64 hval (MProgOkW.ret hpost)

/-- General `MProgOkW` continuation rule for bounds-checked `ArrayLens` writes via `writeElemRW`. -/
theorem MProgOkW.writeElemM_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat} {v : α} {k : Unit → MProg β}
    {rw rw' : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hwrite : writeElemRW arr rw base idx v = some rw')
    (hk : MProgOkW W callees ro tailPost (k ()) rw' P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((Transfer.writeElemM arr base idx v).bind k)
      rw P Q tailReclaim := by
  by_cases hidx : idx < arr.count
  · rw [writeElemM_of_lt arr base v hidx]
    rw [writeElemRW_of_lt arr rw base v hidx] at hwrite
    exact MProgOkW.writeFieldM_bind hwrite hk
  · rw [writeElemRW_of_ge arr rw base v (Nat.le_of_not_lt hidx)] at hwrite
    cases hwrite

/-- Standalone `MProgOkW` Hoare rule for bounds-checked `ArrayLens` writes (`writeElemM`). -/
theorem writeElemM_okW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat} {v : α}
    {rw rw' : List RWRegion} {P : W.Prop_} {Q : Unit → List RWRegion → W.Prop_}
    (hwrite : writeElemRW arr rw base idx v = some rw')
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q () rw'))) :
    MProgOkW W callees ro tailPost (Transfer.writeElemM arr base idx v) rw P Q tailReclaim := by
  rw [← MProg.bind_ret (Transfer.writeElemM arr base idx v)]
  exact MProgOkW.writeElemM_bind hwrite (MProgOkW.ret hpost)

/-- Alias for `writeElemM_okW` matching `MProgOkW.writeFieldM` dot-notation. -/
theorem MProgOkW.writeElemM {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat} {v : α}
    {rw rw' : List RWRegion} {P : W.Prop_} {Q : Unit → List RWRegion → W.Prop_}
    (hwrite : writeElemRW arr rw base idx v = some rw')
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q () rw'))) :
    MProgOkW W callees ro tailPost (Transfer.writeElemM arr base idx v) rw P Q tailReclaim :=
  writeElemM_okW hwrite hpost

/-- Head-region `MProgOkW` continuation rule for bounds-checked `ArrayLens` writes. -/
theorem MProgOkW.writeElemM_head_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {arr : ArrayLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {idx : Nat} {v : α} {k : Unit → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hidx : idx < arr.count)
    (htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length)
    (htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64)
    (hk : MProgOkW W callees ro tailPost (k ())
      ((base, writeOptField (arr.elemAt idx) obs v) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((Transfer.writeElemM arr base idx v).bind k)
      ((base, obs) :: rest) P Q tailReclaim := by
  have hwithin := arr.elemAt_within_totalSpan hidx
  rw [writeElemM_of_lt arr base v hidx]
  exact MProgOkW.writeFieldM_head_bind (Nat.le_trans hwithin htotal) (by omega) hk

/-- Head-region standalone `MProgOkW` rule for bounds-checked `ArrayLens` writes. -/
theorem MProgOkW.writeElemM_head {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {idx : Nat} {v : α}
    {P : W.Prop_} {Q : Unit → List RWRegion → W.Prop_}
    (hidx : idx < arr.count)
    (htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length)
    (htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64)
    (hpost : W.Entails
      (W.sepConj (rwRegionsOwnW W ((base, writeOptField (arr.elemAt idx) obs v) :: rest))
        (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (Q () ((base, writeOptField (arr.elemAt idx) obs v) :: rest)))) :
    MProgOkW W callees ro tailPost (Transfer.writeElemM arr base idx v) ((base, obs) :: rest)
      P Q tailReclaim := by
  rw [← MProg.bind_ret (Transfer.writeElemM arr base idx v)]
  exact MProgOkW.writeElemM_head_bind hidx htotal htotal64 (MProgOkW.ret hpost)

/-- Head-region continuation rule for `readElem8M` over `W : VDecWorld`. -/
theorem MProgOkW.readElem8M_head_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 8} {k : BitVec 8 → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hi : i + 1 ≤ obs.length) (hoff : i < 2 ^ 64)
    (hval : readElem8 obs i = some v)
    (hk : MProgOkW W callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((readElem8M base i).bind k) ((base, obs) :: rest)
      P Q tailReclaim :=
  MProgOkW.readFieldM_head_bind (l := FieldLens.u8 i) hi hoff hval hk

/-- Head-region continuation rule for `writeElem8M` over `W : VDecWorld`. -/
theorem MProgOkW.writeElem8M_head_bind {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 8} {k : Unit → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hi : i + 1 ≤ obs.length) (hoff : i < 2 ^ 64)
    (hk : MProgOkW W callees ro tailPost (k ())
      ((base, writeElem8 obs i v) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((writeElem8M base i v).bind k) ((base, obs) :: rest)
      P Q tailReclaim :=
  MProgOkW.writeFieldM_head_bind (l := FieldLens.u8 i) hi hoff hk

/-- Head-region continuation rule for `readElem32M` over `W : VDecWorld`. -/
theorem MProgOkW.readElem32M_head_bind {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 32} {k : BitVec 32 → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hi : 4 * i + 4 ≤ obs.length) (hoff : 4 * i < 2 ^ 64)
    (hval : readElem32 obs i = some v)
    (hk : MProgOkW W callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((readElem32M base i).bind k) ((base, obs) :: rest)
      P Q tailReclaim :=
  MProgOkW.readFieldM_head_bind (l := FieldLens.u32 (4 * i)) hi hoff hval hk

/-- Head-region continuation rule for `writeElem32M` over `W : VDecWorld`. -/
theorem MProgOkW.writeElem32M_head_bind {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 32} {k : Unit → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hi : 4 * i + 4 ≤ obs.length) (hoff : 4 * i < 2 ^ 64)
    (hk : MProgOkW W callees ro tailPost (k ())
      ((base, writeElem32 obs i v) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((writeElem32M base i v).bind k) ((base, obs) :: rest)
      P Q tailReclaim :=
  MProgOkW.writeFieldM_head_bind (l := FieldLens.u32 (4 * i)) hi hoff hk

/-- Head-region continuation rule for `readElem64M` over `W : VDecWorld`. -/
theorem MProgOkW.readElem64M_head_bind {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 64} {k : BitVec 64 → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hi : 8 * i + 8 ≤ obs.length) (hoff : 8 * i < 2 ^ 64)
    (hval : readElem64 obs i = some v)
    (hk : MProgOkW W callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((readElem64M base i).bind k) ((base, obs) :: rest)
      P Q tailReclaim :=
  MProgOkW.readFieldM_head_bind (l := FieldLens.u64 (8 * i)) hi hoff hval hk

/-- Head-region continuation rule for `writeElem64M` over `W : VDecWorld`. -/
theorem MProgOkW.writeElem64M_head_bind {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 64} {k : Unit → MProg β}
    {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hi : 8 * i + 8 ≤ obs.length) (hoff : 8 * i < 2 ^ 64)
    (hk : MProgOkW W callees ro tailPost (k ())
      ((base, writeElem64 obs i v) :: rest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost ((writeElem64M base i v).bind k) ((base, obs) :: rest)
      P Q tailReclaim :=
  MProgOkW.writeFieldM_head_bind (l := FieldLens.u64 (8 * i)) hi hoff hk

/-! ### Branching & Loop Hoare Rules (`VDecWorld`) -/

/-- Boolean branching rule for `MProgOkW`. -/
theorem MProgOkW.ite {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {c : Bool} {p1 p2 : MProg α} {rw : List RWRegion}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (ht : c = true → MProgOkW W callees ro tailPost p1 rw P Q tailReclaim)
    (hf : c = false → MProgOkW W callees ro tailPost p2 rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (if c then p1 else p2) rw P Q tailReclaim := by
  cases hc : c
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hf hc
  · simpa only [↓reduceIte] using ht hc

/-- Decidable `Prop` branching rule for `MProgOkW`. -/
theorem MProgOkW.ite_prop {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {c : Prop} [Decidable c] {p1 p2 : MProg α} {rw : List RWRegion}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (ht : c → MProgOkW W callees ro tailPost p1 rw P Q tailReclaim)
    (hf : ¬ c → MProgOkW W callees ro tailPost p2 rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (if c then p1 else p2) rw P Q tailReclaim := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

/-- Inductive invariant + decreasing measure rule for `whilePureCondM` over any `W : VDecWorld`. -/
theorem MProgOkW.whilePureCondM_inv {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ : Type}
    (cond : σ → Bool) (body : σ → MProg σ)
    (Inv : σ → List RWRegion → W.Prop_) (m : σ → Nat)
    (hstep : ∀ s rw, cond s = true →
      MProgOkW W callees ro tailPost (body s) rw (Inv s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (W.sepConj (W.pure (m s' < m s)) (Inv s' rw')))) tailReclaim) :
    ∀ {fuel : Nat} {s : σ} {rw : List RWRegion},
      m s < fuel →
      MProgOkW W callees ro tailPost (whilePureCondM cond body fuel s) rw (Inv s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (W.sepConj (W.pure (cond s' = false)) (Inv s' rw')))) tailReclaim
  | 0, s, _, hfuel => by omega
  | fuel + 1, s, rw, hfuel => by
      simp only [whilePureCondM_succ]
      apply MProgOkW.ite
      · intro hcond
        refine MProgOkW.bind (hstep s rw hcond) ?_
        intro s' rw'
        apply MProgOkW.pure_left
        intro hlt
        exact MProgOkW.whilePureCondM_inv cond body Inv m hstep (by omega)
      · intro hcond
        apply MProgOkW.ret
        have h1 : W.Entails
            (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) (Inv s rw)))
            (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro)
              (W.sepConj (W.pure (cond s = false)) (Inv s rw)))) :=
          W.sepConj_mono W.entails_refl
            (W.sepConj_mono W.entails_refl (W.pure_sepConj_intro_left hcond W.entails_refl))
        exact W.entails_trans h1 (W.bupd_intro _)

/-- Postcondition-weakened variant of `MProgOkW.whilePureCondM_inv`. -/
theorem MProgOkW.whilePureCondM_inv_post {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ : Type}
    (cond : σ → Bool) (body : σ → MProg σ)
    (Inv : σ → List RWRegion → W.Prop_) (m : σ → Nat)
    {Q : σ → List RWRegion → W.Prop_}
    (hstep : ∀ s rw, cond s = true →
      MProgOkW W callees ro tailPost (body s) rw (Inv s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (W.sepConj (W.pure (m s' < m s)) (Inv s' rw')))) tailReclaim)
    (hpost : ∀ s' rw', cond s' = false →
      W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) (Inv s' rw')))
        (W.bupd (Q s' rw')))
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : m s < fuel) :
    MProgOkW W callees ro tailPost (whilePureCondM cond body fuel s) rw (Inv s rw) Q tailReclaim := by
  refine MProgOkW.conseq W.entails_refl ?_ (fun _ => W.entails_refl)
    (MProgOkW.whilePureCondM_inv cond body Inv m hstep hfuel)
  intro s' rw'
  have hperm :
      W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (W.sepConj (W.pure (cond s' = false)) (Inv s' rw'))) =
      W.sepConj (W.pure (cond s' = false))
        (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) (Inv s' rw'))) := by
    rw [W.sepConj_left_comm (regionsOwnW W ro) (W.pure (cond s' = false)),
        W.sepConj_left_comm (rwRegionsOwnW W rw') (W.pure (cond s' = false))]
  rw [hperm]
  exact W.pure_sepConj_elim_left (fun hc => hpost s' rw' hc)

/-- Inductive invariant + decreasing measure rule for effectful-condition `whileM` over
    any `W : VDecWorld`. -/
theorem MProgOkW.whileM_inv {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ : Type}
    (cond : σ → MProg Bool) (body : σ → MProg σ)
    (Inv : σ → List RWRegion → W.Prop_)
    (InvPostCond : Bool → σ → List RWRegion → W.Prop_)
    (m : σ → Nat)
    (hcond : ∀ s rw,
      MProgOkW W callees ro tailPost (cond s) rw (Inv s rw)
        (fun b rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (InvPostCond b s rw'))) tailReclaim)
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (body s) rw (InvPostCond true s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (W.sepConj (W.pure (m s' < m s)) (Inv s' rw')))) tailReclaim) :
    ∀ {fuel : Nat} {s : σ} {rw : List RWRegion},
      m s < fuel →
      MProgOkW W callees ro tailPost (whileM cond body fuel s) rw (Inv s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (InvPostCond false s' rw'))) tailReclaim
  | 0, s, _, hfuel => by omega
  | fuel + 1, s, rw, hfuel => by
      simp only [whileM_succ]
      refine MProgOkW.bind (hcond s rw) ?_
      intro b rw1
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact MProgOkW.ret (W.bupd_intro _)
      · simp only [↓reduceIte]
        refine MProgOkW.bind (hstep s rw1) ?_
        intro s' rw2
        apply MProgOkW.pure_left
        intro hlt
        exact MProgOkW.whileM_inv cond body Inv InvPostCond m hcond hstep (by omega)

/-- General Hoare invariant + decreasing measure rule for `whileStepM` over any `W : VDecWorld`,
    allowing the measure `meas` to depend on both pure loop state `σ` and mutable `rw`. -/
theorem whileStepM_ok_rwW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → W.Prop_)
    (meas : σ → List RWRegion → Nat)
    (Post : ρ → List RWRegion → W.Prop_)
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (match res with
            | .cont s' => W.sepConj (W.pure (meas s' rw' < meas s rw)) (Inv s' rw')
            | .done r => Post r rw'))) tailReclaim) :
    ∀ {fuel : Nat} {s : σ} {rw : List RWRegion},
      meas s rw < fuel →
      MProgOkW W callees ro tailPost (whileStepM step fuel s) rw (Inv s rw)
        (fun r rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (Post r rw'))) tailReclaim
  | 0, s, rw, hfuel => by omega
  | fuel + 1, s, rw, hfuel => by
      simp only [whileStepM_succ]
      refine MProgOkW.bind (hstep s rw) ?_
      intro res rw'
      cases res with
      | cont s' =>
          apply MProgOkW.pure_left
          intro hlt
          exact whileStepM_ok_rwW step Inv meas Post hstep (by omega)
      | done r =>
          exact MProgOkW.ret (W.bupd_intro _)

/-- General Hoare invariant + decreasing measure rule for `whileStepM` over any `W : VDecWorld`. -/
theorem whileStepM_okW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → W.Prop_)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → W.Prop_)
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (match res with
            | .cont s' => W.sepConj (W.pure (meas s' < meas s)) (Inv s' rw')
            | .done r => Post r rw'))) tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOkW W callees ro tailPost (whileStepM step fuel s) rw (Inv s rw)
      (fun r rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (Post r rw'))) tailReclaim :=
  whileStepM_ok_rwW step Inv (fun t _ => meas t) Post hstep hfuel

/-- Postcondition-weakened variant of `whileStepM_okW`. -/
theorem whileStepM_ok_postW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → W.Prop_)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → W.Prop_)
    {Q : ρ → List RWRegion → W.Prop_}
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (match res with
            | .cont s' => W.sepConj (W.pure (meas s' < meas s)) (Inv s' rw')
            | .done r => Post r rw'))) tailReclaim)
    (hpost : ∀ r rw',
      W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) (Post r rw')))
        (W.bupd (Q r rw')))
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOkW W callees ro tailPost (whileStepM step fuel s) rw (Inv s rw) Q tailReclaim :=
  MProgOkW.conseq W.entails_refl hpost (fun _ => W.entails_refl)
    (whileStepM_okW step Inv meas Post hstep hfuel)

/-- Alias for `whileStepM_okW` matching `MProgOkW.whilePureCondM_inv` / `MProgOkW.whileM_inv`. -/
theorem MProgOkW.whileStepM_inv {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → W.Prop_)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → W.Prop_)
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (match res with
            | .cont s' => W.sepConj (W.pure (meas s' < meas s)) (Inv s' rw')
            | .done r => Post r rw'))) tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOkW W callees ro tailPost (whileStepM step fuel s) rw (Inv s rw)
      (fun r rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (Post r rw'))) tailReclaim :=
  whileStepM_okW step Inv meas Post hstep hfuel

/-- Indexed loop Hoare invariant rule for `forRangeFromM` over any `W : VDecWorld`. -/
theorem MProgOkW.forRangeFromM_inv {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ : Type}
    (start count : Nat) (body : Nat → σ → MProg σ)
    (Inv : Nat → σ → List RWRegion → W.Prop_)
    (hstep : ∀ i s rw, start ≤ i → i < start + count →
      MProgOkW W callees ro tailPost (body i s) rw (Inv i s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (Inv (i + 1) s' rw'))) tailReclaim) :
    ∀ {s : σ} {rw : List RWRegion},
      MProgOkW W callees ro tailPost (forRangeFromM start count body s) rw (Inv start s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (Inv (start + count) s' rw'))) tailReclaim := by
  induction count generalizing start with
  | zero =>
      intro s rw
      simp only [forRangeFromM_zero, Nat.add_zero]
      exact MProgOkW.ret (W.bupd_intro _)
  | succ count ih =>
      intro s rw
      simp only [forRangeFromM_succ]
      refine MProgOkW.bind (hstep start s rw (Nat.le_refl _) (by omega)) ?_
      intro s' rw'
      have hsub : ∀ i t rw0, start + 1 ≤ i → i < (start + 1) + count →
          MProgOkW W callees ro tailPost (body i t) rw0 (Inv i t rw0)
            (fun s'' rw'' => W.sepConj (rwRegionsOwnW W rw'') (W.sepConj (regionsOwnW W ro)
              (Inv (i + 1) s'' rw''))) tailReclaim :=
        fun i t rw0 hlo hhi => hstep i t rw0 (by omega) (by omega)
      have hgoal := ih (start + 1) hsub (s := s') (rw := rw')
      have heq : (start + 1) + count = start + (count + 1) := by omega
      rwa [heq] at hgoal

/-- Indexed loop Hoare invariant rule for `forRangeM` over any `W : VDecWorld`. -/
theorem MProgOkW.forRangeM_inv {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ : Type}
    (n : Nat) (body : Nat → σ → MProg σ)
    (Inv : Nat → σ → List RWRegion → W.Prop_)
    (hstep : ∀ i s rw, i < n →
      MProgOkW W callees ro tailPost (body i s) rw (Inv i s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (Inv (i + 1) s' rw'))) tailReclaim)
    {s : σ} {rw : List RWRegion} :
    MProgOkW W callees ro tailPost (forRangeM n body s) rw (Inv 0 s rw)
      (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (Inv n s' rw'))) tailReclaim := by
  have h := MProgOkW.forRangeFromM_inv 0 n body Inv (fun i t rw0 _ hhi => hstep i t rw0 (by omega))
    (s := s) (rw := rw)
  simpa only [forRangeM, Nat.zero_add] using h

/-- Step-indexed loop Hoare invariant rule for `repeatM` over any `W : VDecWorld`. -/
theorem MProgOkW.repeatM_inv {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ : Type}
    (k : Nat) (step : σ → MProg σ)
    (Inv : Nat → σ → List RWRegion → W.Prop_)
    (hstep : ∀ i s rw, i < k →
      MProgOkW W callees ro tailPost (step s) rw (Inv i s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (Inv (i + 1) s' rw'))) tailReclaim)
    {s : σ} {rw : List RWRegion} :
    MProgOkW W callees ro tailPost (repeatM k step s) rw (Inv 0 s rw)
      (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (Inv k s' rw'))) tailReclaim := by
  rw [← forRangeFromM_const step 0 k s]
  exact MProgOkW.forRangeM_inv k (fun _ t => step t) Inv hstep

/-- Step-independent Hoare invariant rule for `repeatM` over any `W : VDecWorld`. -/
theorem MProgOkW.repeatM_inv_const {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ : Type}
    (k : Nat) (step : σ → MProg σ)
    (Inv : σ → List RWRegion → W.Prop_)
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (step s) rw (Inv s rw)
        (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (Inv s' rw'))) tailReclaim)
    {s : σ} {rw : List RWRegion} :
    MProgOkW W callees ro tailPost (repeatM k step s) rw (Inv s rw)
      (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (Inv s' rw'))) tailReclaim :=
  MProgOkW.repeatM_inv k step (fun _ t rw0 => Inv t rw0) (fun _ t rw0 _ => hstep t rw0)

/-! ### Framed Call Rules (`VDecWorld`) -/

private theorem sep_frame_pair5 (W : VDecWorld) (A B C D E : W.Prop_) :
    W.sepConj (W.sepConj A B) (W.sepConj C (W.sepConj D E)) =
      W.sepConj (W.sepConj A D) (W.sepConj B (W.sepConj C E)) := by
  rw [W.sepConj_assoc, W.sepConj_left_comm C D E, W.sepConj_left_comm B D (W.sepConj C E),
      ← W.sepConj_assoc]

/-- Ergonomic direct-call rule over any `W : VDecWorld` when the callee touches only a prefix
    `rwSub` of `rwSub ++ rwKeep` and a sub-frame `PSub` of `W.sepConj PSub PKeep`. -/
theorem MProgOkW.call_framed {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {rwSub rwKeep : List RWRegion} {PSub PKeep : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    {spec : IRCallSpecW W} {RSub : W.Prop_}
    {rwSubOut : List Val → List RWRegion} {PSubOut : List Val → W.Prop_}
    (hcall : callees.hasCall sym spec)
    (hpre : W.Entails (W.sepConj (rwRegionsOwnW W rwSub) PSub)
      (W.bupd (W.sepConj (spec.pre args) RSub)))
    (hpost : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      W.Entails (W.sepConj (spec.post args rv) RSub)
        (W.bupd (W.sepConj (rwRegionsOwnW W (rwSubOut rv)) (PSubOut rv))))
    (hk : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      MProgOkW W callees ro tailPost (k rv) (rwSubOut rv ++ rwKeep)
        (W.sepConj (PSubOut rv) PKeep) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.call sym args rc k) (rwSub ++ rwKeep)
      (W.sepConj PSub PKeep) Q tailReclaim := by
  refine MProgOkW.call hcall
    (R := W.sepConj RSub (W.sepConj (rwRegionsOwnW W rwKeep) (W.sepConj (regionsOwnW W ro) PKeep)))
    (rwOf := fun rv => rwSubOut rv ++ rwKeep)
    (pOf := fun rv => W.sepConj (PSubOut rv) PKeep) ?_ ?_ hk
  · rw [rwRegionsOwnW_append, sep_frame_pair5]
    refine W.entails_trans (W.sepConj_mono hpre W.entails_refl) ?_
    refine W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_)
    rw [W.sepConj_assoc]
    exact W.entails_refl
  · intro rv hlen hi64
    rw [rwRegionsOwnW_append, ← W.sepConj_assoc (spec.post args rv) RSub]
    refine W.entails_trans (W.sepConj_mono (hpost rv hlen hi64) W.entails_refl) ?_
    refine W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_)
    rw [← sep_frame_pair5]
    exact W.entails_refl

/-- Direct-call rule over any `W : VDecWorld` when the callee does not touch any `rw` or `ro`
    regions, only a sub-frame `PSub` of `W.sepConj PSub PKeep`. -/
theorem MProgOkW.call_frame_rw {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {rw : List RWRegion} {PSub PKeep : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    {spec : IRCallSpecW W} {RSub : W.Prop_} {PSubOut : List Val → W.Prop_}
    (hcall : callees.hasCall sym spec)
    (hpre : W.Entails PSub (W.bupd (W.sepConj (spec.pre args) RSub)))
    (hpost : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      W.Entails (W.sepConj (spec.post args rv) RSub) (W.bupd (PSubOut rv)))
    (hk : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      MProgOkW W callees ro tailPost (k rv) rw (W.sepConj (PSubOut rv) PKeep) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.call sym args rc k) rw
      (W.sepConj PSub PKeep) Q tailReclaim := by
  have h := MProgOkW.call_framed (tailReclaim := tailReclaim)
    (rwSub := []) (rwKeep := rw) (rwSubOut := fun _ => [])
    (PSub := PSub) (PKeep := PKeep) (PSubOut := PSubOut) (RSub := RSub)
    hcall
    (by
      simp only [rwRegionsOwnW, W.emp_sepConj]
      exact hpre)
    (fun rv hlen hi64 => by
      simp only [rwRegionsOwnW, W.emp_sepConj]
      exact hpost rv hlen hi64)
    (fun rv hlen hi64 => by
      simpa only [List.nil_append] using hk rv hlen hi64)
  simpa only [List.nil_append] using h


end VDec.Transfer
