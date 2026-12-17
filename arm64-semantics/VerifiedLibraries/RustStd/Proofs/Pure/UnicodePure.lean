/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Compressed-Table Models for `core::unicode::unicode_data` (`Pure.UnicodePure`)

Pure mathematical foundation for Rust `libcore`'s compressed Unicode property tables
(`core::unicode::unicode_data::skip_search` and `white_space`):
1. `rustWhitespaceMapBytes` and `rustWhiteSpaceNonAscii` — exact 256-byte `WHITESPACE_MAP` table
   and non-ASCII whitespace predicate.
2. `runWord`, `runCp`, `runOff`, `skipScan`, `findRunIdxAux`, and `skipSearchPure` — pure model of
   `core::unicode::unicode_data::skip_search` over `(SHORT_OFFSET_RUNS, OFFSETS)` byte tables.
3. `validSkipRuns` and `validSkipRuns_sound` — fast decidable validator certifying monotonicity
   and bounds of any `(SHORT_OFFSET_RUNS, OFFSETS)` table pair, plus binary-search step lemmas
   (`strictMono_of_step`, `bsearch_step`, `bsearch_finish`, `findRunIdxAux_*`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

open AtomSep.Pure

/-! ## 1. `white_space::WHITESPACE_MAP` Pure Model -/

/-- Exact 256-byte `core::unicode::unicode_data::white_space::WHITESPACE_MAP` table. -/
def rustWhitespaceMapBytes : List (BitVec 8) :=
  (List.range 256).map fun i =>
    if i == 0x85 || i == 0xA0 then 1#8
    else if i ≤ 0x0A || i == 0x28 || i == 0x29 || i == 0x2F || i == 0x5F then 2#8
    else 0#8

theorem rustWhitespaceMapBytes_length : rustWhitespaceMapBytes.length = 256 := by
  simp [rustWhitespaceMapBytes]

/-- Pure non-ASCII predicate computed by `core::unicode::unicode_data::white_space::lookup`. -/
def rustWhiteSpaceNonAscii (c : Nat) : Bool :=
  c == 0x85 || c == 0xA0 || c == 0x1680 ||
  (0x2000 ≤ c && c ≤ 0x200A) ||
  c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F || c == 0x3000

/-! ## 2. `skip_search` Pure Model Over `(SHORT_OFFSET_RUNS, OFFSETS)` -/

/-- Extract the 32-bit packed run entry at index `i` from a `SHORT_OFFSET_RUNS` byte table. -/
def runWord (runsBytes : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  Arm64.word32OfBytesLE runsBytes (4 * i)

/-- Lower 21-bit end codepoint of run `i`. -/
def runCp (runsBytes : List (BitVec 8)) (i : Nat) : Nat :=
  (runWord runsBytes i &&& 0x1fffff#32).toNat

/-- Upper 11-bit start offset index of run `i` into `OFFSETS`. -/
def runOff (runsBytes : List (BitVec 8)) (i : Nat) : Nat :=
  (runWord runsBytes i >>> 21).toNat

/-- Linear scan through one `OFFSETS` run (`rem = endIdx - 1 - startIdx` steps). -/
def skipScan (offsBytes : List (BitVec 8)) (delta : Nat) : Nat → Nat → Nat → Bool
  | 0, idx, _ => decide (idx % 2 = 1)
  | rem + 1, idx, acc =>
    let acc' := acc + (offsBytes.getD idx 0#8).toNat
    if delta < acc' then decide (idx % 2 = 1)
    else skipScan offsBytes delta rem (idx + 1) acc'

/-- Find the first run index `k < n` with `c < runCp runsBytes k` (returns `n` if none). -/
def findRunIdxAux (runsBytes : List (BitVec 8)) (c : Nat) : Nat → Nat → Nat
  | 0, k => k
  | rem + 1, k =>
    if c < runCp runsBytes k then k
    else findRunIdxAux runsBytes c rem (k + 1)

/-- Pure model of `core::unicode::unicode_data::skip_search`. -/
def skipSearchPure (runsBytes offsBytes : List (BitVec 8)) (c : Nat) : Bool :=
  let n := runsBytes.length / 4
  let k := findRunIdxAux runsBytes c n 0
  let baseCp := if k == 0 then 0 else runCp runsBytes (k - 1)
  let startIdx := runOff runsBytes k
  let endIdx := if k + 1 < n then runOff runsBytes (k + 1) else offsBytes.length
  skipScan offsBytes (c - baseCp) (endIdx - 1 - startIdx) startIdx 0

theorem skipScan_zero (offsBytes : List (BitVec 8)) (delta idx acc : Nat) :
    skipScan offsBytes delta 0 idx acc = decide (idx % 2 = 1) := rfl

theorem skipScan_step_hit {offsBytes : List (BitVec 8)} {delta rem idx acc : Nat}
    (hrem : 0 < rem) (hhit : delta < acc + (offsBytes.getD idx 0#8).toNat) :
    skipScan offsBytes delta rem idx acc = decide (idx % 2 = 1) := by
  cases rem with
  | zero => omega
  | succ rem' => simp only [skipScan, hhit, ↓reduceIte]

theorem skipScan_step_cont {offsBytes : List (BitVec 8)} {delta rem idx acc : Nat}
    (hrem : 0 < rem) (hcont : ¬(delta < acc + (offsBytes.getD idx 0#8).toNat)) :
    skipScan offsBytes delta rem idx acc =
      skipScan offsBytes delta (rem - 1) (idx + 1) (acc + (offsBytes.getD idx 0#8).toNat) := by
  cases rem with
  | zero => omega
  | succ rem' => simp only [skipScan, hcont, ↓reduceIte, Nat.add_sub_cancel]

/-! ## 3. Run-Table Validator & Binary-Search Lemmas -/

/-- Unpack 4-byte little-endian `SHORT_OFFSET_RUNS` entries into `(endCp, startOff)` pairs. -/
def unpackRunsAux : List (BitVec 8) → List (Nat × Nat)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let w := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
    (w % 2097152, w / 2097152) :: unpackRunsAux rest
  | _ => []

private theorem unpackRunsAux_length (bs : List (BitVec 8)) :
    (unpackRunsAux bs).length = bs.length / 4 := by
  match bs with
  | [] | [_] | [_, _] | [_, _, _] => simp [unpackRunsAux]
  | _ :: _ :: _ :: _ :: rest =>
    simp only [unpackRunsAux, List.length_cons, unpackRunsAux_length rest]
    omega

private theorem mul256_or_eq_add (a b : Nat) (hb : b < 256) :
    (a * 256) ||| b = a * 256 + b := by
  have h : (a <<< 8) + b = (a <<< 8) ||| b :=
    Nat.shiftLeft_add_eq_or_of_lt (show b < 2 ^ 8 from hb) a
  simpa [Nat.shiftLeft_eq] using h.symm

private theorem word32OfBytesLE_toNat_eq (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
    (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
  simp only [Arm64.word32OfBytesLE, Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    BitVec.toNat_append, Nat.shiftLeft_eq]
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt
  have hpow : (2 ^ 8 : Nat) = 256 := rfl
  rw [hpow, mul256_or_eq_add _ _ h2, mul256_or_eq_add _ _ h1, mul256_or_eq_add _ _ h0]
  omega

private theorem unpackRunsAux_getElem? (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length / 4) :
    (unpackRunsAux bs)[j]? = some (runCp bs j, runOff bs j) := by
  match bs, j with
  | b0 :: b1 :: b2 :: b3 :: rest, 0 =>
    simp only [unpackRunsAux, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
    have hw := word32OfBytesLE_toNat_eq b0 b1 b2 b3 rest
    have hcp : runCp (b0 :: b1 :: b2 :: b3 :: rest) 0 =
        (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0).toNat % 2097152 := by
      unfold runCp runWord
      rw [Nat.mul_zero, BitVec.toNat_and]
      have hmask : (0x1fffff#32 : BitVec 32).toNat = 2 ^ 21 - 1 := by decide
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    have hoff : runOff (b0 :: b1 :: b2 :: b3 :: rest) 0 =
        (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0).toNat / 2097152 := by
      unfold runOff runWord
      rw [Nat.mul_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hcp, hoff, hw]
    exact ⟨rfl, rfl⟩
  | b0 :: b1 :: b2 :: b3 :: rest, j' + 1 =>
    simp only [unpackRunsAux, List.getElem?_cons_succ]
    have hj' : j' < rest.length / 4 := by simp at hj; omega
    rw [unpackRunsAux_getElem? rest j' hj']
    have hword : runWord (b0 :: b1 :: b2 :: b3 :: rest) (j' + 1) = runWord rest j' := by
      unfold runWord Arm64.word32OfBytesLE
      have hget : ∀ k, (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (j' + 1) + k) 0#8 =
          rest.getD (4 * j' + k) 0#8 := fun k => by
        have heq : 4 * (j' + 1) + k = (4 * j' + k) + 4 := by omega
        rw [heq]
        rfl
      have hget0 : (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (j' + 1)) 0#8 =
          rest.getD (4 * j') 0#8 := by
        simpa using hget 0
      rw [hget 3, hget 2, hget 1, hget0]
    simp only [runCp, runOff, hword]
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp at hj

/-- Linear check that unpacked runs have strictly increasing `(endCp, startOff)`,
    all `startOff < offsLen`, and final `0x10FFFF < endCp`. -/
def checkRunsMonotone (offsLen : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | [(endCp, startIdx)] =>
    decide (0x10FFFF < endCp) && decide (startIdx < offsLen)
  | (endCp, startIdx) :: (nextCp, nextIdx) :: rest =>
    decide (endCp < nextCp) &&
    decide (startIdx < nextIdx) &&
    decide (startIdx < offsLen) &&
    checkRunsMonotone offsLen ((nextCp, nextIdx) :: rest)

/-- Fast decidable validator certifying structural invariants needed by `skip_search` proofs. -/
def validSkipRuns (runsBytes offsBytes : List (BitVec 8)) : Bool :=
  decide (runsBytes.length % 4 = 0) &&
  checkRunsMonotone offsBytes.length (unpackRunsAux runsBytes)

private theorem checkRunsMonotone_props (offsLen : Nat) :
    ∀ runs : List (Nat × Nat),
      checkRunsMonotone offsLen runs = true →
      runs ≠ [] ∧
      (∀ i (hi : i < runs.length), runs[i].2 < offsLen) ∧
      (∀ i (hi : i + 1 < runs.length),
        runs[i].1 < runs[i + 1].1 ∧ runs[i].2 < runs[i + 1].2) ∧
      (∀ hne : 0 < runs.length, 0x10FFFF < runs[runs.length - 1].1)
  | [], h => by simp [checkRunsMonotone] at h
  | [(endCp, startIdx)], h => by
    simp only [checkRunsMonotone, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact h.2
    · intro i hi; simp at hi
    · intro _; exact h.1
  | (endCp, startIdx) :: (nextCp, nextIdx) :: rest, h => by
    simp only [checkRunsMonotone, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hcp, hoff⟩, hlt⟩, hrec⟩
    have ⟨_, hall, hstep, hlast⟩ := checkRunsMonotone_props offsLen ((nextCp, nextIdx) :: rest) hrec
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hlt
      | succ i' => exact hall i' (by simpa using hi)
    · intro i hi
      cases i with
      | zero => exact ⟨hcp, hoff⟩
      | succ i' => exact hstep i' (by simpa using hi)
    · intro _
      simpa using hlast (by simp)

theorem validSkipRuns_sound (runsBytes offsBytes : List (BitVec 8))
    (hval : validSkipRuns runsBytes offsBytes = true) :
    runsBytes.length % 4 = 0 ∧
    0 < runsBytes.length / 4 ∧
    (∀ i, i < runsBytes.length / 4 → runOff runsBytes i < offsBytes.length) ∧
    (∀ i, i + 1 < runsBytes.length / 4 →
      runCp runsBytes i < runCp runsBytes (i + 1) ∧
      runOff runsBytes i < runOff runsBytes (i + 1)) ∧
    0x10FFFF < runCp runsBytes (runsBytes.length / 4 - 1) := by
  simp only [validSkipRuns, Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨hmod, hcheck⟩
  have hlen : (unpackRunsAux runsBytes).length = runsBytes.length / 4 := unpackRunsAux_length runsBytes
  have hget : ∀ j (hj : j < (unpackRunsAux runsBytes).length),
      (unpackRunsAux runsBytes)[j] = (runCp runsBytes j, runOff runsBytes j) := by
    intro j hj
    have hge := unpackRunsAux_getElem? runsBytes j (by omega)
    rw [List.getElem?_eq_getElem hj] at hge
    exact Option.some.inj hge
  have ⟨hne, hall, hstep, hlast⟩ := checkRunsMonotone_props offsBytes.length _ hcheck
  have hpos : 0 < runsBytes.length / 4 := by
    cases hunp : unpackRunsAux runsBytes with
    | nil => exact absurd hunp hne
    | cons _ _ => rw [← hlen, hunp]; simp
  refine ⟨hmod, hpos, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (unpackRunsAux runsBytes).length := by omega
    have h := hall i hi'
    rw [hget i hi'] at h; exact h
  · intro i hi
    have hi' : i < (unpackRunsAux runsBytes).length := by omega
    have hi1' : i + 1 < (unpackRunsAux runsBytes).length := by omega
    have h := hstep i hi1'
    rw [hget i hi', hget (i + 1) hi1'] at h; exact h
  · have hl := hlast (by omega)
    have hidx : (unpackRunsAux runsBytes).length - 1 < (unpackRunsAux runsBytes).length := by omega
    rw [hget _ hidx] at hl
    simpa [hlen] using hl

theorem strictMono_of_step {f : Nat → Nat} {n : Nat}
    (hstep : ∀ i, i + 1 < n → f i < f (i + 1)) :
    ∀ i j, i < j → j < n → f i < f j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases h : i = j'
    · subst h; exact hstep i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (hstep j' hj)

theorem findRunIdxAux_bounds (runs : List (BitVec 8)) (c : Nat) :
    ∀ rem start,
      (∀ j, start ≤ j → j < findRunIdxAux runs c rem start → runCp runs j ≤ c) ∧
      (findRunIdxAux runs c rem start < start + rem →
        c < runCp runs (findRunIdxAux runs c rem start)) ∧
      findRunIdxAux runs c rem start ≤ start + rem
  | 0, start => ⟨fun _ h1 h2 => by simp [findRunIdxAux] at h2; omega,
      fun h => by simp [findRunIdxAux] at h, Nat.le_refl _⟩
  | rem + 1, start => by
    unfold findRunIdxAux
    split
    · rename_i hlt
      exact ⟨fun _ h1 h2 => by omega, fun _ => hlt, by omega⟩
    · rename_i hge
      have ⟨h1, h2, h3⟩ := findRunIdxAux_bounds runs c rem (start + 1)
      refine ⟨fun j hj1 hj2 => ?_, fun hlt => h2 (by omega), by omega⟩
      by_cases heq : j = start
      · subst heq; omega
      · exact h1 j (by omega) hj2

theorem findRunIdxAux_lt_of_last {runs : List (BitVec 8)} {n c : Nat}
    (hn : 0 < n) (hlast : c < runCp runs (n - 1)) :
    findRunIdxAux runs c n 0 < n := by
  have ⟨hprev, _, hle⟩ := findRunIdxAux_bounds runs c n 0
  rcases Nat.lt_or_ge (findRunIdxAux runs c n 0) n with hlt | hge
  · exact hlt
  · have := hprev (n - 1) (Nat.zero_le _) (by omega)
    omega

theorem bsearch_step {runs : List (BitVec 8)} {n c k lo rem step : Nat}
    (hmono : ∀ i j, i < j → j < n → runCp runs i < runCp runs j)
    (hk_lt : k < n)
    (hprev : ∀ j, j < k → runCp runs j ≤ c)
    (hcur : c < runCp runs k)
    (hlo : lo ≤ k) (hhi : k ≤ lo + rem)
    (hstep : lo + step < n) :
    let lo' := if c < runCp runs (lo + step) then lo else lo + step
    lo' ≤ k ∧ k ≤ lo' + max step (rem - step) := by
  dsimp only []
  by_cases hlt : c < runCp runs (lo + step)
  · simp only [hlt, ↓reduceIte]
    have hmax : step ≤ max step (rem - step) := Nat.le_max_left _ _
    refine ⟨hlo, ?_⟩
    rcases Nat.lt_or_ge (lo + step) k with hgt | hle
    · have := hprev (lo + step) hgt
      omega
    · omega
  · simp only [hlt, ↓reduceIte]
    have hmid_lt : lo + step < k := by
      rcases Nat.lt_or_ge (lo + step) k with hlt' | hge'
      · exact hlt'
      · by_cases heq : k = lo + step
        · subst heq; omega
        · have := hmono k (lo + step) (by omega) hstep
          omega
    have hmax : rem - step ≤ max step (rem - step) := Nat.le_max_right _ _
    exact ⟨by omega, by omega⟩

theorem bsearch_finish {runs : List (BitVec 8)} {c k lo : Nat}
    (hprev : ∀ j, j < k → runCp runs j ≤ c)
    (hcur : c < runCp runs k)
    (hlo : lo ≤ k) (hhi : k ≤ lo + 1) :
    lo + (if runCp runs lo ≤ c then 1 else 0) = k := by
  by_cases heq : k = lo
  · subst heq
    have hnot : ¬(runCp runs k ≤ c) := by omega
    simp [hnot]
  · have hlt : lo < k := by omega
    have hle : runCp runs lo ≤ c := hprev lo hlt
    simp [hle]; omega

end VerifiedLibraries.RustStd.Pure

end
