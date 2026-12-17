/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Crochemore-Perrin Two-Way String Search Theory (`VerifiedLibraries.RustStd.Proofs.Pure.TwoWayNextMatchPure`)

- **Layer / Role**: Untrusted pure proof module (`Proofs/Pure`, importing only `ProofLib.Pure`).
- **Purpose**: Defines the pure substring search model (`findSubstrFrom`, `findSubstr?`),
  strict 8-bit lexicographic suffix orders (`StrictOrder8`, `ltFwd`, `ltRev`, `lexLt`),
  maximal-suffix periodicity certificates (`MinPerChain`, `MaxSuffixSpec`), and the complete
  Two-Way searcher soundness invariant (`StrSearcherState`, `TwoWayValid`, `twoWayValid_of_maxSuffix`)
  used by `core::str::pattern::StrSearcher::next_match`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. Pure Substring Search Specification (`findSubstrFrom`, `findSubstr?`) -/

/-- Return the smallest index `idx ≥ pos` with `idx + needle.length ≤ hay.length` and
    `AtomSep.Pure.readSlice hay idx needle.length = needle`, or `none`. -/
@[expose] def findSubstrFrom (hay needle : List (BitVec 8)) (pos : Nat) : Option Nat :=
  if _h : pos + needle.length ≤ hay.length then
    if AtomSep.Pure.readSlice hay pos needle.length == needle then some pos
    else findSubstrFrom hay needle (pos + 1)
  else none
termination_by hay.length + 1 - pos

/-- Return the smallest index `idx` where `needle` occurs as a contiguous subslice of `hay`,
    or `none`. -/
@[expose] def findSubstr? (hay needle : List (BitVec 8)) : Option Nat :=
  findSubstrFrom hay needle 0

theorem findSubstrFrom_of_gt {hay needle : List (BitVec 8)} {pos : Nat}
    (hgt : hay.length < pos + needle.length) :
    findSubstrFrom hay needle pos = none := by
  rw [findSubstrFrom]; simp [show ¬ (pos + needle.length ≤ hay.length) by omega]

theorem findSubstrFrom_of_match {hay needle : List (BitVec 8)} {pos : Nat}
    (hle : pos + needle.length ≤ hay.length)
    (hm : AtomSep.Pure.readSlice hay pos needle.length = needle) :
    findSubstrFrom hay needle pos = some pos := by
  rw [findSubstrFrom]; simp [hle, hm]

theorem findSubstrFrom_of_ne {hay needle : List (BitVec 8)} {pos : Nat}
    (hle : pos + needle.length ≤ hay.length)
    (hne : AtomSep.Pure.readSlice hay pos needle.length ≠ needle) :
    findSubstrFrom hay needle pos = findSubstrFrom hay needle (pos + 1) := by
  rw [findSubstrFrom]; simp [hle, beq_eq_false_iff_ne.mpr hne]

theorem findSubstrFrom_skip {hay needle : List (BitVec 8)} {pos pos' : Nat}
    (hle_pos : pos ≤ pos')
    (hno : ∀ m, pos ≤ m → m < pos' → m + needle.length ≤ hay.length →
      AtomSep.Pure.readSlice hay m needle.length ≠ needle) :
    findSubstrFrom hay needle pos = findSubstrFrom hay needle pos' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle_pos
  induction d generalizing pos with
  | zero => simp
  | succ d ih =>
    by_cases hfit : pos + needle.length ≤ hay.length
    · rw [findSubstrFrom_of_ne hfit (hno pos (Nat.le_refl _) (by omega) hfit),
        show pos + (d + 1) = (pos + 1) + d by omega]
      exact ih (by omega) (fun m hm1 hm2 => hno m (by omega) (by omega))
    · rw [findSubstrFrom_of_gt (by omega), findSubstrFrom_of_gt (by omega)]

theorem findSubstrFrom_eq_some_iff {hay needle : List (BitVec 8)} :
    ∀ {pos idx : Nat},
      findSubstrFrom hay needle pos = some idx ↔
        pos ≤ idx ∧ idx + needle.length ≤ hay.length ∧
        AtomSep.Pure.readSlice hay idx needle.length = needle ∧
        ∀ m, pos ≤ m → m < idx → AtomSep.Pure.readSlice hay m needle.length ≠ needle := by
  intro pos idx
  by_cases hle : pos + needle.length ≤ hay.length
  · by_cases hm : AtomSep.Pure.readSlice hay pos needle.length = needle
    · rw [findSubstrFrom_of_match hle hm]
      refine ⟨fun h => ?_, fun ⟨hp, _, _, hno⟩ => ?_⟩
      · cases h; exact ⟨Nat.le_refl _, hle, hm, fun _ _ _ => by omega⟩
      · exact if heq : pos = idx then heq ▸ rfl else absurd hm (hno pos (Nat.le_refl _) (by omega))
    · rw [findSubstrFrom_of_ne hle hm, findSubstrFrom_eq_some_iff (pos := pos + 1)]
      refine ⟨fun ⟨_, hidx, hmi, hno⟩ => ⟨by omega, hidx, hmi, fun m hpm hmi' => ?_⟩,
              fun ⟨hp, hidx, hmi, hno⟩ => ?_⟩
      · exact if hmp : m = pos then hmp ▸ hm else hno m (by omega) hmi'
      · have hne : pos ≠ idx := fun he => hm (he ▸ hmi)
        exact ⟨by omega, hidx, hmi, fun m hm1 hm2 => hno m (by omega) hm2⟩
  · rw [findSubstrFrom_of_gt (by omega)]
    constructor
    · rintro ⟨⟩
    · rintro ⟨_, _, _, _⟩; omega
termination_by pos => hay.length + 1 - pos

theorem findSubstrFrom_eq_none_iff {hay needle : List (BitVec 8)} {pos : Nat} :
    findSubstrFrom hay needle pos = none ↔
      ∀ m, pos ≤ m → m + needle.length ≤ hay.length →
        AtomSep.Pure.readSlice hay m needle.length ≠ needle := by
  refine ⟨fun hnone m hpm hm hmatch => ?_, fun hall => ?_⟩
  · have hrec : ∀ p, pos ≤ p → p ≤ m → findSubstrFrom hay needle p ≠ none := by
      intro p hp1 hp2
      induction hrem : m - p generalizing p with
      | zero => rw [show p = m by omega, findSubstrFrom_of_match hm hmatch]; simp
      | succ d ih =>
        by_cases hmp : AtomSep.Pure.readSlice hay p needle.length = needle
        · rw [findSubstrFrom_of_match (by omega) hmp]; simp
        · rw [findSubstrFrom_of_ne (by omega) hmp]
          exact ih (p + 1) (by omega) (by omega) (by omega)
    exact hrec pos (Nat.le_refl _) hpm hnone
  · cases h : findSubstrFrom hay needle pos with
    | none => rfl
    | some idx =>
      obtain ⟨hpm, hle, hm, _⟩ := findSubstrFrom_eq_some_iff.mp h
      exact absurd hm (hall idx hpm hle)

theorem findSubstr?_eq_some_iff {hay needle : List (BitVec 8)} {idx : Nat} :
    findSubstr? hay needle = some idx ↔
      idx + needle.length ≤ hay.length ∧
      AtomSep.Pure.readSlice hay idx needle.length = needle ∧
      ∀ m, m < idx → AtomSep.Pure.readSlice hay m needle.length ≠ needle := by
  unfold findSubstr?; rw [findSubstrFrom_eq_some_iff]; simp

theorem findSubstr?_eq_none_iff {hay needle : List (BitVec 8)} :
    findSubstr? hay needle = none ↔
      ∀ m, m + needle.length ≤ hay.length → AtomSep.Pure.readSlice hay m needle.length ≠ needle := by
  unfold findSubstr?; rw [findSubstrFrom_eq_none_iff]; simp

private theorem findSubstrFrom_cons (b : BitVec 8) (rest needle : List (BitVec 8)) (pos : Nat) :
    findSubstrFrom (b :: rest) needle (pos + 1) = (findSubstrFrom rest needle pos).map (· + 1) := by
  by_cases hle : pos + needle.length ≤ rest.length
  · have hle' : (pos + 1) + needle.length ≤ (b :: rest).length := by simp; omega
    have hsl : AtomSep.Pure.readSlice (b :: rest) (pos + 1) needle.length =
        AtomSep.Pure.readSlice rest pos needle.length := by
      unfold AtomSep.Pure.readSlice; simp
    by_cases hm : AtomSep.Pure.readSlice rest pos needle.length = needle
    · rw [findSubstrFrom_of_match hle' (hsl.trans hm), findSubstrFrom_of_match hle hm]; rfl
    · rw [findSubstrFrom_of_ne hle' (hsl ▸ hm), findSubstrFrom_of_ne hle hm]
      exact findSubstrFrom_cons b rest needle (pos + 1)
  · rw [findSubstrFrom_of_gt (by simp; omega), findSubstrFrom_of_gt (by omega)]; rfl
termination_by rest.length + 1 - pos

theorem findSubstr?_singleton_eq_findIdx? (hay : List (BitVec 8)) (c : BitVec 8) :
    findSubstr? hay [c] = hay.findIdx? (· == c) := by
  induction hay with
  | nil => simp [findSubstr?, findSubstrFrom]
  | cons b rest ih =>
    have hle : 0 + ([c] : List (BitVec 8)).length ≤ (b :: rest).length := by simp
    cases hbc : b == c
    · have hne_l : AtomSep.Pure.readSlice (b :: rest) 0 ([c] : List (BitVec 8)).length ≠ [c] := by
        rintro ⟨⟩; simp at hbc
      unfold findSubstr?
      rw [findSubstrFrom_of_ne hle hne_l, findSubstrFrom_cons, List.findIdx?_cons, hbc]
      exact congrArg (Option.map (· + 1)) ih
    · have hbc_eq := beq_iff_eq.mp hbc; subst hbc_eq
      unfold findSubstr?; rw [findSubstrFrom_of_match hle rfl]; simp [List.findIdx?_cons]

private theorem readSlice_getElem_eq {bs : List (BitVec 8)} {off len k : Nat}
    (hlen : off + len ≤ bs.length) (hk : k < len) :
    (AtomSep.Pure.readSlice bs off len)[k]'(by unfold AtomSep.Pure.readSlice; simp; omega) =
      bs[off + k]'(by omega) := by
  unfold AtomSep.Pure.readSlice; simp

theorem readSlice_eq_iff_forall {bs1 bs2 : List (BitVec 8)} {o1 o2 len : Nat}
    (h1 : o1 + len ≤ bs1.length) (h2 : o2 + len ≤ bs2.length) :
    AtomSep.Pure.readSlice bs1 o1 len = AtomSep.Pure.readSlice bs2 o2 len ↔
      ∀ k (hk : k < len), bs1[o1 + k]'(by omega) = bs2[o2 + k]'(by omega) := by
  have hl1 : (AtomSep.Pure.readSlice bs1 o1 len).length = len := by
    unfold AtomSep.Pure.readSlice; simp; omega
  have hl2 : (AtomSep.Pure.readSlice bs2 o2 len).length = len := by
    unfold AtomSep.Pure.readSlice; simp; omega
  refine ⟨fun heq k hk => ?_, fun hall => List.ext_getElem (by omega) fun k _ _ => ?_⟩
  · have h := congrArg (fun l => l[k]?) heq
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      readSlice_getElem_eq h1 hk, readSlice_getElem_eq h2 hk] at h
    exact Option.some.inj h
  · rw [readSlice_getElem_eq h1 (by omega), readSlice_getElem_eq h2 (by omega)]
    exact hall k (by omega)

theorem readSlice_eq_self_iff {hay needle : List (BitVec 8)} {pos : Nat}
    (hle : pos + needle.length ≤ hay.length) :
    AtomSep.Pure.readSlice hay pos needle.length = needle ↔
      ∀ k (hk : k < needle.length), hay[pos + k]'(by omega) = needle[k]'hk := by
  conv => lhs; rhs; rw [← show AtomSep.Pure.readSlice needle 0 needle.length = needle by
    unfold AtomSep.Pure.readSlice; simp]
  rw [readSlice_eq_iff_forall hle (by omega)]; simp

/-! ## 2. Lexicographic Suffix Order & `MaxSuffixSpec` -/

local macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction fun $h => ?_)

private theorem w_idx_eq {α : Type} {xs : List α} (i j : Nat)
    (hi : i < xs.length := by omega) (hj : j < xs.length := by omega)
    (heq : i = j := by omega) :
    xs[i]'hi = xs[j]'hj := heq ▸ rfl

/-- Strict total order on 8-bit bytes (`ltFwd` and `ltRev`). -/
structure StrictOrder8 (lt : BitVec 8 → BitVec 8 → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true
  trichotomy : ∀ a b, a = b ∨ lt a b = true ∨ lt b a = true

@[expose] def ltFwd (a b : BitVec 8) : Bool := decide (a < b)
@[expose] def ltRev (a b : BitVec 8) : Bool := decide (b < a)

theorem strictOrder8_ltFwd : StrictOrder8 ltFwd where
  irrefl a := by simp [ltFwd]
  trans h1 h2 := by simp only [ltFwd, BitVec.lt_def, decide_eq_true_eq] at h1 h2 ⊢; omega
  trichotomy a b :=
    if h1 : a = b then Or.inl h1
    else if h2 : a.toNat < b.toNat then Or.inr (Or.inl (by simp [ltFwd, BitVec.lt_def, h2]))
    else Or.inr (Or.inr (by
      have : a.toNat ≠ b.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      simp [ltFwd, BitVec.lt_def]; omega))

theorem strictOrder8_ltRev : StrictOrder8 ltRev where
  irrefl a := by simp [ltRev]
  trans h1 h2 := by simp only [ltRev, BitVec.lt_def, decide_eq_true_eq] at h1 h2 ⊢; omega
  trichotomy a b := by
    rcases strictOrder8_ltFwd.trichotomy b a with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Strict lexicographic ordering on byte lists induced by `lt`. -/
@[expose] def lexLt (lt : BitVec 8 → BitVec 8 → Bool) (xs ys : List (BitVec 8)) : Prop :=
  (∃ t, ∃ htx : t < xs.length, ∃ hty : t < ys.length,
    (∀ u (_hu : u < t), xs[u]'(by omega) = ys[u]'(by omega)) ∧
    lt (xs[t]'htx) (ys[t]'hty) = true) ∨
  (∃ _hlen : xs.length < ys.length,
    ∀ u (hu : u < xs.length), xs[u]'hu = ys[u]'(by omega))

theorem lexLt_irrefl {lt : BitVec 8 → BitVec 8 → Bool} (ho : StrictOrder8 lt)
    (xs : List (BitVec 8)) : ¬ lexLt lt xs xs := by
  rintro (⟨t, _, _, _, hlt⟩ | ⟨hlen, _⟩)
  · rw [ho.irrefl] at hlt; cases hlt
  · omega

theorem lexLt_asymm {lt : BitVec 8 → BitVec 8 → Bool} (ho : StrictOrder8 lt)
    {xs ys : List (BitVec 8)} (h1 : lexLt lt xs ys) (h2 : lexLt lt ys xs) : False := by
  rcases h1 with ⟨t1, htx1, hty1, heq1, hlt1⟩ | ⟨hlen1, heq1⟩ <;>
    rcases h2 with ⟨t2, hty2, htx2, heq2, hlt2⟩ | ⟨hlen2, heq2⟩
  · by_cases hlt_t : t1 < t2
    · rw [heq2 t1 hlt_t, ho.irrefl] at hlt1; cases hlt1
    · by_cases hgt_t : t2 < t1
      · rw [heq1 t2 hgt_t, ho.irrefl] at hlt2; cases hlt2
      · have ht_eq : t1 = t2 := by omega
        subst ht_eq
        have hc := ho.trans hlt1 hlt2; rw [ho.irrefl] at hc; cases hc
  · rw [heq2 t1 hty1, ho.irrefl] at hlt1; cases hlt1
  · rw [heq1 t2 htx2, ho.irrefl] at hlt2; cases hlt2
  · omega

theorem lexLt_trans {lt : BitVec 8 → BitVec 8 → Bool} (ho : StrictOrder8 lt)
    {xs ys zs : List (BitVec 8)} (h1 : lexLt lt xs ys) (h2 : lexLt lt ys zs) :
    lexLt lt xs zs := by
  rcases h1 with ⟨t1, htx1, hty1, heq1, hlt1⟩ | ⟨hlen1, heq1⟩ <;>
    rcases h2 with ⟨t2, hty2, htz2, heq2, hlt2⟩ | ⟨hlen2, heq2⟩
  · by_cases hc : t1 < t2
    · exact Or.inl ⟨t1, htx1, by omega, fun u hu => (heq1 u hu).trans (heq2 u (by omega)),
        by rwa [← heq2 t1 hc]⟩
    · by_cases hc2 : t2 < t1
      · exact Or.inl ⟨t2, by omega, htz2, fun u hu => (heq1 u (by omega)).trans (heq2 u hu),
          by rwa [heq1 t2 hc2]⟩
      · have ht_eq : t1 = t2 := by omega
        subst ht_eq
        exact Or.inl ⟨t1, htx1, htz2, fun u hu => (heq1 u hu).trans (heq2 u hu), ho.trans hlt1 hlt2⟩
  · exact Or.inl ⟨t1, htx1, by omega, fun u hu => (heq1 u hu).trans (heq2 u (by omega)),
      by rwa [← heq2 t1 hty1]⟩
  · by_cases hc : t2 < xs.length
    · exact Or.inl ⟨t2, hc, htz2, fun u hu => (heq1 u (by omega)).trans (heq2 u hu),
        by rwa [heq1 t2 hc]⟩
    · exact Or.inr ⟨by omega, fun u hu => (heq1 u hu).trans (heq2 u (by omega))⟩
  · exact Or.inr ⟨by omega, fun u hu => (heq1 u hu).trans (heq2 u (by omega))⟩

/-- Inductive witness chain certifying that `p` is the minimal period of `w[i .. i + p)`
    produced by Duval's maximal-suffix scan. -/
inductive MinPerChain (lt : BitVec 8 → BitVec 8 → Bool) (w : List (BitVec 8)) (i : Nat) :
    Nat → Prop where
  | one : MinPerChain lt w i 1
  | step {p_old j₀ k₀ p' : Nat}
      (hprev : MinPerChain lt w i p_old)
      (hp_old : 1 ≤ p_old)
      (hp_le : p_old ≤ j₀ - i)
      (hdiv : (j₀ - i) % p_old = 0)
      (hp' : p' = j₀ + k₀ + 1 - i)
      (hip' : i + p' ≤ w.length)
      (hper_old : ∀ m (_hm1 : i + p_old ≤ m) (_hm2 : m < j₀ + k₀),
        w[m]'(by omega) = w[m - p_old]'(by omega))
      (heq_k : ∀ u (_hu : u < k₀), w[j₀ + u]'(by omega) = w[i + u]'(by omega))
      (hlt_jk : lt (w[j₀ + k₀]'(by omega)) (w[i + k₀]'(by omega)) = true) :
      MinPerChain lt w i p'

/-- Maximal suffix and minimal suffix-period certificate for `w` under `lt`. -/
structure MaxSuffixSpec (lt : BitVec 8 → BitVec 8 → Bool) (w : List (BitVec 8))
    (i p : Nat) : Prop where
  hi_lt : i < w.length
  hp_pos : 1 ≤ p
  hip_le : i + p ≤ w.length
  hper : ∀ m (hm : m < w.length) (_hge : i + p ≤ m), w[m]'hm = w[m - p]'(by omega)
  hmax : ∀ m (_hm : m < w.length) (_hne : m ≠ i), lexLt lt (w.drop m) (w.drop i)
  hmin_per : ∀ d (_hd1 : 1 ≤ d) (_hd2 : d < p),
    ¬ (∀ m (_hm1 : i + d ≤ m) (_hm2 : m < i + p), w[m]'(by omega) = w[m - d]'(by omega))

theorem period_shift_mul {w : List (BitVec 8)} {base per len : Nat}
    (hp : 1 ≤ per) (hbnd : base + len ≤ w.length)
    (hper : ∀ m (_hm1 : base + per ≤ m) (_hm2 : m < base + len),
      w[m]'(by omega) = w[m - per]'(by omega)) :
    ∀ q u (_hlt : u + q * per < len),
      w[base + u + q * per]'(by omega) = w[base + u]'(by omega) := by
  intro q
  induction q with
  | zero => intro _ _; simp
  | succ q ih =>
    intro u hlt
    have hmul : (q + 1) * per = q * per + per := Nat.succ_mul q per
    exact ((hper (base + u + (q + 1) * per) (by omega) (by omega)).trans
      (w_idx_eq (xs := w) (base + u + (q + 1) * per - per) (base + u + q * per))).trans
      (ih u (by omega))

theorem minPer_of_chain {lt : BitVec 8 → BitVec 8 → Bool} (ho : StrictOrder8 lt)
    {w : List (BitVec 8)} {i p : Nat}
    (_hi_lt : i < w.length)
    (hmax : ∀ m (_hm : m < w.length) (_hne : m ≠ i), lexLt lt (w.drop m) (w.drop i))
    (hc : MinPerChain lt w i p) :
    ∀ d (_hd1 : 1 ≤ d) (_hd2 : d < p) (_hid_le : i + p ≤ w.length),
      ¬ (∀ m (_hm1 : i + d ≤ m) (_hm2 : m < i + p), w[m]'(by omega) = w[m - d]'(by omega)) := by
  induction hc with
  | one => intro _ _ _ _; omega
  | @step p_old j₀ k₀ p' _ hp_old hp_le hdiv hp' hip' hper_old heq_k hlt_jk ih =>
    intro d hd1 hdp _ hd_per
    by_cases hd_lt : d < p_old
    · exact ih d hd1 hd_lt (by omega) (fun m hm1 hm2 => hd_per m hm1 (by omega))
    · by_cases hd_eq : d = p_old
      · subst hd_eq
        obtain ⟨q, hq⟩ : ∃ q, j₀ - i = q * d :=
          ⟨(j₀ - i) / d, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)).symm⟩
        have heq_end := period_shift_mul hd1 hip' (fun m hm1 hm2 => hd_per m hm1 hm2) q k₀ (by omega)
        rw [w_idx_eq (xs := w) (i + k₀ + q * d) (j₀ + k₀)] at heq_end
        rw [heq_end, ho.irrefl] at hlt_jk; cases hlt_jk
      · let u := j₀ + k₀ - (i + d)
        by_cases hj_lt : j₀ < i + d
        · let δ := i + d - j₀
          have hbeat : lexLt lt (w.drop i) (w.drop (i + δ)) := by
            refine Or.inl ⟨u, by simp; omega, by simp; omega, fun v hv => ?_, ?_⟩
            · simp only [List.getElem_drop]
              have h1 := heq_k (δ + v) (by omega)
              rw [w_idx_eq (xs := w) (j₀ + (δ + v)) (i + d + v),
                w_idx_eq (xs := w) (i + (δ + v)) (i + δ + v)] at h1
              have h3 := hd_per (i + d + v) (by omega) (by omega)
              rw [w_idx_eq (xs := w) (i + d + v - d) (i + v)] at h3
              exact h3.symm.trans h1
            · simp only [List.getElem_drop]
              have h1 := hd_per (j₀ + k₀) (by omega) (by omega)
              rw [w_idx_eq (xs := w) (j₀ + k₀ - d) (i + u)] at h1
              rw [← h1, w_idx_eq (xs := w) (i + δ + u) (i + k₀)]; exact hlt_jk
          exact lexLt_asymm ho hbeat (hmax (i + δ) (by omega) (by omega))
        · let δ := d - p_old
          obtain ⟨q, hq⟩ : ∃ q, j₀ - i = q * p_old :=
            ⟨(j₀ - i) / p_old, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)).symm⟩
          have hq_ge1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by simp [hq0] at hq; omega
          have hqp : q * p_old = (q - 1) * p_old + p_old := by
            conv => lhs; rw [show q = (q - 1) + 1 by omega, Nat.succ_mul]
          have hbeat : lexLt lt (w.drop i) (w.drop (i + δ)) := by
            refine Or.inl ⟨u, by simp; omega, by simp; omega, fun v hv => ?_, ?_⟩
            · simp only [List.getElem_drop]
              have h1 := hd_per (i + d + v) (by omega) (by omega)
              rw [w_idx_eq (xs := w) (i + d + v - d) (i + v)] at h1
              have h3 := hper_old (i + d + v) (by omega) (by omega)
              rw [w_idx_eq (xs := w) (i + d + v - p_old) (i + δ + v)] at h3
              exact h1.symm.trans h3
            · simp only [List.getElem_drop]
              have h1 := hd_per (j₀ + k₀) (by omega) (by omega)
              rw [w_idx_eq (xs := w) (j₀ + k₀ - d) (i + u)] at h1
              have h4 := period_shift_mul hp_old (len := j₀ + k₀ - i) (by omega)
                (fun m hm1 hm2 => hper_old m hm1 (by omega)) (q - 1) k₀ (by omega)
              rw [← h1, w_idx_eq (xs := w) (i + δ + u) (i + k₀ + (q - 1) * p_old), h4]
              exact hlt_jk
          exact lexLt_asymm ho hbeat (hmax (i + δ) (by omega) (by omega))

private theorem no_left_square_at_max {lt : BitVec 8 → BitVec 8 → Bool} (ho : StrictOrder8 lt)
    {w : List (BitVec 8)} {i d : Nat}
    (hi_lt : i < w.length)
    (hmax : ∀ m (_hm : m < w.length) (_hne : m ≠ i), lexLt lt (w.drop m) (w.drop i))
    (hd_pos : 1 ≤ d) (hd_le : d ≤ i) :
    ¬ (∀ t (_ht1 : t < d) (_ht2 : i + t < w.length),
      w[i - d + t]'(by omega) = w[i + t]'(by omega)) := by
  intro hsq
  by_cases hfit : i + d ≤ w.length
  · rcases hmax (i - d) (by omega) (by omega) with ⟨q, hq1, hq2, heq_q, hlt_q⟩ | ⟨hlen_lt, _⟩
    · simp only [List.length_drop] at hq1 hq2
      have hqd : d ≤ q := by
        by_contra hlt_d
        have h := hsq q (by omega) (by omega)
        simp only [List.getElem_drop] at hlt_q; rw [h, ho.irrefl] at hlt_q; cases hlt_q
      simp only [List.getElem_drop] at heq_q hlt_q
      have hbeat : lexLt lt (w.drop i) (w.drop (i + d)) := by
        refine Or.inl ⟨q - d, by simp; omega, by simp; omega, fun s hs => ?_, ?_⟩
        · simp only [List.getElem_drop]
          have he := heq_q (d + s) (by omega)
          rwa [w_idx_eq (xs := w) (i - d + (d + s)) (i + s),
            w_idx_eq (xs := w) (i + (d + s)) (i + d + s)] at he
        · simp only [List.getElem_drop]
          rwa [w_idx_eq (xs := w) (i + (q - d)) (i - d + q),
            w_idx_eq (xs := w) (i + d + (q - d)) (i + q)]
      exact lexLt_asymm ho hbeat (hmax (i + d) (by omega) (by omega))
    · simp only [List.length_drop] at hlen_lt; omega
  · refine lexLt_asymm ho (Or.inr ⟨by simp; omega, fun u hu => ?_⟩)
      (hmax (i - d) (by omega) (by omega))
    simp only [List.length_drop] at hu; simp only [List.getElem_drop]
    exact (hsq u (by omega) (by omega)).symm

private theorem fn_period_gcd {α : Type} (h : Nat → α) :
    ∀ (a b : Nat), 0 < a → 0 < b →
      (∀ x, h (x + a) = h x) → (∀ x, h (x + b) = h x) →
      ∀ x, h (x + Nat.gcd a b) = h x := by
  intro a b ha hb hpa hpb
  by_cases hab : a = b
  · subst hab; rw [Nat.gcd_self]; exact hpa
  · by_cases hlt : a < b
    · have hsub : ∀ x, h (x + (b - a)) = h x := fun x => by
        have h1 := hpa (x + (b - a))
        rw [show x + (b - a) + a = x + b by omega, hpb x] at h1; exact h1.symm
      rw [show Nat.gcd a b = Nat.gcd a (b - a) by
        conv => lhs; rw [show b = (b - a) + a by omega, Nat.gcd_add_self_right]]
      exact fn_period_gcd h a (b - a) ha (by omega) hpa hsub
    · have hsub : ∀ x, h (x + (a - b)) = h x := fun x => by
        have h1 := hpb (x + (a - b))
        rw [show x + (a - b) + b = x + a by omega, hpa x] at h1; exact h1.symm
      rw [show Nat.gcd a b = Nat.gcd (a - b) b by
        conv => lhs; rw [Nat.gcd_comm, show a = (a - b) + b by omega,
          Nat.gcd_add_self_right, Nat.gcd_comm]]
      exact fn_period_gcd h (a - b) b (by omega) hb hsub hpb
termination_by a b => a + b

/-! ## 3. Complete Two-Way Soundness Invariant (`StrSearcherState`, `TwoWayValid`) -/

/-- Pure fields of Rust's `TwoWaySearcher` inside `core::str::pattern::StrSearcher`. -/
structure StrSearcherState where
  critPos : Nat
  critPosBack : BitVec 64
  period : Nat
  byteset : BitVec 64
  isPeriodic : Bool
  memBack : BitVec 64

/-- Complete Crochemore-Perrin Two-Way soundness invariant for `st` searching `needleBs`. -/
structure TwoWayValid (needleBs : List (BitVec 8)) (st : StrSearcherState) : Prop where
  hne : 1 ≤ needleBs.length
  hcrit_lt : st.critPos < needleBs.length
  hper_pos : 1 ≤ st.period
  hbyteset : ∀ b ∈ needleBs, st.byteset.getLsbD (b.toNat % 64) = true
  hshift_right : ∀ (hayBs : List (BitVec 8)) (pos k : Nat)
    (_hpos : pos + needleBs.length ≤ hayBs.length)
    (_hck : st.critPos ≤ k) (hkn : k < needleBs.length)
    (_hmatch : ∀ r (_hr1 : st.critPos ≤ r) (_hr2 : r < k),
      hayBs[pos + r]'(by omega) = needleBs[r]'(by omega))
    (_hmis : hayBs[pos + k]'(by omega) ≠ needleBs[k]'hkn),
    ∀ m, pos ≤ m → m < pos + (k - st.critPos) + 1 →
      m + needleBs.length ≤ hayBs.length →
      AtomSep.Pure.readSlice hayBs m needleBs.length ≠ needleBs
  hperiodic_props : st.isPeriodic = true →
    st.critPos < st.period ∧
    st.critPos + st.period ≤ needleBs.length ∧
    (∀ j (hj : j + st.period < needleBs.length),
      needleBs[j + st.period]'hj = needleBs[j]'(by omega)) ∧
    ∀ (hayBs : List (BitVec 8)) (pos : Nat)
      (_hpos : pos + needleBs.length ≤ hayBs.length)
      (_hright : ∀ r (_hr1 : st.critPos ≤ r) (hr2 : r < needleBs.length),
        hayBs[pos + r]'(by omega) = needleBs[r]'hr2)
      (_hne_pos : AtomSep.Pure.readSlice hayBs pos needleBs.length ≠ needleBs),
      ∀ m, pos ≤ m → m < pos + st.period →
        m + needleBs.length ≤ hayBs.length →
        AtomSep.Pure.readSlice hayBs m needleBs.length ≠ needleBs
  hnonperiodic_props : st.isPeriodic = false →
    st.period = Nat.max (needleBs.length - st.critPos) st.critPos + 1 ∧
    ∀ (hayBs : List (BitVec 8)) (pos : Nat)
      (_hpos : pos + needleBs.length ≤ hayBs.length)
      (_hright : ∀ r (_hr1 : st.critPos ≤ r) (hr2 : r < needleBs.length),
        hayBs[pos + r]'(by omega) = needleBs[r]'hr2)
      (_hne_pos : AtomSep.Pure.readSlice hayBs pos needleBs.length ≠ needleBs),
      ∀ m, pos ≤ m → m < pos + st.period →
        m + needleBs.length ≤ hayBs.length →
        AtomSep.Pure.readSlice hayBs m needleBs.length ≠ needleBs

/-- Unconditional non-vacuity witness for `TwoWayValid` on any single-byte needle `[b]`. -/
theorem TwoWayValid_init (b : BitVec 8) :
    TwoWayValid [b]
      { critPos := 0, critPosBack := 0#64, period := 1,
        byteset := (1#64 : BitVec 64) <<< (b.toNat % 64),
        isPeriodic := true, memBack := 0#64 } where
  hne := by simp
  hcrit_lt := by simp
  hper_pos := by simp
  hbyteset := by
    intro x hx
    simp only [List.mem_singleton] at hx
    rw [hx, BitVec.getLsbD_shiftLeft]
    have hlt : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    simp [hlt]
  hshift_right := by
    intro hayBs pos k hpos _ hkn _ hmis m hm1 hm2 _ heq
    have hk0 : k = 0 := by simp at hkn; omega
    have hm_eq : m = pos := by omega
    subst hk0
    rw [hm_eq] at heq
    have h0 := congrArg (fun xs => xs[0]?) heq
    simp only [AtomSep.Pure.readSlice, List.getElem?_take, List.getElem?_drop] at h0
    have hpos_lt : pos < hayBs.length := by simp at hpos; omega
    simp only [Nat.add_zero, List.getElem?_eq_getElem hpos_lt, List.getElem?_cons_zero] at h0
    exact hmis (by simpa using h0)
  hperiodic_props := by
    intro _
    refine ⟨by simp, by simp, fun j hj => by simp at hj, ?_⟩
    intro hayBs pos hpos _ hne_pos m hm1 hm2 _
    have hm_eq : m = pos := by simp at hm2; omega
    rwa [hm_eq]
  hnonperiodic_props := fun h => by cases h

private theorem beat_max_suffix {lt : BitVec 8 → BitVec 8 → Bool} (ho : StrictOrder8 lt)
    {w : List (BitVec 8)} {i p d idx : Nat}
    (hs : MaxSuffixSpec lt w i p) (hd_pos : 1 ≤ d) (hi_le : i ≤ idx) (hid_lt : idx + d < w.length)
    (hpre : ∀ s (_hs : s < idx), w[s]'(by omega) = w[s + d]'(by omega))
    (hlt : lt (w[idx]'(by omega)) (w[idx + d]'hid_lt) = true) : False := by
  have hbeat : lexLt lt (w.drop i) (w.drop (i + d)) := by
    refine Or.inl ⟨idx - i, by simp; omega, by simp; omega, fun u hu => ?_, ?_⟩
    · simp only [List.getElem_drop]
      have h := hpre (i + u) (by omega)
      rwa [w_idx_eq (xs := w) (i + u + d) (i + d + u)] at h
    · simp only [List.getElem_drop]
      rwa [w_idx_eq (xs := w) (i + (idx - i)) idx, w_idx_eq (xs := w) (i + d + (idx - i)) (idx + d)]
  exact lexLt_asymm ho hbeat (hs.hmax (i + d) (by omega) (by omega))

private theorem twoWayValid_core {w : List (BitVec 8)}
    {i₁ p₁ i₂ p₂ crit p₀ : Nat} {critBack byteset : BitVec 64}
    (hs1 : MaxSuffixSpec ltFwd w i₁ p₁)
    (hs2 : MaxSuffixSpec ltRev w i₂ p₂)
    (hcrit_lt : crit < w.length) (hp₀_pos : 1 ≤ p₀) (hcp_le : crit + p₀ ≤ w.length)
    (hi1_le : i₁ ≤ crit) (hi2_le : i₂ ≤ crit)
    (hper_s : ∀ m (hm : m < w.length) (_hge : crit + p₀ ≤ m), w[m]'hm = w[m - p₀]'(by omega))
    (hmin_s : ∀ d (_hd1 : 1 ≤ d) (_hd2 : d < p₀),
      ¬ (∀ m (_hm1 : crit + d ≤ m) (_hm2 : m < crit + p₀), w[m]'(by omega) = w[m - d]'(by omega)))
    (hno_sq : ∀ d, 1 ≤ d → d ≤ crit →
      ¬ (∀ t (_ht1 : t < d) (_ht2 : crit + t < w.length),
        w[crit - d + t]'(by omega) = w[crit + t]'(by omega))) :
    ((AtomSep.Pure.readSlice w 0 crit = AtomSep.Pure.readSlice w p₀ crit) →
      (∀ idx (hidx : idx < w.length), idx < p₀ →
        byteset.getLsbD ((w[idx]'hidx).toNat % 64) = true) →
      TwoWayValid w {
        critPos := crit, critPosBack := critBack, period := p₀,
        byteset := byteset, isPeriodic := true, memBack := BitVec.ofNat 64 w.length }) ∧
    ((AtomSep.Pure.readSlice w 0 crit ≠ AtomSep.Pure.readSlice w p₀ crit) →
      (∀ idx (hidx : idx < w.length),
        byteset.getLsbD ((w[idx]'hidx).toNat % 64) = true) →
      TwoWayValid w {
        critPos := crit, critPosBack := critBack,
        period := Nat.max (w.length - crit) crit + 1,
        byteset := byteset, isPeriodic := false, memBack := 0xffffffffffffffff#64 }) := by
  have hn : 1 ≤ w.length := by omega
  have hshift_r : ∀ (hayBs : List (BitVec 8)) (pos k : Nat)
      (_hpos_le : pos + w.length ≤ hayBs.length)
      (_hck : crit ≤ k) (hkw : k < w.length)
      (_hmatch_r : ∀ r (_hr1 : crit ≤ r) (_hr2 : r < k), hayBs[pos + r]'(by omega) = w[r]'(by omega))
      (_hmismatch : hayBs[pos + k]'(by omega) ≠ w[k]'hkw),
      ∀ m, pos ≤ m → m < pos + (k - crit) + 1 → m + w.length ≤ hayBs.length →
        AtomSep.Pure.readSlice hayBs m w.length ≠ w := by
    intro hayBs pos k _ hck hkw hmatch_r hmismatch m hpm hm_lt hm_le heq_m
    have hm_all := (readSlice_eq_self_iff hm_le).mp heq_m
    by_cases hmp : m = pos
    · subst hmp; exact hmismatch (hm_all k hkw)
    · let d := m - pos
      by_cases hd_crit : d ≤ crit
      · exact hno_sq d (by omega) hd_crit fun t _ _ => by
          have h1 := hmatch_r (crit + t) (by omega) (by omega)
          have h2 := hm_all (crit - d + t) (by omega)
          rw [w_idx_eq (xs := hayBs) (m + (crit - d + t)) (pos + (crit + t))] at h2
          exact h2.symm.trans h1
      · have heq_pre : ∀ s (_hs : s < k - d), w[s]'(by omega) = w[s + d]'(by omega) := fun s _ => by
          have h1 := hm_all s (by omega)
          have h2 := hmatch_r (d + s) (by omega) (by omega)
          rw [w_idx_eq (xs := hayBs) (m + s) (pos + (d + s))] at h1
          exact h1.symm.trans (h2.trans (w_idx_eq (xs := w) (d + s) (s + d)))
        have hne_end : w[k - d]'(by omega) ≠ w[k]'hkw := fun he => by
          have h1 := hm_all (k - d) (by omega)
          rw [w_idx_eq (xs := hayBs) (m + (k - d)) (pos + k), he] at h1
          exact hmismatch h1
        have hkd_eq : k - d + d = k := by omega
        rcases strictOrder8_ltFwd.trichotomy (w[k - d]'(by omega)) (w[k]'hkw) with he | hlt | hgt
        · exact hne_end he
        · exact beat_max_suffix strictOrder8_ltFwd hs1 (by omega) (by omega) (by omega) heq_pre
            (by rwa [w_idx_eq (xs := w) (k - d + d) k])
        · exact beat_max_suffix strictOrder8_ltRev hs2 (by omega) (by omega) (by omega) heq_pre
            (by rwa [w_idx_eq (xs := w) (k - d + d) k])
  have hglobal_per : ∀ d, crit < d → crit + d ≤ w.length →
      (∀ s (hs : s + d < w.length), w[s]'(by omega) = w[s + d]'hs) →
      p₀ ≤ d ∧ AtomSep.Pure.readSlice w 0 crit = AtomSep.Pure.readSlice w p₀ crit := by
    intro d hcd hcd_le hgper
    have hp₀_le_d : p₀ ≤ d := by
      by_contra hgt
      exact hmin_s d (by omega) (by omega) fun m _ _ => by
        have h' := hgper (m - d) (by omega)
        rw [w_idx_eq (xs := w) (m - d + d) m] at h'; exact h'.symm
    refine ⟨hp₀_le_d, ?_⟩
    let r := d % p₀
    have hr_lt : r < p₀ := Nat.mod_lt d hp₀_pos
    have hdr : d = (d / p₀) * p₀ + r := by
      have h := (Nat.div_add_mod d p₀).symm; rwa [Nat.mul_comm p₀ (d / p₀)] at h
    by_cases hr0 : r = 0
    · have hq1 : 1 ≤ d / p₀ := Nat.pos_of_ne_zero fun hz => by rw [hz, hr0] at hdr; omega
      have hmul : (d / p₀) * p₀ = (d / p₀ - 1) * p₀ + p₀ := by
        conv => lhs; rw [show d / p₀ = (d / p₀ - 1) + 1 by omega, Nat.succ_mul]
      have hcrit_lt_p₀ : crit < p₀ := by
        by_contra hge
        exact hno_sq p₀ hp₀_pos (by omega) fun u _ _ => by
          have h1 := hgper (crit - p₀ + u) (by omega)
          have h2 := period_shift_mul hp₀_pos (base := crit) (len := w.length - crit) (by omega)
            (fun m hm1 _ => hper_s m (by omega) hm1) (d / p₀ - 1) u (by omega)
          rwa [w_idx_eq (xs := w) (crit - p₀ + u + d) (crit + u + (d / p₀ - 1) * p₀), h2] at h1
      rw [readSlice_eq_iff_forall (by omega) (by omega)]
      intro k hk; simp only [Nat.zero_add]
      have h1 := hgper k (by omega)
      have h2 := period_shift_mul hp₀_pos (base := crit) (len := w.length - crit) (by omega)
        (fun m hm1 _ => hper_s m (by omega) hm1) (d / p₀ - 1) (p₀ + k - crit) (by omega)
      rwa [w_idx_eq (xs := w) (k + d) (crit + (p₀ + k - crit) + (d / p₀ - 1) * p₀), h2,
        w_idx_eq (xs := w) (crit + (p₀ + k - crit)) (p₀ + k)] at h1
    · exfalso
      have hr_pos : 1 ≤ r := by omega
      have hq1 : 1 ≤ d / p₀ := Nat.pos_of_ne_zero fun hz => by rw [hz] at hdr; omega
      have hd_ge_pr : p₀ + r ≤ d := by
        have := Nat.mul_le_mul_right p₀ hq1; omega
      by_cases hr_le_c : r ≤ crit
      · exact hno_sq r hr_pos hr_le_c fun u _ _ => by
          have h1 := hgper (crit - r + u) (by omega)
          have h2 := period_shift_mul hp₀_pos (base := crit) (len := w.length - crit) (by omega)
            (fun m hm1 _ => hper_s m (by omega) hm1) (d / p₀) u (by omega)
          rwa [w_idx_eq (xs := w) (crit - r + u + d) (crit + u + (d / p₀) * p₀), h2] at h1
      · have hpre_r : ∀ t (_ht : t < crit), w[t]'(by omega) = w[r + t]'(by omega) := fun t _ => by
          have h1 := hgper t (by omega)
          have h2 := period_shift_mul hp₀_pos (base := crit) (len := w.length - crit) (by omega)
            (fun m hm1 _ => hper_s m (by omega) hm1) (d / p₀) (r + t - crit) (by omega)
          rwa [w_idx_eq (xs := w) (t + d) (crit + (r + t - crit) + (d / p₀) * p₀), h2,
            w_idx_eq (xs := w) (crit + (r + t - crit)) (r + t)] at h1
        have hnot_all_r :
            ¬ (∀ v (_hv : v < p₀), w[crit + v]'(by omega) = w[crit + r + v]'(by omega)) := by
          intro hall_r
          let g := Nat.gcd p₀ r
          have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun hz => by rw [Nat.gcd_eq_zero_iff] at hz; omega
          have hg_lt_p : g < p₀ := by have := Nat.le_of_dvd hr_pos (Nat.gcd_dvd_right p₀ r); omega
          let hfn : Nat → BitVec 8 := fun x => w[crit + x % p₀]'(by have := Nat.mod_lt x hp₀_pos; omega)
          have hp1 : ∀ x, hfn (x + p₀) = hfn x := fun x =>
            w_idx_eq (xs := w) (crit + (x + p₀) % p₀) (crit + x % p₀)
              (hi := by have := Nat.mod_lt (x + p₀) hp₀_pos; omega)
              (hj := by have := Nat.mod_lt x hp₀_pos; omega) (heq := by rw [Nat.add_mod_right])
          have hp2 : ∀ x, hfn (x + r) = hfn x := fun x => by
            dsimp [hfn]
            let y := x % p₀
            have hy : y < p₀ := Nat.mod_lt x hp₀_pos
            have hyr_mod : (y + r) % p₀ < p₀ := Nat.mod_lt (y + r) hp₀_pos
            have hxr_mod : (x + r) % p₀ < p₀ := Nat.mod_lt (x + r) hp₀_pos
            have hmod : (x + r) % p₀ = (y + r) % p₀ := by
              rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p₀)]
            rw [w_idx_eq (xs := w) (crit + (x + r) % p₀) (crit + (y + r) % p₀)
              (hi := by omega) (hj := by omega) (heq := by omega)]
            by_cases hyr : y + r < p₀
            · rw [w_idx_eq (xs := w) (crit + (y + r) % p₀) (crit + r + y)
                (hi := by omega) (hj := by omega) (heq := by rw [Nat.mod_eq_of_lt hyr]; omega)]
              exact (hall_r y hy).symm
            · have hyr_lt : y + r - p₀ < p₀ := by omega
              have hmod2 : (y + r) % p₀ = y + r - p₀ := by
                conv => lhs; rw [show y + r = (y + r - p₀) + p₀ by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hyr_lt]
              have h1 := hall_r y hy
              rw [hper_s (crit + r + y) (by omega) (by omega)] at h1
              rw [w_idx_eq (xs := w) (crit + (y + r) % p₀) (crit + r + y - p₀)
                (hi := by omega) (hj := by omega) (heq := by rw [hmod2]; omega)]
              exact h1.symm
          have hpg := fn_period_gcd hfn p₀ r hp₀_pos hr_pos hp1 hp2
          exact hmin_s g hg_pos hg_lt_p fun m _ _ => by
            have hmg : m - crit < p₀ := by omega
            have hmg2 : m - g - crit < p₀ := by omega
            have step_g := hpg (m - g - crit)
            dsimp [hfn] at step_g
            have hm_mod1 : (m - g - crit + g) % p₀ < p₀ := Nat.mod_lt _ hp₀_pos
            have hm_mod2 : (m - g - crit) % p₀ < p₀ := Nat.mod_lt _ hp₀_pos
            rwa [w_idx_eq (xs := w) (crit + (m - g - crit + g) % p₀) m
                (hi := by omega) (hj := by omega)
                (heq := by rw [show m - g - crit + g = m - crit by omega, Nat.mod_eq_of_lt hmg]; omega),
              w_idx_eq (xs := w) (crit + (m - g - crit) % p₀) (m - g)
                (hi := by omega) (hj := by omega)
                (heq := by rw [Nat.mod_eq_of_lt hmg2]; omega)] at step_g
        have hex_first : ∃ v, ∃ _hv : v < p₀,
            (∀ u (_hu : u < v), w[crit + u]'(by omega) = w[crit + r + u]'(by omega)) ∧
            w[crit + v]'(by omega) ≠ w[crit + r + v]'(by omega) := by
          by_contra hnone
          exact hnot_all_r fun v hv => by
            induction v using Nat.strongRecOn with
            | ind v ih => by_contra hne; exact hnone ⟨v, hv, fun u huv => ih u huv (by omega), hne⟩
        obtain ⟨v, hv_lt, hv_pre, hv_ne⟩ := hex_first
        have hpre_cv : ∀ s (_hs : s < crit + v), w[s]'(by omega) = w[s + r]'(by omega) := fun s hs =>
          if hsc : s < crit then (hpre_r s hsc).trans (w_idx_eq (xs := w) (r + s) (s + r))
          else by
            have h := hv_pre (s - crit) (by omega)
            rwa [w_idx_eq (xs := w) (crit + (s - crit)) s,
              w_idx_eq (xs := w) (crit + r + (s - crit)) (s + r)] at h
        rcases strictOrder8_ltFwd.trichotomy (w[crit + v]'(by omega)) (w[crit + r + v]'(by omega)) with
          he | hlt | hgt
        · exact hv_ne he
        · exact beat_max_suffix strictOrder8_ltFwd hs1 hr_pos (by omega) (by omega) hpre_cv
            (by rwa [w_idx_eq (xs := w) (crit + v + r) (crit + r + v)])
        · exact beat_max_suffix strictOrder8_ltRev hs2 hr_pos (by omega) (by omega) hpre_cv
            (by rwa [w_idx_eq (xs := w) (crit + v + r) (crit + r + v)])
  constructor
  · intro hbcmp hbs_p₀
    have hbcmp_el := (readSlice_eq_iff_forall (by omega) (by omega)).mp hbcmp
    have hcrit_lt_p₀ : crit < p₀ := by
      by_contra hge
      exact hno_sq p₀ hp₀_pos (by omega) fun u _ _ => by
        have h := hbcmp_el (crit - p₀ + u) (by omega)
        rwa [w_idx_eq (xs := w) (0 + (crit - p₀ + u)) (crit - p₀ + u),
          w_idx_eq (xs := w) (p₀ + (crit - p₀ + u)) (crit + u)] at h
    have hgper_p₀ : ∀ j (hj : j + p₀ < w.length), w[j + p₀]'hj = w[j]'(by omega) := fun j hj =>
      if hjc : j < crit then by
        have h := hbcmp_el j hjc
        rw [w_idx_eq (xs := w) (0 + j) j, w_idx_eq (xs := w) (p₀ + j) (j + p₀)] at h
        exact h.symm
      else (hper_s (j + p₀) hj (by omega)).trans (w_idx_eq (xs := w) (j + p₀ - p₀) j)
    refine ⟨hn, hcrit_lt, hp₀_pos, ?_, hshift_r, ?_, fun h => nomatch h⟩
    · intro b hb
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb
      have hmod_lt : idx % p₀ < p₀ := Nat.mod_lt idx hp₀_pos
      have hmod_w : idx % p₀ < w.length := by omega
      have hdiv_eq : idx % p₀ + (idx / p₀) * p₀ = idx := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
      have h := period_shift_mul (w := w) hp₀_pos (base := 0) (len := w.length) (by omega)
        (fun m _ _ => (hgper_p₀ (m - p₀) (by omega)) ▸ w_idx_eq (xs := w) m (m - p₀ + p₀))
        (idx / p₀) (idx % p₀) (by omega)
      rw [w_idx_eq (xs := w) (0 + idx % p₀ + (idx / p₀) * p₀) idx (hi := by omega) (hj := hidx),
        w_idx_eq (xs := w) (0 + idx % p₀) (idx % p₀)] at h
      rw [h]; exact hbs_p₀ (idx % p₀) hmod_w hmod_lt
    · refine fun _ => ⟨hcrit_lt_p₀, hcp_le, hgper_p₀,
        fun hayBs pos _ hright hne_pos m hpm hm_lt hm_le heq_m => ?_⟩
      dsimp only at hright hm_lt
      by_cases hmp : m = pos
      · exact hne_pos (hmp ▸ heq_m)
      · have hm_all := (readSlice_eq_self_iff hm_le).mp heq_m
        let d := m - pos
        by_cases hd_le_c : d ≤ crit
        · exact hno_sq d (by omega) hd_le_c fun u _ _ => by
            have h1 := hright (crit + u) (by omega) (by omega)
            have h2 := hm_all (crit - d + u) (by omega)
            rw [w_idx_eq (xs := hayBs) (m + (crit - d + u)) (pos + (crit + u))] at h2
            exact h2.symm.trans h1
        · have ⟨hp₀_le_d, _⟩ := hglobal_per d (by omega) (by omega) fun s _ => by
            have h1 := hm_all s (by omega)
            have h2 := hright (s + d) (by omega) (by omega)
            rw [w_idx_eq (xs := hayBs) (m + s) (pos + (s + d))] at h1
            exact h1.symm.trans h2
          omega
  · intro hbcmp_ne hbs_all
    let perNP := Nat.max (w.length - crit) crit + 1
    refine ⟨hn, hcrit_lt, Nat.succ_le_succ (Nat.zero_le _),
      (fun b hb => by obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb; exact hbs_all idx hidx),
      hshift_r, (fun h => nomatch h), (fun _ => ?_)⟩
    refine ⟨rfl, fun hayBs pos _ hright hne_pos m hpm hm_lt hm_le heq_m => ?_⟩
    dsimp only at hright hm_lt
    by_cases hmp : m = pos
    · exact hne_pos (hmp ▸ heq_m)
    · have hm_all := (readSlice_eq_self_iff hm_le).mp heq_m
      let d := m - pos
      have hd_lt_per : d < perNP := by dsimp [perNP] at hm_lt ⊢; omega
      by_cases hd_le_c : d ≤ crit
      · exact hno_sq d (by omega) hd_le_c fun u _ _ => by
          have h1 := hright (crit + u) (by omega) (by omega)
          have h2 := hm_all (crit - d + u) (by omega)
          rw [w_idx_eq (xs := hayBs) (m + (crit - d + u)) (pos + (crit + u))] at h2
          exact h2.symm.trans h1
      · have hd_le_nc : d ≤ w.length - crit := by
          have : ¬ (w.length - crit < d ∧ crit < d) := fun ⟨h1, h2⟩ => by
            have : Nat.max (w.length - crit) crit < d := Nat.max_lt.mpr ⟨h1, h2⟩
            dsimp [perNP] at hd_lt_per; omega
          omega
        exact hbcmp_ne (hglobal_per d (by omega) (by omega) fun s _ => by
          have h1 := hm_all s (by omega)
          have h2 := hright (s + d) (by omega) (by omega)
          rw [w_idx_eq (xs := hayBs) (m + s) (pos + (s + d))] at h1
          exact h1.symm.trans h2).2

/-- Main Crochemore-Perrin factorization theorem: combining forward (`ltFwd`) and reverse (`ltRev`)
    maximal-suffix certificates yields `TwoWayValid` in both the periodic and non-periodic branches. -/
theorem twoWayValid_of_maxSuffix {w : List (BitVec 8)}
    {i₁ p₁ i₂ p₂ : Nat} {critBack : BitVec 64} {byteset : BitVec 64}
    (hs1 : MaxSuffixSpec ltFwd w i₁ p₁)
    (hs2 : MaxSuffixSpec ltRev w i₂ p₂) :
    let crit := if i₁ > i₂ then i₁ else i₂
    let p₀ := if i₁ > i₂ then p₁ else p₂
    ((AtomSep.Pure.readSlice w 0 crit = AtomSep.Pure.readSlice w p₀ crit) →
      (∀ idx (hidx : idx < w.length), idx < p₀ →
        byteset.getLsbD ((w[idx]'hidx).toNat % 64) = true) →
      TwoWayValid w {
        critPos := crit, critPosBack := critBack, period := p₀,
        byteset := byteset, isPeriodic := true, memBack := BitVec.ofNat 64 w.length }) ∧
    ((AtomSep.Pure.readSlice w 0 crit ≠ AtomSep.Pure.readSlice w p₀ crit) →
      (∀ idx (hidx : idx < w.length),
        byteset.getLsbD ((w[idx]'hidx).toNat % 64) = true) →
      TwoWayValid w {
        critPos := crit, critPosBack := critBack,
        period := Nat.max (w.length - crit) crit + 1,
        byteset := byteset, isPeriodic := false, memBack := 0xffffffffffffffff#64 }) := by
  dsimp only
  by_cases hc : i₁ > i₂ <;> simp only [hc, ↓reduceIte]
  · exact twoWayValid_core hs1 hs2 hs1.hi_lt hs1.hp_pos hs1.hip_le (Nat.le_refl _) (by omega)
      hs1.hper hs1.hmin_per (fun _ => no_left_square_at_max strictOrder8_ltFwd hs1.hi_lt hs1.hmax)
  · exact twoWayValid_core hs1 hs2 hs2.hi_lt hs2.hp_pos hs2.hip_le (by omega) (Nat.le_refl _)
      hs2.hper hs2.hmin_per (fun _ => no_left_square_at_max strictOrder8_ltRev hs2.hi_lt hs2.hmax)

/-! ## 4. Key Search Advancement Lemmas -/

/-- When the last byte of the current window `hay[pos + needle.length - 1]` is absent from
    `st.byteset`, no match starts in `[pos, pos + needle.length)`. -/
theorem findSubstrFrom_skip_byteset {hay needle : List (BitVec 8)} {st : StrSearcherState}
    (hv : TwoWayValid needle st) {pos : Nat}
    (hfit : pos + needle.length ≤ hay.length)
    (hmiss : st.byteset.getLsbD ((hay[pos + (needle.length - 1)]'(by have := hv.hne; omega)).toNat % 64) = false) :
    findSubstrFrom hay needle pos = findSubstrFrom hay needle (pos + needle.length) := by
  have hne := hv.hne
  apply findSubstrFrom_skip (by omega)
  intro m hm1 hm2 hm_le heq_m
  have hm_all := (readSlice_eq_self_iff hm_le).mp heq_m
  let k := pos + (needle.length - 1) - m
  have hk_lt : k < needle.length := by omega
  have hmem : needle[k]'hk_lt ∈ needle := List.getElem_mem hk_lt
  have hbit := hv.hbyteset (needle[k]'hk_lt) hmem
  have hget := hm_all k hk_lt
  rw [w_idx_eq (xs := hay) (m + k) (pos + (needle.length - 1))] at hget
  rw [← hget, hmiss] at hbit
  cases hbit

/-- Advancement lemma for a right-half mismatch at index `k ∈ [st.critPos, needle.length)`. -/
theorem findSubstrFrom_skip_right_mismatch {hay needle : List (BitVec 8)} {st : StrSearcherState}
    (hv : TwoWayValid needle st) {pos k : Nat}
    (hfit : pos + needle.length ≤ hay.length)
    (hck : st.critPos ≤ k) (hkn : k < needle.length)
    (hmatch : ∀ r (_hr1 : st.critPos ≤ r) (_hr2 : r < k),
      hay[pos + r]'(by omega) = needle[r]'(by omega))
    (hmis : hay[pos + k]'(by omega) ≠ needle[k]'hkn) :
    findSubstrFrom hay needle pos = findSubstrFrom hay needle (pos + (k - st.critPos) + 1) :=
  findSubstrFrom_skip (by omega) (hv.hshift_right hay pos k hfit hck hkn hmatch hmis)

/-- Advancement lemma when the right half matches completely but the left half mismatches
    (valid in both periodic and non-periodic modes). -/
theorem findSubstrFrom_skip_left_mismatch {hay needle : List (BitVec 8)} {st : StrSearcherState}
    (hv : TwoWayValid needle st) {pos : Nat}
    (hfit : pos + needle.length ≤ hay.length)
    (hright : ∀ r (_hr1 : st.critPos ≤ r) (hr2 : r < needle.length),
      hay[pos + r]'(by omega) = needle[r]'hr2)
    (hne_pos : AtomSep.Pure.readSlice hay pos needle.length ≠ needle) :
    findSubstrFrom hay needle pos = findSubstrFrom hay needle (pos + st.period) := by
  have hper := hv.hper_pos
  apply findSubstrFrom_skip (by omega)
  cases hmode : st.isPeriodic
  · exact (hv.hnonperiodic_props hmode).2 hay pos hfit hright hne_pos
  · exact (hv.hperiodic_props hmode).2.2.2 hay pos hfit hright hne_pos

end VerifiedLibraries.RustStd.Pure

end
