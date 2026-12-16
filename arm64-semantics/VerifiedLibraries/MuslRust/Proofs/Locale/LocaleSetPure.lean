/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleC
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleGetPure

import ProofLib.Pure.Bytes

/-!
# Pure Models & Spatial Lemmas for Musl `setlocale` (`LocaleSetPure`)

Pure category-pointer validity, `LC_ALL` semicolon-splitting step, `buf` formatting bounds,
and spatial helpers for `localeCachePtsTo` name focusing and `muslLocaleStructPtsTo` updates.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ABI AtomSep.ObjLink

public section

/-- A category `struct __locale_map *` pointer is valid wrt `nodes` if it is `NULL` (`"C"`),
    `&__c_dot_utf8` (`"C.UTF-8"`), or a node currently owned by `localeCachePtsTo`. -/
@[expose] def LocaleCatPtrValid (pl : LinkPlacement)
    (nodes : List (BitVec 64 × List (BitVec 8))) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ p = pl.symAddr "__c_dot_utf8" ∨ ∃ nm, (p, nm) ∈ nodes

/-- All 6 locale categories (`LC_CTYPE .. LC_MESSAGES`) hold valid `struct __locale_map *` pointers. -/
@[expose] def LocaleCatsValid (pl : LinkPlacement)
    (nodes : List (BitVec 64 × List (BitVec 8))) (cats : Fin 6 → BitVec 64) : Prop :=
  ∀ i : Fin 6, LocaleCatPtrValid pl nodes (cats i)

/-- Single step of musl's `LC_ALL` semicolon splitter (`setlocale` `+00d8..+0138`).
    Returns `(nextRemainingStr, partBufStr)`. -/
@[expose] def setlocalePartStep (s part : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  match bytesFindIdx s 0x3b#8 with
  | some idx =>
    if idx ≤ 23 then (s.drop (idx + 1), s.take idx)
    else (s, part)
  | none =>
    if s.length ≤ 23 then (s, s)
    else (s, part)

/-- Iterated `LC_ALL` part string at category index `i` (`0 ≤ i < 6`), starting from
    `(s, "C.UTF-8")`. -/
@[expose] def setlocaleAllPart (s : List (BitVec 8)) : Nat → List (BitVec 8) × List (BitVec 8)
  | 0 => setlocalePartStep s strBytesCDotUtf8
  | k + 1 =>
    let st := setlocaleAllPart s k
    setlocalePartStep st.1 st.2

/-- Relation characterizing the 6-category `LC_ALL` update loop against `GetLocaleOutcome`. -/
@[expose] def SetlocaleAllOutcome (pl : LinkPlacement)
    (s : List (BitVec 8)) (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (nodes newNodes : List (BitVec 64 × List (BitVec 8)))
    (newCats : Fin 6 → BitVec 64) : Prop :=
  ∃ n0 n1 n2 n3 n4 n5 : List (BitVec 64 × List (BitVec 8)),
    GetLocaleOutcome pl 0#32 (localeNormalizeName (localeSelectRaw 0 (setlocaleAllPart s 0).2 envp entries))
      nodes n0 (newCats 0) ∧
    GetLocaleOutcome pl 1#32 (localeNormalizeName (localeSelectRaw 1 (setlocaleAllPart s 1).2 envp entries))
      n0 n1 (newCats 1) ∧
    GetLocaleOutcome pl 2#32 (localeNormalizeName (localeSelectRaw 2 (setlocaleAllPart s 2).2 envp entries))
      n1 n2 (newCats 2) ∧
    GetLocaleOutcome pl 3#32 (localeNormalizeName (localeSelectRaw 3 (setlocaleAllPart s 3).2 envp entries))
      n2 n3 (newCats 3) ∧
    GetLocaleOutcome pl 4#32 (localeNormalizeName (localeSelectRaw 4 (setlocaleAllPart s 4).2 envp entries))
      n3 n4 (newCats 4) ∧
    GetLocaleOutcome pl 5#32 (localeNormalizeName (localeSelectRaw 5 (setlocaleAllPart s 5).2 envp entries))
      n4 n5 (newCats 5) ∧
    newNodes = n5

/-- Name string pointer for a category `struct __locale_map *` (`"C"` if NULL, else `p + 16`). -/
@[expose] def localeCatNamePtr (cStrAddr p : BitVec 64) : BitVec 64 :=
  if p = 0#64 then cStrAddr else p + 16#64

/-- All 6 categories share the same `struct __locale_map *` pointer. -/
@[expose] def localeCatsAllSame (cats : Fin 6 → BitVec 64) : Bool :=
  (cats 0 == cats 0) && (cats 1 == cats 0) && (cats 2 == cats 0) &&
  (cats 3 == cats 0) && (cats 4 == cats 0) && (cats 5 == cats 0)

/-- Return pointer of `setlocale` after formatting `cats`: either the shared category name pointer
    (when all 6 categories agree) or the static `buf` address. -/
@[expose] def setlocaleAllRetPtr (cStrAddr bufAddr : BitVec 64) (cats : Fin 6 → BitVec 64) : BitVec 64 :=
  if localeCatsAllSame cats then localeCatNamePtr cStrAddr (cats 5) else bufAddr

/-- Update a single category slot in a `Fin 6 → BitVec 64` table. -/
@[expose] def updateCat (cats : Fin 6 → BitVec 64) (idx : Fin 6) (v : BitVec 64) : Fin 6 → BitVec 64 :=
  fun i => if i = idx then v else cats i

/-- Byte representation of a `Fin 6 → BitVec 64` category pointer array (48 bytes). -/
@[expose] def localeCatsBytes (cats : Fin 6 → BitVec 64) : List (BitVec 8) :=
  leBytes64 (cats 0) ++ leBytes64 (cats 1) ++ leBytes64 (cats 2) ++
  leBytes64 (cats 3) ++ leBytes64 (cats 4) ++ leBytes64 (cats 5)

end

/-! ## Pure & Spatial Lemmas -/

public theorem localeCatsBytes_length (cats : Fin 6 → BitVec 64) :
    (localeCatsBytes cats).length = 48 := by
  unfold localeCatsBytes
  simp [AtomSep.Pure.leBytes64_length]

public theorem muslLocaleStructPtsTo_eq_catsBytes (locPtr : BitVec 64) (dq : Dfrac)
    (cats : Fin 6 → BitVec 64) :
    muslLocaleStructPtsTo locPtr dq (cats 0) (cats 1) (cats 2) (cats 3) (cats 4) (cats 5) =
    ptsTo locPtr dq (localeCatsBytes cats) := rfl

public theorem getLocaleOutcome_ne_neg1 {pl : LinkPlacement} {cat : BitVec 32}
    {norm : List (BitVec 8)} {nodes newNodes : List (BitVec 64 × List (BitVec 8))} {res : BitVec 64}
    (h : GetLocaleOutcome pl cat norm nodes newNodes res) :
    res ≠ 0xffffffffffffffff#64 := h.1

private theorem localeCacheFind_mem {name : List (BitVec 8)}
    {nodes : List (BitVec 64 × List (BitVec 8))} {p : BitVec 64}
    (h : localeCacheFind name nodes = some p) :
    (p, name) ∈ nodes := by
  induction nodes with
  | nil => simp [localeCacheFind] at h
  | cons hd tl ih =>
    rcases hd with ⟨q, nm⟩
    simp only [localeCacheFind] at h
    by_cases heq : (nm == name) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hnm : nm = name := beq_iff_eq.mp heq
      subst h; subst hnm; exact List.mem_cons_self
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

public theorem getLocaleOutcome_mono {pl : LinkPlacement} {cat : BitVec 32}
    {norm : List (BitVec 8)} {nodes newNodes : List (BitVec 64 × List (BitVec 8))} {res : BitVec 64}
    (h : GetLocaleOutcome pl cat norm nodes newNodes res) :
    ∀ e, e ∈ nodes → e ∈ newNodes := by
  have h2 := h.2
  split at h2
  · rw [h2.2]; exact fun _ hx => hx
  · split at h2
    · rw [h2.2]; exact fun _ hx => hx
    · cases hf : localeCacheFind norm nodes with
      | some p =>
        rw [hf] at h2; rw [h2.2]; exact fun _ hx => hx
      | none =>
        rw [hf] at h2
        rcases h2 with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · rw [hEq]; exact fun _ hx => hx
        · rw [hEq]; exact fun _ hx => List.mem_cons_of_mem _ hx

public theorem getLocaleOutcome_valid {pl : LinkPlacement} {cat : BitVec 32}
    {norm : List (BitVec 8)} {nodes newNodes : List (BitVec 64 × List (BitVec 8))} {res : BitVec 64}
    (h : GetLocaleOutcome pl cat norm nodes newNodes res) :
    LocaleCatPtrValid pl newNodes res := by
  have h2 := h.2
  split at h2
  · exact Or.inl h2.1
  · split at h2
    · rcases h2 with ⟨hres, _⟩
      by_cases hc : cat = 0#32
      · simp only [hc, ↓reduceIte] at hres; exact Or.inr (Or.inl hres)
      · simp only [hc, ↓reduceIte] at hres; exact Or.inl hres
    · cases hf : localeCacheFind norm nodes with
      | some p =>
        rw [hf] at h2
        rw [h2.1, h2.2]
        exact Or.inr (Or.inr ⟨norm, localeCacheFind_mem hf⟩)
      | none =>
        rw [hf] at h2
        rcases h2 with ⟨hres, _⟩ | ⟨_, hEq⟩
        · by_cases hc : cat = 0#32
          · simp only [hc, ↓reduceIte] at hres; exact Or.inr (Or.inl hres)
          · simp only [hc, ↓reduceIte] at hres; exact Or.inl hres
        · rw [hEq]; exact Or.inr (Or.inr ⟨norm, List.mem_cons_self⟩)

public theorem localeCatsValid_mono {pl : LinkPlacement}
    {nodes newNodes : List (BitVec 64 × List (BitVec 8))} {cats : Fin 6 → BitVec 64}
    (hMono : ∀ e, e ∈ nodes → e ∈ newNodes)
    (hValid : LocaleCatsValid pl nodes cats) :
    LocaleCatsValid pl newNodes cats := by
  intro i
  rcases hValid i with h0 | hU | ⟨nm, hMem⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hU)
  · exact Or.inr (Or.inr ⟨nm, hMono _ hMem⟩)

public theorem localeCatsValid_update {pl : LinkPlacement}
    {nodes : List (BitVec 64 × List (BitVec 8))} {cats : Fin 6 → BitVec 64}
    (hValid : LocaleCatsValid pl nodes cats) (idx : Fin 6) {v : BitVec 64}
    (hv : LocaleCatPtrValid pl nodes v) :
    LocaleCatsValid pl nodes (updateCat cats idx v) := by
  intro i
  by_cases hi : i = idx
  · subst hi; simp [updateCat, hv]
  · simp [updateCat, hi, hValid i]

/-- Focus a node's NUL-terminated padded name string (`name ++ [0] ++ (pad ++ leBytes64 next)`,
    with `name.length ≤ 23` and `7 ≤ (pad ++ leBytes64 next).length`) out of `localeCachePtsTo`. -/
public theorem localeCachePtsTo_focus_name {head p : BitVec 64} {nm : List (BitVec 8)}
    {nodes : List (BitVec 64 × List (BitVec 8))} (hMem : (p, nm) ∈ nodes) :
    localeCachePtsTo head nodes ⊢
      sepExists fun padFull : List (BitVec 8) => sepExists fun R : SepProp =>
        ⌜nm.length ≤ 23 ∧ 0#8 ∉ nm ∧ p + 16#64 ≠ 0#64 ∧
          ((cstrPaddedPtsTo (p + 16#64) .full nm padFull ∗ R) ⊢ localeCachePtsTo head nodes)⌝ ∗
        cstrPaddedPtsTo (p + 16#64) .full nm padFull ∗ R := by
  induction nodes generalizing head with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases hd with ⟨q, nm'⟩
    simp only [localeCachePtsTo]
    refine sepExists_elim fun next => ?_
    refine pure_sepConj_elim_left fun hEq => ?_
    rcases List.mem_cons.mp hMem with hHead | hTail
    · cases hHead
      unfold localeMapNodePtsTo
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun hdr => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun pad => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hp0, hpNeg, h0, hlen, hhdr, hsum, hbd⟩ => ?_
      let padFull := pad ++ leBytes64 next
      have hpadLen : 7 ≤ padFull.length := by
        simp only [padFull, List.length_append, AtomSep.Pure.leBytes64_length]; omega
      have hp16_nz : p + 16#64 ≠ 0#64 := by
        intro h
        have h1 : (p + 16#64).toNat = 0 := by rw [h]; rfl
        rw [BitVec.toNat_add] at h1
        have hpLt : p.toNat < 2 ^ 64 := p.isLt
        have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
        omega
      have hp16_bd : (p + 16#64).toNat + nm.length + 1 + padFull.length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add]
        have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
        have hpl : padFull.length = pad.length + 8 := by
          simp only [padFull, List.length_append, AtomSep.Pure.leBytes64_length]
        omega
      have hMerge : (ptsTo (p + 16#64) .full (nm ++ [0#8] ++ pad) ∗ ptsTo (p + 40#64) .full (leBytes64 next)) ⊢
          ptsTo (p + 16#64) .full (nm ++ [0#8] ++ padFull) := by
        have haddr : p + 16#64 + BitVec.ofNat 64 (nm ++ [0#8] ++ pad).length = p + 40#64 := by
          have hl : (nm ++ [0#8] ++ pad).length = 24 := by simp; omega
          rw [hl]; bv_omega
        have hcat : (nm ++ [0#8] ++ pad) ++ leBytes64 next = nm ++ [0#8] ++ padFull := by
          simp [padFull, List.append_assoc]
        have h := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := nm ++ [0#8] ++ pad)
          (bs2 := leBytes64 next) (by simp [AtomSep.Pure.leBytes64_length]; omega)
        rw [haddr, hcat] at h
        exact Entails.of_eq h.symm
      have hSplit : ptsTo (p + 16#64) .full (nm ++ [0#8] ++ padFull) ⊢
          ptsTo (p + 16#64) .full (nm ++ [0#8] ++ pad) ∗ ptsTo (p + 40#64) .full (leBytes64 next) := by
        have haddr : p + 16#64 + BitVec.ofNat 64 (nm ++ [0#8] ++ pad).length = p + 40#64 := by
          have hl : (nm ++ [0#8] ++ pad).length = 24 := by simp; omega
          rw [hl]; bv_omega
        have hcat : (nm ++ [0#8] ++ pad) ++ leBytes64 next = nm ++ [0#8] ++ padFull := by
          simp [padFull, List.append_assoc]
        have h := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := nm ++ [0#8] ++ pad)
          (bs2 := leBytes64 next) (by simp [AtomSep.Pure.leBytes64_length]; omega)
        rw [haddr, hcat] at h
        exact Entails.of_eq h
      let R := ptsTo p .full hdr ∗ localeCachePtsTo next tl
      have hBack : (cstrPaddedPtsTo (p + 16#64) .full nm padFull ∗ R) ⊢
          sepExists fun next' : BitVec 64 =>
            ⌜head = p⌝ ∗ localeMapNodePtsTo p .full nm next' ∗ localeCachePtsTo next' tl := by
        unfold cstrPaddedPtsTo
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun _ => ?_
        refine Entails.trans (sepConj_mono hSplit (Entails.refl _)) ?_
        refine Entails.trans ?_ (sepExists_intro _ next)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hEq) ?_)
        refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢
            (ptsTo p .full hdr ∗ ptsTo (p + 16#64) .full (nm ++ [0#8] ++ pad) ∗
              ptsTo (p + 40#64) .full (leBytes64 next)) ∗ localeCachePtsTo next tl)
          (sepConj_mono ?_ (Entails.refl _))
        unfold localeMapNodePtsTo
        refine Entails.trans ?_ (sepExists_intro _ hdr)
        refine Entails.trans ?_ (sepExists_intro _ pad)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro ⟨hp0, hpNeg, h0, hlen, hhdr, hsum, hbd⟩) (by sep_perm))
      refine Entails.trans ?_ (sepExists_intro _ padFull)
      refine Entails.trans ?_ (sepExists_intro _ R)
      refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ emp ∗
          ((ptsTo (p + 16#64) .full (nm ++ [0#8] ++ pad) ∗ ptsTo (p + 40#64) .full (leBytes64 next)) ∗ R)) ?_
      refine sepConj_mono (pure_intro ⟨hlen, h0, hp16_nz, hBack⟩) ?_
      refine sepConj_mono ?_ (Entails.refl _)
      unfold cstrPaddedPtsTo
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (pure_intro ⟨hp16_nz, h0, hpadLen, hp16_bd⟩) hMerge)
    · refine Entails.trans (sepConj_mono (Entails.refl _) (ih hTail)) ?_
      rw [sepConj_comm, sepExists_sepConj_left]
      refine sepExists_elim fun padFull => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun R => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hlen, h0, hp16, hBack⟩ => ?_
      let R' := R ∗ localeMapNodePtsTo q .full nm' next
      have hBack' : (cstrPaddedPtsTo (p + 16#64) .full nm padFull ∗ R') ⊢
          sepExists fun next' : BitVec 64 =>
            ⌜head = q⌝ ∗ localeMapNodePtsTo q .full nm' next' ∗ localeCachePtsTo next' tl := by
        refine Entails.trans (by dsimp only [R']; sep_perm : _ ⊢
            (cstrPaddedPtsTo (p + 16#64) .full nm padFull ∗ R) ∗ localeMapNodePtsTo q .full nm' next) ?_
        refine Entails.trans (sepConj_mono hBack (Entails.refl _)) ?_
        refine Entails.trans ?_ (sepExists_intro _ next)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hEq) (by sep_perm))
      refine Entails.trans ?_ (sepExists_intro _ padFull)
      refine Entails.trans ?_ (sepExists_intro _ R')
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (pure_intro ⟨hlen, h0, hp16, hBack'⟩) (by dsimp only [R']; sep_perm))

private theorem localeCatsBytes_split_at (cats : Fin 6 → BitVec 64) (idx : Fin 6) :
    localeCatsBytes cats =
      (localeCatsBytes cats).take (8 * idx.val) ++ leBytes64 (cats idx) ++
      (localeCatsBytes cats).drop (8 * idx.val + 8) := by
  have hl : ∀ x : BitVec 64, (leBytes64 x).length = 8 := AtomSep.Pure.leBytes64_length
  have ht : ∀ (x : BitVec 64) (n : Nat), 8 ≤ n → (leBytes64 x).take n = leBytes64 x :=
    fun x n hn => List.take_of_length_le (by rw [hl]; omega)
  have hd : ∀ (x : BitVec 64) (n : Nat), 8 ≤ n → (leBytes64 x).drop n = [] :=
    fun x n hn => List.drop_eq_nil_of_le (by rw [hl]; omega)
  rcases idx with ⟨i, hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    unfold localeCatsBytes
    simp [List.take_append, List.drop_append, hl, ht, hd, List.append_assoc]
  | _ + 6 => omega

private theorem localeCatsBytes_update_eq (cats : Fin 6 → BitVec 64) (idx : Fin 6) (v : BitVec 64) :
    (localeCatsBytes cats).take (8 * idx.val) ++ leBytes64 v ++
      (localeCatsBytes cats).drop (8 * idx.val + 8) =
    localeCatsBytes (updateCat cats idx v) := by
  have hl : ∀ x : BitVec 64, (leBytes64 x).length = 8 := AtomSep.Pure.leBytes64_length
  have ht : ∀ (x : BitVec 64) (n : Nat), 8 ≤ n → (leBytes64 x).take n = leBytes64 x :=
    fun x n hn => List.take_of_length_le (by rw [hl]; omega)
  have hd : ∀ (x : BitVec 64) (n : Nat), 8 ≤ n → (leBytes64 x).drop n = [] :=
    fun x n hn => List.drop_eq_nil_of_le (by rw [hl]; omega)
  rcases idx with ⟨i, hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    unfold localeCatsBytes updateCat
    simp [List.take_append, List.drop_append, hl, ht, hd, List.append_assoc]
  | _ + 6 => omega

/-- Focus a single 8-byte category slot `idx` out of `localeCatsBytes` (supports read or write). -/
public theorem localeCats_focus_slot (base : BitVec 64) (dq : Dfrac) (cats : Fin 6 → BitVec 64)
    (idx : Fin 6) :
    ptsTo base dq (localeCatsBytes cats) ⊢
      sepExists fun R : SepProp =>
        ⌜((ptsTo (base + BitVec.ofNat 64 (8 * idx.val)) dq (leBytes64 (cats idx)) ∗ R) ⊢
            ptsTo base dq (localeCatsBytes cats)) ∧
          (∀ v : BitVec 64, (ptsTo (base + BitVec.ofNat 64 (8 * idx.val)) dq (leBytes64 v) ∗ R) ⊢
            ptsTo base dq (localeCatsBytes (updateCat cats idx v)))⌝ ∗
        ptsTo (base + BitVec.ofNat 64 (8 * idx.val)) dq (leBytes64 (cats idx)) ∗ R := by
  let pre := (localeCatsBytes cats).take (8 * idx.val)
  let suf := (localeCatsBytes cats).drop (8 * idx.val + 8)
  have hlen : (localeCatsBytes cats).length = 48 := localeCatsBytes_length cats
  have hpreLen : pre.length = 8 * idx.val := by simp [pre, hlen]; omega
  have hsplit : localeCatsBytes cats = pre ++ (leBytes64 (cats idx) ++ suf) := by
    rw [← List.append_assoc]; exact localeCatsBytes_split_at cats idx
  have hApp1 := ptsTo_append (addr := base) (dq := dq) (bs1 := pre) (bs2 := leBytes64 (cats idx) ++ suf)
    (by simp [pre, suf, hlen, AtomSep.Pure.leBytes64_length]; omega)
  rw [← hsplit, hpreLen] at hApp1
  have hApp2 := ptsTo_append (addr := base + BitVec.ofNat 64 (8 * idx.val)) (dq := dq)
    (bs1 := leBytes64 (cats idx)) (bs2 := suf) (by simp [suf, hlen, AtomSep.Pure.leBytes64_length]; omega)
  rw [AtomSep.Pure.leBytes64_length] at hApp2
  let R := ptsTo base dq pre ∗ ptsTo (base + BitVec.ofNat 64 (8 * idx.val) + BitVec.ofNat 64 8) dq suf
  have hWrite : ∀ v : BitVec 64, (ptsTo (base + BitVec.ofNat 64 (8 * idx.val)) dq (leBytes64 v) ∗ R) ⊢
      ptsTo base dq (localeCatsBytes (updateCat cats idx v)) := fun v => by
    have hUpd : localeCatsBytes (updateCat cats idx v) = pre ++ (leBytes64 v ++ suf) := by
      rw [← List.append_assoc]; exact (localeCatsBytes_update_eq cats idx v).symm
    have hW1 := ptsTo_append (addr := base) (dq := dq) (bs1 := pre) (bs2 := leBytes64 v ++ suf)
      (by simp [pre, suf, hlen, AtomSep.Pure.leBytes64_length]; omega)
    rw [← hUpd, hpreLen] at hW1
    have hW2 := ptsTo_append (addr := base + BitVec.ofNat 64 (8 * idx.val)) (dq := dq)
      (bs1 := leBytes64 v) (bs2 := suf) (by simp [suf, hlen, AtomSep.Pure.leBytes64_length]; omega)
    rw [AtomSep.Pure.leBytes64_length] at hW2
    refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ptsTo base dq pre ∗
        (ptsTo (base + BitVec.ofNat 64 (8 * idx.val)) dq (leBytes64 v) ∗
         ptsTo (base + BitVec.ofNat 64 (8 * idx.val) + BitVec.ofNat 64 8) dq suf)) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (Entails.of_eq hW2.symm)) ?_
    exact Entails.of_eq hW1.symm
  have hRead : (ptsTo (base + BitVec.ofNat 64 (8 * idx.val)) dq (leBytes64 (cats idx)) ∗ R) ⊢
      ptsTo base dq (localeCatsBytes cats) := by
    have hEq : updateCat cats idx (cats idx) = cats := by
      funext i; unfold updateCat; split <;> simp_all
    have hw := hWrite (cats idx)
    rw [hEq] at hw; exact hw
  refine Entails.trans ?_ (sepExists_intro _ R)
  refine Entails.trans (Entails.of_eq hApp1) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (Entails.of_eq hApp2)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨hRead, hWrite⟩) (by dsimp only [R]; sep_perm))

private theorem bytesFindIdx_go_some (c : BitVec 8) :
    ∀ (i : Nat) (bs : List (BitVec 8)) (idx : Nat),
      bytesFindIdx.go c i bs = some idx → i ≤ idx ∧ idx - i < bs.length ∧ bs.getD (idx - i) 0#8 = c := by
  intro i bs
  induction bs generalizing i with
  | nil => intro idx h; simp [bytesFindIdx.go] at h
  | cons b rest ih =>
    intro idx h
    simp only [bytesFindIdx.go] at h
    by_cases hbc : (b == c) = true
    · simp only [hbc, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by simp, by simpa using beq_iff_eq.mp hbc⟩
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hge, hlt, hget⟩ := ih (i + 1) idx h
      have hsub : idx - i = (idx - (i + 1)) + 1 := by omega
      exact ⟨by omega, by simp; omega, by rw [hsub]; simpa [List.getD] using hget⟩

/-- Split `cstrPaddedPtsTo ptr dq s pad` at a `';'` separator (`idx < s.length`),
    yielding `cstrPaddedPtsTo (ptr + idx + 1) dq (s.drop (idx + 1)) pad` and a rest frame `R`. -/
public theorem cstrPadded_advance_semi {ptr : BitVec 64} {dq : Dfrac} {s pad : List (BitVec 8)}
    {idx : Nat} (hFind : bytesFindIdx s 0x3b#8 = some idx) :
    idx < s.length ∧
    (s ++ [0#8] ++ pad).getD idx 0#8 = 0x3b#8 ∧
    (cstrPaddedPtsTo ptr dq s pad ⊢
      sepExists fun R : SepProp =>
        ⌜(cstrPaddedPtsTo (ptr + BitVec.ofNat 64 (idx + 1)) dq (s.drop (idx + 1)) pad ∗ R) ⊢
          cstrPaddedPtsTo ptr dq s pad⌝ ∗
        cstrPaddedPtsTo (ptr + BitVec.ofNat 64 (idx + 1)) dq (s.drop (idx + 1)) pad ∗ R) := by
  have ⟨_, hlt, hget⟩ := bytesFindIdx_go_some 0x3b#8 0 s idx hFind
  simp only [Nat.sub_zero] at hlt hget
  have hgetFull : (s ++ [0#8] ++ pad).getD idx 0#8 = 0x3b#8 := by
    rw [List.append_assoc]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    simpa [List.getD_eq_getElem?_getD] using hget
  refine ⟨hlt, hgetFull, ?_⟩
  unfold cstrPaddedPtsTo
  refine pure_sepConj_elim_left fun ⟨hptr0, h0, hpad, hbd⟩ => ?_
  have h0drop : 0#8 ∉ s.drop (idx + 1) := fun hm => h0 (List.mem_of_mem_drop hm)
  have hnz : ptr + BitVec.ofNat 64 (idx + 1) ≠ 0#64 := by
    intro h
    have h1 : (ptr + BitVec.ofNat 64 (idx + 1)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have hpLt : ptr.toNat < 2 ^ 64 := ptr.isLt
    omega
  have hbdDrop : (ptr + BitVec.ofNat 64 (idx + 1)).toNat + (s.drop (idx + 1)).length + 1 + pad.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]
    omega
  have hsplitBs : s ++ [0#8] ++ pad = s.take (idx + 1) ++ (s.drop (idx + 1) ++ [0#8] ++ pad) := by
    rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop]
  have htakeLen : (s.take (idx + 1)).length = idx + 1 := by simp; omega
  have hApp := ptsTo_append (addr := ptr) (dq := dq) (bs1 := s.take (idx + 1))
    (bs2 := s.drop (idx + 1) ++ [0#8] ++ pad) (by simp; omega)
  rw [← hsplitBs, htakeLen] at hApp
  let R := ptsTo ptr dq (s.take (idx + 1))
  have hBack : ((⌜ptr + BitVec.ofNat 64 (idx + 1) ≠ 0#64 ∧ 0#8 ∉ s.drop (idx + 1) ∧ 7 ≤ pad.length ∧
      (ptr + BitVec.ofNat 64 (idx + 1)).toNat + (s.drop (idx + 1)).length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
      ptsTo (ptr + BitVec.ofNat 64 (idx + 1)) dq (s.drop (idx + 1) ++ [0#8] ++ pad)) ∗ R) ⊢
      ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
      ptsTo ptr dq (s ++ [0#8] ++ pad) := by
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (R ∗
        ptsTo (ptr + BitVec.ofNat 64 (idx + 1)) dq (s.drop (idx + 1) ++ [0#8] ++ pad))) ?_
    exact sepConj_mono (pure_intro ⟨hptr0, h0, hpad, hbd⟩) (Entails.of_eq hApp.symm)
  refine Entails.trans ?_ (sepExists_intro _ R)
  refine Entails.trans (Entails.of_eq hApp) ?_
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗
      ((emp ∗ ptsTo (ptr + BitVec.ofNat 64 (idx + 1)) dq (s.drop (idx + 1) ++ [0#8] ++ pad)) ∗ R)) ?_
  exact sepConj_mono (pure_intro hBack)
    (sepConj_mono (sepConj_mono (pure_intro ⟨hnz, h0drop, hpad, hbdDrop⟩) (Entails.refl _)) (Entails.refl _))

end VerifiedLibraries.MuslRust
