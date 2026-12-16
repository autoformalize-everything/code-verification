/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Elf64
public import AsmCore.Process.Assumptions
public import AsmCore.Pure.Bytes
public import ProofLib.Pure.Bytes
public import ProofLib.Object.TypesCore
public import ProofLib.Object.StaticTypesCore
public import ProofLib.Object.ElfSliceCore
public import ProofLib.Process.FastElfCore
public import ProofLib.Process.ElfInitCore
public import ProofLib.Process.ElfInitWorldCore
public import ProofLib.IPM.Core
public meta import Lean
public meta import AsmCore.Surface.IncludeBytes
public meta import AsmCore.Process.Elf64
public meta import AsmCore.Process.Assumptions
public meta import ProofLib.Object.TypesCore
public meta import ProofLib.Object.StaticTypesCore
public meta import ProofLib.Process.FastElfCore
public meta import ProofLib.Process.ElfInitWorldCore

/-!
# Architecture-Neutral Static ELF64 Memory Carving & Context Projection Core (`ProofLib.Process.StaticCarveCore`)

- **Layer / Role**: Untrusted, ISA-agnostic static ELF64 linking and carving infrastructure
  (`ProofLib.Process`, zero ISA-specific imports).
- **Purpose & Key Exports**:
  1. 4096-byte `B4K` (`Quad` $4^6 = 4096$) page representation and $O(1)$-in-page `pageExtract`
     (`Quad`, `B4`..`B4K`, `flattenPages`, `fastHasExactLen`, `dropPages`, `pageDrop`,
     `pageExtract`, `slice_eq_of_pageExtract`, `hdr_eq_of_pageExtract`,
     `slice_eq_of_pageExtract_dec`, `hdr_eq_of_pageExtract_dec`).
  2. Segment-body-free `ElfImage.parseFor` validator parameterized by `cfg : ElfArchConfig`
     (`RegionSummary`, `parseProgramHeaderSummaryFor`, `parseProgramHeadersSummaryFor`,
     `checkSymtabSummary`, `checkElfHeaderSummaryFor`, `checkElfHeaderSummaryFor_sound`).
  3. Generic binary-tree `memPool` carving, merge, and spatial extraction combinators over any
     `[IpmLogic Prop_]` + `ElfInitWorldOps Prop_` (`staticRangeDom`,
     `memPool_split_staticRange_core`, `memPool_sub_addrRange_core`, `carve_leaf_rawRoSlice_core`,
     `carve_leaf_rawRelroSlice_core`, `carve_leaf_eq_core`, `carve_merge_*_core`,
     `carve_root_*_core`, `checkNoPtTls`, `phdr_no_pt_tls_of_bool`,
     `persistent_entails_sepConj_core`, `proj_step_{left,right}_core`, `AllSlicesMatch.*`,
     `sepListCore`, `sepList_*_core`).
  4. ISA-parameterized `MetaM`/`CommandElabM` infrastructure (`StaticCarveMetaOps`,
     `extractLoadedCtxCore`, `extractWritableInitCore`, `decodeStaticConfigExpr`,
     `computeFastElfDescFor`, `buildPropTreeCore`, `buildCarveTreeCore`,
     `elabStaticCarvePropCore`, `elabStaticCarveIntervalsCore`, `elabStaticCarveDescConstCore`,
     `elabStaticCarveSliceTreeCore`, `elabStaticCarveParseProofCore`, `elabStaticCarveHdrEqCore`,
     `elabStaticCarveBuildProofCore`, `elabStaticCarveCmdCore`).
-/

set_option autoImplicit false

public section

namespace StaticCarveCore

open AsmCore AsmCore.Process FastElfCore ElfInitCore ElfInitWorldCore AtomSep AtomSep.ObjLink AtomSep.IPM

/-! ## 1. 4096-Byte `B4K` (`Quad` $4^6 = 4096$) Pages & $O(1)$-In-Page `pageExtract` -/

/-- 4-way tuple used to build 4096-byte pages (`4^6 = 4096`) with 6-step in-page random access
    and zero equation-compiler `brecOn` overhead in the Lean kernel. -/
structure Quad (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α

abbrev B4   := Quad (BitVec 8)
abbrev B16  := Quad B4
abbrev B64  := Quad B16
abbrev B256 := Quad B64
abbrev B1K  := Quad B256
abbrev B4K  := Quad B1K

@[expose] def quadCons {α β : Type} (sub : α → List β → List β) (q : Quad α) (acc : List β) :
    List β :=
  sub q.x0 (sub q.x1 (sub q.x2 (sub q.x3 acc)))

@[expose] def b1Cons   (b : BitVec 8) (acc : List (BitVec 8)) : List (BitVec 8) := b :: acc
@[expose] def b4Cons   : B4   → List (BitVec 8) → List (BitVec 8) := quadCons b1Cons
@[expose] def b16Cons  : B16  → List (BitVec 8) → List (BitVec 8) := quadCons b4Cons
@[expose] def b64Cons  : B64  → List (BitVec 8) → List (BitVec 8) := quadCons b16Cons
@[expose] def b256Cons : B256 → List (BitVec 8) → List (BitVec 8) := quadCons b64Cons
@[expose] def b1kCons  : B1K  → List (BitVec 8) → List (BitVec 8) := quadCons b256Cons
@[expose] def b4kCons  : B4K  → List (BitVec 8) → List (BitVec 8) := quadCons b1kCons

@[expose] def quadDrop {α β : Type} (sz : Nat)
    (subCons : α → List β → List β)
    (subDrop : Nat → α → List β → List β)
    (r : Nat) (q : Quad α) (acc : List β) : List β :=
  if r == 0 then quadCons subCons q acc
  else if r < sz then subDrop r q.x0 (subCons q.x1 (subCons q.x2 (subCons q.x3 acc)))
  else if r < 2 * sz then subDrop (r - sz) q.x1 (subCons q.x2 (subCons q.x3 acc))
  else if r < 3 * sz then subDrop (r - 2 * sz) q.x2 (subCons q.x3 acc)
  else if r < 4 * sz then subDrop (r - 3 * sz) q.x3 acc
  else acc

@[expose] def b1Drop (r : Nat) (b : BitVec 8) (acc : List (BitVec 8)) : List (BitVec 8) :=
  if r == 0 then b :: acc else acc

@[expose] def b4Drop   : Nat → B4   → List (BitVec 8) → List (BitVec 8) := quadDrop 1 b1Cons b1Drop
@[expose] def b16Drop  : Nat → B16  → List (BitVec 8) → List (BitVec 8) := quadDrop 4 b4Cons b4Drop
@[expose] def b64Drop  : Nat → B64  → List (BitVec 8) → List (BitVec 8) := quadDrop 16 b16Cons b16Drop
@[expose] def b256Drop : Nat → B256 → List (BitVec 8) → List (BitVec 8) := quadDrop 64 b64Cons b64Drop
@[expose] def b1kDrop  : Nat → B1K  → List (BitVec 8) → List (BitVec 8) := quadDrop 256 b256Cons b256Drop
@[expose] def b4kDrop  : Nat → B4K  → List (BitVec 8) → List (BitVec 8) := quadDrop 1024 b1kCons b1kDrop

private theorem quadCons_append {α β : Type} {sub : α → List β → List β}
    (hsub : ∀ x acc, sub x acc = sub x [] ++ acc) (q : Quad α) (acc : List β) :
    quadCons sub q acc = quadCons sub q [] ++ acc := by
  have h1 : quadCons sub q acc =
      sub q.x0 [] ++ (sub q.x1 [] ++ (sub q.x2 [] ++ (sub q.x3 [] ++ acc))) := by
    dsimp only [quadCons]
    rw [hsub q.x0 (sub q.x1 _), hsub q.x1 (sub q.x2 _), hsub q.x2 (sub q.x3 _), hsub q.x3 acc]
  have h2 : quadCons sub q [] =
      sub q.x0 [] ++ (sub q.x1 [] ++ (sub q.x2 [] ++ sub q.x3 [])) := by
    dsimp only [quadCons]
    rw [hsub q.x0 (sub q.x1 _), hsub q.x1 (sub q.x2 _), hsub q.x2 (sub q.x3 [])]
  rw [h1, h2]
  simp only [List.append_assoc]

private theorem quadCons_length {α β : Type} {sub : α → List β → List β} {sz : Nat}
    (hsub : ∀ x acc, sub x acc = sub x [] ++ acc)
    (hlen : ∀ x, (sub x []).length = sz) (q : Quad α) :
    (quadCons sub q []).length = 4 * sz := by
  dsimp only [quadCons]
  rw [hsub q.x0 (sub q.x1 _), hsub q.x1 (sub q.x2 _), hsub q.x2 (sub q.x3 [])]
  simp only [List.length_append, hlen]
  omega

private theorem quadDrop_eq {α β : Type} {sz : Nat}
    {subCons : α → List β → List β}
    {subDrop : Nat → α → List β → List β}
    (hcons : ∀ x acc, subCons x acc = subCons x [] ++ acc)
    (hlen : ∀ x, (subCons x []).length = sz)
    (hdrop : ∀ r x acc, subDrop r x acc = (subCons x []).drop r ++ acc)
    (r : Nat) (q : Quad α) (acc : List β) :
    quadDrop sz subCons subDrop r q acc = (quadCons subCons q []).drop r ++ acc := by
  have hfull : quadCons subCons q [] =
      subCons q.x0 [] ++ (subCons q.x1 [] ++ (subCons q.x2 [] ++ subCons q.x3 [])) := by
    dsimp only [quadCons]
    rw [hcons q.x0 (subCons q.x1 _), hcons q.x1 (subCons q.x2 _), hcons q.x2 (subCons q.x3 [])]
  have hl0 : (subCons q.x0 []).length = sz := hlen q.x0
  have hl1 : (subCons q.x1 []).length = sz := hlen q.x1
  have hl2 : (subCons q.x2 []).length = sz := hlen q.x2
  have hl3 : (subCons q.x3 []).length = sz := hlen q.x3
  unfold quadDrop
  by_cases hr0 : (r == 0) = true
  · simp only [hr0, ↓reduceIte]
    have hrz : r = 0 := beq_iff_eq.mp hr0
    subst hrz
    simpa only [List.drop_zero] using quadCons_append hcons q acc
  · have hr0f : (r == 0) = false := Bool.eq_false_iff.mpr hr0
    simp only [hr0f, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : r < sz
    · simp only [h1, ↓reduceIte]
      rw [hdrop, hcons q.x1 (subCons q.x2 _), hcons q.x2 (subCons q.x3 _), hcons q.x3 acc,
          hfull, List.drop_append_of_le_length (by omega)]
      simp only [List.append_assoc]
    · simp only [h1, ↓reduceIte]
      have hdrop0 : (subCons q.x0 [] ++ (subCons q.x1 [] ++ (subCons q.x2 [] ++ subCons q.x3 []))).drop r =
          (subCons q.x1 [] ++ (subCons q.x2 [] ++ subCons q.x3 [])).drop (r - sz) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl0]
      by_cases h2 : r < 2 * sz
      · simp only [h2, ↓reduceIte]
        rw [hdrop, hcons q.x2 (subCons q.x3 _), hcons q.x3 acc,
            hfull, hdrop0, List.drop_append_of_le_length (by omega)]
        simp only [List.append_assoc]
      · simp only [h2, ↓reduceIte]
        have hdrop1 : (subCons q.x1 [] ++ (subCons q.x2 [] ++ subCons q.x3 [])).drop (r - sz) =
            (subCons q.x2 [] ++ subCons q.x3 []).drop (r - 2 * sz) := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl1]
          exact congrArg (List.drop · _) (by omega)
        by_cases h3 : r < 3 * sz
        · simp only [h3, ↓reduceIte]
          rw [hdrop, hcons q.x3 acc, hfull, hdrop0, hdrop1,
              List.drop_append_of_le_length (by omega)]
          simp only [List.append_assoc]
        · simp only [h3, ↓reduceIte]
          have hdrop2 : (subCons q.x2 [] ++ subCons q.x3 []).drop (r - 2 * sz) =
              (subCons q.x3 []).drop (r - 3 * sz) := by
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl2]
            exact congrArg (List.drop · _) (by omega)
          by_cases h4 : r < 4 * sz
          · simp only [h4, ↓reduceIte, hdrop, hfull, hdrop0, hdrop1, hdrop2]
          · simp only [h4, ↓reduceIte, hfull, hdrop0, hdrop1, hdrop2]
            rw [List.drop_eq_nil_of_le (by omega), List.nil_append]

private theorem b1Cons_append (b : BitVec 8) (acc : List (BitVec 8)) :
    b1Cons b acc = b1Cons b [] ++ acc := rfl
private theorem b1Cons_length (b : BitVec 8) : (b1Cons b []).length = 1 := rfl
private theorem b1Drop_eq (r : Nat) (b : BitVec 8) (acc : List (BitVec 8)) :
    b1Drop r b acc = (b1Cons b []).drop r ++ acc := by
  cases r with
  | zero => rfl
  | succ n => simp [b1Drop, b1Cons]

private theorem b4Cons_append : ∀ q acc, b4Cons q acc = b4Cons q [] ++ acc :=
  quadCons_append b1Cons_append
private theorem b4Cons_length : ∀ q, (b4Cons q []).length = 4 :=
  quadCons_length b1Cons_append b1Cons_length
private theorem b4Drop_eq : ∀ r q acc, b4Drop r q acc = (b4Cons q []).drop r ++ acc :=
  quadDrop_eq b1Cons_append b1Cons_length b1Drop_eq

private theorem b16Cons_append : ∀ q acc, b16Cons q acc = b16Cons q [] ++ acc :=
  quadCons_append b4Cons_append
private theorem b16Cons_length : ∀ q, (b16Cons q []).length = 16 :=
  quadCons_length b4Cons_append b4Cons_length
private theorem b16Drop_eq : ∀ r q acc, b16Drop r q acc = (b16Cons q []).drop r ++ acc :=
  quadDrop_eq b4Cons_append b4Cons_length b4Drop_eq

private theorem b64Cons_append : ∀ q acc, b64Cons q acc = b64Cons q [] ++ acc :=
  quadCons_append b16Cons_append
private theorem b64Cons_length : ∀ q, (b64Cons q []).length = 64 :=
  quadCons_length b16Cons_append b16Cons_length
private theorem b64Drop_eq : ∀ r q acc, b64Drop r q acc = (b64Cons q []).drop r ++ acc :=
  quadDrop_eq b16Cons_append b16Cons_length b16Drop_eq

private theorem b256Cons_append : ∀ q acc, b256Cons q acc = b256Cons q [] ++ acc :=
  quadCons_append b64Cons_append
private theorem b256Cons_length : ∀ q, (b256Cons q []).length = 256 :=
  quadCons_length b64Cons_append b64Cons_length
private theorem b256Drop_eq : ∀ r q acc, b256Drop r q acc = (b256Cons q []).drop r ++ acc :=
  quadDrop_eq b64Cons_append b64Cons_length b64Drop_eq

private theorem b1kCons_append : ∀ q acc, b1kCons q acc = b1kCons q [] ++ acc :=
  quadCons_append b256Cons_append
private theorem b1kCons_length : ∀ q, (b1kCons q []).length = 1024 :=
  quadCons_length b256Cons_append b256Cons_length
private theorem b1kDrop_eq : ∀ r q acc, b1kDrop r q acc = (b1kCons q []).drop r ++ acc :=
  quadDrop_eq b256Cons_append b256Cons_length b256Drop_eq

private theorem b4kCons_append : ∀ q acc, b4kCons q acc = b4kCons q [] ++ acc :=
  quadCons_append b1kCons_append
private theorem b4kCons_length : ∀ q, (b4kCons q []).length = 4096 :=
  quadCons_length b1kCons_append b1kCons_length
private theorem b4kDrop_eq : ∀ r q acc, b4kDrop r q acc = (b4kCons q []).drop r ++ acc :=
  quadDrop_eq b1kCons_append b1kCons_length b1kDrop_eq

/-- Right-associated concatenation of 4096-byte `B4K` pages followed by `tail`, defined directly
    via `@List.rec` to avoid equation-compiler `List.brecOn` allocations in kernel WHNF. -/
@[expose] noncomputable def flattenPages (pages : List B4K) (tail : List (BitVec 8)) :
    List (BitVec 8) :=
  @List.rec B4K (fun _ => List (BitVec 8)) tail (fun p _ ih => b4kCons p ih) pages

@[expose] noncomputable def fastHasExactLen {α : Type} : Nat → List α → Bool :=
  @Nat.rec (fun _ => List α → Bool)
    (fun xs => @List.rec α (fun _ => Bool) true (fun _ _ _ => false) xs)
    (fun _ ih xs => @List.rec α (fun _ => Bool) false (fun _ tl _ => ih tl) xs)

@[expose] noncomputable def dropPages (r : Nat) (tail : List (BitVec 8)) :
    Nat → List B4K → List (BitVec 8) :=
  @Nat.rec (fun _ => List B4K → List (BitVec 8))
    (fun pages =>
      @List.rec B4K (fun _ => List (BitVec 8))
        (fastDrop r tail)
        (fun p ps _ => b4kDrop r p (flattenPages ps tail))
        pages)
    (fun _ ih pages =>
      @List.rec B4K (fun _ => List (BitVec 8))
        []
        (fun _ ps _ => ih ps)
        pages)

/-- Drop `off` bytes from `flattenPages pages tail` in $O(\text{off}/4096)$ steps. -/
@[expose] noncomputable def pageDrop (pages : List B4K) (tail : List (BitVec 8)) (off : Nat) :
    List (BitVec 8) :=
  dropPages (off % 4096) tail (off / 4096) pages

/-- Extract `[off, off + len)` from `flattenPages pages tail` lazily. -/
@[expose] noncomputable def pageExtract (pages : List B4K) (tail : List (BitVec 8))
    (off len : Nat) : List (BitVec 8) :=
  fastTake len (pageDrop pages tail off)

theorem flattenPages_length (pages : List B4K) (tail : List (BitVec 8)) :
    (flattenPages pages tail).length = pages.length * 4096 + tail.length := by
  induction pages with
  | nil => simp [flattenPages]
  | cons p ps ih =>
    change (b4kCons p (flattenPages ps tail)).length = (ps.length + 1) * 4096 + tail.length
    rw [b4kCons_append, List.length_append, b4kCons_length, ih, Nat.succ_mul]
    omega

private theorem fastHasExactLen_iff {α : Type} :
    ∀ (n : Nat) (xs : List α), fastHasExactLen n xs = true ↔ xs.length = n
  | 0, [] => by change true = true ↔ 0 = 0; simp
  | 0, _ :: xs => by change false = true ↔ xs.length + 1 = 0; simp
  | n + 1, [] => by change false = true ↔ 0 = n + 1; simp
  | n + 1, _ :: xs => by
    change fastHasExactLen n xs = true ↔ xs.length + 1 = n + 1
    rw [fastHasExactLen_iff n xs]
    omega

private theorem flattenPages_drop_mul :
    ∀ (q : Nat) (pages : List B4K) (tail : List (BitVec 8)),
      q ≤ pages.length →
      (flattenPages pages tail).drop (q * 4096) = flattenPages (pages.drop q) tail
  | 0, _, _, _ => by simp
  | _ + 1, [], _, h => by simp at h
  | q + 1, p :: ps, tail, h => by
    change (b4kCons p (flattenPages ps tail)).drop ((q + 1) * 4096) = flattenPages (ps.drop q) tail
    rw [b4kCons_append p (flattenPages ps tail)]
    have hmul : (q + 1) * 4096 = (b4kCons p []).length + q * 4096 := by
      rw [b4kCons_length, Nat.succ_mul, Nat.add_comm]
    rw [hmul, List.drop_append,
        show (b4kCons p []).length + q * 4096 - (b4kCons p []).length = q * 4096 by omega,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]
    exact flattenPages_drop_mul q ps tail (by simp at h; omega)

private theorem dropPages_eq {r : Nat} (hr : r < 4096) {tail : List (BitVec 8)}
    (htail : tail.length ≤ 4096) :
    ∀ (q : Nat) (pages : List B4K),
      dropPages r tail q pages = (flattenPages pages tail).drop (q * 4096 + r)
  | 0, [] => by
    change fastDrop r tail = tail.drop (0 * 4096 + r)
    simp [fastDrop_eq_drop]
  | 0, p :: ps => by
    change b4kDrop r p (flattenPages ps tail) =
      (b4kCons p (flattenPages ps tail)).drop (0 * 4096 + r)
    rw [Nat.zero_mul, Nat.zero_add, b4kDrop_eq, b4kCons_append p (flattenPages ps tail),
        List.drop_append_of_le_length (by rw [b4kCons_length]; omega)]
  | q + 1, [] => by
    change [] = tail.drop ((q + 1) * 4096 + r)
    symm
    apply List.drop_eq_nil_of_le
    rw [Nat.succ_mul]
    omega
  | q + 1, p :: ps => by
    change dropPages r tail q ps = (b4kCons p (flattenPages ps tail)).drop ((q + 1) * 4096 + r)
    rw [dropPages_eq hr htail q ps, b4kCons_append p (flattenPages ps tail)]
    have hsplit : (q + 1) * 4096 + r = (b4kCons p []).length + (q * 4096 + r) := by
      rw [b4kCons_length, Nat.succ_mul]
      omega
    rw [hsplit, List.drop_append,
        show (b4kCons p []).length + (q * 4096 + r) - (b4kCons p []).length = q * 4096 + r by omega,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]

theorem pageDrop_eq {pages : List B4K} {tail : List (BitVec 8)}
    (htail : tail.length ≤ 4096) (off : Nat) :
    pageDrop pages tail off = (flattenPages pages tail).drop off := by
  unfold pageDrop
  rw [dropPages_eq (Nat.mod_lt off (by decide)) htail (off / 4096) pages]
  exact congrArg (List.drop · _) (by omega)

theorem pageExtract_eq_drop_take {pages : List B4K} {tail : List (BitVec 8)}
    (htail : tail.length ≤ 4096) (off len : Nat) :
    ((flattenPages pages tail).drop off).take len = pageExtract pages tail off len := by
  unfold pageExtract
  rw [fastTake_eq_take, pageDrop_eq htail off]

theorem slice_eq_of_pageExtract {elfBytes slice : List (BitVec 8)}
    {pages : List B4K} {tail : List (BitVec 8)} {off len : Nat}
    (helf : elfBytes = flattenPages pages tail)
    (htail : tail.length ≤ 4096)
    (hbeq : (slice == pageExtract pages tail off len) = true) :
    slice = (elfBytes.drop off).take len := by
  rw [beq_iff_eq.mp hbeq, helf, pageExtract_eq_drop_take htail off len]

theorem hdr_eq_of_pageExtract {elfBytes hdrBytes : List (BitVec 8)}
    {pages : List B4K} {tail : List (BitVec 8)} {len : Nat}
    (helf : elfBytes = flattenPages pages tail)
    (htail : tail.length ≤ 4096)
    (hbeq : (hdrBytes == pageExtract pages tail 0 len) = true) :
    hdrBytes = elfBytes.take len := by
  simpa only [List.drop_zero] using slice_eq_of_pageExtract helf htail hbeq

theorem slice_eq_of_pageExtract_dec {elfBytes slice : List (BitVec 8)}
    {pages : List B4K} {tail : List (BitVec 8)} {lastLen off len : Nat}
    (helf : elfBytes = flattenPages pages tail)
    (htail_len : fastHasExactLen lastLen tail = true)
    (hlast : decide (lastLen ≤ 4096) = true)
    (hbeq : (slice == pageExtract pages tail off len) = true) :
    slice = (elfBytes.drop off).take len := by
  have htl : tail.length ≤ 4096 := by
    rw [(fastHasExactLen_iff lastLen tail).mp htail_len]
    exact of_decide_eq_true hlast
  exact slice_eq_of_pageExtract helf htl hbeq

theorem hdr_eq_of_pageExtract_dec {elfBytes hdrBytes : List (BitVec 8)}
    {pages : List B4K} {tail : List (BitVec 8)} {lastLen len : Nat}
    (helf : elfBytes = flattenPages pages tail)
    (htail_len : fastHasExactLen lastLen tail = true)
    (hlast : decide (lastLen ≤ 4096) = true)
    (hbeq : (hdrBytes == pageExtract pages tail 0 len) = true) :
    hdrBytes = elfBytes.take len := by
  simpa only [List.drop_zero] using slice_eq_of_pageExtract_dec helf htail_len hlast hbeq

/-! ## 2. Segment-Body-Free `ElfImage.parseFor` Validator (`checkElfHeaderSummaryFor`) -/

/-- Lightweight `(start, len, perm)` descriptor matching `Snapshot.Region` without allocating
    segment byte lists during `decide +kernel`. -/
structure RegionSummary where
  start : BitVec 64
  len   : Nat
  perm  : Perm

@[expose] def regionToSummary (r : Snapshot.Region) : RegionSummary :=
  { start := r.start, len := r.bytes.length, perm := r.perm }

@[expose] def insertRegionSummary (r : RegionSummary) : List RegionSummary → List RegionSummary
  | [] => [r]
  | q :: qs =>
    if r.start.toNat ≤ q.start.toNat then r :: q :: qs
    else q :: insertRegionSummary r qs

@[expose] def regionSummaryAlignedValidFor (cfg : ElfArchConfig) (r : RegionSummary) : Bool :=
  r.start.toNat ≥ Obj.pageSize &&
  r.start.toNat % Obj.pageSize == 0 &&
  r.len > 0 &&
  r.len % Obj.pageSize == 0 &&
  r.start.toNat + r.len ≤ cfg.vaLimit.toNat &&
  !(r.perm.w && r.perm.x) &&
  (r.perm.r || r.perm.w || r.perm.x)

@[expose] def regionSummariesDisjointAndAlignedFor (cfg : ElfArchConfig) : List RegionSummary → Bool
  | [] => true
  | [r] => regionSummaryAlignedValidFor cfg r
  | r1 :: r2 :: rest =>
    regionSummaryAlignedValidFor cfg r1 &&
    r1.start.toNat + r1.len ≤ r2.start.toNat &&
    regionSummariesDisjointAndAlignedFor cfg (r2 :: rest)

@[expose] def entryInExecSummaryFor (cfg : ElfArchConfig) (entry : BitVec 64)
    (rs : List RegionSummary) : Bool :=
  (cfg.entryAlign == 0 || entry.toNat % cfg.entryAlign == 0) &&
  rs.any fun r =>
    r.perm.x &&
    r.start.toNat ≤ entry.toNat &&
    entry.toNat + cfg.entryMinBytes ≤ r.start.toNat + r.len

/-- Segment-body-free mirror of `AsmCore.Process.parseProgramHeaderFor`. -/
@[expose] def parseProgramHeaderSummaryFor (cfg : ElfArchConfig) (fileSize : Nat)
    (ph : List (BitVec 8)) (ePhoff ePhBytes : Nat) (accRegions : List RegionSummary)
    (accPhdrVaddr : BitVec 64) (accMaxEnd : Nat) :
    Option (List RegionSummary × BitVec 64 × Nat) :=
  let pType   := listReadU32LE ph 0
  let pFlags  := listReadU32LE ph 4
  let pOffset := listReadU64LE ph 8
  let pVaddr  := listReadU64LE ph 16
  let pFilesz := listReadU64LE ph 32
  let pMemsz  := listReadU64LE ph 40
  if pType == 0 then
    some (accRegions, accPhdrVaddr, accMaxEnd)
  else if pType == 2 then
    none
  else if pType == 3 then
    none
  else if pType == 6 then
    some (accRegions, BitVec.ofNat 64 pVaddr, accMaxEnd)
  else if pType == 0x6474e551 then
    if (pFlags &&& 1) != 0 then none
    else some (accRegions, accPhdrVaddr, accMaxEnd)
  else if pType == 4 || pType == 7 || pType == 0x6474e550 || pType == 0x6474e552 ||
          pType == 0x6474e553 || (cfg.acceptArmExidx && pType == 0x70000002) then
    some (accRegions, accPhdrVaddr, accMaxEnd)
  else if pType == 1 then
    if pMemsz == 0 then
      some (accRegions, accPhdrVaddr, accMaxEnd)
    else
      if pOffset + pFilesz > fileSize then none
      else if pFilesz > pMemsz then none
      else if pVaddr < Obj.pageSize then none
      else if pVaddr % Obj.pageSize != pOffset % Obj.pageSize then none
      else
        let perm : Perm :=
          { r := (pFlags &&& 4) != 0
            w := (pFlags &&& 2) != 0
            x := (pFlags &&& 1) != 0 }
        if perm.w && perm.x then none
        else if !(perm.r || perm.w || perm.x) then none
        else if pFilesz < pMemsz && !perm.w then none
        else
          let pageStart := AsmCore.Process.pageAlignDown pVaddr
          let lead      := pVaddr - pageStart
          let pageEnd   := AsmCore.Process.pageAlignUp (pVaddr + pMemsz)
          if pageEnd > cfg.vaLimit.toNat then none
          else
            let regionSize := pageEnd - pageStart
            let reg : RegionSummary :=
              { start := BitVec.ofNat 64 pageStart, len := regionSize, perm := perm }
            let fileMapStart := if pOffset ≥ lead && pFilesz > 0 then pOffset - lead else pOffset
            let fileMapEnd   := pOffset + pFilesz
            let phdrVaddr' :=
              if accPhdrVaddr != 0#64 then accPhdrVaddr
              else if fileMapStart ≤ ePhoff && ePhoff + ePhBytes ≤ fileMapEnd then
                BitVec.ofNat 64 (pageStart + (ePhoff - fileMapStart) +
                  (if fileMapStart == pOffset then lead else 0))
              else 0#64
            some (insertRegionSummary reg accRegions, phdrVaddr', Nat.max accMaxEnd pageEnd)
  else
    none

/-- Advance `xs` by `d` elements before invoking `k`, forcing spine reduction in kernel WHNF
    instead of accumulating nested `List.drop` thunks across recursive calls. -/
@[expose] def skipBytesAndCont {α : Type} : Nat → List (BitVec 8) → (List (BitVec 8) → α) → α
  | 0, xs, k => k xs
  | d + 1, _ :: xs, k => skipBytesAndCont d xs k
  | _ + 1, [], k => k []

@[expose] def parseProgramHeadersSummaryFor (cfg : ElfArchConfig)
    (fileSize ePhoff ePhBytes : Nat) :
    Nat → List (BitVec 8) → List RegionSummary → BitVec 64 → Nat →
    Option (List RegionSummary × BitVec 64 × Nat)
  | 0, _, regs, phdr, mx => some (regs, phdr, mx)
  | n + 1, phTable, regs, phdr, mx =>
    match parseProgramHeaderSummaryFor cfg fileSize phTable ePhoff ePhBytes regs phdr mx with
    | none => none
    | some (regs', phdr', mx') =>
      skipBytesAndCont 56 phTable fun nextPh =>
        parseProgramHeadersSummaryFor cfg fileSize ePhoff ePhBytes n nextPh regs' phdr' mx'

/-- Short-circuiting check that `xs` contains `0#8` within its first `rem` bytes. -/
@[expose] def hasNulByte : Nat → List (BitVec 8) → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | rem + 1, b :: bs => (b == 0#8) || hasNulByte rem bs

/-- `@Nat.rec` / `@List.rec` equivalent of `hasNulByte` avoiding `brecOn` in kernel WHNF. -/
@[expose] noncomputable def fastHasNul : Nat → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => List (BitVec 8) → Bool)
    (fun _ => false)
    (fun _ ih xs =>
      @List.rec (BitVec 8) (fun _ => Bool) false
        (fun b bs _ => (b == 0#8) || ih bs) xs)

@[expose] def drop4Bytes : List (BitVec 8) → List (BitVec 8)
  | _ :: _ :: _ :: _ :: xs => xs
  | _ => []

@[expose] def drop24Bytes (xs : List (BitVec 8)) : List (BitVec 8) :=
  drop4Bytes (drop4Bytes (drop4Bytes (drop4Bytes (drop4Bytes (drop4Bytes xs)))))

/-- Validate `numEntries` 24-byte `SHT_SYMTAB` entries using `B4K` page-dropped `.strtab`
    streams (allocating zero `String`s and zero `List.take` closures). -/
@[expose] noncomputable def checkSymtabEntries (strPages : List B4K) (tail : List (BitVec 8))
    (strRem strSize symWin : Nat) : Nat → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => List (BitVec 8) → Bool)
    (fun _ => true)
    (fun _ ih sym =>
      let ok : Bool :=
        if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
          let stName := listReadU32LE sym 0
          if stName == 0 then true
          else
            decide (stName < strSize) &&
            (let w := Nat.min symWin (strSize - stName)
             fastHasNul w (pageDrop strPages tail (strRem + stName)))
        else true
      ok && ih (drop24Bytes sym))

/-- Fast bounds-only scan of `numEntries` 24-byte `SHT_SYMTAB` entries when `.strtab` is known to
    end with a NUL byte (`st_name < strSize` guarantees NUL termination for every entry). -/
@[expose] noncomputable def checkSymtabBounds (strSize : Nat) : Nat → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => List (BitVec 8) → Bool)
    (fun _ => true)
    (fun _ ih sym =>
      let ok : Bool :=
        if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
          let stName := listReadU32LE sym 0
          stName == 0 || decide (stName < strSize)
        else true
      ok && ih (drop24Bytes sym))

@[expose] noncomputable def checkSymtabSummary (pages : List B4K) (tail : List (BitVec 8))
    (fileSize eShoff eShentsize eShnum symWin : Nat) : Bool :=
  if eShoff == 0 then
    true
  else if eShnum == 0 then
    false
  else
    eShentsize == 64 &&
    decide (eShoff + eShnum * 64 ≤ fileSize) &&
    let shSlice := pageExtract pages tail eShoff (eShnum * 64)
    match findSymtabShdr eShnum shSlice with
    | none => true
    | some (shFlags, shOffset, shSize, shLink, shInfo, shEntsize) =>
      (shFlags &&& 0x800) == 0 &&
      shEntsize == 24 &&
      decide (shOffset + shSize ≤ fileSize) &&
      shSize % 24 == 0 &&
      let totalEntries := shSize / 24
      decide (shInfo ≤ totalEntries) &&
      decide (shLink < eShnum) &&
      let strSh := fastDrop (shLink * 64) shSlice
      let strType := listReadU32LE strSh 4
      let strFlags := listReadU64LE strSh 8
      let strOffset := listReadU64LE strSh 24
      let strSize := listReadU64LE strSh 32
      strType == 3 &&
      (strFlags &&& 0x800) == 0 &&
      decide (strOffset + strSize ≤ fileSize) &&
      let symTail := pageDrop pages tail shOffset
      let strPages := fastDrop (strOffset / 4096) pages
      let hasEndNul :=
        strSize == 0 ||
        ((pageDrop strPages tail (strOffset % 4096 + (strSize - 1))).head? == some 0#8)
      if hasEndNul then
        checkSymtabBounds strSize totalEntries symTail
      else
        checkSymtabEntries strPages tail (strOffset % 4096) strSize symWin totalEntries symTail

/-- Segment-body-free validator for `ElfImage.parseFor cfg` over 4096-byte `B4K` `pages` + `tail`. -/
@[expose] noncomputable def checkElfHeaderSummaryFor (cfg : ElfArchConfig)
    (pages : List B4K) (tail : List (BitVec 8))
    (numFull lastLen symWin : Nat) (entry phdrVaddr : BitVec 64) (phnum maxBrk : Nat) : Bool :=
  fastHasExactLen numFull pages &&
  fastHasExactLen lastLen tail &&
  decide (lastLen < 4096) &&
  let fileSize := numFull * 4096 + lastLen
  decide (64 ≤ fileSize) &&
  let hdr64 := pageExtract pages tail 0 64
  listGetByte hdr64 0 == 0x7f &&
  listGetByte hdr64 1 == 0x45 &&
  listGetByte hdr64 2 == 0x4c &&
  listGetByte hdr64 3 == 0x46 &&
  listGetByte hdr64 4 == 2 &&
  listGetByte hdr64 5 == 1 &&
  listGetByte hdr64 6 == 1 &&
  let eType      := listReadU16LE hdr64 16
  let eMachine   := listReadU16LE hdr64 18
  let eVersion   := listReadU32LE hdr64 20
  let eEntry     := listReadU64LE hdr64 24
  let ePhoff     := listReadU64LE hdr64 32
  let eShoff     := listReadU64LE hdr64 40
  let ePhentsize := listReadU16LE hdr64 54
  let ePhnum     := listReadU16LE hdr64 56
  let eShentsize := listReadU16LE hdr64 58
  let eShnum     := listReadU16LE hdr64 60
  eType == 2 &&
  eMachine == cfg.eMachine.toNat &&
  eVersion == 1 &&
  ePhentsize == 56 &&
  ePhnum != 0 &&
  ePhnum != 0xffff &&
  ePhoff != 0 &&
  let ePhBytes := ePhnum * 56
  decide (ePhoff + ePhBytes ≤ fileSize) &&
  let phSlice := pageExtract pages tail ePhoff ePhBytes
  match parseProgramHeadersSummaryFor cfg fileSize ePhoff ePhBytes ePhnum phSlice [] 0#64 0 with
  | none => false
  | some (regSummaries, outPhdr, maxEnd) =>
    checkSymtabSummary pages tail fileSize eShoff eShentsize eShnum symWin &&
    let entryBV := BitVec.ofNat 64 eEntry
    let brkBV   := BitVec.ofNat 64 maxEnd
    !regSummaries.isEmpty &&
    regionSummariesDisjointAndAlignedFor cfg regSummaries &&
    entryInExecSummaryFor cfg entryBV regSummaries &&
    brkBV.toNat % Obj.pageSize == 0 &&
    regSummaries.all (fun s => decide (s.start.toNat + s.len ≤ brkBV.toNat)) &&
    entryBV == entry &&
    outPhdr == phdrVaddr &&
    ePhnum == phnum &&
    decide (brkBV.toNat ≤ maxBrk)

private theorem insertRegionSorted_map_summary (r : Snapshot.Region)
    (rs : List Snapshot.Region) :
    (insertRegionSorted r rs).map regionToSummary =
      insertRegionSummary (regionToSummary r) (rs.map regionToSummary) := by
  induction rs with
  | nil => rfl
  | cons q qs ih =>
    by_cases hle : r.start.toNat ≤ q.start.toNat <;>
      simp [insertRegionSorted, insertRegionSummary, regionToSummary, hle, ih]

private theorem regionsDisjointAndAlignedFor_map_summary (cfg : ElfArchConfig) :
    ∀ (rs : List Snapshot.Region),
      regionsDisjointAndAlignedFor cfg rs =
        regionSummariesDisjointAndAlignedFor cfg (rs.map regionToSummary)
  | [] => rfl
  | [_] => rfl
  | r1 :: r2 :: rest => by
    simp only [List.map_cons, regionsDisjointAndAlignedFor, regionSummariesDisjointAndAlignedFor,
      regionsDisjointAndAlignedFor_map_summary cfg (r2 :: rest)]
    rfl

private theorem entryInExecRegionFor_map_summary (cfg : ElfArchConfig)
    (entry : BitVec 64) (rs : List Snapshot.Region) :
    entryInExecRegionFor cfg entry rs = entryInExecSummaryFor cfg entry (rs.map regionToSummary) := by
  simp only [entryInExecRegionFor, entryInExecSummaryFor, List.any_map]
  rfl

private theorem ptLoadRegBytes_length (bytes : List (BitVec 8))
    (fileSize pOffset pVaddr pFilesz pMemsz : Nat)
    (hlen_bytes : bytes.length = fileSize)
    (hfit : ¬ (pOffset + pFilesz > fileSize))
    (hle : ¬ (pFilesz > pMemsz))
    (hcong : pVaddr % 4096 = pOffset % 4096) :
    let pageStart  := AsmCore.Process.pageAlignDown pVaddr
    let lead       := pVaddr - pageStart
    let pageEnd    := AsmCore.Process.pageAlignUp (pVaddr + pMemsz)
    let regionSize := pageEnd - pageStart
    (if pFilesz == pMemsz then
      let fileStart := pOffset - lead
      let avail     := Nat.min regionSize (fileSize - fileStart)
      let fileBytes := (bytes.drop fileStart).take avail
      let padLen    := regionSize - avail
      if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
    else if pFilesz > 0 then
      let fileStart := pOffset - lead
      let fileLen   := (pOffset + pFilesz) - fileStart
      let fileBytes := (bytes.drop fileStart).take fileLen
      let tailLen   := pageEnd - (pVaddr + pFilesz)
      if tailLen == 0 then fileBytes else fileBytes ++ List.replicate tailLen 0#8
    else
      List.replicate regionSize 0#8).length = regionSize := by
  have hpage : Obj.pageSize = 4096 := rfl
  have hlead_le : pVaddr - AsmCore.Process.pageAlignDown pVaddr ≤ pOffset := by
    unfold AsmCore.Process.pageAlignDown; rw [hpage]; omega
  have hmem_le : pVaddr + pFilesz ≤ AsmCore.Process.pageAlignUp (pVaddr + pMemsz) := by
    unfold AsmCore.Process.pageAlignUp; rw [hpage]; omega
  have hstart_le : AsmCore.Process.pageAlignDown pVaddr ≤ pVaddr := by
    unfold AsmCore.Process.pageAlignDown; rw [hpage]; omega
  dsimp only
  split
  · have hav_reg :
        Nat.min (AsmCore.Process.pageAlignUp (pVaddr + pMemsz) - AsmCore.Process.pageAlignDown pVaddr)
          (fileSize - (pOffset - (pVaddr - AsmCore.Process.pageAlignDown pVaddr))) ≤
        AsmCore.Process.pageAlignUp (pVaddr + pMemsz) - AsmCore.Process.pageAlignDown pVaddr :=
      Nat.min_le_left _ _
    have hav_drop :
        Nat.min (AsmCore.Process.pageAlignUp (pVaddr + pMemsz) - AsmCore.Process.pageAlignDown pVaddr)
          (fileSize - (pOffset - (pVaddr - AsmCore.Process.pageAlignDown pVaddr))) ≤
        (bytes.drop (pOffset - (pVaddr - AsmCore.Process.pageAlignDown pVaddr))).length := by
      rw [List.length_drop, hlen_bytes]; exact Nat.min_le_right _ _
    split
    · rename_i hpad
      simp only [beq_iff_eq] at hpad
      rw [List.length_take_of_le hav_drop]
      omega
    · rw [List.length_append, List.length_take_of_le hav_drop, List.length_replicate]
      omega
  · split
    · let fileStart := pOffset - (pVaddr - AsmCore.Process.pageAlignDown pVaddr)
      let fileLen := (pOffset + pFilesz) - fileStart
      have hfl_drop : fileLen ≤ (bytes.drop fileStart).length := by
        rw [List.length_drop, hlen_bytes]; dsimp only [fileLen, fileStart]; omega
      split
      · rename_i htail
        simp only [beq_iff_eq] at htail
        rw [List.length_take_of_le hfl_drop]
        dsimp only [fileLen, fileStart]
        omega
      · rw [List.length_append, List.length_take_of_le hfl_drop, List.length_replicate]
        dsimp only [fileLen, fileStart]
        omega
    · simp only [List.length_replicate]

private theorem parseProgramHeaderSummaryFor_sound {cfg : ElfArchConfig}
    {bytes : List (BitVec 8)} {fileSize : Nat}
    (hlen_bytes : bytes.length = fileSize)
    {ph phFull : List (BitVec 8)} {m : Nat} (hm : 56 ≤ m) (hph : ph = phFull.take m)
    {ePhoff ePhBytes : Nat} {accRegs : List Snapshot.Region}
    {accPhdr outPhdr : BitVec 64} {accMax outMax : Nat}
    {outSummaries : List RegionSummary}
    (hsum : parseProgramHeaderSummaryFor cfg fileSize ph ePhoff ePhBytes
      (accRegs.map regionToSummary) accPhdr accMax = some (outSummaries, outPhdr, outMax)) :
    ∃ outRegs,
      parseProgramHeaderFor cfg bytes fileSize phFull ePhoff ePhBytes accRegs accPhdr accMax =
        .ok (outRegs, outPhdr, outMax) ∧
      outRegs.map regionToSummary = outSummaries := by
  have hr0 : listReadU32LE ph 0 = listReadU32LE phFull 0 := by
    rw [hph, AtomSep.Pure.listReadU32LE_take phFull (by omega)]
  have hr4 : listReadU32LE ph 4 = listReadU32LE phFull 4 := by
    rw [hph, AtomSep.Pure.listReadU32LE_take phFull (by omega)]
  have hr8 : listReadU64LE ph 8 = listReadU64LE phFull 8 := by
    rw [hph, AtomSep.Pure.listReadU64LE_take phFull (by omega)]
  have hr16 : listReadU64LE ph 16 = listReadU64LE phFull 16 := by
    rw [hph, AtomSep.Pure.listReadU64LE_take phFull (by omega)]
  have hr32 : listReadU64LE ph 32 = listReadU64LE phFull 32 := by
    rw [hph, AtomSep.Pure.listReadU64LE_take phFull (by omega)]
  have hr40 : listReadU64LE ph 40 = listReadU64LE phFull 40 := by
    rw [hph, AtomSep.Pure.listReadU64LE_take phFull (by omega)]
  unfold parseProgramHeaderSummaryFor at hsum
  unfold parseProgramHeaderFor
  dsimp only at hsum ⊢
  rw [hr0, hr4, hr8, hr16, hr32, hr40] at hsum
  by_cases ht0 : (listReadU32LE phFull 0 == 0) = true
  · rw [ht0] at hsum ⊢
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsum ⊢
    obtain ⟨h1, h2, h3⟩ := hsum; subst h2 h3; exact ⟨accRegs, rfl, h1⟩
  · have ht0f : (listReadU32LE phFull 0 == 0) = false := Bool.eq_false_iff.mpr ht0
    rw [ht0f] at hsum ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
    by_cases ht2 : (listReadU32LE phFull 0 == 2) = true
    · rw [ht2] at hsum; simp only [↓reduceIte] at hsum; cases hsum
    · have ht2f : (listReadU32LE phFull 0 == 2) = false := Bool.eq_false_iff.mpr ht2
      rw [ht2f] at hsum ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
      by_cases ht3 : (listReadU32LE phFull 0 == 3) = true
      · rw [ht3] at hsum; simp only [↓reduceIte] at hsum; cases hsum
      · have ht3f : (listReadU32LE phFull 0 == 3) = false := Bool.eq_false_iff.mpr ht3
        rw [ht3f] at hsum ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
        by_cases ht6 : (listReadU32LE phFull 0 == 6) = true
        · rw [ht6] at hsum ⊢
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsum ⊢
          obtain ⟨h1, h2, h3⟩ := hsum; subst h2 h3; exact ⟨accRegs, rfl, h1⟩
        · have ht6f : (listReadU32LE phFull 0 == 6) = false := Bool.eq_false_iff.mpr ht6
          rw [ht6f] at hsum ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
          by_cases htgs : (listReadU32LE phFull 0 == 0x6474e551) = true
          · rw [htgs] at hsum ⊢
            simp only [↓reduceIte] at hsum ⊢
            by_cases hgnux : (listReadU32LE phFull 4 &&& 1 != 0) = true
            · rw [hgnux] at hsum; simp only [↓reduceIte] at hsum; cases hsum
            · have hgnuxf : (listReadU32LE phFull 4 &&& 1 != 0) = false :=
                Bool.eq_false_iff.mpr hgnux
              rw [hgnuxf] at hsum ⊢
              simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hsum ⊢
              obtain ⟨h1, h2, h3⟩ := hsum; subst h2 h3; exact ⟨accRegs, rfl, h1⟩
          · have htgsf : (listReadU32LE phFull 0 == 0x6474e551) = false :=
              Bool.eq_false_iff.mpr htgs
            rw [htgsf] at hsum ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
            by_cases hother :
                (listReadU32LE phFull 0 == 4 || listReadU32LE phFull 0 == 7 ||
                 listReadU32LE phFull 0 == 0x6474e550 || listReadU32LE phFull 0 == 0x6474e552 ||
                 listReadU32LE phFull 0 == 0x6474e553 ||
                 (cfg.acceptArmExidx && listReadU32LE phFull 0 == 0x70000002)) = true
            · rw [hother] at hsum ⊢
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsum ⊢
              obtain ⟨h1, h2, h3⟩ := hsum; subst h2 h3; exact ⟨accRegs, rfl, h1⟩
            · have hotherf :
                  (listReadU32LE phFull 0 == 4 || listReadU32LE phFull 0 == 7 ||
                   listReadU32LE phFull 0 == 0x6474e550 || listReadU32LE phFull 0 == 0x6474e552 ||
                   listReadU32LE phFull 0 == 0x6474e553 ||
                   (cfg.acceptArmExidx && listReadU32LE phFull 0 == 0x70000002)) =
                  false := Bool.eq_false_iff.mpr hother
              rw [hotherf] at hsum ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
              by_cases ht1 : (listReadU32LE phFull 0 == 1) = true
              · rw [ht1] at hsum ⊢
                simp only [↓reduceIte] at hsum ⊢
                by_cases hmsz0 : (listReadU64LE phFull 40 == 0) = true
                · rw [hmsz0] at hsum ⊢
                  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsum ⊢
                  obtain ⟨h1, h2, h3⟩ := hsum; subst h2 h3; exact ⟨accRegs, rfl, h1⟩
                · have hmsz0f : (listReadU64LE phFull 40 == 0) = false :=
                    Bool.eq_false_iff.mpr hmsz0
                  rw [hmsz0f] at hsum ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
                  by_cases hc1 : listReadU64LE phFull 8 + listReadU64LE phFull 32 > fileSize
                  · simp only [hc1, ↓reduceIte] at hsum; cases hsum
                  · simp only [hc1, ↓reduceIte] at hsum ⊢
                    by_cases hc2 : listReadU64LE phFull 32 > listReadU64LE phFull 40
                    · simp only [hc2, ↓reduceIte] at hsum; cases hsum
                    · simp only [hc2, ↓reduceIte] at hsum ⊢
                      by_cases hc3 : listReadU64LE phFull 16 < Obj.pageSize
                      · simp only [hc3, ↓reduceIte] at hsum; cases hsum
                      · simp only [hc3, ↓reduceIte] at hsum ⊢
                        by_cases hc4 : (listReadU64LE phFull 16 % Obj.pageSize !=
                            listReadU64LE phFull 8 % Obj.pageSize) = true
                        · rw [hc4] at hsum; simp only [↓reduceIte] at hsum; cases hsum
                        · have hc4f := Bool.eq_false_iff.mpr hc4
                          rw [hc4f] at hsum ⊢
                          simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
                          by_cases hc5 : ((listReadU32LE phFull 4 &&& 2 != 0) &&
                              (listReadU32LE phFull 4 &&& 1 != 0)) = true
                          · rw [hc5] at hsum; simp only [↓reduceIte] at hsum; cases hsum
                          · have hc5f := Bool.eq_false_iff.mpr hc5
                            rw [hc5f] at hsum ⊢
                            simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
                            by_cases hc6 : (!((listReadU32LE phFull 4 &&& 4 != 0) ||
                                (listReadU32LE phFull 4 &&& 2 != 0) ||
                                (listReadU32LE phFull 4 &&& 1 != 0))) = true
                            · rw [hc6] at hsum; simp only [↓reduceIte] at hsum; cases hsum
                            · have hc6f := Bool.eq_false_iff.mpr hc6
                              rw [hc6f] at hsum ⊢
                              simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
                              by_cases hc7 : (decide (listReadU64LE phFull 32 < listReadU64LE phFull 40) &&
                                  !(listReadU32LE phFull 4 &&& 2 != 0)) = true
                              · rw [hc7] at hsum; simp only [↓reduceIte] at hsum; cases hsum
                              · have hc7f := Bool.eq_false_iff.mpr hc7
                                rw [hc7f] at hsum ⊢
                                simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
                                by_cases hc8 :
                                    AsmCore.Process.pageAlignUp (listReadU64LE phFull 16 +
                                      listReadU64LE phFull 40) > cfg.vaLimit.toNat
                                · simp only [hc8, ↓reduceIte] at hsum; cases hsum
                                · simp only [hc8, ↓reduceIte, Option.some.injEq,
                                    Prod.mk.injEq] at hsum ⊢
                                  obtain ⟨h1, h2, h3⟩ := hsum
                                  subst h2 h3
                                  refine ⟨_, rfl, ?_⟩
                                  rw [← h1, insertRegionSorted_map_summary]
                                  congr 1
                                  unfold regionToSummary
                                  dsimp only
                                  congr 1
                                  have hpage : Obj.pageSize = 4096 := rfl
                                  have hcong : listReadU64LE phFull 16 % 4096 =
                                      listReadU64LE phFull 8 % 4096 := by
                                    rw [hpage] at hc4f
                                    exact bne_eq_false_iff_eq.mp hc4f
                                  exact ptLoadRegBytes_length bytes fileSize
                                    (listReadU64LE phFull 8) (listReadU64LE phFull 16)
                                    (listReadU64LE phFull 32) (listReadU64LE phFull 40)
                                    hlen_bytes hc1 hc2 hcong
              · have ht1f := Bool.eq_false_iff.mpr ht1
                rw [ht1f] at hsum; simp only [Bool.false_eq_true, ↓reduceIte] at hsum; cases hsum

private theorem skipBytesAndCont_eq {α : Type} :
    ∀ (d : Nat) (xs : List (BitVec 8)) (k : List (BitVec 8) → α),
      skipBytesAndCont d xs k = k (xs.drop d)
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp [skipBytesAndCont]
  | d + 1, _ :: xs, k => by
    simpa only [skipBytesAndCont, List.drop_succ_cons] using skipBytesAndCont_eq d xs k

private theorem parseProgramHeadersSummaryFor_sound {cfg : ElfArchConfig}
    {bytes : List (BitVec 8)} {fileSize : Nat}
    (hlen_bytes : bytes.length = fileSize) {ePhoff ePhBytes : Nat} :
    ∀ (n : Nat) (phFull : List (BitVec 8)) (accRegs : List Snapshot.Region)
      (accPhdr outPhdr : BitVec 64) (accMax outMax : Nat) (outSummaries : List RegionSummary),
      parseProgramHeadersSummaryFor cfg fileSize ePhoff ePhBytes n (phFull.take (n * 56))
        (accRegs.map regionToSummary) accPhdr accMax = some (outSummaries, outPhdr, outMax) →
      ∃ outRegs,
        parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes n phFull accRegs accPhdr accMax =
          .ok (outRegs, outPhdr, outMax) ∧
        outRegs.map regionToSummary = outSummaries
  | 0, _, accRegs, accPhdr, outPhdr, accMax, outMax, outSummaries, hsum => by
    simp only [parseProgramHeadersSummaryFor, Option.some.injEq, Prod.mk.injEq] at hsum
    obtain ⟨h1, h2, h3⟩ := hsum
    subst h2 h3
    exact ⟨accRegs, rfl, h1⟩
  | n + 1, phFull, accRegs, accPhdr, outPhdr, accMax, outMax, outSummaries, hsum => by
    unfold parseProgramHeadersSummaryFor at hsum
    cases hstep : parseProgramHeaderSummaryFor cfg fileSize (phFull.take ((n + 1) * 56)) ePhoff ePhBytes
        (accRegs.map regionToSummary) accPhdr accMax with
    | none => rw [hstep] at hsum; cases hsum
    | some val =>
      rcases val with ⟨midSummaries, midPhdr, midMax⟩
      rw [hstep] at hsum
      dsimp only at hsum
      rw [skipBytesAndCont_eq] at hsum
      obtain ⟨midRegs, hstep_ok, hmid_map⟩ :=
        parseProgramHeaderSummaryFor_sound hlen_bytes (by omega : 56 ≤ (n + 1) * 56) rfl hstep
      have hdrop : (phFull.take ((n + 1) * 56)).drop 56 = (phFull.drop 56).take (n * 56) := by
        rw [List.drop_take]
        exact congrArg (List.take · (phFull.drop 56)) (by omega)
      rw [hdrop, ← hmid_map] at hsum
      obtain ⟨outRegs, hrest_ok, hout_map⟩ :=
        parseProgramHeadersSummaryFor_sound hlen_bytes n (phFull.drop 56) midRegs
          midPhdr outPhdr midMax outMax outSummaries hsum
      refine ⟨outRegs, ?_, hout_map⟩
      unfold parseProgramHeadersFor
      simp only [Bind.bind, Except.bind, hstep_ok, hrest_ok]

private theorem hasNulByte_readStrtabCString :
    ∀ (rem : Nat) (xs : List (BitVec 8)) (acc : List Char),
      hasNulByte rem xs = true →
      ∃ s, readStrtabCString rem xs acc = some s
  | 0, _, _, h => by simp [hasNulByte] at h
  | _ + 1, [], _, h => by simp [hasNulByte] at h
  | rem + 1, b :: bs, acc, h => by
    unfold hasNulByte at h
    unfold readStrtabCString
    by_cases hb : (b == 0#8) = true
    · simp only [hb, ↓reduceIte]
      exact ⟨String.ofList acc.reverse, rfl⟩
    · have hbf : (b == 0#8) = false := Bool.eq_false_iff.mpr hb
      rw [hbf, Bool.false_or] at h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact hasNulByte_readStrtabCString rem bs (Char.ofNat b.toNat :: acc) h

private theorem fastHasNul_eq :
    ∀ (rem : Nat) (xs : List (BitVec 8)), fastHasNul rem xs = hasNulByte rem xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | rem + 1, b :: bs => by
    change ((b == 0#8) || fastHasNul rem bs) = hasNulByte (rem + 1) (b :: bs)
    rw [fastHasNul_eq rem bs]
    rfl

private theorem drop4Bytes_eq : ∀ (xs : List (BitVec 8)), drop4Bytes xs = xs.drop 4
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => rfl

private theorem drop24Bytes_eq (xs : List (BitVec 8)) : drop24Bytes xs = xs.drop 24 := by
  simp only [drop24Bytes, drop4Bytes_eq, List.drop_drop]

private theorem hasNulByte_mono :
    ∀ (w rem : Nat) (xs : List (BitVec 8)),
      w ≤ rem →
      hasNulByte w xs = true →
      hasNulByte rem xs = true
  | 0, _, _, _, h => by simp [hasNulByte] at h
  | _ + 1, 0, _, hle, _ => by omega
  | _ + 1, _ + 1, [], _, h => by simp [hasNulByte] at h
  | w + 1, rem + 1, b :: bs, hle, h => by
    simp only [hasNulByte] at h ⊢
    by_cases hb : (b == 0#8) = true
    · rw [hb, Bool.true_or]
    · have hbf : (b == 0#8) = false := Bool.eq_false_iff.mpr hb
      rw [hbf, Bool.false_or] at h ⊢
      exact hasNulByte_mono w rem bs (by omega) h

private theorem findSymtabShdr_take :
    ∀ (n : Nat) (shFull : List (BitVec 8)),
      findSymtabShdr n (shFull.take (n * 64)) = findSymtabShdr n shFull
  | 0, _ => rfl
  | n + 1, shFull => by
    unfold findSymtabShdr
    have hm : 64 ≤ (n + 1) * 64 := by omega
    rw [AtomSep.Pure.listReadU32LE_take shFull (by omega : 4 + 4 ≤ (n + 1) * 64),
        AtomSep.Pure.listReadU64LE_take shFull (by omega : 8 + 8 ≤ (n + 1) * 64),
        AtomSep.Pure.listReadU64LE_take shFull (by omega : 24 + 8 ≤ (n + 1) * 64),
        AtomSep.Pure.listReadU64LE_take shFull (by omega : 32 + 8 ≤ (n + 1) * 64),
        AtomSep.Pure.listReadU32LE_take shFull (by omega : 40 + 4 ≤ (n + 1) * 64),
        AtomSep.Pure.listReadU32LE_take shFull (by omega : 44 + 4 ≤ (n + 1) * 64),
        AtomSep.Pure.listReadU64LE_take shFull (by omega : 56 + 8 ≤ (n + 1) * 64)]
    split
    · rfl
    · have hdrop : (shFull.take ((n + 1) * 64)).drop 64 = (shFull.drop 64).take (n * 64) := by
        rw [List.drop_take]
        exact congrArg (List.take · (shFull.drop 64)) (by omega)
      rw [hdrop, findSymtabShdr_take n (shFull.drop 64)]

private theorem checkSymtabEntries_sound {strPages : List B4K} {tail bytes : List (BitVec 8)}
    (htail : tail.length ≤ 4096)
    {strOffset strPage strRem strSize symWin : Nat}
    (hstr_eq : flattenPages strPages tail = bytes.drop (strPage * 4096))
    (hstr_off : strOffset = strPage * 4096 + strRem) :
    ∀ (n : Nat) (symFull : List (BitVec 8)) (acc : List (String × BitVec 64)),
      checkSymtabEntries strPages tail strRem strSize symWin n symFull = true →
      ∃ syms, parseSymtabEntries (bytes.drop strOffset) strSize n symFull acc = .ok syms
  | 0, _, acc, _ => ⟨acc.reverse, rfl⟩
  | n + 1, symFull, acc, h => by
    change
      ((if (listGetByte symFull 4 &&& 0xf) == 2 && listReadU16LE symFull 6 != 0 then
          let stName := listReadU32LE symFull 0
          if stName == 0 then true
          else
            decide (stName < strSize) &&
            (let w := Nat.min symWin (strSize - stName)
             fastHasNul w (pageDrop strPages tail (strRem + stName)))
        else true) &&
       checkSymtabEntries strPages tail strRem strSize symWin n (drop24Bytes symFull)) = true at h
    rw [drop24Bytes_eq] at h
    unfold parseSymtabEntries
    dsimp only at h ⊢
    cases hc1 : (listGetByte symFull 4 &&& 0xf == 2 && listReadU16LE symFull 6 != 0)
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at h ⊢
      exact checkSymtabEntries_sound htail hstr_eq hstr_off n (symFull.drop 24) acc h
    · simp only [hc1, ↓reduceIte] at h ⊢
      cases hc2 : (listReadU32LE symFull 0 == 0)
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        obtain ⟨⟨hst_lt, hnul⟩, hrest⟩ := h
        have hnot_ge : ¬ (listReadU32LE symFull 0 ≥ strSize) := by omega
        simp only [hnot_ge, ↓reduceIte]
        let stName := listReadU32LE symFull 0
        let w := Nat.min symWin (strSize - stName)
        have hdrop_eq : pageDrop strPages tail (strRem + stName) =
            (bytes.drop strOffset).drop stName := by
          rw [pageDrop_eq htail, hstr_eq, List.drop_drop, List.drop_drop]
          exact congrArg (List.drop · bytes) (by omega)
        rw [fastHasNul_eq, hdrop_eq] at hnul
        have hrem : hasNulByte (strSize - stName) ((bytes.drop strOffset).drop stName) = true :=
          hasNulByte_mono w (strSize - stName) _ (Nat.min_le_right _ _) hnul
        obtain ⟨name, hname⟩ := hasNulByte_readStrtabCString (strSize - stName)
          ((bytes.drop strOffset).drop stName) [] hrem
        rw [hname]
        exact checkSymtabEntries_sound htail hstr_eq hstr_off n (symFull.drop 24)
          ((name, BitVec.ofNat 64 (listReadU64LE symFull 8)) :: acc) hrest
      · simp only [hc2, ↓reduceIte, Bool.true_and] at h ⊢
        exact checkSymtabEntries_sound htail hstr_eq hstr_off n (symFull.drop 24) acc h

private theorem readStrtabCString_isSome_of_last_zero_sc :
    ∀ (rem : Nat) (bs : List (BitVec 8)) (acc : List Char),
      0 < rem →
      (bs.drop (rem - 1)).head? = some 0#8 →
      ∃ s, readStrtabCString rem bs acc = some s
  | 0, _, _, hpos, _ => by omega
  | 1, [], _, _, hlast => by simp at hlast
  | 1, b :: _, acc, _, hlast => by
    simp only [Nat.sub_self, List.drop_zero, List.head?_cons, Option.some.injEq] at hlast
    subst hlast
    exact ⟨String.ofList acc.reverse, by simp [readStrtabCString]⟩
  | rem + 2, [], _, _, hlast => by simp at hlast
  | rem + 2, b :: bs, acc, _, hlast => by
    unfold readStrtabCString
    by_cases hb : (b == 0#8) = true
    · simp only [hb, ↓reduceIte]
      exact ⟨String.ofList acc.reverse, rfl⟩
    · simp only [hb]
      have hlast' : (bs.drop ((rem + 1) - 1)).head? = some 0#8 := by
        simpa [Nat.add_sub_cancel] using hlast
      exact readStrtabCString_isSome_of_last_zero_sc (rem + 1) bs (Char.ofNat b.toNat :: acc)
        (by omega) hlast'

private theorem checkSymtabBounds_sound {strtab : List (BitVec 8)} {strSize : Nat}
    (hstr : (strSize == 0 || (strtab.drop (strSize - 1)).head? == some 0#8) = true) :
    ∀ (n : Nat) (symFull : List (BitVec 8)) (acc : List (String × BitVec 64)),
      checkSymtabBounds strSize n symFull = true →
      ∃ syms, parseSymtabEntries strtab strSize n symFull acc = .ok syms
  | 0, _, acc, _ => ⟨acc.reverse, rfl⟩
  | n + 1, symFull, acc, h => by
    change
      ((if (listGetByte symFull 4 &&& 0xf) == 2 && listReadU16LE symFull 6 != 0 then
          let stName := listReadU32LE symFull 0
          stName == 0 || decide (stName < strSize)
        else true) &&
       checkSymtabBounds strSize n (drop24Bytes symFull)) = true at h
    rw [drop24Bytes_eq] at h
    unfold parseSymtabEntries
    dsimp only at h ⊢
    cases hc1 : (listGetByte symFull 4 &&& 0xf == 2 && listReadU16LE symFull 6 != 0)
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at h ⊢
      exact checkSymtabBounds_sound hstr n (symFull.drop 24) acc h
    · simp only [hc1, ↓reduceIte] at h ⊢
      cases hc2 : (listReadU32LE symFull 0 == 0)
      · simp only [hc2, Bool.false_eq_true, Bool.false_or, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at h ⊢
        obtain ⟨hst_lt, hrest⟩ := h
        have hnot_ge : ¬ (listReadU32LE symFull 0 ≥ strSize) := by omega
        simp only [hnot_ge, ↓reduceIte]
        have hsz_nz : (strSize == 0) = false := by rw [beq_eq_false_iff_ne]; omega
        have hlast0 : (strtab.drop (strSize - 1)).head? = some 0#8 := by
          simp only [hsz_nz, Bool.false_or, beq_iff_eq] at hstr
          exact hstr
        have hdrop_eq : ((strtab.drop (listReadU32LE symFull 0)).drop
            ((strSize - listReadU32LE symFull 0) - 1)).head? = some 0#8 := by
          rw [List.drop_drop,
            show listReadU32LE symFull 0 + (strSize - listReadU32LE symFull 0 - 1) = strSize - 1 by omega]
          exact hlast0
        obtain ⟨name, hname⟩ := readStrtabCString_isSome_of_last_zero_sc
          (strSize - listReadU32LE symFull 0) (strtab.drop (listReadU32LE symFull 0)) []
          (by omega) hdrop_eq
        rw [hname]
        exact checkSymtabBounds_sound hstr n (symFull.drop 24)
          ((name, BitVec.ofNat 64 (listReadU64LE symFull 8)) :: acc) hrest
      · simp only [hc2, Bool.true_or, ↓reduceIte, Bool.true_and] at h ⊢
        exact checkSymtabBounds_sound hstr n (symFull.drop 24) acc h

private theorem checkSymtabBounds_add (strSize : Nat) :
    ∀ (a b : Nat) (symFull : List (BitVec 8)),
      checkSymtabBounds strSize (a + b) symFull = true →
      checkSymtabBounds strSize a symFull = true ∧
      checkSymtabBounds strSize b (symFull.drop (a * 24)) = true
  | 0, _, _, h => ⟨rfl, by simpa using h⟩
  | a + 1, b, symFull, h => by
    have h1 :
        ((if (listGetByte symFull 4 &&& 0xf) == 2 && listReadU16LE symFull 6 != 0 then
            let stName := listReadU32LE symFull 0
            stName == 0 || decide (stName < strSize)
          else true) &&
         checkSymtabBounds strSize (a + b) (drop24Bytes symFull)) = true := by
      have heq : a + 1 + b = (a + b) + 1 := by omega
      rw [heq] at h
      exact h
    rw [drop24Bytes_eq, Bool.and_eq_true] at h1
    have ⟨ha, hb⟩ := checkSymtabBounds_add strSize a b (symFull.drop 24) h1.2
    have hdrop : (symFull.drop 24).drop (a * 24) = symFull.drop ((a + 1) * 24) := by
      rw [List.drop_drop]; congr 1; omega
    refine ⟨?_, hdrop ▸ hb⟩
    change ((if _ then _ else _) && checkSymtabBounds strSize a (drop24Bytes symFull)) = true
    rw [drop24Bytes_eq, Bool.and_eq_true]
    exact ⟨h1.1, ha⟩

private theorem checkSymtabEntries_add (strPages : List B4K) (tail : List (BitVec 8))
    (strRem strSize symWin : Nat) :
    ∀ (a b : Nat) (symFull : List (BitVec 8)),
      checkSymtabEntries strPages tail strRem strSize symWin (a + b) symFull = true →
      checkSymtabEntries strPages tail strRem strSize symWin a symFull = true ∧
      checkSymtabEntries strPages tail strRem strSize symWin b (symFull.drop (a * 24)) = true
  | 0, _, _, h => ⟨rfl, by simpa using h⟩
  | a + 1, b, symFull, h => by
    have h1 :
        ((if (listGetByte symFull 4 &&& 0xf) == 2 && listReadU16LE symFull 6 != 0 then
            let stName := listReadU32LE symFull 0
            if stName == 0 then true
            else
              decide (stName < strSize) &&
              (let w := Nat.min symWin (strSize - stName)
               fastHasNul w (pageDrop strPages tail (strRem + stName)))
          else true) &&
         checkSymtabEntries strPages tail strRem strSize symWin (a + b) (drop24Bytes symFull)) = true := by
      have heq : a + 1 + b = (a + b) + 1 := by omega
      rw [heq] at h
      exact h
    rw [drop24Bytes_eq, Bool.and_eq_true] at h1
    have ⟨ha, hb⟩ :=
      checkSymtabEntries_add strPages tail strRem strSize symWin a b (symFull.drop 24) h1.2
    have hdrop : (symFull.drop 24).drop (a * 24) = symFull.drop ((a + 1) * 24) := by
      rw [List.drop_drop]; congr 1; omega
    refine ⟨?_, hdrop ▸ hb⟩
    change ((if _ then _ else _) &&
      checkSymtabEntries strPages tail strRem strSize symWin a (drop24Bytes symFull)) = true
    rw [drop24Bytes_eq, Bool.and_eq_true]
    exact ⟨h1.1, ha⟩

private theorem checkSymtabSummary_sound {pages : List B4K} {tail bytes : List (BitVec 8)}
    {fileSize eShoff eShentsize eShnum symWin : Nat}
    (helf : bytes = flattenPages pages tail)
    (hfsz : fileSize = pages.length * 4096 + tail.length)
    (htail_lt : tail.length < 4096)
    (h : checkSymtabSummary pages tail fileSize eShoff eShentsize eShnum symWin = true) :
    ∃ syms, parseSymtab bytes fileSize eShoff eShentsize eShnum = .ok syms := by
  have htail : tail.length ≤ 4096 := Nat.le_of_lt htail_lt
  unfold checkSymtabSummary at h
  unfold parseSymtab
  dsimp only at h ⊢
  by_cases hshoff0 : (eShoff == 0) = true
  · exact ⟨[], by simp [hshoff0, Pure.pure, Except.pure]⟩
  simp only [hshoff0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hsh0 : (eShnum == 0)
  · simp only [hsh0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, and_assoc] at h ⊢
    rcases h with ⟨hshent, hsh_fit, hbody⟩
    have hnot_shent : ¬ (eShentsize != 64) := by simp [hshent]
    have hnot_fit : ¬ (eShoff + eShnum * 64 > fileSize) := by omega
    simp only [hnot_shent, hnot_fit, ↓reduceIte]
    have hsh_eq : pageExtract pages tail eShoff (eShnum * 64) =
        (bytes.drop eShoff).take (eShnum * 64) := by
      rw [← pageExtract_eq_drop_take htail eShoff (eShnum * 64), ← helf]
    rw [hsh_eq, findSymtabShdr_take eShnum (bytes.drop eShoff)] at hbody
    cases hfind : findSymtabShdr eShnum (bytes.drop eShoff) with
    | none => exact ⟨[], rfl⟩
    | some tup =>
      rcases tup with ⟨shFlags, shOffset, shSize, shLink, shInfo, shEntsize⟩
      rw [hfind] at hbody
      dsimp only at hbody ⊢
      rw [fastDrop_eq_drop] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hbody
      rcases hbody with ⟨hcomp0, hent24, hsym_fit, hmod24, hinfo_le, hlink_lt, hstr_ty,
        hscomp0, hstr_fit, hentries⟩
      have hstr_drop :
          ((bytes.drop eShoff).take (eShnum * 64)).drop (shLink * 64) =
            ((bytes.drop eShoff).drop (shLink * 64)).take ((eShnum - shLink) * 64) := by
        rw [List.drop_take]
        exact congrArg (List.take · ((bytes.drop eShoff).drop (shLink * 64)))
          (by rw [Nat.sub_mul])
      have hrem64 : 64 ≤ (eShnum - shLink) * 64 := by
        have : 1 ≤ eShnum - shLink := by omega
        exact Nat.le_mul_of_pos_left 64 (by omega)
      let strShFull := (bytes.drop eShoff).drop (shLink * 64)
      have hstr4 : listReadU32LE (((bytes.drop eShoff).take (eShnum * 64)).drop (shLink * 64)) 4 =
          listReadU32LE strShFull 4 := by
        rw [hstr_drop, AtomSep.Pure.listReadU32LE_take strShFull (by omega)]
      have hstr8 : listReadU64LE (((bytes.drop eShoff).take (eShnum * 64)).drop (shLink * 64)) 8 =
          listReadU64LE strShFull 8 := by
        rw [hstr_drop, AtomSep.Pure.listReadU64LE_take strShFull (by omega)]
      have hstr24 : listReadU64LE (((bytes.drop eShoff).take (eShnum * 64)).drop (shLink * 64)) 24 =
          listReadU64LE strShFull 24 := by
        rw [hstr_drop, AtomSep.Pure.listReadU64LE_take strShFull (by omega)]
      have hstr32 : listReadU64LE (((bytes.drop eShoff).take (eShnum * 64)).drop (shLink * 64)) 32 =
          listReadU64LE strShFull 32 := by
        rw [hstr_drop, AtomSep.Pure.listReadU64LE_take strShFull (by omega)]
      rw [hstr4] at hstr_ty
      rw [hstr8] at hscomp0
      rw [hstr24, hstr32] at hstr_fit hentries
      dsimp only [strShFull] at hstr_ty hscomp0 hstr_fit hentries
      have hn0 : ((shFlags &&& 0x800) != 0) = false := bne_eq_false_iff_eq.mpr hcomp0
      have hn1 : (shEntsize != 24) = false := by simp [hent24]
      have hn2 : ¬ (shOffset + shSize > fileSize) := by omega
      have hn3 : (shSize % 24 != 0) = false := by simp [hmod24]
      have hn4 : ¬ (shInfo > shSize / 24) := by omega
      have hn5 : ¬ (shLink ≥ eShnum) := by omega
      have hn6 : (listReadU32LE ((bytes.drop eShoff).drop (shLink * 64)) 4 != 3) = false :=
        bne_eq_false_iff_eq.mpr hstr_ty
      have hn6b : ((listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 8 &&& 0x800) != 0) = false :=
        bne_eq_false_iff_eq.mpr hscomp0
      have hn7 : ¬ (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 24 +
          listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 32 > fileSize) := by omega
      simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn6b, hn7, Bool.false_eq_true, ↓reduceIte]
      have hsym_eq : pageDrop pages tail shOffset = bytes.drop shOffset := by
        rw [pageDrop_eq htail, ← helf]
      rw [hsym_eq, fastDrop_eq_drop] at hentries
      have hstr_q_le :
          listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 24 / 4096 ≤ pages.length := by
        omega
      have hstr_pages :
          flattenPages
            (pages.drop (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 24 / 4096)) tail =
          bytes.drop
            ((listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 24 / 4096) * 4096) :=
        (flattenPages_drop_mul _ pages tail hstr_q_le).symm.trans (congrArg (List.drop _) helf.symm)
      have htot : shInfo + (shSize / 24 - shInfo) = shSize / 24 := by omega
      split at hentries
      · rename_i hnul
        have hstr :
            (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 32 == 0 ||
             ((bytes.drop (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 24)).drop
               (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 32 - 1)).head? == some 0#8) = true := by
          have hpd :
              pageDrop (pages.drop (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 24 / 4096)) tail
                (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 24 % 4096 +
                  (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 32 - 1)) =
              (bytes.drop (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 24)).drop
                (listReadU64LE ((bytes.drop eShoff).drop (shLink * 64)) 32 - 1) := by
            rw [pageDrop_eq htail, hstr_pages, List.drop_drop, List.drop_drop, List.drop_drop]
            exact congrArg (List.drop · bytes) (by omega)
          rw [hpd] at hnul
          exact hnul
        rw [← htot] at hentries
        have ⟨hloc, hglob⟩ := checkSymtabBounds_add _ shInfo (shSize / 24 - shInfo)
          (bytes.drop shOffset) hentries
        have hdrop_sh : (bytes.drop shOffset).drop (shInfo * 24) =
            bytes.drop (shOffset + shInfo * 24) := List.drop_drop
        have hdrop_link : (bytes.drop eShoff).drop (shLink * 64) =
            bytes.drop (eShoff + shLink * 64) := List.drop_drop
        rw [hdrop_sh] at hglob
        rw [hdrop_link] at hstr hloc hglob
        obtain ⟨gsyms, hg⟩ := checkSymtabBounds_sound hstr (shSize / 24 - shInfo)
          (bytes.drop (shOffset + shInfo * 24)) [] hglob
        obtain ⟨lsyms, hl⟩ := checkSymtabBounds_sound hstr shInfo (bytes.drop shOffset) [] hloc
        exact ⟨gsyms ++ filterUnambiguousSymbols lsyms, by rw [hdrop_link, hg, hl]; rfl⟩
      · rw [← htot] at hentries
        have ⟨hloc, hglob⟩ := checkSymtabEntries_add _ tail _ _ symWin shInfo (shSize / 24 - shInfo)
          (bytes.drop shOffset) hentries
        have hdrop_sh : (bytes.drop shOffset).drop (shInfo * 24) =
            bytes.drop (shOffset + shInfo * 24) := List.drop_drop
        have hdrop_link : (bytes.drop eShoff).drop (shLink * 64) =
            bytes.drop (eShoff + shLink * 64) := List.drop_drop
        rw [hdrop_sh] at hglob
        rw [hdrop_link] at hstr_pages hloc hglob
        obtain ⟨gsyms, hg⟩ := checkSymtabEntries_sound
          (strOffset := listReadU64LE (bytes.drop (eShoff + shLink * 64)) 24)
          htail hstr_pages (by omega)
          (shSize / 24 - shInfo) (bytes.drop (shOffset + shInfo * 24)) [] hglob
        obtain ⟨lsyms, hl⟩ := checkSymtabEntries_sound
          (strOffset := listReadU64LE (bytes.drop (eShoff + shLink * 64)) 24)
          htail hstr_pages (by omega)
          shInfo (bytes.drop shOffset) [] hloc
        exact ⟨gsyms ++ filterUnambiguousSymbols lsyms, by rw [hdrop_link, hg, hl]; rfl⟩
  · simp [hsh0] at h

/-- Soundness of the segment-body-free `checkElfHeaderSummaryFor cfg` validator against
    `ElfImage.parseFor cfg`. -/
theorem checkElfHeaderSummaryFor_sound {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {pages : List B4K} {tail : List (BitVec 8)}
    {numFull lastLen symWin : Nat}
    {entry phdrVaddr : BitVec 64} {phnum maxBrk : Nat}
    (helf : elfBytes = flattenPages pages tail)
    (hok : checkElfHeaderSummaryFor cfg pages tail numFull lastLen symWin
      entry phdrVaddr phnum maxBrk = true) :
    ∃ img,
      ElfImage.parseFor cfg elfBytes = .ok img ∧
      img.WellFormedFor cfg = true ∧
      img.entry = entry ∧
      img.phdrVaddr = phdrVaddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ maxBrk := by
  unfold checkElfHeaderSummaryFor at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, fastHasExactLen_iff, and_assoc] at hok
  rcases hok with ⟨hpages_len, htail_len, hlast_lt, hge64, hhdr_rest⟩
  have htail_le : tail.length ≤ 4096 := by omega
  have hfileSize : elfBytes.length = numFull * 4096 + lastLen := by
    rw [helf, flattenPages_length, hpages_len, htail_len]
  have hhdr64 : pageExtract pages tail 0 64 = elfBytes.take 64 := by
    rw [← pageExtract_eq_drop_take htail_le 0 64, ← helf, List.drop_zero]
  rw [hhdr64] at hhdr_rest
  rw [AtomSep.Pure.listGetByte_take elfBytes (by omega : 0 + 1 ≤ 64),
      AtomSep.Pure.listGetByte_take elfBytes (by omega : 1 + 1 ≤ 64),
      AtomSep.Pure.listGetByte_take elfBytes (by omega : 2 + 1 ≤ 64),
      AtomSep.Pure.listGetByte_take elfBytes (by omega : 3 + 1 ≤ 64),
      AtomSep.Pure.listGetByte_take elfBytes (by omega : 4 + 1 ≤ 64),
      AtomSep.Pure.listGetByte_take elfBytes (by omega : 5 + 1 ≤ 64),
      AtomSep.Pure.listGetByte_take elfBytes (by omega : 6 + 1 ≤ 64),
      AtomSep.Pure.listReadU16LE_take elfBytes (by omega : 16 + 2 ≤ 64),
      AtomSep.Pure.listReadU16LE_take elfBytes (by omega : 18 + 2 ≤ 64),
      AtomSep.Pure.listReadU32LE_take elfBytes (by omega : 20 + 4 ≤ 64),
      AtomSep.Pure.listReadU64LE_take elfBytes (by omega : 24 + 8 ≤ 64),
      AtomSep.Pure.listReadU64LE_take elfBytes (by omega : 32 + 8 ≤ 64),
      AtomSep.Pure.listReadU64LE_take elfBytes (by omega : 40 + 8 ≤ 64),
      AtomSep.Pure.listReadU16LE_take elfBytes (by omega : 54 + 2 ≤ 64),
      AtomSep.Pure.listReadU16LE_take elfBytes (by omega : 56 + 2 ≤ 64),
      AtomSep.Pure.listReadU16LE_take elfBytes (by omega : 58 + 2 ≤ 64),
      AtomSep.Pure.listReadU16LE_take elfBytes (by omega : 60 + 2 ≤ 64)] at hhdr_rest
  rcases hhdr_rest with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hty, hmach, hver, hphent, hphnz,
    hphnx, hphoffnz, hphfit, hrest⟩
  simp only [beq_iff_eq, bne_iff_ne] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hty hmach hver hphent hphnz hphnx hphoffnz
  let fileSize := numFull * 4096 + lastLen
  let ePhoff := listReadU64LE elfBytes 32
  let ePhnum := listReadU16LE elfBytes 56
  let ePhBytes := ePhnum * 56
  have hph_slice : pageExtract pages tail ePhoff ePhBytes = (elfBytes.drop ePhoff).take ePhBytes := by
    rw [← pageExtract_eq_drop_take htail_le ePhoff ePhBytes, ← helf]
  rw [hph_slice] at hrest
  cases hph_sum : parseProgramHeadersSummaryFor cfg fileSize ePhoff ePhBytes ePhnum
      ((elfBytes.drop ePhoff).take ePhBytes) [] 0#64 0 with
  | none => rw [hph_sum] at hrest; simp at hrest
  | some val =>
    rcases val with ⟨regSummaries, outPhdr, maxEnd⟩
    rw [hph_sum] at hrest
    dsimp only at hrest
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hrest
    rcases hrest with ⟨hsym_ok, hnonempty, hdisj, hexec, hbrk_align, hall_le,
      hentry_eq, hphdr_eq, hphnum_eq, hbrk_le⟩
    simp only [beq_iff_eq] at hentry_eq hphdr_eq hphnum_eq
    obtain ⟨regions, hph_ok, hreg_map⟩ :=
      parseProgramHeadersSummaryFor_sound (cfg := cfg) hfileSize ePhnum (elfBytes.drop ePhoff)
        [] 0#64 outPhdr 0 maxEnd regSummaries hph_sum
    have hfsz_eq : fileSize = pages.length * 4096 + tail.length := by
      dsimp only [fileSize]
      rw [hpages_len, htail_len]
    have htail_lt' : tail.length < 4096 := by rw [htail_len]; exact hlast_lt
    obtain ⟨syms, hsyms_ok⟩ := checkSymtabSummary_sound helf hfsz_eq htail_lt' hsym_ok
    let img : ElfImage :=
      { entry     := BitVec.ofNat 64 (listReadU64LE elfBytes 24)
        phdrVaddr := outPhdr
        phent     := 56
        phnum     := ePhnum
        segments  := regions
        brkStart  := BitVec.ofNat 64 maxEnd
        symbols   := syms }
    have hwf : img.WellFormedFor cfg = true := by
      unfold ElfImage.WellFormedFor
      dsimp only [img]
      have hisEmpty : regions.isEmpty = regSummaries.isEmpty := by
        rw [← hreg_map, List.isEmpty_map]
      have hdisj' : regionsDisjointAndAlignedFor cfg regions =
          regionSummariesDisjointAndAlignedFor cfg regSummaries := by
        rw [← hreg_map, regionsDisjointAndAlignedFor_map_summary]
      have hexec' : entryInExecRegionFor cfg (BitVec.ofNat 64 (listReadU64LE elfBytes 24)) regions =
          entryInExecSummaryFor cfg (BitVec.ofNat 64 (listReadU64LE elfBytes 24)) regSummaries := by
        rw [← hreg_map, entryInExecRegionFor_map_summary]
      have hall' :
          regions.all (fun r => decide (r.start.toNat + r.bytes.length ≤ (BitVec.ofNat 64 maxEnd).toNat)) =
          regSummaries.all (fun s => decide (s.start.toNat + s.len ≤ (BitVec.ofNat 64 maxEnd).toNat)) := by
        rw [← hreg_map, List.all_map]
        rfl
      simp only [Bool.and_eq_true, hisEmpty, hnonempty, beq_self_eq_true, hdisj', hdisj,
        hexec', hexec, hbrk_align, hall', hall_le, and_self]
    refine ⟨img, ?_, hwf, hentry_eq, hphdr_eq, rfl, hphnum_eq, hbrk_le⟩
    unfold ElfImage.parseFor
    rw [hfileSize]
    have hc1 : ¬ (numFull * 4096 + lastLen < 64) := by omega
    have hc2 : (listGetByte elfBytes 0 != 0x7f || listGetByte elfBytes 1 != 0x45 ||
        listGetByte elfBytes 2 != 0x4c || listGetByte elfBytes 3 != 0x46) = false := by
      simp [hb0, hb1, hb2, hb3]
    have hc3 : (listGetByte elfBytes 4 != 2) = false := by simp [hb4]
    have hc4 : (listGetByte elfBytes 5 != 1) = false := by simp [hb5]
    have hc5 : (listGetByte elfBytes 6 != 1) = false := by simp [hb6]
    have hc6 : (listReadU16LE elfBytes 16 != 2) = false := by simp [hty]
    have hc7 : (listReadU16LE elfBytes 18 != cfg.eMachine.toNat) = false := by simp [hmach]
    have hc7b : (listReadU32LE elfBytes 20 != 1) = false := by simp [hver]
    have hc8 : (listReadU16LE elfBytes 54 != 56) = false := by simp [hphent]
    have hc9 : (listReadU16LE elfBytes 56 == 0) = false := by simp [hphnz]
    have hc9b : (listReadU16LE elfBytes 56 == 0xffff) = false := by simp [hphnx]
    have hc9c : (listReadU64LE elfBytes 32 == 0) = false := by simp [hphoffnz]
    have hc10 : ¬ (listReadU64LE elfBytes 32 + listReadU16LE elfBytes 56 * 56 >
        numFull * 4096 + lastLen) := by omega
    have hph_ok' : parseProgramHeadersFor cfg elfBytes (numFull * 4096 + lastLen)
        (listReadU64LE elfBytes 32) (listReadU16LE elfBytes 56 * 56) (listReadU16LE elfBytes 56)
        (elfBytes.drop (listReadU64LE elfBytes 32)) [] 0#64 0 =
        .ok (regions, outPhdr, maxEnd) := hph_ok
    have hsyms_ok' : parseSymtab elfBytes (numFull * 4096 + lastLen)
        (listReadU64LE elfBytes 40) (listReadU16LE elfBytes 58) (listReadU16LE elfBytes 60) =
        .ok syms := hsyms_ok
    have hnwf : (!img.WellFormedFor cfg) = false := by simp [hwf]
    dsimp only [img, ePhnum] at hnwf
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc7b, hc8, hc9, hc9b, hc9c, hc10, Bool.false_eq_true,
      ↓reduceIte, Bind.bind, Except.bind, hph_ok', hsyms_ok', hnwf]
    rfl

/-! ## 3. Generic Binary-Tree `memPool` Carving & Spatial Extraction Combinators -/

/-- Half-open `Nat` virtual-address interval `[lo, hi)` for divide-and-conquer `memPool` carving. -/
@[expose] def staticRangeDom (lo hi : Nat) : BitVec 64 → Bool :=
  fun a => decide (lo ≤ a.toNat ∧ a.toNat < hi)

theorem staticRangeDom_zero_eq (bound : Nat) :
    (fun a : BitVec 64 => decide (a.toNat < bound)) = staticRangeDom 0 bound := by
  funext a
  simp [staticRangeDom]

theorem memPool_split_staticRange_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) (m : Memory) {lo cut hi : Nat}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true) :
    W.memPool m (staticRangeDom lo hi) =
      L.sepConj (W.memPool m (staticRangeDom lo cut)) (W.memPool m (staticRangeDom cut hi)) := by
  have h1 : lo ≤ cut := of_decide_eq_true hle1
  have h2 : cut ≤ hi := of_decide_eq_true hle2
  have hdom : staticRangeDom lo hi =
      fun a => staticRangeDom lo cut a || staticRangeDom cut hi a := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [staticRangeDom, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hdisj : ∀ a, !(staticRangeDom lo cut a && staticRangeDom cut hi a) = true := by
    intro a
    cases hlc : staticRangeDom lo cut a <;> cases hch : staticRangeDom cut hi a <;>
      simp_all [staticRangeDom] <;> omega
  rw [hdom]
  exact W.memPool_disjoint m hdisj

theorem memPool_sub_addrRange_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) (m : Memory) {lo hi : Nat} {vaddr : BitVec 64} {size : Nat}
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (W.memPool m (addrRangeDomCore vaddr size)) := by
  have hlo' : lo ≤ vaddr.toNat := of_decide_eq_true hlo
  have hhi' : vaddr.toNat + size ≤ hi := of_decide_eq_true hhi
  have hbound' : hi ≤ 2 ^ 64 := of_decide_eq_true hbound
  have hsub : ∀ a, addrRangeDomCore vaddr size a = true → staticRangeDom lo hi a = true := by
    intro a ha
    simp only [addrRangeDomCore, staticRangeDom, decide_eq_true_eq, BitVec.toNat_sub] at ha ⊢
    have := a.isLt
    have := vaddr.isLt
    omega
  exact L.entails_trans (IpmLogic.entails_of_eq (W.memPool_carve m hsub)) (L.sepConj_elim_left _ _)

theorem carve_leaf_rawRoSlice_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ObjLink.ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr size 4 2 = true) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd (L.ptsTo vaddr .discarded slice)) :=
  L.entails_trans (memPool_sub_addrRange_core W m hlo hhi hbound)
    (L.entails_trans (memPool_of_phdrMapsFileSlice_ro_core W hparse hmem hhdr hslice hphdr)
      (L.bupd_intro _))

theorem carve_leaf_rawRelroSlice_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ObjLink.ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr size 6 1 = true) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd (L.ptsTo vaddr .discarded slice)) :=
  L.entails_trans (memPool_sub_addrRange_core W m hlo hhi hbound)
    (L.entails_trans
      (IpmLogic.entails_of_eq (memPool_of_phdrMapsFileSlice_rw_core W hparse hmem hhdr hslice hphdr))
      (L.ptsTo_persist vaddr .full slice))

/-- Transport a carved leaf's separation-logic postcondition along a propositional equality. -/
theorem carve_leaf_eq_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo hi : Nat} {P Q : Prop_}
    (h : L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd P)) (heq : P = Q) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd Q) :=
  heq ▸ h

private theorem carve_split_bupd_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) (m : Memory) {lo cut hi : Nat} {A B Out : Prop_}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : L.Entails (W.memPool m (staticRangeDom lo cut)) (L.bupd A))
    (hr : L.Entails (W.memPool m (staticRangeDom cut hi)) (L.bupd B))
    (hmerge : L.sepConj A B = Out) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd Out) := by
  rw [memPool_split_staticRange_core W m hle1 hle2, ← hmerge]
  exact L.entails_trans (L.sepConj_mono hl hr) (L.bupd_sepConj A B)

theorem carve_merge_adj_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo cut hi : Nat} {A B : Prop_}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : L.Entails (W.memPool m (staticRangeDom lo cut)) (L.bupd A))
    (hr : L.Entails (W.memPool m (staticRangeDom cut hi)) (L.bupd B)) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd (L.sepConj A B)) :=
  carve_split_bupd_core W m hle1 hle2 hl hr rfl

theorem carve_merge_wp_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo cut hi : Nat} {W1 P2 : Prop_}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : L.Entails (W.memPool m (staticRangeDom lo cut)) (L.bupd W1))
    (hr : L.Entails (W.memPool m (staticRangeDom cut hi)) (L.bupd P2)) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd (L.sepConj P2 W1)) :=
  carve_split_bupd_core W m hle1 hle2 hl hr (L.sepConj_comm W1 P2)

theorem carve_merge_pb_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo cut hi : Nat} {P1 P2 W2 : Prop_}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : L.Entails (W.memPool m (staticRangeDom lo cut)) (L.bupd P1))
    (hr : L.Entails (W.memPool m (staticRangeDom cut hi)) (L.bupd (L.sepConj P2 W2))) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd (L.sepConj (L.sepConj P1 P2) W2)) :=
  carve_split_bupd_core W m hle1 hle2 hl hr (L.sepConj_assoc P1 P2 W2).symm

theorem carve_merge_bp_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo cut hi : Nat} {P1 W1 P2 : Prop_}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : L.Entails (W.memPool m (staticRangeDom lo cut)) (L.bupd (L.sepConj P1 W1)))
    (hr : L.Entails (W.memPool m (staticRangeDom cut hi)) (L.bupd P2)) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd (L.sepConj (L.sepConj P1 P2) W1)) :=
  carve_split_bupd_core W m hle1 hle2 hl hr (IpmLogic.sepConj_right_comm P1 W1 P2)

theorem carve_merge_wb_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo cut hi : Nat} {W1 P2 W2 : Prop_}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : L.Entails (W.memPool m (staticRangeDom lo cut)) (L.bupd W1))
    (hr : L.Entails (W.memPool m (staticRangeDom cut hi)) (L.bupd (L.sepConj P2 W2))) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd (L.sepConj P2 (L.sepConj W1 W2))) :=
  carve_split_bupd_core W m hle1 hle2 hl hr (IpmLogic.sepConj_left_comm W1 P2 W2)

theorem carve_merge_bw_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo cut hi : Nat} {P1 W1 W2 : Prop_}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : L.Entails (W.memPool m (staticRangeDom lo cut)) (L.bupd (L.sepConj P1 W1)))
    (hr : L.Entails (W.memPool m (staticRangeDom cut hi)) (L.bupd W2)) :
    L.Entails (W.memPool m (staticRangeDom lo hi)) (L.bupd (L.sepConj P1 (L.sepConj W1 W2))) :=
  carve_split_bupd_core W m hle1 hle2 hl hr (L.sepConj_assoc P1 W1 W2)

theorem carve_merge_bb_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo cut hi : Nat} {P1 W1 P2 W2 : Prop_}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : L.Entails (W.memPool m (staticRangeDom lo cut)) (L.bupd (L.sepConj P1 W1)))
    (hr : L.Entails (W.memPool m (staticRangeDom cut hi)) (L.bupd (L.sepConj P2 W2))) :
    L.Entails (W.memPool m (staticRangeDom lo hi))
      (L.bupd (L.sepConj (L.sepConj P1 P2) (L.sepConj W1 W2))) := by
  refine carve_split_bupd_core W m hle1 hle2 hl hr ?_
  rw [L.sepConj_assoc P1 W1 (L.sepConj P2 W2),
      IpmLogic.sepConj_left_comm W1 P2 W2,
      ← L.sepConj_assoc P1 P2 (L.sepConj W1 W2)]

theorem carve_root_both_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {bound : Nat} {P Q : Prop_}
    (h : L.Entails (W.memPool m (staticRangeDom 0 bound)) (L.bupd (L.sepConj P Q))) :
    L.Entails (W.memPool m (fun a => decide (a.toNat < bound))) (L.bupd (L.sepConj P Q)) := by
  rw [staticRangeDom_zero_eq bound]
  exact h

theorem carve_root_pers_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {bound : Nat} {P : Prop_}
    (h : L.Entails (W.memPool m (staticRangeDom 0 bound)) (L.bupd P)) :
    L.Entails (W.memPool m (fun a => decide (a.toNat < bound))) (L.bupd (L.sepConj P L.emp)) := by
  rw [staticRangeDom_zero_eq bound, IpmLogic.sepConj_emp]
  exact h

theorem carve_root_rw_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {bound : Nat} {Q : Prop_}
    (h : L.Entails (W.memPool m (staticRangeDom 0 bound)) (L.bupd Q)) :
    L.Entails (W.memPool m (fun a => decide (a.toNat < bound))) (L.bupd (L.sepConj L.emp Q)) := by
  rw [staticRangeDom_zero_eq bound, L.emp_sepConj]
  exact h

theorem carve_root_empty_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) (m : Memory) (bound : Nat) :
    L.Entails (W.memPool m (fun a => decide (a.toNat < bound))) (L.bupd (L.sepConj L.emp L.emp)) := by
  rw [L.emp_sepConj]
  exact L.entails_trans (IpmLogic.affine_elim _) (L.bupd_intro L.emp)

theorem bupd_frame_mid_core {Prop_ : Type} [L : IpmLogic Prop_]
    {A M M' R : Prop_} (h : L.Entails M (L.bupd M')) :
    L.Entails (L.sepConj A (L.sepConj M R)) (L.bupd (L.sepConj A (L.sepConj M' R))) :=
  L.entails_trans
    (IpmLogic.sepConj_mono_right A (L.entails_trans (IpmLogic.sepConj_mono_left R h) (L.bupd_frame_r M' R)))
    (IpmLogic.bupd_frame_l A (L.sepConj M' R))

/-- Boolean scan checking that none of the `n` 56-byte program headers in `phdrBytes` has
    `p_type == 7` (`PT_TLS`). -/
@[expose] def checkNoPtTls (phdrBytes : List (BitVec 8)) : Nat → Bool
  | 0 => true
  | k + 1 => (AsmCore.word32OfBytesLE phdrBytes (56 * k) != 7#32) && checkNoPtTls phdrBytes k

theorem phdr_no_pt_tls_of_bool {phdrBytes : List (BitVec 8)} {n : Nat}
    (hok : checkNoPtTls phdrBytes n = true) :
    ∀ i < n, AsmCore.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 := by
  induction n with
  | zero =>
    intro _ hi
    omega
  | succ k ih =>
    simp only [checkNoPtTls, Bool.and_eq_true, bne_iff_ne] at hok
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · exact hok.1
    · exact ih hok.2 i hlt

/-! ### Persistent & Linear Spatial Extraction Combinators -/

theorem persistent_entails_sepConj_core {Prop_ : Type} [L : IpmLogic Prop_]
    (Ctx : Prop_) (hP : L.Persistent Ctx) {A B : Prop_}
    (ha : L.Entails Ctx A) (hb : L.Entails Ctx B) :
    L.Entails Ctx (L.sepConj A B) := by
  have hdup : Ctx = L.sepConj Ctx Ctx := by
    have heq : L.pers Ctx = Ctx := L.pers_eq_self Ctx hP
    conv => lhs; rw [← heq]
    rw [L.pers_dup_box Ctx, heq]
  exact L.entails_trans (IpmLogic.entails_of_eq hdup) (L.sepConj_mono ha hb)

theorem proj_step_left_core {Prop_ : Type} [L : IpmLogic Prop_]
    {Ctx A B : Prop_} (h : L.Entails Ctx (L.sepConj A B)) : L.Entails Ctx A :=
  L.entails_trans h (L.sepConj_elim_left A B)

theorem proj_step_right_core {Prop_ : Type} [L : IpmLogic Prop_]
    {Ctx A B : Prop_} (h : L.Entails Ctx (L.sepConj A B)) : L.Entails Ctx B :=
  L.entails_trans h (IpmLogic.sepConj_elim_right A B)

theorem allSlicesMatch_left {bytes : List (BitVec 8)} {l r : SliceTree}
    (h : AllSlicesMatch bytes (.node l r)) : AllSlicesMatch bytes l := h.1

theorem allSlicesMatch_right {bytes : List (BitVec 8)} {l r : SliceTree}
    (h : AllSlicesMatch bytes (.node l r)) : AllSlicesMatch bytes r := h.2

theorem allSlicesMatch_leaf_len {bytes : List (BitVec 8)} {off len : Nat} {slice : List (BitVec 8)}
    (h : AllSlicesMatch bytes (.leaf off len slice)) : slice.length = len := h.1

theorem allSlicesMatch_leaf_eq {bytes : List (BitVec 8)} {off len : Nat} {slice : List (BitVec 8)}
    (h : AllSlicesMatch bytes (.leaf off len slice)) : slice = (bytes.drop off).take len := h.2

/-- Right-associated separating conjunction over a list of `Prop_`s (`sepList` generic core). -/
@[expose] def sepListCore {Prop_ : Type} [L : IpmLogic Prop_] : List Prop_ → Prop_
  | [] => L.emp
  | P :: ps => L.sepConj P (sepListCore ps)

theorem sepListCore_nil_intro {Prop_ : Type} [L : IpmLogic Prop_] :
    L.Entails L.emp (sepListCore (Prop_ := Prop_) []) :=
  IpmLogic.entails_rfl

theorem sepListCore_singleton_intro {Prop_ : Type} [L : IpmLogic Prop_] (P : Prop_) :
    L.Entails P (sepListCore [P]) :=
  IpmLogic.entails_of_eq (IpmLogic.sepConj_emp P).symm

theorem sepListCore_append_intro {Prop_ : Type} [L : IpmLogic Prop_]
    {A B : Prop_} {xs ys : List Prop_}
    (ha : L.Entails A (sepListCore xs)) (hb : L.Entails B (sepListCore ys)) :
    L.Entails (L.sepConj A B) (sepListCore (xs ++ ys)) := by
  have hmerge : ∀ (l1 l2 : List Prop_),
      L.sepConj (sepListCore l1) (sepListCore l2) = sepListCore (l1 ++ l2) := by
    intro l1 l2
    induction l1 with
    | nil => simp [sepListCore, L.emp_sepConj]
    | cons x l1' ih => simp [sepListCore, L.sepConj_assoc, ih]
  exact L.entails_trans (L.sepConj_mono ha hb) (IpmLogic.entails_of_eq (hmerge xs ys))

theorem sepListCore_nil_elim {Prop_ : Type} [L : IpmLogic Prop_] :
    L.Entails (sepListCore (Prop_ := Prop_) []) L.emp :=
  IpmLogic.entails_rfl

theorem sepListCore_singleton_elim {Prop_ : Type} [L : IpmLogic Prop_] (P : Prop_) :
    L.Entails (sepListCore [P]) P :=
  IpmLogic.entails_of_eq (IpmLogic.sepConj_emp P)

theorem sepListCore_append_elim {Prop_ : Type} [L : IpmLogic Prop_]
    {A B : Prop_} {xs ys : List Prop_}
    (ha : L.Entails (sepListCore xs) A) (hb : L.Entails (sepListCore ys) B) :
    L.Entails (sepListCore (xs ++ ys)) (L.sepConj A B) := by
  have hsplit : ∀ (l1 l2 : List Prop_),
      sepListCore (l1 ++ l2) = L.sepConj (sepListCore l1) (sepListCore l2) := by
    intro l1 l2
    induction l1 with
    | nil => simp [sepListCore, L.emp_sepConj]
    | cons x l1' ih => simp [sepListCore, L.sepConj_assoc, ih]
  exact L.entails_trans (IpmLogic.entails_of_eq (hsplit xs ys)) (L.sepConj_mono ha hb)

theorem sepListCore_pull_here {Prop_ : Type} [L : IpmLogic Prop_] (x : Prop_) (xs : List Prop_) :
    L.Entails (sepListCore (x :: xs)) (L.sepConj x (sepListCore xs)) :=
  IpmLogic.entails_rfl

theorem sepListCore_pull_there {Prop_ : Type} [L : IpmLogic Prop_]
    (y x : Prop_) {xs rest : List Prop_}
    (h : L.Entails (sepListCore xs) (L.sepConj x (sepListCore rest))) :
    L.Entails (sepListCore (y :: xs)) (L.sepConj x (sepListCore (y :: rest))) := by
  dsimp only [sepListCore]
  rw [← IpmLogic.sepConj_left_comm y x (sepListCore rest)]
  exact IpmLogic.sepConj_mono_right y h

theorem sepListCore_perm_nil {Prop_ : Type} [L : IpmLogic Prop_] (xs : List Prop_) :
    L.Entails (sepListCore xs) (sepListCore []) :=
  IpmLogic.affine_elim (sepListCore xs)

theorem sepListCore_perm_cons {Prop_ : Type} [L : IpmLogic Prop_]
    {xs rest : List Prop_} {x : Prop_} {ys : List Prop_}
    (hpull : L.Entails (sepListCore xs) (L.sepConj x (sepListCore rest)))
    (hrest : L.Entails (sepListCore rest) (sepListCore ys)) :
    L.Entails (sepListCore xs) (sepListCore (x :: ys)) :=
  L.entails_trans hpull (IpmLogic.sepConj_mono_right x hrest)

end StaticCarveCore

end

/-! ## 4. ISA-Parameterized Spatial Extraction Tactics & `elab_static_carve` Elaborator Core -/

public meta section

namespace StaticCarveCore

open Lean Meta Elab Tactic Command

/-- Constant-name table and optional fast-placement hooks parameterizing the ISA-neutral
    `extract_loaded_ctx`, `extract_writable_init`, and `elab_static_carve` MetaM engines. -/
structure StaticCarveMetaOps where
  -- Separation-logic carrier & core combinators
  propTy : Name
  entails : Name
  entailsRfl : Name
  entailsTrans : Name
  emp : Name
  sepConj : Name
  affineElim : Name
  sepPersistent : Name
  sepPersistentEmp : Name
  sepPersistentSepConj : Name
  sepPersistentPtsToDiscarded : Name
  ptsTo : Name
  codeAt : Name
  atomicLeafHeads : Array Name
  -- Object-linking atom descriptor constructors/projections
  codeAtomId : Name
  codeAtomMk : Name
  codeAtomRelocs : Name
  objDataAtomId : Name
  objDataAtomMk : Name
  objDataAtomRelocs : Name
  relocSiteTarget : Name
  -- Object-linking atom predicates, persistence instances, and dead-symbol masking theorems
  codeAtomLoaded : Name
  instPersCodeAtomLoaded : Name
  codeAtomMaskThm : Name
  roDataAtomLoaded : Name
  instPersRODataAtomLoaded : Name
  roDataAtomMaskThm : Name
  gotSlotFrozen : Name
  instPersGotSlotFrozen : Name
  gotSlotMaskThm : Name
  rwDataAtomInit : Name
  rwDataAtomMaskThm : Name
  bssDataAtomInit : Name
  bssDataAtomMaskThm : Name
  -- Projection & `sepList` combinator names
  persistentEntailsSepConj : Name
  projStepLeft : Name
  projStepRight : Name
  sepList : Name
  sepListNilIntro : Name
  sepListSingletonIntro : Name
  sepListAppendIntro : Name
  sepListNilElim : Name
  sepListSingletonElim : Name
  sepListAppendElim : Name
  sepListPullHere : Name
  sepListPullThere : Name
  sepListPermNil : Name
  sepListPermCons : Name
  -- Carve leaf, merge, and root theorem names
  carveLeafRawRoSlice : Name
  carveLeafRawRelroSlice : Name
  carveLeafCodeSliceFast : Name
  carveLeafCodePhdrAndRealizesFast : Name
  carveLeafRoDataSlice : Name
  carveLeafRelroDataAtom : Name
  carveLeafGotSlotRo : Name
  carveLeafGotSlotRw : Name
  carveLeafRwDataAtom : Name
  carveLeafBssDataAtom : Name
  carveLeafBssInFileSlice : Name
  carveLeafEq : Name
  carveMergeAdj : Name
  carveMergeWp : Name
  carveMergePb : Name
  carveMergeBp : Name
  carveMergeWb : Name
  carveMergeBw : Name
  carveMergeBb : Name
  carveRootBoth : Name
  carveRootPers : Name
  carveRootRw : Name
  carveRootEmpty : Name
  -- ELF / FastElf / header / PT_TLS parameters
  eMachine : Nat
  parseOkOfFastCheckElfDesc : Name
  checkElfHeaderAndParseSound : Name
  fastCheckElfDesc : Name
  hdrEqOfFastBytesEq : Name
  checkSliceTree : Name
  allSlicesMatch : Name
  checkSliceTreeSound : Name
  allSlicesMatchLeft : Name
  allSlicesMatchRight : Name
  allSlicesMatchLeafLen : Name
  allSlicesMatchLeafEq : Name
  stackBaseMin : Name
  stackBaseMinVal : Nat
  word32OfBytesLE : Name
  checkNoPtTls : Name
  phdrNoPtTlsOfBool : Name
  -- Optional fast-placement proof builders (default to `Eq.refl`)
  mkFastAtomAddrEq : Expr → Expr → Expr → MetaM Expr :=
    fun _ _ vaddrE => return mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 64)) vaddrE
  mkFastGotSlotEq : Expr → Expr → Expr → MetaM Expr :=
    fun _ _ vaddrE => return mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 64)) vaddrE
  buildDeadBytesList? : Expr → MetaM (Option (Expr × Expr × Bool)) :=
    fun _ => return none
  mkFastNoDeadSymTargetProof : Expr → Expr → Option (Expr × Expr × Bool) → MetaM Expr :=
    fun _ _ _ => return mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  mkFastNoDeadSymRelocsProof : Expr → Expr → Option (Expr × Expr × Bool) → MetaM Expr :=
    fun _ _ _ => return mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private inductive SpatialLeafKey where
  | codeAtom (atomConst : Name)
  | codeAtomId (unit : String) (idx : Nat)
  | roDataAtom (atomConst : Name)
  | roDataAtomId (unit : String) (idx : Nat)
  | rwDataAtom (atomConst : Name)
  | rwDataAtomId (unit : String) (idx : Nat)
  | bssDataAtom (atomConst : Name)
  | bssDataAtomId (unit : String) (idx : Nat)
  | gotSlotSym (name : String) (weak : Bool)
  | gotSlotAtom (unit : String) (idx : Nat) (secOff : Nat)
  | gotSlot
  | ptsToAddr (vaddr : Nat)
  | ptsToAny
  | codeAtAddr (vaddr : Nat)
  | codeAtAny
  | otherHead (head : Name)
  | unknown
  deriving BEq, Hashable, Repr

private def isAtomicSpatialLeaf (ops : StaticCarveMetaOps) (e : Expr) : Bool :=
  match e.getAppFn.constName? with
  | some nm => ops.atomicLeafHeads.contains nm
  | none => false

def evalNatFast? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.rawNatLit? then return some n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.appFn!.appArg!.rawNatLit? then return some n
  let ew ← whnf e
  return ew.rawNatLit?

def evalBv64Fast? (e : Expr) : MetaM (Option Nat) := do
  if e.isAppOfArity ``BitVec.ofNat 2 then
    if let some n := e.appArg!.rawNatLit? then
      return some (n % (2 ^ 64))
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.appFn!.appArg!.rawNatLit? then
      return some (n % (2 ^ 64))
  let ew ← whnf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) e)
  return ew.rawNatLit?

def decodeAtomIdFast? (e : Expr) : MetaM (Option (String × Nat)) := do
  let ew ← if e.isAppOfArity ``AtomSep.ObjLink.AtomId.mk 2 then Pure.pure e else whnf e
  if ew.isAppOfArity ``AtomSep.ObjLink.AtomId.mk 2 then
    let uE ← whnf ew.appFn!.appArg!
    if let .lit (.strVal u) := uE then
      if let some idx ← evalNatFast? ew.appArg! then
        return some (u, idx)
  return none

private def spatialLeafKey (ops : StaticCarveMetaOps) (e : Expr) : MetaM SpatialLeafKey := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName? with
  | some nm =>
    if nm == ops.codeAtomLoaded then
      if h : 0 < args.size then
        if let some (u, idx) ← decodeAtomIdFast?
            (mkApp (mkConst ops.codeAtomId) args[0]) then
          return .codeAtomId u idx
        if let some n := args[0].getAppFn.constName? then
          if n != ops.codeAtomMk then
            return .codeAtom n
      return .otherHead ops.codeAtomLoaded
    else if nm == ops.roDataAtomLoaded then
      if h : 0 < args.size then
        if let some (u, idx) ← decodeAtomIdFast?
            (mkApp (mkConst ops.objDataAtomId) args[0]) then
          return .roDataAtomId u idx
        if let some n := args[0].getAppFn.constName? then
          if n != ops.objDataAtomMk then
            return .roDataAtom n
      return .otherHead ops.roDataAtomLoaded
    else if nm == ops.rwDataAtomInit then
      if h : 0 < args.size then
        if let some (u, idx) ← decodeAtomIdFast?
            (mkApp (mkConst ops.objDataAtomId) args[0]) then
          return .rwDataAtomId u idx
        if let some n := args[0].getAppFn.constName? then
          if n != ops.objDataAtomMk then
            return .rwDataAtom n
      return .otherHead ops.rwDataAtomInit
    else if nm == ops.bssDataAtomInit then
      if h : 0 < args.size then
        if let some (u, idx) ← decodeAtomIdFast?
            (mkApp (mkConst ops.objDataAtomId) args[0]) then
          return .bssDataAtomId u idx
        if let some n := args[0].getAppFn.constName? then
          if n != ops.objDataAtomMk then
            return .bssDataAtom n
      return .otherHead ops.bssDataAtomInit
    else if nm == ops.gotSlotFrozen then
      if h : 1 < args.size then
        let tE := args[1]
        let tw ← if tE.isAppOf ``AtomSep.ObjLink.TargetRef.sym ||
            tE.isAppOf ``AtomSep.ObjLink.TargetRef.atom then
          Pure.pure tE else whnfCore tE
        if tw.isAppOfArity ``AtomSep.ObjLink.TargetRef.sym 2 then
          let sE ← whnf tw.appFn!.appArg!
          let wE ← whnf tw.appArg!
          if let .lit (.strVal s) := sE then
            if wE.isConstOf ``Bool.true then return .gotSlotSym s true
            if wE.isConstOf ``Bool.false then return .gotSlotSym s false
        if tw.isAppOfArity ``AtomSep.ObjLink.TargetRef.atom 2 then
          if let some (u, idx) ← decodeAtomIdFast? tw.appFn!.appArg! then
            if let some secOff ← evalNatFast? tw.appArg! then
              return .gotSlotAtom u idx secOff
      return .gotSlot
    else if nm == ops.ptsTo then
      if h : 0 < args.size then
        if let some v ← evalBv64Fast? args[0] then
          return .ptsToAddr v
      return .ptsToAny
    else if nm == ops.codeAt then
      if h : 0 < args.size then
        if let some v ← evalBv64Fast? args[0] then
          return .codeAtAddr v
      return .codeAtAny
    else
      return .otherHead nm
  | none => return .unknown

private def parseEntailsGoal (ops : StaticCarveMetaOps) (goalType : Expr) : MetaM (Expr × Expr) := do
  let g ← instantiateMVars goalType
  if g.isAppOfArity ops.entails 2 then
    return (g.appFn!.appArg!, g.appArg!)
  let gw ← whnfCore g
  if gw.isAppOfArity ops.entails 2 then
    return (gw.appFn!.appArg!, gw.appArg!)
  throwError "expected separation-logic entailment goal `LHS ⊢ RHS`, got:\n  {g}"

private structure ProjNode where
  parent : Option (Nat × Bool)
  lhs : Expr
  rhs : Expr
  deriving Inhabited

private structure LeafEntry where
  prop : Expr
  path : Option (Nat × Bool)

private structure PersistentTreeIndex where
  treeExpr : Expr
  unfoldedDefs : Array (Name × Expr)
  nodes : Array ProjNode
  byKey : Std.HashMap SpatialLeafKey (Array LeafEntry)
  ptsAll : Array LeafEntry
  codesAll : Array LeafEntry

private structure PersistentTreeBuildState where
  unfoldedDefs : Array (Name × Expr) := #[]
  nodes : Array ProjNode := #[]
  byKey : Std.HashMap SpatialLeafKey (Array LeafEntry) := {}
  ptsAll : Array LeafEntry := #[]
  codesAll : Array LeafEntry := #[]

private structure PersistentTreeCacheKey where
  propTy : Name
  constName : Name
  mainModule : Name
  numModules : Nat
  numImports : Nat
  deriving BEq, Hashable

private initialize persistentTreeIndexCacheRef :
    IO.Ref (Std.HashMap PersistentTreeCacheKey PersistentTreeIndex) ←
  IO.mkRef {}

private partial def indexPersistentTree (ops : StaticCarveMetaOps)
    (curProp : Expr) (curPath : Option (Nat × Bool)) :
    StateRefT PersistentTreeBuildState MetaM Unit := do
  if curProp.isAppOfArity ops.sepConj 2 then
    let a := curProp.appFn!.appArg!
    let b := curProp.appArg!
    let nodeIdx ← modifyGet fun st =>
      let idx := st.nodes.size
      (idx, { st with nodes := st.nodes.push { parent := curPath, lhs := a, rhs := b } })
    indexPersistentTree ops a (some (nodeIdx, false))
    indexPersistentTree ops b (some (nodeIdx, true))
  else if curProp.isConstOf ops.emp then
    Pure.pure ()
  else if !isAtomicSpatialLeaf ops curProp then
    match ← liftM (unfoldDefinition? curProp) with
    | some unfolded =>
      if let some nm := curProp.getAppFn.constName? then
        if let some val := ((← getEnv).find? nm).bind ConstantInfo.value? then
          modify fun st =>
            if st.unfoldedDefs.any (fun (n, _) => n == nm) then st
            else { st with unfoldedDefs := st.unfoldedDefs.push (nm, val) }
      indexPersistentTree ops unfolded curPath
    | none =>
      let k ← liftM (spatialLeafKey ops curProp)
      let entry : LeafEntry := { prop := curProp, path := curPath }
      modify fun st =>
        let bucket := st.byKey.getD k #[]
        { st with byKey := st.byKey.insert k (bucket.push entry) }
  else
    let k ← liftM (spatialLeafKey ops curProp)
    let entry : LeafEntry := { prop := curProp, path := curPath }
    modify fun st =>
      let bucket := st.byKey.getD k #[]
      let byKey' := st.byKey.insert k (bucket.push entry)
      let pts' := if curProp.getAppFn.isConstOf ops.ptsTo then
        st.ptsAll.push entry else st.ptsAll
      let codes' := if curProp.getAppFn.isConstOf ops.codeAt then
        st.codesAll.push entry else st.codesAll
      { st with byKey := byKey', ptsAll := pts', codesAll := codes' }

private partial def materializeProjProof (ops : StaticCarveMetaOps) (nodes : Array ProjNode)
    (ctxExpr htreeFVar : Expr) : Option (Nat × Bool) → Expr
  | none => htreeFVar
  | some (nodeIdx, isRight) =>
    let node := nodes[nodeIdx]!
    let parentProof := materializeProjProof ops nodes ctxExpr htreeFVar node.parent
    let stepConst := if isRight then ops.projStepRight else ops.projStepLeft
    mkApp4 (mkConst stepConst) ctxExpr node.lhs node.rhs parentProof

private def findMatchingLeaf? (ops : StaticCarveMetaOps) (nodes : Array ProjNode)
    (ctxExpr htreeFVar t : Expr) (cands : Array LeafEntry) : MetaM (Option Expr) := do
  for cand in cands do
    if cand.prop == t then
      return some (materializeProjProof ops nodes ctxExpr htreeFVar cand.path)
  for cand in cands do
    if ← withNewMCtxDepth (withReducible (isDefEq cand.prop t)) then
      return some (materializeProjProof ops nodes ctxExpr htreeFVar cand.path)
  for cand in cands do
    if ← withNewMCtxDepth (isDefEq cand.prop t) then
      return some (materializeProjProof ops nodes ctxExpr htreeFVar cand.path)
  return none

private def persistentTreeCacheKey? (ops : StaticCarveMetaOps) (ctxExpr treeExpr : Expr) :
    MetaM (Option PersistentTreeCacheKey) := do
  if !ctxExpr.isConst || !ctxExpr.constLevels!.isEmpty then
    return none
  if treeExpr.hasFVar || treeExpr.hasMVar then
    return none
  let some constName := ctxExpr.constName? | return none
  let env ← getEnv
  return some {
    propTy := ops.propTy
    constName
    mainModule := env.header.mainModule
    numModules := env.header.moduleNames.size
    numImports := env.header.imports.size
  }

private def persistentTreeIndexValid (idx : PersistentTreeIndex) (treeExpr : Expr) :
    MetaM Bool := do
  if idx.treeExpr != treeExpr then
    return false
  let env ← getEnv
  for (nm, val) in idx.unfoldedDefs do
    match (env.find? nm).bind ConstantInfo.value? with
    | some curVal =>
      if curVal != val then
        return false
    | none =>
      return false
  return true

private def buildPersistentTreeIndex (ops : StaticCarveMetaOps) (treeExpr : Expr) :
    MetaM PersistentTreeIndex := do
  let ((), st) ← (indexPersistentTree ops treeExpr none).run {}
  return {
    treeExpr
    unfoldedDefs := st.unfoldedDefs
    nodes := st.nodes
    byKey := st.byKey
    ptsAll := st.ptsAll
    codesAll := st.codesAll
  }

private def getOrBuildPersistentTreeIndex (ops : StaticCarveMetaOps) (ctxExpr treeExpr : Expr) :
    MetaM (PersistentTreeIndex × Option PersistentTreeCacheKey × Bool) := do
  if let some key ← persistentTreeCacheKey? ops ctxExpr treeExpr then
    let cache ← persistentTreeIndexCacheRef.get
    if let some cached := cache[key]? then
      if ← persistentTreeIndexValid cached treeExpr then
        return (cached, some key, true)
    let fresh ← buildPersistentTreeIndex ops treeExpr
    persistentTreeIndexCacheRef.modify fun m =>
      let m := if m.size >= 16 then {} else m
      m.insert key fresh
    return (fresh, some key, false)
  else
    let fresh ← buildPersistentTreeIndex ops treeExpr
    return (fresh, none, false)

private partial def provePersistentTarget (ops : StaticCarveMetaOps)
    (ctxExpr instPers htreeFVar : Expr)
    (idx : PersistentTreeIndex)
    (t : Expr) : MetaM Expr := do
  if t == ctxExpr || (ctxExpr.constName?.isSome && ctxExpr.constName? == t.constName?) then
    return mkApp (mkConst ops.entailsRfl) ctxExpr
  if t.isConstOf ops.emp then
    return mkApp (mkConst ops.affineElim) ctxExpr
  if t.isAppOfArity ops.sepConj 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let pa ← provePersistentTarget ops ctxExpr instPers htreeFVar idx a
    let pb ← provePersistentTarget ops ctxExpr instPers htreeFVar idx b
    return mkApp6 (mkConst ops.persistentEntailsSepConj) ctxExpr instPers a b pa pb
  if !isAtomicSpatialLeaf ops t then
    if let some tu ← unfoldDefinition? t then
      return ← provePersistentTarget ops ctxExpr instPers htreeFVar idx tu
    let tw ← whnfCore t
    if tw != t then
      return ← provePersistentTarget ops ctxExpr instPers htreeFVar idx tw
  let k ← spatialLeafKey ops t
  if let some prf ← findMatchingLeaf? ops idx.nodes ctxExpr htreeFVar t (idx.byKey.getD k #[]) then
    return prf
  if t.getAppFn.isConstOf ops.ptsTo then
    if let some prf ← findMatchingLeaf? ops idx.nodes ctxExpr htreeFVar t idx.ptsAll then
      return prf
  if t.getAppFn.isConstOf ops.codeAt then
    if let some prf ← findMatchingLeaf? ops idx.nodes ctxExpr htreeFVar t idx.codesAll then
      return prf
  throwError "extract_loaded_ctx: persistent leaf not found in context:\n  {t}"

/-- ISA-parameterized `extract_loaded_ctx` engine closing `⊢ Ctx ⊢ Target` for any persistent `Ctx`
    by cached parent-indexed binary-tree projection. -/
def extractLoadedCtxCore (ops : StaticCarveMetaOps) (mvarId : MVarId) : MetaM Unit :=
  mvarId.withContext do
    let (ctxExpr, targetExpr) ← parseEntailsGoal ops (← mvarId.getType)
    if targetExpr.isMVar then
      throwError "extract_loaded_ctx: target assertion is an unassigned metavariable"
    let instPers ← synthInstance (mkApp (mkConst ops.sepPersistent) ctxExpr)
    let treeExpr ←
      if ctxExpr.isAppOfArity ops.sepConj 2 || ctxExpr.isConstOf ops.emp ||
          isAtomicSpatialLeaf ops ctxExpr then
        Pure.pure ctxExpr
      else
        Pure.pure ((← unfoldDefinition? ctxExpr).getD ctxExpr)
    let (idx, key?, fromCache) ← getOrBuildPersistentTreeIndex ops ctxExpr treeExpr
    let runWithIndex (idx : PersistentTreeIndex) : MetaM Expr := do
      let entailsTreeTy := mkApp2 (mkConst ops.entails) ctxExpr treeExpr
      withLocalDeclD `htree entailsTreeTy fun htreeFVar => do
        let body ← provePersistentTarget ops ctxExpr instPers htreeFVar idx targetExpr
        let lam ← mkLambdaFVars #[htreeFVar] body
        return mkApp lam (mkApp (mkConst ops.entailsRfl) ctxExpr)
    let fullProof ←
      if fromCache then
        try
          runWithIndex idx
        catch _ =>
          let fresh ← buildPersistentTreeIndex ops treeExpr
          if let some key := key? then
            persistentTreeIndexCacheRef.modify fun m => m.insert key fresh
          runWithIndex fresh
      else
        runWithIndex idx
    mvarId.assign fullProof

private def mkPropListExpr (ops : StaticCarveMetaOps) (xs : List Expr) : Expr :=
  AsmCore.IncludeBytes.listExpr (mkConst ops.propTy) xs

private partial def flattenWritableSrc (ops : StaticCarveMetaOps) (e : Expr) :
    MetaM (Array Expr × Expr) := do
  if e.isConstOf ops.emp then
    return (#[], mkConst ops.sepListNilIntro)
  if e.isAppOfArity ops.sepConj 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (xs, pa) ← flattenWritableSrc ops a
    let (ys, pb) ← flattenWritableSrc ops b
    let xsE := mkPropListExpr ops xs.toList
    let ysE := mkPropListExpr ops ys.toList
    return (xs ++ ys,
      mkApp6 (mkConst ops.sepListAppendIntro) a b xsE ysE pa pb)
  if !isAtomicSpatialLeaf ops e then
    if let some eu ← unfoldDefinition? e then
      return ← flattenWritableSrc ops eu
    let ew ← whnfCore e
    if ew != e then
      return ← flattenWritableSrc ops ew
  return (#[e], mkApp (mkConst ops.sepListSingletonIntro) e)

private partial def unflattenWritableTgt (ops : StaticCarveMetaOps) (e : Expr) :
    MetaM (Array Expr × Expr) := do
  if e.isConstOf ops.emp then
    return (#[], mkConst ops.sepListNilElim)
  if e.isAppOfArity ops.sepConj 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (xs, pa) ← unflattenWritableTgt ops a
    let (ys, pb) ← unflattenWritableTgt ops b
    let xsE := mkPropListExpr ops xs.toList
    let ysE := mkPropListExpr ops ys.toList
    return (xs ++ ys,
      mkApp6 (mkConst ops.sepListAppendElim) a b xsE ysE pa pb)
  if !isAtomicSpatialLeaf ops e then
    if let some eu ← unfoldDefinition? e then
      return ← unflattenWritableTgt ops eu
    let ew ← whnfCore e
    if ew != e then
      return ← unflattenWritableTgt ops ew
  return (#[e], mkApp (mkConst ops.sepListSingletonElim) e)

private def keysCompatible (k1 k2 : SpatialLeafKey) : Bool :=
  if k1 == k2 then true
  else match k1, k2 with
    | .ptsToAddr _, .ptsToAny | .ptsToAny, .ptsToAddr _ => true
    | .codeAtAddr _, .codeAtAny | .codeAtAny, .codeAtAddr _ => true
    | _, _ => false

private def pullMatchingWritableLeaf (ops : StaticCarveMetaOps) (t : Expr) (tKey : SpatialLeafKey) :
    List (Expr × SpatialLeafKey) → MetaM (List (Expr × SpatialLeafKey) × Expr)
  | [] => throwError "extract_writable_init: linear leaf not found in source:\n  {t}"
  | (s, sKey) :: rest => do
    let matched ←
      if keysCompatible sKey tKey then
        if s == t then Pure.pure true
        else if ← withNewMCtxDepth (withReducible (isDefEq s t)) then Pure.pure true
        else withNewMCtxDepth (isDefEq s t)
      else
        Pure.pure false
    if matched then
      let restExprs := rest.map Prod.fst
      let prf := mkApp2 (mkConst ops.sepListPullHere) s (mkPropListExpr ops restExprs)
      return (rest, prf)
    else
      let (restAfter, subPrf) ← pullMatchingWritableLeaf ops t tKey rest
      let tailBefore := mkPropListExpr ops (rest.map Prod.fst)
      let tailAfter := mkPropListExpr ops (restAfter.map Prod.fst)
      let prf := mkApp5 (mkConst ops.sepListPullThere) s t tailBefore tailAfter subPrf
      return ((s, sKey) :: restAfter, prf)

private def buildWritableListPerm (ops : StaticCarveMetaOps) :
    List (Expr × SpatialLeafKey) → List (Expr × SpatialLeafKey) → MetaM Expr
  | curSrc, [] =>
    return mkApp (mkConst ops.sepListPermNil) (mkPropListExpr ops (curSrc.map Prod.fst))
  | curSrc, (t, tKey) :: ts => do
    let (nextSrc, hpull) ← pullMatchingWritableLeaf ops t tKey curSrc
    let hrest ← buildWritableListPerm ops nextSrc ts
    let xsE := mkPropListExpr ops (curSrc.map Prod.fst)
    let restE := mkPropListExpr ops (nextSrc.map Prod.fst)
    let ysE := mkPropListExpr ops (ts.map Prod.fst)
    return mkApp6 (mkConst ops.sepListPermCons) xsE restE t ysE hpull hrest

/-- ISA-parameterized `extract_writable_init` engine closing `⊢ Src ⊢ Target` for linear writable
    initializations by key-indexed list permutation + affine weakening. -/
def extractWritableInitCore (ops : StaticCarveMetaOps) (mvarId : MVarId) : MetaM Unit :=
  mvarId.withContext do
    let (srcExpr, tgtExpr) ← parseEntailsGoal ops (← mvarId.getType)
    if tgtExpr.isMVar then
      throwError "extract_writable_init: target assertion is an unassigned metavariable"
    let (srcLeaves, hSrc) ← flattenWritableSrc ops srcExpr
    let (tgtLeaves, hTgt) ← unflattenWritableTgt ops tgtExpr
    let srcKeyed ← srcLeaves.toList.mapM fun e => do return (e, ← spatialLeafKey ops e)
    let tgtKeyed ← tgtLeaves.toList.mapM fun e => do return (e, ← spatialLeafKey ops e)
    let hMid ← buildWritableListPerm ops srcKeyed tgtKeyed
    let srcListProp := mkApp (mkConst ops.sepList) (mkPropListExpr ops srcLeaves.toList)
    let tgtListProp := mkApp (mkConst ops.sepList) (mkPropListExpr ops tgtLeaves.toList)
    let hMidTgt := mkApp5 (mkConst ops.entailsTrans)
      srcListProp tgtListProp tgtExpr hMid hTgt
    let fullProof := mkApp5 (mkConst ops.entailsTrans)
      srcExpr srcListProp tgtExpr hSrc hMidTgt
    mvarId.assign fullProof

/-! ### Decoded `StaticElfConfig`, `SliceTree`, & Carve Tree Synthesis -/

inductive DecodedAtomKind where
  | rawRoSlice (fileOff : Nat) (sliceConst phdrThm : Name)
  | rawRelroSlice (fileOff : Nat) (sliceConst phdrThm : Name)
  | codeSlice (fileOff : Nat) (atomConst sliceConst sliceThm : Name)
  | codePhdrAndRealizes (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | roDataSlice (fileOff : Nat) (atomConst sliceConst sliceThm : Name)
  | relroDataAtom (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | gotSlot (fileOff : Nat) (isRw : Bool) (targetExpr : Expr) (sliceConst phdrThm bytesThm : Name)
  | rwDataAtom (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | bssDataAtom (atomConst bssThm : Name)
  | bssInFileSlice (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  deriving Inhabited

structure DecodedStaticEntry where
  vaddrNat : Nat
  vaddrExpr : Expr
  size : Nat
  kind : DecodedAtomKind
  deriving Inhabited

structure DecodedStaticConfig where
  placementConst : Name
  hdrBytesConst : Name
  phdrBytesConst? : Option Name
  phdrVaddrNat : Nat
  phdrVaddrExpr : Expr
  entryVaddrNat : Nat
  entryVaddrExpr : Expr
  ePhnum : Nat
  elfFileSize : Nat
  elfRelPath : Option String
  entries : Array DecodedStaticEntry

structure FileSliceReq where
  fileOff : Nat
  size : Nat
  sliceConst : Name
  entryIdx : Nat
  deriving Inhabited

inductive BuiltSliceTree where
  | leaf (req : FileSliceReq) (treeExpr : Expr)
  | node (l r : BuiltSliceTree) (treeExpr : Expr)
  deriving Inhabited

def BuiltSliceTree.treeExpr : BuiltSliceTree → Expr
  | .leaf _ e => e
  | .node _ _ e => e

structure FastCarveProofEnv where
  descConst : Expr
  hdescOkProof : Expr
  hhdrBeqProof : Expr
  sliceProofs : Std.HashMap Nat (Expr × Expr)

def decodeNatExpr (e : Expr) : MetaM Nat := do
  if let some n := e.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat e then return n
  let ew ← whnf e
  if let some n := ew.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat ew then return n
  throwError "elab_static_carve: expected concrete Nat, got:\n  {e}"

def decodeStringExpr (e : Expr) : MetaM String := do
  let ew ← whnf e
  if let .lit (.strVal s) := ew then return s
  throwError "elab_static_carve: expected concrete String literal, got:\n  {e}"

def decodeBoolExpr (e : Expr) : MetaM Bool := do
  let ew ← whnf e
  if ew.isConstOf ``Bool.true then return true
  if ew.isConstOf ``Bool.false then return false
  throwError "elab_static_carve: expected concrete Bool, got:\n  {e}"

partial def decodeNameExpr (e : Expr) : MetaM Name := do
  if let some n := e.name? then return n
  let ew ← whnf e
  if let some n := ew.name? then return n
  let fn := ew.getAppFn
  let args := ew.getAppArgs
  if fn.isConstOf ``Name.anonymous then return .anonymous
  if fn.isConstOf ``Name.str && args.size == 2 then
    return Name.str (← decodeNameExpr args[0]!) (← decodeStringExpr args[1]!)
  if fn.isConstOf ``Name.num && args.size == 2 then
    return Name.num (← decodeNameExpr args[0]!) (← decodeNatExpr args[1]!)
  throwError "elab_static_carve: expected concrete Lean.Name, got:\n  {e}"

def decodeOptionExpr {α : Type} (decodeElem : Expr → MetaM α) (e : Expr) :
    MetaM (Option α) := do
  let ew ← whnf e
  let fn := ew.getAppFn
  let args := ew.getAppArgs
  if fn.isConstOf ``Option.none then return none
  if fn.isConstOf ``Option.some && args.size == 2 then
    return some (← decodeElem args[1]!)
  throwError "elab_static_carve: expected concrete Option, got:\n  {e}"

partial def decodeListExpr {α : Type} (decodeElem : Expr → MetaM α) (e : Expr) :
    MetaM (Array α) := do
  let mut cur := e
  let mut acc : Array α := #[]
  while true do
    let cw ← whnf cur
    if cw.isAppOfArity ``List.nil 1 then
      return acc
    else if cw.isAppOfArity ``List.cons 3 then
      let args := cw.getAppArgs
      acc := acc.push (← decodeElem args[1]!)
      cur := args[2]!
    else
      throwError "elab_static_carve: expected concrete List, got:\n  {cw}"
  return acc

def decodeArrayExpr {α : Type} (decodeElem : Expr → MetaM α) (e : Expr) :
    MetaM (Array α) := do
  let ew ← whnf e
  if ew.isAppOfArity ``Array.mk 2 then
    decodeListExpr decodeElem ew.appArg!
  else
    throwError "elab_static_carve: expected concrete Array, got:\n  {ew}"

def decodeBv64Expr (e : Expr) : MetaM (Nat × Expr) := do
  let v ← decodeNatExpr (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) e)
  return (v, AsmCore.IncludeBytes.bv64Expr v)

def decodeAtomKindExpr (e : Expr) : MetaM DecodedAtomKind := do
  let ew ← whnf e
  let fn := ew.getAppFn
  let args := ew.getAppArgs
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.rawRoSlice && args.size == 3 then
    return .rawRoSlice (← decodeNatExpr args[0]!)
      (← decodeNameExpr args[1]!) (← decodeNameExpr args[2]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.rawRelroSlice && args.size == 3 then
    return .rawRelroSlice (← decodeNatExpr args[0]!)
      (← decodeNameExpr args[1]!) (← decodeNameExpr args[2]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.codeSlice && args.size == 4 then
    return .codeSlice (← decodeNatExpr args[0]!)
      (← decodeNameExpr args[1]!) (← decodeNameExpr args[2]!) (← decodeNameExpr args[3]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.codePhdrAndRealizes && args.size == 5 then
    return .codePhdrAndRealizes (← decodeNatExpr args[0]!)
      (← decodeNameExpr args[1]!) (← decodeNameExpr args[2]!)
      (← decodeNameExpr args[3]!) (← decodeNameExpr args[4]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.roDataSlice && args.size == 4 then
    return .roDataSlice (← decodeNatExpr args[0]!)
      (← decodeNameExpr args[1]!) (← decodeNameExpr args[2]!) (← decodeNameExpr args[3]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.relroDataAtom && args.size == 5 then
    return .relroDataAtom (← decodeNatExpr args[0]!)
      (← decodeNameExpr args[1]!) (← decodeNameExpr args[2]!)
      (← decodeNameExpr args[3]!) (← decodeNameExpr args[4]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.gotSlot && args.size == 6 then
    return .gotSlot (← decodeNatExpr args[0]!) (← decodeBoolExpr args[1]!) args[2]!
      (← decodeNameExpr args[3]!) (← decodeNameExpr args[4]!) (← decodeNameExpr args[5]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.rwDataAtom && args.size == 5 then
    return .rwDataAtom (← decodeNatExpr args[0]!)
      (← decodeNameExpr args[1]!) (← decodeNameExpr args[2]!)
      (← decodeNameExpr args[3]!) (← decodeNameExpr args[4]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.bssDataAtom && args.size == 2 then
    return .bssDataAtom (← decodeNameExpr args[0]!) (← decodeNameExpr args[1]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.bssInFileSlice && args.size == 5 then
    return .bssInFileSlice (← decodeNatExpr args[0]!)
      (← decodeNameExpr args[1]!) (← decodeNameExpr args[2]!)
      (← decodeNameExpr args[3]!) (← decodeNameExpr args[4]!)
  throwError "elab_static_carve: unexpected StaticAtomKind:\n  {ew}"

def decodeStaticEntryExpr (e : Expr) : MetaM DecodedStaticEntry := do
  let ew ← whnf e
  if ew.isAppOfArity ``AtomSep.ObjLink.StaticAtomEntry.mk 3 then
    let args := ew.getAppArgs
    let (vNat, vExpr) ← decodeBv64Expr args[0]!
    let sz ← decodeNatExpr args[1]!
    let k ← decodeAtomKindExpr args[2]!
    return { vaddrNat := vNat, vaddrExpr := vExpr, size := sz, kind := k }
  throwError "elab_static_carve: expected StaticAtomEntry.mk, got:\n  {ew}"

def decodeStaticConfigExpr (cfgConst : Name) : MetaM DecodedStaticConfig := do
  let ew ← whnf (mkConst cfgConst)
  if ew.isAppOfArity ``AtomSep.ObjLink.StaticElfConfig.mk 9 then
    let args := ew.getAppArgs
    let plConst ← decodeNameExpr args[0]!
    let hdrConst ← decodeNameExpr args[1]!
    let phdrConst? ← decodeOptionExpr decodeNameExpr args[2]!
    let (phdrVNat, phdrVExpr) ← decodeBv64Expr args[3]!
    let (entryVNat, entryVExpr) ← decodeBv64Expr args[4]!
    let ePhnum ← decodeNatExpr args[5]!
    let elfFileSize ← decodeNatExpr args[6]!
    let elfRelPath ← decodeOptionExpr decodeStringExpr args[7]!
    let entries ← decodeArrayExpr decodeStaticEntryExpr args[8]!
    return {
      placementConst := plConst
      hdrBytesConst := hdrConst
      phdrBytesConst? := phdrConst?
      phdrVaddrNat := phdrVNat
      phdrVaddrExpr := phdrVExpr
      entryVaddrNat := entryVNat
      entryVaddrExpr := entryVExpr
      ePhnum := ePhnum
      elfFileSize := elfFileSize
      elfRelPath := elfRelPath
      entries := entries
    }
  throwError "elab_static_carve: expected StaticElfConfig.mk from `{cfgConst}`, got:\n  {ew}"

def resolveStaticElfPath (cfgConstName : Name) (rel : String) (expectedSize : Nat) :
    Term.TermElabM System.FilePath := do
  let relPath : System.FilePath := rel
  if relPath.isAbsolute then
    if ← relPath.pathExists then return relPath
    throwError "elab_static_carve: ELF path does not exist: {relPath}"
  let curDir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let cwd ← IO.currentDir
  let mut cands : Array System.FilePath := #[
    curDir / relPath,
    curDir / "Generated" / relPath,
    cwd / relPath
  ]
  if let some modIdx := (← getEnv).getModuleIdxFor? cfgConstName then
    if let some modName := (← getEnv).header.moduleNames[modIdx]? then
      let comps := modName.components.dropLast.map Name.toString
      let modDir := comps.foldl (fun p c => p / c) (System.FilePath.mk ".")
      cands := cands.push (cwd / modDir / relPath)
      let mut anc := curDir
      for _ in [0:6] do
        cands := cands.push (anc / modDir / relPath)
        if let some p := anc.parent then anc := p else break
  for cand in cands do
    if ← cand.pathExists then
      if expectedSize == 0 || (← cand.metadata).byteSize.toNat == expectedSize then
        return cand
  for cand in cands do
    if ← cand.pathExists then
      return cand
  throwError "elab_static_carve: could not locate ELF binary `{rel}` (searched from {curDir})"

def baReadU16LE (bs : ByteArray) (off : Nat) : Nat :=
  if off + 2 > bs.size then 0
  else (bs.get! off).toNat ||| ((bs.get! (off + 1)).toNat <<< 8)

def baReadU32LE (bs : ByteArray) (off : Nat) : Nat :=
  if off + 4 > bs.size then 0
  else baReadU16LE bs off ||| (baReadU16LE bs (off + 2) <<< 16)

def baReadU64LE (bs : ByteArray) (off : Nat) : Nat :=
  if off + 8 > bs.size then 0
  else baReadU32LE bs off ||| (baReadU32LE bs (off + 4) <<< 32)

def computeFastElfDescFor (expectedMachine : Nat) (bs : ByteArray) :
    Option FastElfCore.FastElfDesc := Id.run do
  let fileSize := bs.size
  if fileSize < 64 then return none
  if (bs.get! 0).toNat != 0x7f || (bs.get! 1).toNat != 0x45 ||
     (bs.get! 2).toNat != 0x4c || (bs.get! 3).toNat != 0x46 ||
     (bs.get! 4).toNat != 2 || (bs.get! 5).toNat != 1 || (bs.get! 6).toNat != 1 then
    return none
  let eType := baReadU16LE bs 16
  let eMachine := baReadU16LE bs 18
  let eEntry := baReadU64LE bs 24
  let ePhoff := baReadU64LE bs 32
  let ePhentsize := baReadU16LE bs 54
  let ePhnum := baReadU16LE bs 56
  let ePhBytes := ePhnum * 56
  if eType != 2 || eMachine != expectedMachine || ePhentsize != 56 || ePhnum == 0 ||
     ePhoff + ePhBytes > fileSize then
    return none
  let mut accSegs : List FastElfCore.FastSegDesc := []
  let mut accPhdr : BitVec 64 := 0#64
  let mut accMax : Nat := 0
  for i in [0:ePhnum] do
    let phOff := ePhoff + i * 56
    let pType := baReadU32LE bs phOff
    let pFlags := baReadU32LE bs (phOff + 4)
    let pOffset := baReadU64LE bs (phOff + 8)
    let pVaddr := baReadU64LE bs (phOff + 16)
    let pFilesz := baReadU64LE bs (phOff + 32)
    let pMemsz := baReadU64LE bs (phOff + 40)
    if pType == 6 then
      accPhdr := BitVec.ofNat 64 pVaddr
    else if pType == 1 && pMemsz > 0 then
      let perm : AsmCore.Perm :=
        { r := (pFlags &&& 4) != 0
          w := (pFlags &&& 2) != 0
          x := (pFlags &&& 1) != 0 }
      let pageStart := AsmCore.Process.pageAlignDown pVaddr
      let lead := pVaddr - pageStart
      let pageEnd := AsmCore.Process.pageAlignUp (pVaddr + pMemsz)
      let regionSize := pageEnd - pageStart
      let (fileStart, fileLen, padLen) :=
        if pFilesz == pMemsz then
          let fs := pOffset - lead
          let avail := Nat.min regionSize (fileSize - fs)
          (fs, avail, regionSize - avail)
        else if pFilesz > 0 then
          let fs := pOffset - lead
          let fl := (pOffset + pFilesz) - fs
          (fs, fl, pageEnd - (pVaddr + pFilesz))
        else
          (0, 0, regionSize)
      let nonAnonLen :=
        if pFilesz > 0 then AsmCore.Process.pageAlignUp (pVaddr + pFilesz) - pageStart else 0
      let seg : FastElfCore.FastSegDesc :=
        { start := BitVec.ofNat 64 pageStart
          perm := perm
          regionSize := regionSize
          fileStart := fileStart
          fileLen := fileLen
          padLen := padLen
          nonAnonLen := nonAnonLen }
      let fileMapStart := if pOffset ≥ lead && pFilesz > 0 then pOffset - lead else pOffset
      let fileMapEnd := pOffset + pFilesz
      if accPhdr == 0#64 && fileMapStart ≤ ePhoff && ePhoff + ePhBytes ≤ fileMapEnd then
        accPhdr := BitVec.ofNat 64 (pageStart + (ePhoff - fileMapStart) +
          (if fileMapStart == pOffset then lead else 0))
      accSegs := FastElfCore.insertSegDescSorted seg accSegs
      accMax := Nat.max accMax pageEnd
  return some
    { entry := BitVec.ofNat 64 eEntry
      phdrVaddr := accPhdr
      phent := 56
      phnum := ePhnum
      segments := accSegs
      brkStart := BitVec.ofNat 64 accMax }

private def boolToExpr (b : Bool) : Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

private def permToExpr (p : AsmCore.Perm) : Expr :=
  mkApp3 (mkConst ``AsmCore.Perm.mk)
    (boolToExpr p.r) (boolToExpr p.w) (boolToExpr p.x)

def fastSegDescToExpr (d : FastElfCore.FastSegDesc) : Expr :=
  mkAppN (mkConst ``FastElfCore.FastSegDesc.mk) #[
    AsmCore.IncludeBytes.bv64Expr d.start.toNat,
    permToExpr d.perm,
    mkNatLit d.regionSize,
    mkNatLit d.fileStart,
    mkNatLit d.fileLen,
    mkNatLit d.padLen,
    mkNatLit d.nonAnonLen
  ]

def fastElfDescToExpr (d : FastElfCore.FastElfDesc) : Expr :=
  let segTy := mkConst ``FastElfCore.FastSegDesc
  let segsE := AsmCore.IncludeBytes.listExpr segTy (d.segments.map fastSegDescToExpr)
  mkAppN (mkConst ``FastElfCore.FastElfDesc.mk) #[
    AsmCore.IncludeBytes.bv64Expr d.entry.toNat,
    AsmCore.IncludeBytes.bv64Expr d.phdrVaddr.toNat,
    mkNatLit d.phent,
    mkNatLit d.phnum,
    segsE,
    AsmCore.IncludeBytes.bv64Expr d.brkStart.toNat
  ]

def mkEqReflBoolTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

def mkEqReflBv64 (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 64)) e

def mkEqReflNat (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) e

def mkEqReflByteList (e : Expr) : Expr :=
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8Ty := mkApp (mkConst ``List [Level.zero]) bv8Ty
  mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8Ty e

inductive CarveSubtree where
  | pers (prop : Expr) (persInst : Expr) (proof : Expr)
  | rw (prop : Expr) (proof : Expr)
  | both (persProp : Expr) (persInst : Expr) (rwProp : Expr) (proof : Expr)
  deriving Inhabited

inductive PropSubtree where
  | pers (prop : Expr) (persInst : Expr)
  | rw (prop : Expr)
  | both (persProp : Expr) (persInst : Expr) (rwProp : Expr)
  deriving Inhabited

private def entryPropLeaf (ops : StaticCarveMetaOps) (plExpr : Expr)
    (entry : DecodedStaticEntry) : PropSubtree :=
  match entry.kind with
  | .rawRoSlice _ sliceConst _ | .rawRelroSlice _ sliceConst _ =>
    let sliceE := mkConst sliceConst
    let prop := mkApp3 (mkConst ops.ptsTo) entry.vaddrExpr
      (mkConst ``AtomSep.Dfrac.discarded) sliceE
    let inst := mkApp2 (mkConst ops.sepPersistentPtsToDiscarded) entry.vaddrExpr sliceE
    .pers prop inst
  | .codeSlice _ atomConst _ _ | .codePhdrAndRealizes _ atomConst _ _ _ =>
    let atomE := mkConst atomConst
    let prop := mkApp2 (mkConst ops.codeAtomLoaded) atomE plExpr
    let inst := mkApp2 (mkConst ops.instPersCodeAtomLoaded) atomE plExpr
    .pers prop inst
  | .roDataSlice _ atomConst _ _ | .relroDataAtom _ atomConst _ _ _ =>
    let atomE := mkConst atomConst
    let prop := mkApp2 (mkConst ops.roDataAtomLoaded) atomE plExpr
    let inst := mkApp2 (mkConst ops.instPersRODataAtomLoaded) atomE plExpr
    .pers prop inst
  | .gotSlot _ _ tgtExpr _ _ _ =>
    let prop := mkApp2 (mkConst ops.gotSlotFrozen) plExpr tgtExpr
    let inst := mkApp2 (mkConst ops.instPersGotSlotFrozen) plExpr tgtExpr
    .pers prop inst
  | .rwDataAtom _ atomConst _ _ _ =>
    .rw (mkApp2 (mkConst ops.rwDataAtomInit) (mkConst atomConst) plExpr)
  | .bssDataAtom atomConst _ | .bssInFileSlice _ atomConst _ _ _ =>
    .rw (mkApp2 (mkConst ops.bssDataAtomInit) (mkConst atomConst) plExpr)

partial def buildPropTreeCore (ops : StaticCarveMetaOps) (plExpr : Expr)
    (entries : Array DecodedStaticEntry) (l r : Nat) : PropSubtree :=
  if r - l ≤ 1 then
    entryPropLeaf ops plExpr entries[l]!
  else
    let mid := l + (r - l) / 2
    let left := buildPropTreeCore ops plExpr entries l mid
    let right := buildPropTreeCore ops plExpr entries mid r
    let mkSep p1 p2 := mkApp2 (mkConst ops.sepConj) p1 p2
    let mkPers p1 p2 i1 i2 := mkApp4 (mkConst ops.sepPersistentSepConj) p1 p2 i1 i2
    match left, right with
    | .pers p1 i1, .pers p2 i2 => .pers (mkSep p1 p2) (mkPers p1 p2 i1 i2)
    | .rw w1, .rw w2 => .rw (mkSep w1 w2)
    | .pers p1 i1, .rw w2 => .both p1 i1 w2
    | .rw w1, .pers p2 i2 => .both p2 i2 w1
    | .pers p1 i1, .both p2 i2 w2 => .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w2
    | .both p1 i1 w1, .pers p2 i2 => .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w1
    | .rw w1, .both p2 i2 w2 => .both p2 i2 (mkSep w1 w2)
    | .both p1 i1 w1, .rw w2 => .both p1 i1 (mkSep w1 w2)
    | .both p1 i1 w1, .both p2 i2 w2 => .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) (mkSep w1 w2)

private def entryFileSlice? (entry : DecodedStaticEntry) : Option (Nat × Name × Nat) :=
  match entry.kind with
  | .rawRoSlice fileOff sliceConst _ => some (fileOff, sliceConst, entry.size)
  | .rawRelroSlice fileOff sliceConst _ => some (fileOff, sliceConst, entry.size)
  | .codeSlice fileOff _ sliceConst _ => some (fileOff, sliceConst, entry.size)
  | .codePhdrAndRealizes fileOff _ sliceConst _ _ => some (fileOff, sliceConst, entry.size)
  | .roDataSlice fileOff _ sliceConst _ => some (fileOff, sliceConst, entry.size)
  | .relroDataAtom fileOff _ sliceConst _ _ => some (fileOff, sliceConst, entry.size)
  | .gotSlot fileOff _ _ sliceConst _ _ => some (fileOff, sliceConst, 8)
  | .rwDataAtom fileOff _ sliceConst _ _ => some (fileOff, sliceConst, entry.size)
  | .bssDataAtom _ _ => none
  | .bssInFileSlice fileOff _ sliceConst _ _ => some (fileOff, sliceConst, entry.size)

def buildSliceRuns (entries : Array DecodedStaticEntry) : Array (Array FileSliceReq) := Id.run do
  let mut reqs : Array FileSliceReq := #[]
  for idx in [0:entries.size] do
    if let some (fileOff, sliceConst, sliceSz) := entryFileSlice? entries[idx]! then
      reqs := reqs.push { fileOff := fileOff, size := sliceSz, sliceConst := sliceConst, entryIdx := idx }
  let sorted := reqs.qsort fun a b =>
    a.fileOff < b.fileOff ||
    (a.fileOff == b.fileOff && (a.size < b.size || (a.size == b.size && a.entryIdx < b.entryIdx)))
  let mut remaining := sorted
  let mut runs : Array (Array FileSliceReq) := #[]
  while !remaining.isEmpty do
    let mut curRun : Array FileSliceReq := #[]
    let mut leftover : Array FileSliceReq := #[]
    let mut curEnd : Nat := 0
    for item in remaining do
      if curRun.isEmpty || curEnd ≤ item.fileOff then
        curRun := curRun.push item
        curEnd := item.fileOff + item.size
      else
        leftover := leftover.push item
    runs := runs.push curRun
    remaining := leftover
  return runs

partial def buildSliceTreeFromRun (run : Array FileSliceReq) (lo hi : Nat) : BuiltSliceTree :=
  if hi - lo ≤ 1 then
    let req := run[lo]!
    let leafE := mkApp3 (mkConst ``FastElfCore.SliceTree.leaf)
      (mkNatLit req.fileOff) (mkNatLit req.size) (mkConst req.sliceConst)
    .leaf req leafE
  else
    let mid := lo + (hi - lo) / 2
    let l := buildSliceTreeFromRun run lo mid
    let r := buildSliceTreeFromRun run mid hi
    let nodeE := mkApp2 (mkConst ``FastElfCore.SliceTree.node) l.treeExpr r.treeExpr
    .node l r nodeE

partial def collectSliceTreeProofs (ops : StaticCarveMetaOps) (elfBytesE : Expr)
    (t : BuiltSliceTree) (curPrf : Expr)
    (acc : Std.HashMap Nat (Expr × Expr)) : Std.HashMap Nat (Expr × Expr) :=
  match t with
  | .leaf req _ =>
    let offE := mkNatLit req.fileOff
    let szE := mkNatLit req.size
    let sliceE := mkConst req.sliceConst
    let hslen := mkApp5 (mkConst ops.allSlicesMatchLeafLen)
      elfBytesE offE szE sliceE curPrf
    let hslice := mkApp5 (mkConst ops.allSlicesMatchLeafEq)
      elfBytesE offE szE sliceE curPrf
    acc.insert req.entryIdx (hslen, hslice)
  | .node l r _ =>
    let pL := mkApp4 (mkConst ops.allSlicesMatchLeft)
      elfBytesE l.treeExpr r.treeExpr curPrf
    let pR := mkApp4 (mkConst ops.allSlicesMatchRight)
      elfBytesE l.treeExpr r.treeExpr curPrf
    let acc1 := collectSliceTreeProofs ops elfBytesE l pL acc
    collectSliceTreeProofs ops elfBytesE r pR acc1

private def buildSliceLenAndEqProof (fenv? : Option FastCarveProofEnv)
    (idx : Nat) (sliceConst : Name) (size : Nat) : Expr × Expr :=
  let fallback := (mkEqReflNat (mkNatLit size), mkEqReflByteList (mkConst sliceConst))
  match fenv? with
  | some fenv => fenv.sliceProofs.getD idx fallback
  | none => fallback

private def mkCarveLeafMask (ops : StaticCarveMetaOps)
    (s0MemExpr loE hiE origProp maskedProp origPrf eqPrf : Expr) : Expr :=
  mkAppN (mkConst ops.carveLeafEq) #[
    s0MemExpr, loE, hiE, origProp, maskedProp, origPrf, eqPrf
  ]

private def finishPersAtomLeaf (ops : StaticCarveMetaOps)
    (predConst instConst maskThm relocsProj : Name)
    (s0MemExpr loE hiE atomE plExpr prf : Expr)
    (maskedPl? : Option (Expr × Expr × Option (Expr × Expr × Bool))) : MetaM CarveSubtree := do
  let origProp := mkApp2 (mkConst predConst) atomE plExpr
  match maskedPl? with
  | none =>
    return .pers origProp (mkApp2 (mkConst instConst) atomE plExpr) prf
  | some (deadListE, maskedPlE, deadInfo?) =>
    let maskedProp := mkApp2 (mkConst predConst) atomE maskedPlE
    let relocsE := mkApp (mkConst relocsProj) atomE
    let hNoDead ← ops.mkFastNoDeadSymRelocsProof deadListE relocsE deadInfo?
    let eqPrf := mkApp4 (mkConst maskThm) atomE plExpr deadListE hNoDead
    let prf' := mkCarveLeafMask ops s0MemExpr loE hiE origProp maskedProp prf eqPrf
    return .pers maskedProp (mkApp2 (mkConst instConst) atomE maskedPlE) prf'

private def finishBssAtomLeaf (ops : StaticCarveMetaOps)
    (s0MemExpr loE hiE atomE plExpr prf : Expr)
    (maskedPl? : Option (Expr × Expr × Option (Expr × Expr × Bool))) : CarveSubtree :=
  let origProp := mkApp2 (mkConst ops.bssDataAtomInit) atomE plExpr
  match maskedPl? with
  | none => .rw origProp prf
  | some (deadListE, maskedPlE, _) =>
    let maskedProp := mkApp2 (mkConst ops.bssDataAtomInit) atomE maskedPlE
    let eqPrf := mkApp3 (mkConst ops.bssDataAtomMaskThm) atomE plExpr deadListE
    .rw maskedProp (mkCarveLeafMask ops s0MemExpr loE hiE origProp maskedProp prf eqPrf)

private def buildCarveLeafCore (ops : StaticCarveMetaOps) (cfg : DecodedStaticConfig)
    (fenv? : Option FastCarveProofEnv)
    (elfBytesExpr hdrEqExpr imgExpr inputsExpr s0Expr s0MemExpr hparseExpr hloadExpr : Expr)
    (idx lo hi : Nat) (entry : DecodedStaticEntry)
    (maskedPl? : Option (Expr × Expr × Option (Expr × Expr × Bool)) := none) : MetaM CarveSubtree := do
  let plExpr := mkConst cfg.placementConst
  let hdrExpr := mkConst cfg.hdrBytesConst
  let ePhnumE := mkNatLit cfg.ePhnum
  let loE := mkNatLit lo
  let hiE := mkNatLit hi
  let sizeE := mkNatLit entry.size
  let vaddrE := entry.vaddrExpr
  let eqTrue := mkEqReflBoolTrue
  match entry.kind with
  | .rawRoSlice fileOff sliceConst phdrThm =>
    let sliceE := mkConst sliceConst
    let (_, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst entry.size
    let prf := mkAppN (mkConst ops.carveLeafRawRoSlice) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, sizeE, vaddrE,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue, hslice, mkConst phdrThm
    ]
    let prop := mkApp3 (mkConst ops.ptsTo) vaddrE (mkConst ``AtomSep.Dfrac.discarded) sliceE
    let inst := mkApp2 (mkConst ops.sepPersistentPtsToDiscarded) vaddrE sliceE
    return .pers prop inst prf
  | .rawRelroSlice fileOff sliceConst phdrThm =>
    let sliceE := mkConst sliceConst
    let (_, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst entry.size
    let prf := mkAppN (mkConst ops.carveLeafRawRelroSlice) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, sizeE, vaddrE,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue, hslice, mkConst phdrThm
    ]
    let prop := mkApp3 (mkConst ops.ptsTo) vaddrE (mkConst ``AtomSep.Dfrac.discarded) sliceE
    let inst := mkApp2 (mkConst ops.sepPersistentPtsToDiscarded) vaddrE sliceE
    return .pers prop inst prf
  | .codeSlice fileOff atomConst sliceConst sliceThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst sliceConst
    let (hslen, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst entry.size
    let hv ← ops.mkFastAtomAddrEq plExpr (mkApp (mkConst ops.codeAtomId) atomE) vaddrE
    let prf := mkAppN (mkConst ops.carveLeafCodeSliceFast) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, sizeE, vaddrE, atomE, plExpr,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue,
      hv, hslen, hslice, mkConst sliceThm
    ]
    finishPersAtomLeaf ops ops.codeAtomLoaded ops.instPersCodeAtomLoaded
      ops.codeAtomMaskThm ops.codeAtomRelocs
      s0MemExpr loE hiE atomE plExpr prf maskedPl?
  | .codePhdrAndRealizes fileOff atomConst sliceConst phdrThm realizesThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst sliceConst
    let (hslen, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst entry.size
    let hv ← ops.mkFastAtomAddrEq plExpr (mkApp (mkConst ops.codeAtomId) atomE) vaddrE
    let prf := mkAppN (mkConst ops.carveLeafCodePhdrAndRealizesFast) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, sizeE, vaddrE, atomE, plExpr,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue,
      hv, hslen, hslice, mkConst phdrThm, mkConst realizesThm
    ]
    finishPersAtomLeaf ops ops.codeAtomLoaded ops.instPersCodeAtomLoaded
      ops.codeAtomMaskThm ops.codeAtomRelocs
      s0MemExpr loE hiE atomE plExpr prf maskedPl?
  | .roDataSlice fileOff atomConst sliceConst sliceThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst sliceConst
    let (_, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst entry.size
    let hv ← ops.mkFastAtomAddrEq plExpr (mkApp (mkConst ops.objDataAtomId) atomE) vaddrE
    let prf := mkAppN (mkConst ops.carveLeafRoDataSlice) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, sizeE, vaddrE, atomE, plExpr,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue,
      hv, mkEqReflNat sizeE, hslice, mkConst sliceThm
    ]
    finishPersAtomLeaf ops ops.roDataAtomLoaded ops.instPersRODataAtomLoaded
      ops.roDataAtomMaskThm ops.objDataAtomRelocs
      s0MemExpr loE hiE atomE plExpr prf maskedPl?
  | .relroDataAtom fileOff atomConst sliceConst phdrThm realizesThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst sliceConst
    let (_, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst entry.size
    let hv ← ops.mkFastAtomAddrEq plExpr (mkApp (mkConst ops.objDataAtomId) atomE) vaddrE
    let prf := mkAppN (mkConst ops.carveLeafRelroDataAtom) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, sizeE, vaddrE, atomE, plExpr,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue,
      hv, mkEqReflNat sizeE, hslice, mkConst phdrThm, mkConst realizesThm
    ]
    finishPersAtomLeaf ops ops.roDataAtomLoaded ops.instPersRODataAtomLoaded
      ops.roDataAtomMaskThm ops.objDataAtomRelocs
      s0MemExpr loE hiE atomE plExpr prf maskedPl?
  | .gotSlot fileOff isRw tgtExpr sliceConst phdrThm bytesThm =>
    let sliceE := mkConst sliceConst
    let (_, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst 8
    let thmName := if isRw then ops.carveLeafGotSlotRw else ops.carveLeafGotSlotRo
    let hv ← ops.mkFastGotSlotEq plExpr tgtExpr vaddrE
    let prf := mkAppN (mkConst thmName) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, vaddrE, plExpr, tgtExpr,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue,
      hv, hslice, mkConst phdrThm, mkConst bytesThm
    ]
    let origProp := mkApp2 (mkConst ops.gotSlotFrozen) plExpr tgtExpr
    match maskedPl? with
    | none =>
      let inst := mkApp2 (mkConst ops.instPersGotSlotFrozen) plExpr tgtExpr
      return .pers origProp inst prf
    | some (deadListE, maskedPlE, deadInfo?) =>
      let maskedProp := mkApp2 (mkConst ops.gotSlotFrozen) maskedPlE tgtExpr
      let hNoDead ← ops.mkFastNoDeadSymTargetProof deadListE tgtExpr deadInfo?
      let eqPrf := mkApp4 (mkConst ops.gotSlotMaskThm) plExpr deadListE tgtExpr hNoDead
      let prf' := mkCarveLeafMask ops s0MemExpr loE hiE origProp maskedProp prf eqPrf
      let inst := mkApp2 (mkConst ops.instPersGotSlotFrozen) maskedPlE tgtExpr
      return .pers maskedProp inst prf'
  | .rwDataAtom fileOff atomConst sliceConst phdrThm realizesThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst sliceConst
    let (_, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst entry.size
    let hv ← ops.mkFastAtomAddrEq plExpr (mkApp (mkConst ops.objDataAtomId) atomE) vaddrE
    let prf := mkAppN (mkConst ops.carveLeafRwDataAtom) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, sizeE, vaddrE, atomE, plExpr,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue,
      hv, mkEqReflNat sizeE, hslice, mkConst phdrThm, mkConst realizesThm
    ]
    let origProp := mkApp2 (mkConst ops.rwDataAtomInit) atomE plExpr
    match maskedPl? with
    | none => return .rw origProp prf
    | some (deadListE, maskedPlE, deadInfo?) =>
      let maskedProp := mkApp2 (mkConst ops.rwDataAtomInit) atomE maskedPlE
      let relocsE := mkApp (mkConst ops.objDataAtomRelocs) atomE
      let hNoDead ← ops.mkFastNoDeadSymRelocsProof deadListE relocsE deadInfo?
      let eqPrf := mkApp4 (mkConst ops.rwDataAtomMaskThm) atomE plExpr deadListE hNoDead
      return .rw maskedProp (mkCarveLeafMask ops s0MemExpr loE hiE origProp maskedProp prf eqPrf)
  | .bssDataAtom atomConst bssThm =>
    let atomE := mkConst atomConst
    let hv ← ops.mkFastAtomAddrEq plExpr (mkApp (mkConst ops.objDataAtomId) atomE) vaddrE
    let prf := mkAppN (mkConst ops.carveLeafBssDataAtom) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr,
      ePhnumE, loE, hiE, sizeE, vaddrE, atomE, plExpr,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue,
      hv, mkEqReflNat sizeE, mkConst bssThm
    ]
    return finishBssAtomLeaf ops s0MemExpr loE hiE atomE plExpr prf maskedPl?
  | .bssInFileSlice fileOff atomConst sliceConst phdrThm realizesThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst sliceConst
    let (_, hslice) := buildSliceLenAndEqProof fenv? idx sliceConst entry.size
    let hv ← ops.mkFastAtomAddrEq plExpr (mkApp (mkConst ops.objDataAtomId) atomE) vaddrE
    let prf := mkAppN (mkConst ops.carveLeafBssInFileSlice) #[
      elfBytesExpr, imgExpr, inputsExpr, s0Expr, hdrExpr, sliceE,
      ePhnumE, loE, hiE, mkNatLit fileOff, sizeE, vaddrE, atomE, plExpr,
      hparseExpr, hloadExpr, hdrEqExpr, eqTrue, eqTrue, eqTrue,
      hv, mkEqReflNat sizeE, hslice, mkConst phdrThm, mkConst realizesThm, eqTrue
    ]
    return finishBssAtomLeaf ops s0MemExpr loE hiE atomE plExpr prf maskedPl?

partial def buildCarveTreeCore (ops : StaticCarveMetaOps) (cfg : DecodedStaticConfig)
    (fenv? : Option FastCarveProofEnv)
    (elfBytesExpr hdrEqExpr imgExpr inputsExpr s0Expr s0MemExpr hparseExpr hloadExpr : Expr)
    (l r lo hi : Nat) (maskedPl? : Option (Expr × Expr × Option (Expr × Expr × Bool)) := none) :
    MetaM CarveSubtree := do
  if r - l ≤ 1 then
    buildCarveLeafCore ops cfg fenv? elfBytesExpr hdrEqExpr imgExpr inputsExpr s0Expr s0MemExpr
      hparseExpr hloadExpr l lo hi cfg.entries[l]! maskedPl?
  else
    let mid := l + (r - l) / 2
    let cut := cfg.entries[mid]!.vaddrNat
    let left ← buildCarveTreeCore ops cfg fenv? elfBytesExpr hdrEqExpr imgExpr inputsExpr s0Expr
      s0MemExpr hparseExpr hloadExpr l mid lo cut maskedPl?
    let right ← buildCarveTreeCore ops cfg fenv? elfBytesExpr hdrEqExpr imgExpr inputsExpr s0Expr
      s0MemExpr hparseExpr hloadExpr mid r cut hi maskedPl?
    let loE := mkNatLit lo
    let cutE := mkNatLit cut
    let hiE := mkNatLit hi
    let eqTrue := mkEqReflBoolTrue
    let mkSep p1 p2 := mkApp2 (mkConst ops.sepConj) p1 p2
    let mkPers p1 p2 i1 i2 := mkApp4 (mkConst ops.sepPersistentSepConj) p1 p2 i1 i2
    return match left, right with
    | .pers p1 i1 hl, .pers p2 i2 hr =>
      let prf := mkAppN (mkConst ops.carveMergeAdj) #[
        s0MemExpr, loE, cutE, hiE, p1, p2, eqTrue, eqTrue, hl, hr
      ]
      .pers (mkSep p1 p2) (mkPers p1 p2 i1 i2) prf
    | .rw w1 hl, .rw w2 hr =>
      let prf := mkAppN (mkConst ops.carveMergeAdj) #[
        s0MemExpr, loE, cutE, hiE, w1, w2, eqTrue, eqTrue, hl, hr
      ]
      .rw (mkSep w1 w2) prf
    | .pers p1 i1 hl, .rw w2 hr =>
      let prf := mkAppN (mkConst ops.carveMergeAdj) #[
        s0MemExpr, loE, cutE, hiE, p1, w2, eqTrue, eqTrue, hl, hr
      ]
      .both p1 i1 w2 prf
    | .rw w1 hl, .pers p2 i2 hr =>
      let prf := mkAppN (mkConst ops.carveMergeWp) #[
        s0MemExpr, loE, cutE, hiE, w1, p2, eqTrue, eqTrue, hl, hr
      ]
      .both p2 i2 w1 prf
    | .pers p1 i1 hl, .both p2 i2 w2 hr =>
      let prf := mkAppN (mkConst ops.carveMergePb) #[
        s0MemExpr, loE, cutE, hiE, p1, p2, w2, eqTrue, eqTrue, hl, hr
      ]
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w2 prf
    | .both p1 i1 w1 hl, .pers p2 i2 hr =>
      let prf := mkAppN (mkConst ops.carveMergeBp) #[
        s0MemExpr, loE, cutE, hiE, p1, w1, p2, eqTrue, eqTrue, hl, hr
      ]
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w1 prf
    | .rw w1 hl, .both p2 i2 w2 hr =>
      let prf := mkAppN (mkConst ops.carveMergeWb) #[
        s0MemExpr, loE, cutE, hiE, w1, p2, w2, eqTrue, eqTrue, hl, hr
      ]
      .both p2 i2 (mkSep w1 w2) prf
    | .both p1 i1 w1 hl, .rw w2 hr =>
      let prf := mkAppN (mkConst ops.carveMergeBw) #[
        s0MemExpr, loE, cutE, hiE, p1, w1, w2, eqTrue, eqTrue, hl, hr
      ]
      .both p1 i1 (mkSep w1 w2) prf
    | .both p1 i1 w1 hl, .both p2 i2 w2 hr =>
      let prf := mkAppN (mkConst ops.carveMergeBb) #[
        s0MemExpr, loE, cutE, hiE, p1, w1, p2, w2, eqTrue, eqTrue, hl, hr
      ]
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) (mkSep w1 w2) prf

structure PrivateFastDeclNames where
  descNm      : Name
  hdescOkNm   : Name
  hhdrBeqNm   : Name

def mkPrivateFastDeclNames (env : Environment) (ns : Name) (stemStr : String) :
    PrivateFastDeclNames :=
  { descNm      := Lean.mkPrivateName env (ns ++ Name.mkSimple s!"__{stemStr}_fast_desc")
    hdescOkNm   := Lean.mkPrivateName env (ns ++ Name.mkSimple s!"__{stemStr}_fast_desc_ok")
    hhdrBeqNm   := Lean.mkPrivateName env (ns ++ Name.mkSimple s!"__{stemStr}_hdr_beq_ok") }

def mkPrivateSliceTreeNames (env : Environment) (ns : Name) (stemStr : String)
    (runIdx : Nat) : Name × Name :=
  (Lean.mkPrivateName env (ns ++ Name.mkSimple s!"__{stemStr}_slice_tree_{runIdx}_ok"),
   Lean.mkPrivateName env (ns ++ Name.mkSimple s!"__{stemStr}_slice_tree_{runIdx}_match"))

def lookupFastCarveEnv? (ops : StaticCarveMetaOps) (stemStr : String) (elfBytesE : Expr)
    (entries : Array DecodedStaticEntry) : Term.TermElabM (Option FastCarveProofEnv) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let nms := mkPrivateFastDeclNames env ns stemStr
  if env.contains nms.descNm then
    let runs := buildSliceRuns entries
    let mut sliceMap : Std.HashMap Nat (Expr × Expr) := {}
    for runIdx in [0:runs.size] do
      let run := runs[runIdx]!
      let bt := buildSliceTreeFromRun run 0 run.size
      let (_, matchNm) := mkPrivateSliceTreeNames env ns stemStr runIdx
      sliceMap := collectSliceTreeProofs ops elfBytesE bt (mkConst matchNm) sliceMap
    return some {
      descConst := mkConst nms.descNm
      hdescOkProof := mkConst nms.hdescOkNm
      hhdrBeqProof := mkConst nms.hhdrBeqNm
      sliceProofs := sliceMap
    }
  else
    return none

def capitalizeIdentStem (s : String) : String :=
  match s.toList with
  | [] => s
  | c :: cs => String.ofList (c.toUpper :: cs)

def validateSortedStaticEntries (bound : Nat) (entries : Array DecodedStaticEntry) : MetaM Unit := do
  let mut prevEnd : Nat := 0
  for i in [0:entries.size] do
    let e := entries[i]!
    if e.size == 0 then
      throwError "elab_static_carve: StaticAtomEntry #{i} at 0x{Nat.toDigits 16 e.vaddrNat |> String.ofList} has size 0"
    if i > 0 && e.vaddrNat < prevEnd then
      throwError "elab_static_carve: StaticAtomEntry #{i} at 0x{Nat.toDigits 16 e.vaddrNat |> String.ofList} overlaps previous interval ending at 0x{Nat.toDigits 16 prevEnd |> String.ofList}"
    if e.vaddrNat + e.size > bound then
      throwError "elab_static_carve: StaticAtomEntry #{i} exceeds STACK_BASE_MIN"
    prevEnd := e.vaddrNat + e.size

private def decodeTargetSymName? (entryDesc : String) (tgtE : Expr) : MetaM (Option String) := do
  let tw ← if tgtE.isAppOf ``AtomSep.ObjLink.TargetRef.sym ||
      tgtE.isAppOf ``AtomSep.ObjLink.TargetRef.atom then
    Pure.pure tgtE
  else
    whnf tgtE
  if tw.isAppOfArity ``AtomSep.ObjLink.TargetRef.sym 2 then
    let sE ← whnf tw.appFn!.appArg!
    if let .lit (.strVal s) := sE then
      return some s
    throwError "elab_static_carve: {entryDesc} references a symbol name `{tw.appFn!.appArg!}` that did not reduce to a concrete String literal; mark it `@[expose]` or use a literal"
  else if tw.isAppOfArity ``AtomSep.ObjLink.TargetRef.atom 2 then
    return none
  else
    throwError "elab_static_carve: {entryDesc} has non-concrete TargetRef `{tw}` while validating masked symbols; ensure the atom and its relocations are `@[expose]`"

private def checkAtomRelocsNotMasked (ops : StaticCarveMetaOps) (kindLabel : String) (atomConst : Name)
    (relocsProj : Name) (deadSet : Std.HashSet String) : MetaM Unit := do
  let relocsE := mkApp (mkConst relocsProj) (mkConst atomConst)
  let relocExprs ← try
    decodeListExpr Pure.pure relocsE
  catch _ =>
    throwError "elab_static_carve: could not inspect relocations of carved {kindLabel} atom `{atomConst}` while validating masked symbols; ensure `{atomConst}` is `@[expose]`"
  for rE in relocExprs do
    let tgtE := mkApp (mkConst ops.relocSiteTarget) rE
    if let some s ← decodeTargetSymName? s!"carved {kindLabel} atom `{atomConst}`" tgtE then
      if deadSet.contains s then
        throwError "elab_static_carve: cannot mask symbol \"{s}\" — carved {kindLabel} atom `{atomConst}` has a relocation referencing \"{s}\""

def validateMaskedSyms (ops : StaticCarveMetaOps) (deadTerms : Array (TSyntax `term))
    (entries : Array DecodedStaticEntry) : Term.TermElabM Unit := do
  let mut deadSet : Std.HashSet String := {}
  for stx in deadTerms do
    let e ← Term.elabTermEnsuringType stx (some (mkConst ``String))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ew ← whnf e
    match ew with
    | .lit (.strVal s) => deadSet := deadSet.insert s
    | _ =>
      throwError "elab_static_carve: masked symbol `{e}` did not reduce to a concrete String literal; mark the constant `@[expose]` (if defined in another module) or pass a string literal directly"
  for entry in entries do
    match entry.kind with
    | .rawRoSlice .. | .rawRelroSlice .. | .bssDataAtom .. | .bssInFileSlice .. =>
      Pure.pure ()
    | .codeSlice _ atomConst _ _ | .codePhdrAndRealizes _ atomConst _ _ _ =>
      checkAtomRelocsNotMasked ops "code" atomConst ops.codeAtomRelocs deadSet
    | .roDataSlice _ atomConst _ _ | .relroDataAtom _ atomConst _ _ _ =>
      checkAtomRelocsNotMasked ops "read-only data" atomConst ops.objDataAtomRelocs deadSet
    | .rwDataAtom _ atomConst _ _ _ =>
      checkAtomRelocsNotMasked ops "writable data" atomConst ops.objDataAtomRelocs deadSet
    | .gotSlot _ _ tgtExpr _ _ _ =>
      let hexAddr := Nat.toDigits 16 entry.vaddrNat |> String.ofList
      if let some s ← decodeTargetSymName? s!"carved GOT slot at 0x{hexAddr}" tgtExpr then
        if deadSet.contains s then
          throwError "elab_static_carve: cannot mask symbol \"{s}\" — carved GOT slot at 0x{hexAddr} references \"{s}\""

def mkIntervalsExpr (entries : Array DecodedStaticEntry) : Expr :=
  let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let natTy := mkConst ``Nat
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) bv64Ty natTy
  let items := entries.toList.map fun e =>
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) bv64Ty natTy e.vaddrExpr (mkNatLit e.size)
  AsmCore.IncludeBytes.listExpr pairTy items

/-- Raise `maxRecDepth` in `opts` to at least `floor`, preserving any higher outer setting. -/
def maxRecDepthWithFloor (opts : Options) (floor : Nat) : Nat :=
  max (Lean.maxRecDepth.get opts) floor

/-! ### Term-Elaborator & Command-Elaborator Core Engines -/

def elabStaticCarvePropCore (ops : StaticCarveMetaOps) (kind : Nat)
    (cfgId : Ident) (plId? : Option Ident) : Term.TermElabM Expr := do
  let cfgName ← realizeGlobalConstNoOverload cfgId
  let cfg ← decodeStaticConfigExpr cfgName
  let plExpr ← match plId? with
    | some plId => Pure.pure (mkConst (← realizeGlobalConstNoOverload plId))
    | none => Pure.pure (mkConst cfg.placementConst)
  let (loadedPropE, persInstE, writablePropE) :=
    if cfg.entries.isEmpty then
      (mkConst ops.emp, mkConst ops.sepPersistentEmp, mkConst ops.emp)
    else
      match buildPropTreeCore ops plExpr cfg.entries 0 cfg.entries.size with
      | .both p inst w => (p, inst, w)
      | .pers p inst => (p, inst, mkConst ops.emp)
      | .rw w => (mkConst ops.emp, mkConst ops.sepPersistentEmp, w)
  match kind with
  | 0 => return loadedPropE
  | 1 => return persInstE
  | _ => return writablePropE

def elabStaticCarveIntervalsCore (cfgId : Ident) : Term.TermElabM Expr := do
  let cfgName ← realizeGlobalConstNoOverload cfgId
  let cfg ← decodeStaticConfigExpr cfgName
  return mkIntervalsExpr cfg.entries

def elabStaticCarveDescConstCore (stemId : Ident) : Term.TermElabM Expr := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let nms := mkPrivateFastDeclNames env ns stemId.getId.toString
  return mkConst nms.descNm

def elabStaticCarveSliceTreeCore (idx : Nat) (cfgId : Ident) : Term.TermElabM Expr := do
  let cfgName ← realizeGlobalConstNoOverload cfgId
  let cfg ← decodeStaticConfigExpr cfgName
  let runs := buildSliceRuns cfg.entries
  let run := runs[idx]!
  return (buildSliceTreeFromRun run 0 run.size).treeExpr

def elabStaticCarveParseProofCore (ops : StaticCarveMetaOps)
    (stemId elfId cfgId : Ident) : Term.TermElabM Expr := do
  let elfName ← realizeGlobalConstNoOverload elfId
  let cfgName ← realizeGlobalConstNoOverload cfgId
  let cfg ← decodeStaticConfigExpr cfgName
  let elfBytesConstE := mkConst elfName
  match ← lookupFastCarveEnv? ops stemId.getId.toString elfBytesConstE cfg.entries with
  | some env =>
    return mkApp5 (mkConst ops.parseOkOfFastCheckElfDesc)
      elfBytesConstE env.descConst (mkConst ops.stackBaseMin)
      env.hdescOkProof mkEqReflBoolTrue
  | none =>
    return mkAppN (mkConst ops.checkElfHeaderAndParseSound) #[
      elfBytesConstE, cfg.entryVaddrExpr, cfg.phdrVaddrExpr,
      mkNatLit cfg.ePhnum, mkConst ops.stackBaseMin, mkEqReflBoolTrue
    ]

def elabStaticCarveHdrEqCore (ops : StaticCarveMetaOps)
    (stemId elfId cfgId : Ident) : Term.TermElabM Expr := do
  let elfName ← realizeGlobalConstNoOverload elfId
  let cfgName ← realizeGlobalConstNoOverload cfgId
  let cfg ← decodeStaticConfigExpr cfgName
  let elfBytesConstE := mkConst elfName
  match ← lookupFastCarveEnv? ops stemId.getId.toString elfBytesConstE cfg.entries with
  | some env =>
    return mkApp4 (mkConst ops.hdrEqOfFastBytesEq)
      (mkConst cfg.hdrBytesConst) elfBytesConstE
      (mkNatLit (64 + 56 * cfg.ePhnum)) env.hhdrBeqProof
  | none => return mkEqReflByteList (mkConst cfg.hdrBytesConst)

def elabStaticCarveBuildProofCore (ops : StaticCarveMetaOps)
    (stemId cfgId elfBytesT hdrEqT imgT inputsT s0T : Ident) (s0MemT : Term)
    (hparseT hloadT : Ident) (maskedPlId? : Option Ident) (deadListT? : Option Term) :
    Term.TermElabM Expr := do
  let cfgName ← realizeGlobalConstNoOverload cfgId
  let cfg ← decodeStaticConfigExpr cfgName
  let elfBytesE ← Term.elabTerm elfBytesT none
  let fenv? ← lookupFastCarveEnv? ops stemId.getId.toString elfBytesE cfg.entries
  let hdrEqE ← Term.elabTerm hdrEqT none
  let imgE ← Term.elabTerm imgT none
  let inputsE ← Term.elabTerm inputsT none
  let s0E ← Term.elabTerm s0T none
  let s0MemE ← Term.elabTerm s0MemT none
  let hparseE ← Term.elabTerm hparseT none
  let hloadE ← Term.elabTerm hloadT none
  let maskedPl? ← match maskedPlId?, deadListT? with
    | some plId, some deadT =>
      let plName ← realizeGlobalConstNoOverload plId
      let listStringTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
      let deadE ← Term.elabTermEnsuringType deadT (some listStringTy)
      Term.synthesizeSyntheticMVarsNoPostponing
      let deadE' ← instantiateMVars deadE
      let deadInfo? ← ops.buildDeadBytesList? deadE'
      Pure.pure (some (deadE', mkConst plName, deadInfo?))
    | _, _ => Pure.pure none
  let boundVal := ops.stackBaseMinVal
  let boundE := mkConst ops.stackBaseMin
  if cfg.entries.isEmpty then
    return mkApp2 (mkConst ops.carveRootEmpty) s0MemE boundE
  let root ← buildCarveTreeCore ops cfg fenv? elfBytesE hdrEqE imgE inputsE s0E s0MemE hparseE hloadE
    0 cfg.entries.size 0 boundVal maskedPl?
  match root with
  | .both p _ w prf =>
    return mkAppN (mkConst ops.carveRootBoth) #[s0MemE, boundE, p, w, prf]
  | .pers p _ prf =>
    return mkAppN (mkConst ops.carveRootPers) #[s0MemE, boundE, p, prf]
  | .rw w prf =>
    return mkAppN (mkConst ops.carveRootRw) #[s0MemE, boundE, w, prf]

/-- Syntax-level callbacks supplied by an ISA frontend (`StaticCarve.lean`) to `elabStaticCarveCmdCore`
    so the core driver remains 100% free of ISA-specific syntax quotations. -/
structure StaticCarveCmdHooks where
  mkBv64Term : Nat → CommandElabM Term
  mkPropTerm : Nat → Ident → Option Ident → CommandElabM Term
  mkIntervalsTerm : Ident → CommandElabM Term
  mkDescConstTerm : Ident → CommandElabM Term
  mkSliceTreeTerm : Nat → Ident → CommandElabM Term
  mkHdrEqTerm : Ident → Ident → Ident → CommandElabM Term
  mkExactReflTrueTac : CommandElabM (TSyntax `tactic)
  mkFastPlTac : CommandElabM (TSyntax `tactic)
  emitParseOk : Ident → Ident → Ident → DecodedStaticConfig → TSyntax `num → CommandElabM Unit
  emitCarveAndWorldInit :
    Ident → Ident → Ident → Ident → Ident → Ident → DecodedStaticConfig →
    Option (Ident × Syntax.TSepArray `term ",") → TSyntax `num → CommandElabM Unit
  emitExtractHelpers : Ident → Ident → Ident → CommandElabM Unit

/-- ISA-parameterized `elab_static_carve` command elaborator driver. -/
def elabStaticCarveCmdCore (ops : StaticCarveMetaOps) (hooks : StaticCarveCmdHooks)
    (stemId elfBytesId cfgId : Ident)
    (deadTerms? : Option (Syntax.TSepArray `term ",")) : CommandElabM Unit := do
  let stemStr := stemId.getId.toString
  let upperStem := capitalizeIdentStem stemStr
  let (elfBytesName, cfgConstName, cfg, elfBytesOpt) ← liftTermElabM do
    let elfName ← realizeGlobalConstNoOverloadWithInfo elfBytesId
    let cfgName ← realizeGlobalConstNoOverloadWithInfo cfgId
    let decoded ← decodeStaticConfigExpr cfgName
    validateSortedStaticEntries ops.stackBaseMinVal decoded.entries
    if let some deadTerms := deadTerms? then
      validateMaskedSyms ops deadTerms.getElems decoded.entries
    let bytesOpt ← match decoded.elfRelPath with
      | some rel =>
        let path ← resolveStaticElfPath cfgName rel decoded.elfFileSize
        let bs ← IO.FS.readBinFile path
        Pure.pure (some bs)
      | none => Pure.pure none
    Pure.pure (elfName, cfgName, decoded, bytesOpt)
  let elfRef := mkIdentFrom elfBytesId elfBytesName
  let cfgRef := mkIdentFrom cfgId cfgConstName
  let isPublicScope := (← getScope).isPublic
  let outerOpts ← getOptions
  let recDepthLit (floor : Nat) : TSyntax `num :=
    Syntax.mkNumLit (toString (maxRecDepthWithFloor outerOpts floor))
  let recDepth200k := recDepthLit 200000
  let recDepth100k := recDepthLit 100000
  let exactReflTac ← hooks.mkExactReflTrueTac

  -- 0. Optional dead-symbol masked placement `<stem>Pl` and `<stem>Pl_masked_zero`
  let plRef? : Option (Ident × Syntax.TSepArray `term ",") ← match deadTerms? with
    | none => Pure.pure none
    | some deadTerms =>
      let curNs ← getCurrNamespace
      let plSimple := Name.mkSimple s!"{stemStr}Pl"
      let plFull := curNs ++ plSimple
      let env ← getEnv
      if env.contains plFull || env.contains (Lean.mkPrivateName env plFull) then
        throwError "elab_static_carve: masking emits `{plSimple}`, which already exists in the current namespace; choose a distinct stem"
      let plId := mkIdentFrom stemId plSimple
      let origPlRef := mkIdentFrom cfgId cfg.placementConst
      let fastPlTac ← hooks.mkFastPlTac
      if isPublicScope then
        elabCommand (← `(command|
          @[expose] def $plId : AtomSep.ObjLink.LinkPlacement :=
            AtomSep.ObjLink.maskDeadSyms $origPlRef [$deadTerms,*]
        ))
      else
        elabCommand (← `(command|
          def $plId : AtomSep.ObjLink.LinkPlacement :=
            AtomSep.ObjLink.maskDeadSyms $origPlRef [$deadTerms,*]
        ))
      let plMaskedZeroId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}Pl_masked_zero")
      elabCommand (← `(command|
        theorem $plMaskedZeroId (s : String)
            (hs : ([$deadTerms,*] : List String).contains s = true := by $fastPlTac:tactic) :
            ($plId).symAddr s = 0#64 :=
          AtomSep.ObjLink.maskDeadSyms_symAddr_of_mem $origPlRef [$deadTerms,*] s hs
      ))
      Pure.pure (some (plId, deadTerms))

  -- 1. Symbol-table-free `FastElfDesc` + single-pass `SliceTree` kernel certificates
  match elfBytesOpt with
  | some bs =>
    let some desc := computeFastElfDescFor ops.eMachine bs
      | throwError "elab_static_carve: ELF binary failed fast header/segment pre-check"
    if desc.entry.toNat != cfg.entryVaddrNat ||
       desc.phdrVaddr.toNat != cfg.phdrVaddrNat ||
       desc.phnum != cfg.ePhnum then
      throwError "elab_static_carve: StaticElfConfig header scalars do not match ELF binary"
    let descExpr := fastElfDescToExpr desc
    let runs := buildSliceRuns cfg.entries
    liftTermElabM do
      let env ← getEnv
      let ns ← getCurrNamespace
      let nms := mkPrivateFastDeclNames env ns stemStr
      let descTy := mkConst ``FastElfCore.FastElfDesc
      Lean.withExporting (isExporting := false) do
        addDecl (.defnDecl (Lean.mkDefinitionValEx nms.descNm [] descTy descExpr
          (.regular 0) .safe [nms.descNm]))
    let hdescOkId := mkIdentFrom stemId (Name.mkSimple s!"__{stemStr}_fast_desc_ok")
    let fastCheckRef := mkIdentFrom stemId ops.fastCheckElfDesc
    let descConstT ← hooks.mkDescConstTerm stemId
    elabCommand (← `(command|
      set_option maxRecDepth $recDepth200k in
      private theorem $hdescOkId:ident :
          $fastCheckRef $elfRef:ident $descConstT = true := by
        $exactReflTac:tactic
    ))
    let hhdrBeqId := mkIdentFrom stemId (Name.mkSimple s!"__{stemStr}_hdr_beq_ok")
    let hdrConstRef0 := mkIdentFrom cfgId cfg.hdrBytesConst
    let hdrLenLit := Syntax.mkNumLit (toString (64 + 56 * cfg.ePhnum))
    elabCommand (← `(command|
      set_option maxRecDepth $recDepth200k in
      private theorem $hhdrBeqId:ident :
          FastElfCore.fastBytesEq $hdrConstRef0:ident
            (FastElfCore.fastTake $hdrLenLit:num $elfRef:ident) = true := by
        $exactReflTac:tactic
    ))
    let checkSliceTreeRef := mkIdentFrom stemId ops.checkSliceTree
    let allSlicesMatchRef := mkIdentFrom stemId ops.allSlicesMatch
    let checkSliceTreeSoundRef := mkIdentFrom stemId ops.checkSliceTreeSound
    for runIdx in [0:runs.size] do
      let okId := mkIdentFrom stemId (Name.mkSimple s!"__{stemStr}_slice_tree_{runIdx}_ok")
      let matchId := mkIdentFrom stemId (Name.mkSimple s!"__{stemStr}_slice_tree_{runIdx}_match")
      let sliceTreeT ← hooks.mkSliceTreeTerm runIdx cfgRef
      elabCommand (← `(command|
        set_option maxRecDepth $recDepth200k in
        private theorem $okId:ident :
            $checkSliceTreeRef $elfRef:ident $sliceTreeT = true := by
          $exactReflTac:tactic
      ))
      elabCommand (← `(command|
        private theorem $matchId:ident :
            $allSlicesMatchRef $elfRef:ident $sliceTreeT :=
          $checkSliceTreeSoundRef $okId:ident
      ))
  | none => Pure.pure ()

  hooks.emitParseOk stemId elfRef cfgRef cfg recDepth200k

  -- 2. Linear `O(N)` `sortedIntervalsOk` witness + shared header-slice equality
  let ivsOkId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_intervals_ok")
  let stackBaseMinRef := mkIdentFrom stemId ops.stackBaseMin
  let intervalsT ← hooks.mkIntervalsTerm cfgRef
  elabCommand (← `(command|
    set_option maxRecDepth $recDepth100k in
    private theorem $ivsOkId :
        AtomSep.ObjLink.sortedIntervalsOk $stackBaseMinRef $intervalsT = true :=
      by $exactReflTac:tactic
  ))

  let hdrEqId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_hdr_eq")
  let hdrConstRef := mkIdentFrom cfgId cfg.hdrBytesConst
  let phnumLit := Syntax.mkNumLit (toString cfg.ePhnum)
  let hdrEqT ← hooks.mkHdrEqTerm stemId elfRef cfgRef
  elabCommand (← `(command|
    set_option maxRecDepth $recDepth100k in
    private theorem $hdrEqId :
        $hdrConstRef = List.take (64 + 56 * $phnumLit) $elfRef :=
      $hdrEqT
  ))

  -- 3. Balanced `<stem>LoadedCtx` (+ persistence instance) and `<stem>WritableInit`
  let loadedCtxId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}LoadedCtx")
  let persInstId := mkIdentFrom stemId (Name.mkSimple s!"instSepPersistent{upperStem}LoadedCtx")
  let writableInitId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}WritableInit")
  let propTyRef := mkIdentFrom stemId ops.propTy
  let persClassRef := mkIdentFrom stemId ops.sepPersistent
  let plIdOpt := plRef?.map Prod.fst
  let loadedPropT ← hooks.mkPropTerm 0 cfgRef plIdOpt
  let persInstT ← hooks.mkPropTerm 1 cfgRef plIdOpt
  let writablePropT ← hooks.mkPropTerm 2 cfgRef plIdOpt
  if isPublicScope then
    elabCommand (← `(command|
      @[expose] def $loadedCtxId : $propTyRef :=
        $loadedPropT
    ))
  else
    elabCommand (← `(command|
      def $loadedCtxId : $propTyRef :=
        $loadedPropT
    ))
  elabCommand (← `(command|
    instance $persInstId:ident : $persClassRef $loadedCtxId :=
      $persInstT
  ))
  if isPublicScope then
    elabCommand (← `(command|
      @[expose] def $writableInitId : $propTyRef :=
        $writablePropT
    ))
  else
    elabCommand (← `(command|
      def $writableInitId : $propTyRef :=
        $writablePropT
    ))

  -- 4. Binary-tree `<stem>_carve_static` and `<stem>_world_init{,_at}`
  let maxAtomSz := cfg.entries.foldl (fun m e => max m e.size) 0
  let carveRecDepth := recDepthLit (max 200000 (maxAtomSz * 8 + 65536))
  hooks.emitCarveAndWorldInit stemId elfRef cfgRef hdrEqId loadedCtxId writableInitId
    cfg plRef? carveRecDepth

  -- 5. Optional `<stem>PhdrVaddr`, `<stem>PhdrBytes` alias, `<stem>PhdrBytes_length`,
  --    and `<stem>PhdrBytes_no_pt_tls`
  let curNs ← getCurrNamespace
  let phdrVaddrFull := curNs ++ Name.mkSimple s!"{stemStr}PhdrVaddr"
  if !(← getEnv).contains phdrVaddrFull &&
      !(← getEnv).contains (Lean.mkPrivateName (← getEnv) phdrVaddrFull) then
    let phdrVaddrId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}PhdrVaddr")
    let phdrBv64T ← hooks.mkBv64Term cfg.phdrVaddrNat
    if isPublicScope then
      elabCommand (← `(command|
        @[expose] def $phdrVaddrId : BitVec 64 := $phdrBv64T
      ))
    else
      elabCommand (← `(command|
        def $phdrVaddrId : BitVec 64 := $phdrBv64T
      ))
  if let some phdrConst := cfg.phdrBytesConst? then
    let phdrRef := mkIdentFrom cfgId phdrConst
    let phdrAliasSimple := Name.mkSimple s!"{stemStr}PhdrBytes"
    let phdrAliasFull := curNs ++ phdrAliasSimple
    if phdrConst != phdrAliasFull &&
        !(← getEnv).contains phdrAliasFull &&
        !(← getEnv).contains (Lean.mkPrivateName (← getEnv) phdrAliasFull) then
      let phdrAliasId := mkIdentFrom stemId phdrAliasSimple
      if isPublicScope then
        elabCommand (← `(command|
          @[expose] abbrev $phdrAliasId : List (BitVec 8) := $phdrRef
        ))
      else
        elabCommand (← `(command|
          abbrev $phdrAliasId : List (BitVec 8) := $phdrRef
        ))
    let phdrLenId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}PhdrBytes_length")
    elabCommand (← `(command|
      set_option maxRecDepth $recDepth100k in
      theorem $phdrLenId : List.length $phdrRef = 56 * $phnumLit :=
        Eq.refl (56 * $phnumLit)
    ))
    let noPtTlsOk ← match elfBytesOpt with
      | some bs =>
        Pure.pure <| Id.run do
          if bs.size < 64 + 56 * cfg.ePhnum then return false
          for i in [0:cfg.ePhnum] do
            if baReadU32LE bs (64 + 56 * i) == 7 then return false
          return true
      | none =>
        liftTermElabM do
          try
            withOptions (fun o => Lean.maxRecDepth.set o (maxRecDepthWithFloor o 100000)) do
              let chk := mkApp2 (mkConst ops.checkNoPtTls)
                (mkConst phdrConst) (mkNatLit cfg.ePhnum)
              withNewMCtxDepth (isDefEq chk (mkConst ``Bool.true))
          catch _ =>
            Pure.pure false
    if noPtTlsOk then
      let noTlsId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}PhdrBytes_no_pt_tls")
      let word32Ref := mkIdentFrom stemId ops.word32OfBytesLE
      let phdrNoTlsRef := mkIdentFrom stemId ops.phdrNoPtTlsOfBool
      elabCommand (← `(command|
        set_option maxRecDepth $recDepth100k in
        theorem $noTlsId :
            ∀ i < $phnumLit, $word32Ref $phdrRef (56 * i) ≠ 7#32 :=
          @$phdrNoTlsRef $phdrRef $phnumLit (Eq.refl true)
      ))

  -- 6. `<stem>LoadedCtx_extract` and `<stem>WritableInit_extract`
  hooks.emitExtractHelpers stemId loadedCtxId writableInitId

end StaticCarveCore

end
