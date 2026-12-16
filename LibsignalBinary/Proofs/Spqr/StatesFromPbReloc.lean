/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.IPM
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase

/-!
# SPQR v1.6.0 `States::from_pb` Pointer-Independent Byte Relocation (`StatesFromPbReloc`)

Unpack and repack combinators decoupling in-memory byte slices (`ptsTo`) from heap block ownership
for `PolyEncoderTag64Own`, `PolyEncoderOwn`, `PolyDecoderOwn`, `ProtoPolyEncoderOwn`, and
`ProtoPolyDecoderOwn` across unaligned stack/sret byte shuffles in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbReloc

open Arm64
open AtomSep (SepProp Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_intro pure_elim pure_sepConj_elim_left pure_sepConj_intro_left assert_pure_left
  ptsTo_nil ptsTo_append ptsTo_va_bound sepConj_elim_right)
open CryptoVerification.LibsignalSpqrV1 (Poly SortedSetPt PolyEncoder ProtoPolynomialEncoder
  PolyDecoder ProtoPolynomialDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  PolyOwn PolySliceOwn PolyEncoderOwn ProtoPolyEncoderOwn SortedSetPtOwn SortedSetSliceOwn
  PolyDecoderOwn ProtoPolyDecoderOwn gf16ListLeBytes ptListLeBytes)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (add_ofNat_bound pointSliceOwn_eq_polySliceOwn
  leBytes64_length ptsTo_leBytes64_pair)

/-! ## 1. Generic `SpqrFlatVecOwn` & Slice Relocation (`PolySliceOwn`, `SortedSetSliceOwn`) -/

/-- Pointer-independent heap ownership of a single `SpqrFlatVecOwn` (`24` B header `hdrBs`). -/
@[expose] def FlatVecHeap (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (elemBytes hdrBs : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    let len := elemBytes.length / elemSize
    ⌜hdrBs = leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len)) ∧
      elemBytes.length = len * elemSize ∧
      len ≤ cap ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % elemAlign = 0 ∧
      bufPtr.toNat + cap * elemSize ≤ 2 ^ 64⌝ ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full elemBytes ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize) ∗
       block bufPtr (cap * elemSize))

private theorem flatVec_hdr_pts (ptr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (len : Nat) :
    ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap) ++
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len))) =
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 len)) := by
  rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
    show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl]; rfl

theorem unpack_flatVec (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (ptr : BitVec 64) (elemBytes : List (BitVec 8)) :
    SpqrFlatVecOwn block elemSize elemAlign ptr .full elemBytes ⊢
      ∃ₛ hdrBs : List (BitVec 8),
        ⌜hdrBs.length = 24⌝ ∗ ptsTo ptr .full hdrBs ∗
        FlatVecHeap block elemSize elemAlign elemBytes hdrBs := by
  unfold SpqrFlatVecOwn FlatVecHeap
  dsimp only; simp only [↓reduceIte]
  iStart as ⟨%cap, %bufPtr, %hp, h0, h1, h2, hbuf⟩
  rcases hp with ⟨_, hmul, hle, hc63, hcsz, hne, hal, hbnd⟩
  set hdrBs := leBytes64 (BitVec.ofNat 64 cap) ++
    (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 (elemBytes.length / elemSize)))
  iExists hdrBs; iSplitL []; · iPureIntro; simp [hdrBs]
  iSplitL [h0 h1 h2]
  · rw [flatVec_hdr_pts]; iFrame!
  · iExists cap; iExists bufPtr
    iSplitL []; · iPureIntro; exact ⟨rfl, hmul, hle, hc63, hcsz, hne, hal, hbnd⟩
    iExact hbuf

theorem repack_flatVec (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (dst : BitVec 64) (elemBytes hdrBs : List (BitVec 8))
    (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo dst .full hdrBs ∗ FlatVecHeap block elemSize elemAlign elemBytes hdrBs) ⊢
      SpqrFlatVecOwn block elemSize elemAlign dst .full elemBytes := by
  unfold FlatVecHeap SpqrFlatVecOwn
  dsimp only; simp only [↓reduceIte]
  iStart as [hpts ⟨%cap, %bufPtr, %hp, hbuf⟩]
  rcases hp with ⟨rfl, hmul, hle, hc63, hcsz, hne, hal, hbnd⟩
  iDestruct (Entails.of_eq (flatVec_hdr_pts dst cap bufPtr (elemBytes.length / elemSize))) with [hpts] as [h0 [h1 h2]]
  iExists cap; iExists bufPtr
  iSplitL []; · iPureIntro; exact ⟨hdst, hmul, hle, hc63, hcsz, hne, hal, hbnd⟩
  iFrame!

/-- Pointer-independent heap ownership for a slice of `SpqrFlatVecOwn` headers (`24 * items.length` B). -/
@[expose] def FlatSliceHeap (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) : List (List (BitVec 8)) → List (BitVec 8) → SepProp
  | [], bs => ⌜bs = []⌝
  | e :: es, bs =>
    FlatVecHeap block elemSize elemAlign e (bs.take 24) ∗
    FlatSliceHeap block elemSize elemAlign es (bs.drop 24)

private theorem unpack_flatSlice_step {ptr : BitVec 64} {b0 bRest : List (BitVec 8)}
    (hb0 : b0.length = 24) :
    (ptsTo ptr .full b0 ∗ ptsTo (ptr + 24#64) .full bRest) ⊢
      ⌜b0.length + bRest.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full (b0 ++ bRest) := by
  have hva : (ptsTo ptr .full b0 ∗ ptsTo (ptr + 24#64) .full bRest) ⊢
      ⌜b0.length + bRest.length ≤ 2 ^ 64⌝ := by
    by_cases h0 : bRest = []
    · subst h0; exact pure_intro (by simp [hb0])
    · refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (ptsTo_va_bound h0) ?_)
      exact pure_elim fun h => pure_intro (by have : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl; omega)
  refine Entails.trans (assert_pure_left hva) (pure_sepConj_elim_left fun hlen64 => ?_)
  have hm : ptsTo ptr .full (b0 ++ bRest) = (ptsTo ptr .full b0 ∗ ptsTo (ptr + 24#64) .full bRest) := by
    rw [ptsTo_append hlen64, hb0]
  rw [← hm]; exact pure_sepConj_intro_left hlen64 Entails.rfl

private theorem unpack_flatSlice_cons (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (ptr : BitVec 64)
    (e : List (BitVec 8)) (es : List (List (BitVec 8))) :
    ((∃ₛ b0, ⌜b0.length = 24⌝ ∗ ptsTo ptr .full b0 ∗ FlatVecHeap block elemSize elemAlign e b0) ∗
      (∃ₛ br, ⌜br.length = 24 * es.length⌝ ∗ ptsTo (ptr + 24#64) .full br ∗
        FlatSliceHeap block elemSize elemAlign es br)) ⊢
      ∃ₛ bs : List (BitVec 8), ⌜bs.length = 24 * (es.length + 1)⌝ ∗ ptsTo ptr .full bs ∗
        FlatSliceHeap block elemSize elemAlign (e :: es) bs := by
  iStart as [⟨%b0, %hb0, hp0, hf0⟩ ⟨%br, %hbr, hpr, hfr⟩]
  iDestruct (unpack_flatSlice_step hb0) with [hp0 hpr] as [%hlen64 hp]
  iExists (b0 ++ br); iSplitL []; · iPureIntro; simp [hb0, hbr]; omega
  have ht : (b0 ++ br).take 24 = b0 := by simp [List.take_append_of_le_length (Nat.le_of_eq hb0.symm), hb0]
  have hd : (b0 ++ br).drop 24 = br := by simp [List.drop_append_of_le_length (Nat.le_of_eq hb0.symm), hb0]
  simp only [FlatSliceHeap, ht, hd]
  iFrame!

private theorem repack_flatSlice_split (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (dst : BitVec 64) (e : List (BitVec 8))
    (es : List (List (BitVec 8))) (bs : List (BitVec 8))
    (hdst : dst.toNat + 24 * (es.length + 1) ≤ 2 ^ 64) (hlen : bs.length = 24 * (es.length + 1)) :
    (ptsTo dst .full bs ∗ FlatSliceHeap block elemSize elemAlign (e :: es) bs) ⊢
      SpqrFlatVecOwn block elemSize elemAlign dst .full e ∗
      (ptsTo (dst + 24#64) .full (bs.drop 24) ∗
        FlatSliceHeap block elemSize elemAlign es (bs.drop 24)) := by
  have ht24 : (bs.take 24).length = 24 := by simp [List.length_take]; omega
  have hd_len : (bs.drop 24).length = 24 * es.length := by simp [List.length_drop]; omega
  have hsplit : ptsTo dst .full bs =
      (ptsTo dst .full (bs.take 24) ∗ ptsTo (dst + 24#64) .full (bs.drop 24)) := by
    conv_lhs => rw [← List.take_append_drop 24 bs]
    rw [ptsTo_append (by rw [ht24, hd_len]; omega), ht24]
  rw [hsplit]; simp only [FlatSliceHeap]
  iStart as [[hp0 hpr] [hf0 hfr]]
  iSplitL [hp0 hf0]
  · iApply (repack_flatVec block elemSize elemAlign dst e (bs.take 24) (by omega)); iFrame!
  · iFrame!

private theorem dst_add24_bound {dst : BitVec 64} {k : Nat}
    (hdst : dst.toNat + 24 * (k + 1) ≤ 2 ^ 64) :
    (dst + 24#64).toNat + 24 * k ≤ 2 ^ 64 := by
  by_cases hk : k = 0
  · simp [hk]; omega
  · rw [BitVec.toNat_add_of_lt (by change dst.toNat + 24 < 2 ^ 64; omega)]
    change dst.toNat + 24 + 24 * k ≤ 2 ^ 64; omega

theorem unpack_polySlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (ps : List Poly) (ptr : BitVec 64),
      PolySliceOwn block ptr .full ps ⊢
        ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = 24 * ps.length⌝ ∗ ptsTo ptr .full bs ∗
          FlatSliceHeap block 2 2 (ps.map fun p => gf16ListLeBytes p.coefficients) bs
  | [], ptr => by
    dsimp only [PolySliceOwn, List.map_nil, FlatSliceHeap]
    refine Entails.trans ?_ (sepExists_intro _ [])
    rw [ptsTo_nil]; exact pure_sepConj_intro_left rfl (by rw [emp_sepConj]; exact pure_intro rfl)
  | p :: ps, ptr => by
    dsimp only [PolySliceOwn, PolyOwn, List.map_cons]
    refine Entails.trans
      (sepConj_mono (unpack_flatVec block 2 2 ptr _) (unpack_polySlice block ps (ptr + 24#64))) ?_
    simpa [List.length_map] using
      unpack_flatSlice_cons block 2 2 ptr (gf16ListLeBytes p.coefficients)
        (ps.map fun p => gf16ListLeBytes p.coefficients)

theorem repack_polySlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (ps : List Poly) (dst : BitVec 64) (bs : List (BitVec 8)),
      dst.toNat + 24 * ps.length ≤ 2 ^ 64 → bs.length = 24 * ps.length →
      (ptsTo dst .full bs ∗ FlatSliceHeap block 2 2 (ps.map fun p => gf16ListLeBytes p.coefficients) bs) ⊢
        PolySliceOwn block dst .full ps
  | [], dst, bs, _, hlen => by
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hbs; dsimp only [PolySliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact pure_elim fun _ => Entails.rfl
  | p :: ps, dst, bs, hdst, hlen => by
    dsimp only [PolySliceOwn, PolyOwn, List.map_cons]
    have hsp := repack_flatSlice_split block 2 2 dst (gf16ListLeBytes p.coefficients)
      (ps.map fun p => gf16ListLeBytes p.coefficients) bs (by simpa using hdst) (by simpa using hlen)
    exact Entails.trans hsp (sepConj_mono_right _ (repack_polySlice block ps (dst + 24#64)
      (bs.drop 24) (dst_add24_bound hdst) (by simp [List.length_drop, hlen]; omega)))

theorem unpack_sortedSetSlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (ss : List SortedSetPt) (ptr : BitVec 64),
      SortedSetSliceOwn block ptr .full ss ⊢
        ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = 24 * ss.length⌝ ∗ ptsTo ptr .full bs ∗
          FlatSliceHeap block 4 2 (ss.map fun s => ptListLeBytes s.vec) bs
  | [], ptr => by
    dsimp only [SortedSetSliceOwn, List.map_nil, FlatSliceHeap]
    refine Entails.trans ?_ (sepExists_intro _ [])
    rw [ptsTo_nil]; exact pure_sepConj_intro_left rfl (by rw [emp_sepConj]; exact pure_intro rfl)
  | s :: ss, ptr => by
    dsimp only [SortedSetSliceOwn, SortedSetPtOwn, List.map_cons]
    refine Entails.trans
      (sepConj_mono (unpack_flatVec block 4 2 ptr _) (unpack_sortedSetSlice block ss (ptr + 24#64))) ?_
    simpa [List.length_map] using
      unpack_flatSlice_cons block 4 2 ptr (ptListLeBytes s.vec)
        (ss.map fun s => ptListLeBytes s.vec)

theorem repack_sortedSetSlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (ss : List SortedSetPt) (dst : BitVec 64) (bs : List (BitVec 8)),
      dst.toNat + 24 * ss.length ≤ 2 ^ 64 → bs.length = 24 * ss.length →
      (ptsTo dst .full bs ∗ FlatSliceHeap block 4 2 (ss.map fun s => ptListLeBytes s.vec) bs) ⊢
        SortedSetSliceOwn block dst .full ss
  | [], dst, bs, _, hlen => by
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hbs; dsimp only [SortedSetSliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact pure_elim fun _ => Entails.rfl
  | s :: ss, dst, bs, hdst, hlen => by
    dsimp only [SortedSetSliceOwn, SortedSetPtOwn, List.map_cons]
    have hsp := repack_flatSlice_split block 4 2 dst (ptListLeBytes s.vec)
      (ss.map fun s => ptListLeBytes s.vec) bs (by simpa using hdst) (by simpa using hlen)
    exact Entails.trans hsp (sepConj_mono_right _ (repack_sortedSetSlice block ss (dst + 24#64)
      (bs.drop 24) (dst_add24_bound hdst) (by simp [List.length_drop, hlen]; omega)))

/-! ## 2. `PolyEncoder` & `PolyDecoder` Byte Relocation (`0x190 = 400` B) -/

@[expose] def polyEncTag64 (enc : PolyEncoder) : BitVec 64 :=
  match enc.s with | .points _ => 0#64 | .polys _ => 1#64

@[expose] def polyEncTag32 (enc : PolyEncoder) : BitVec 32 :=
  match enc.s with | .points _ => 0#32 | .polys _ => 1#32

@[expose] def polyEncPolys (enc : PolyEncoder) : List Poly :=
  match enc.s with
  | .points pts => pts.map fun pt => { coefficients := pt.value }
  | .polys polys => polys

/-- Pointer-independent heap ownership for bytes `+0x08..+0x18c` (`388` B: `16` `Poly`s + `idx : u32`)
of `enc : PolyEncoder`. -/
@[expose] def PolyEncCoreHeap (block : BitVec 64 → Nat → SepProp)
    (enc : PolyEncoder) (core388 : List (BitVec 8)) : SepProp :=
  ⌜(polyEncPolys enc).length = 16 ∧ core388.drop 384 = leBytes32 enc.idx⌝ ∗
  FlatSliceHeap block 2 2 ((polyEncPolys enc).map fun p => gf16ListLeBytes p.coefficients)
    (core388.take 384)

theorem unpack_polyEncoderTag64 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ core388 pad4 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ core388.length = 388 ∧ pad4.length = 4⌝ ∗
        ptsToU64 ptr .full (polyEncTag64 enc) ∗
        ptsTo (ptr + 8#64) .full core388 ∗
        ptsTo (ptr + 0x18c#64) .full pad4 ∗
        PolyEncCoreHeap block enc core388 := by
  unfold PolyEncoderTag64Own PolyEncCoreHeap
  iStart as ⟨%pad1, %hp, hidx, hpad1, hsl⟩
  have hnorm : (match enc.s with
      | .points pts => ⌜pts.length = 16⌝ ∗ ptsToU64 ptr .full 0#64 ∗ Defs.PointSliceOwn block (ptr + 8#64) .full pts
      | .polys polys => ⌜polys.length = 16⌝ ∗ ptsToU64 ptr .full 1#64 ∗ PolySliceOwn block (ptr + 8#64) .full polys) ⊢
      ⌜(polyEncPolys enc).length = 16⌝ ∗ ptsToU64 ptr .full (polyEncTag64 enc) ∗
      PolySliceOwn block (ptr + 8#64) .full (polyEncPolys enc) := by
    cases hs : enc.s with
    | points pts =>
      simp only [polyEncPolys, polyEncTag64, hs]; rw [pointSliceOwn_eq_polySliceOwn]
      iStart as [%h16 hrest]; iSplitL []; · iPureIntro; simp [h16]
      iExact hrest
    | polys polys => simp only [polyEncPolys, polyEncTag64, hs]; exact Entails.rfl
  iDestruct (hnorm) with [hsl] as [%h16 [htag hps]]
  iDestruct (unpack_polySlice block (polyEncPolys enc) (ptr + 8#64)) with [hps] as ⟨%sBs, %hsBs, hpts, hfh⟩
  have hs384 : sBs.length = 384 := by rw [hsBs, h16]
  have hm : ptsTo (ptr + 8#64) .full (sBs ++ leBytes32 enc.idx) =
      (ptsTo (ptr + 8#64) .full sBs ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx) := by
    rw [ptsTo_append (by simp [hs384]), hs384,
      show (ptr + 8#64) + BitVec.ofNat 64 384 = ptr + 0x188#64 by rw [BitVec.add_assoc]; rfl]; rfl
  iExists (sBs ++ leBytes32 enc.idx); iExists pad1
  iSplitL []; · iPureIntro; exact ⟨hp.1, by simp [hs384], hp.2⟩
  iSplitL [htag]; · iExact htag
  iSplitL [hpts hidx]; · rw [hm]; iFrame!
  iSplitL [hpad1]; · iExact hpad1
  have ht : (sBs ++ leBytes32 enc.idx).take 384 = sBs := by
    simp [List.take_append_of_le_length (Nat.le_of_eq hs384.symm), hs384]
  have hd : (sBs ++ leBytes32 enc.idx).drop 384 = leBytes32 enc.idx := by
    simp [List.drop_append_of_le_length (Nat.le_of_eq hs384.symm), hs384]
  rw [ht, hd]
  iSplitL []; · iPureIntro; exact ⟨h16, rfl⟩
  iExact hfh

theorem extract_polySlice_from_core388 (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (enc : PolyEncoder) (core388 : List (BitVec 8))
    (hdst : dst.toNat + 0x184 ≤ 2 ^ 64) (hcore : core388.length = 388) :
    (ptsTo dst .full core388 ∗ PolyEncCoreHeap block enc core388) ⊢
      ⌜(polyEncPolys enc).length = 16⌝ ∗
      PolySliceOwn block dst .full (polyEncPolys enc) ∗
      ptsToU32 (dst + 0x180#64) .full enc.idx := by
  unfold PolyEncCoreHeap
  iStart as [hpts [%hp hfh]]
  rcases hp with ⟨h16, hd⟩
  have hsplit : core388 = core388.take 384 ++ leBytes32 enc.idx := by
    rw [← hd]; exact (List.take_append_drop 384 core388).symm
  have ht384 : (core388.take 384).length = 384 := by simp [List.length_take, hcore]
  have hsp : ptsTo dst .full core388 =
      (ptsTo dst .full (core388.take 384) ∗ ptsToU32 (dst + 0x180#64) .full enc.idx) := by
    conv_lhs => rw [hsplit]
    rw [ptsTo_append (by simp [ht384]), ht384]; rfl
  iDestruct (Entails.of_eq hsp) with [hpts] as [h384 hidx]
  iSplitL []; · iPureIntro; exact h16
  iSplitL [h384 hfh]
  · iApply (repack_polySlice block (polyEncPolys enc) dst (core388.take 384)
      (by rw [h16]; omega) (by rw [h16, ht384])); iFrame!
  · iExact hidx

theorem repack_polyEncoderTag64 (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64) (hcore : core388.length = 388) (hpad : pad4.length = 4) :
    (ptsToU64 dst .full (polyEncTag64 enc) ∗
      ptsTo (dst + 8#64) .full core388 ∗
      ptsTo (dst + 0x18c#64) .full pad4 ∗
      PolyEncCoreHeap block enc core388) ⊢
      PolyEncoderTag64Own block dst .full enc := by
  have hex := extract_polySlice_from_core388 block (dst + 8#64) enc core388
    (add_ofNat_bound hdst (by decide)) hcore
  rw [show (dst + 8#64) + 0x180#64 = dst + 0x188#64 by rw [BitVec.add_assoc]; rfl] at hex
  iStart as [htag [hcoreP [hpad4 hfh]]]
  iDestruct (hex) with [hcoreP hfh] as [%h16 [hps hidx]]
  unfold PolyEncoderTag64Own
  iExists pad4; iSplitL []; · iPureIntro; exact ⟨hdst, hpad⟩
  iSplitL [hidx]; · iExact hidx
  iSplitL [hpad4]; · iExact hpad4
  cases hs : enc.s with
  | points pts =>
    simp only [polyEncPolys, polyEncTag64, hs] at h16 ⊢
    rw [pointSliceOwn_eq_polySliceOwn]
    iSplitL []; · iPureIntro; simpa using h16
    iFrame!
  | polys polys =>
    simp only [polyEncPolys, polyEncTag64, hs] at h16 ⊢
    iSplitL []; · iPureIntro; exact h16
    iFrame!

theorem repack_polyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (enc : PolyEncoder) (pad0 core388 pad4 : List (BitVec 8))
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64)
    (hp0 : pad0.length = 4) (hcore : core388.length = 388) (hpad : pad4.length = 4) :
    (ptsToU32 dst .full (polyEncTag32 enc) ∗
      ptsTo (dst + 4#64) .full pad0 ∗
      ptsTo (dst + 8#64) .full core388 ∗
      ptsTo (dst + 0x18c#64) .full pad4 ∗
      PolyEncCoreHeap block enc core388) ⊢
      PolyEncoderOwn block dst .full enc := by
  have hex := extract_polySlice_from_core388 block (dst + 8#64) enc core388
    (add_ofNat_bound hdst (by decide)) hcore
  rw [show (dst + 8#64) + 0x180#64 = dst + 0x188#64 by rw [BitVec.add_assoc]; rfl] at hex
  iStart as [htag [hpad0 [hcoreP [hpad4 hfh]]]]
  iDestruct (hex) with [hcoreP hfh] as [%h16 [hps hidx]]
  unfold PolyEncoderOwn
  iExists pad0; iExists pad4; iSplitL []; · iPureIntro; exact ⟨hdst, hp0, hpad⟩
  iSplitL [hpad0]; · iExact hpad0
  iSplitL [hidx]; · iExact hidx
  iSplitL [hpad4]; · iExact hpad4
  cases hs : enc.s with
  | points pts =>
    simp only [polyEncPolys, polyEncTag32, hs] at h16 ⊢
    rw [pointSliceOwn_eq_polySliceOwn]
    iSplitL []; · iPureIntro; simpa using h16
    iFrame!
  | polys polys =>
    simp only [polyEncPolys, polyEncTag32, hs] at h16 ⊢
    iSplitL []; · iPureIntro; exact h16
    iFrame!

/-- Pointer-independent heap ownership for `dec : PolyDecoder` (`cap0` at `+0x00` + `376` B `mid376`
at `+0x08..+0x180`). -/
@[expose] def PolyDecCoreHeap (block : BitVec 64 → Nat → SepProp)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) : SepProp :=
  ⌜dec.pts.length = 16 ∧ dec.ptsNeeded < 2 ^ 64 ∧ cap0 < 2 ^ 63⌝ ∗
  FlatSliceHeap block 4 2 (dec.pts.map fun s => ptListLeBytes s.vec)
    (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376)

theorem unpack_polyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      ∃ₛ cap0 : Nat, ∃ₛ mid376 pad7 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧ mid376.length = 376 ∧ pad7.length = 7⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
        ptsTo (ptr + 8#64) .full mid376 ∗
        ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo (ptr + 0x189#64) .full pad7 ∗
        PolyDecCoreHeap block dec cap0 mid376 := by
  unfold PolyDecoderOwn PolyDecCoreHeap
  cases hpts : dec.pts with
  | nil =>
    iStart as ⟨%pad7, %hp, hrest⟩; exfalso; simp at hp
  | cons s0 sRest =>
    dsimp only [SortedSetSliceOwn, SortedSetPtOwn, SpqrFlatVecOwn]; simp only [↓reduceIte]
    iStart as ⟨%pad7, %hp, [⟨%cap0, %buf0, %h0, hc0, hb0, hl0, hbuf0⟩ hrest], hpn, hdone, hpad7⟩
    rcases hp with ⟨hbnd, h16, hpn64, hpad7_len⟩
    have hsRest : sRest.length = 15 := by simp at h16; omega
    rcases h0 with ⟨_, hmul0, hle0, hc0_63, hcsz0, hne0, hal0, hbnd0⟩
    iDestruct (unpack_sortedSetSlice block sRest (ptr + 24#64)) with [hrest] as ⟨%rBs, %hrBs, hrPts, hrHeap⟩
    have hr360 : rBs.length = 360 := by rw [hrBs, hsRest]
    set len0 := (ptListLeBytes s0.vec).length / 4
    set mid376 := (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0)) ++ rBs
    have hmid_pts : ptsTo (ptr + 8#64) .full mid376 =
        (ptsToU64 (ptr + 8#64) .full buf0 ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 len0) ∗
          ptsTo (ptr + 24#64) .full rBs) := by
      dsimp only [mid376]
      rw [ptsTo_append (by rw [hr360]; simp), show (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0)).length = 16 by simp,
        ptsTo_leBytes64_pair, show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl,
        show (ptr + 8#64) + BitVec.ofNat 64 16 = ptr + 24#64 by rw [BitVec.add_assoc]; rfl, sepConj_assoc]
    iExists cap0; iExists mid376; iExists pad7
    iSplitL []; · iPureIntro; exact ⟨hbnd, hc0_63, by simp [mid376, hr360], hpad7_len⟩
    iSplitL [hc0]; · iExact hc0
    iSplitL [hb0 hl0 hrPts]; · rw [hmid_pts]; iFrame!
    iSplitL [hpn]; · iExact hpn
    iSplitL [hdone]; · iExact hdone
    iSplitL [hpad7]; · iExact hpad7
    iSplitL []; · iPureIntro; exact ⟨by simp [hsRest], hpn64, hc0_63⟩
    have ha : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 =
        (leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0))) ++ rBs := by
      simp [mid376, List.append_assoc]
    have h24 : (leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0))).length = 24 := by simp
    have ht24 : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376).take 24 =
        leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0)) := by
      rw [ha, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hd24 : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376).drop 24 = rBs := by
      rw [ha, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    simp only [List.map_cons, FlatSliceHeap, ht24, hd24]
    iSplitL [hbuf0]
    · unfold FlatVecHeap; dsimp only; iExists cap0; iExists buf0
      iSplitL []; · iPureIntro; exact ⟨rfl, hmul0, hle0, hc0_63, hcsz0, hne0, hal0, hbnd0⟩
      iExact hbuf0
    · iExact hrHeap

theorem repack_polyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dec : PolyDecoder) (cap0 : Nat) (mid376 pad7 : List (BitVec 8))
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64) (hmid : mid376.length = 376) (hpad : pad7.length = 7) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
      ptsTo (dst + 8#64) .full mid376 ∗
      ptsToU64 (dst + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (dst + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (dst + 0x189#64) .full pad7 ∗
      PolyDecCoreHeap block dec cap0 mid376) ⊢
      PolyDecoderOwn block dst .full dec := by
  unfold PolyDecCoreHeap PolyDecoderOwn
  iStart as [hc0 [hmidP [hpn [hdone [hpad7 [%hp hfh]]]]]]
  rcases hp with ⟨h16, hpn64, _⟩
  have hm : (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗ ptsTo (dst + 8#64) .full mid376) =
      ptsTo dst .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376) := by
    rw [ptsTo_append (by rw [hmid]; simp), leBytes64_length]; rfl
  iExists pad7; iSplitL []; · iPureIntro; exact ⟨hdst, h16, hpn64, hpad⟩
  iSplitL [hc0 hmidP hfh]
  · iApply (repack_sortedSetSlice block dec.pts dst (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376)
      (by rw [h16]; omega) (by simp [hmid, h16]))
    rw [← hm]; iFrame!
  · iFrame!

/-! ## 3. `ProtoPolyEncoderOwn` (`0x38` B) & `ProtoPolyDecoderOwn` (`0x28` B) Relocation -/

/-- Pointer-independent heap ownership of `SpqrNestedByteVecOwn`. -/
@[expose] def NestedVecHeap (block : BitVec 64 → Nat → SepProp)
    (vecs : List (List (BitVec 8))) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
    bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
     block bufPtr (cap * 24))

/-- Pointer-independent heap ownership of `epb : ProtoPolynomialEncoder` (`cap0` at `+0x00`, `44` B
`mid44` at `+0x08..+0x34`). -/
@[expose] def ProtoPolyEncHeap (block : BitVec 64 → Nat → SepProp)
    (epb : ProtoPolynomialEncoder) (cap0 : Nat) (mid44 : List (BitVec 8)) : SepProp :=
  ∃ₛ buf0 : BitVec 64, ∃ₛ cap1 : Nat, ∃ₛ buf1 : BitVec 64,
    ⌜cap0 < 2 ^ 63 ∧
      mid44 = leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 epb.pts.length) ++
        leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 buf1 ++
        leBytes64 (BitVec.ofNat 64 epb.polys.length) ++ leBytes32 epb.idx⌝ ∗
    NestedVecHeap block epb.pts cap0 buf0 ∗
    NestedVecHeap block epb.polys cap1 buf1

private theorem protoEnc_mid44_pts (ptr buf0 buf1 : BitVec 64) (cap1 nPts nPolys : Nat) (idx : BitVec 32) :
    ptsTo (ptr + 8#64) .full
      (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 nPts) ++
        leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 buf1 ++
        leBytes64 (BitVec.ofNat 64 nPolys) ++ leBytes32 idx) =
      (ptsToU64 (ptr + 8#64) .full buf0 ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 nPts) ∗
        ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 ((ptr + 0x18#64) + 8#64) .full buf1 ∗
        ptsToU64 ((ptr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 nPolys) ∗
        ptsToU32 (ptr + 0x30#64) .full idx) := by
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
    ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
    ptsTo_append (by simp), leBytes64_length]
  simp only [BitVec.add_assoc]; rfl

theorem unpack_protoPolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (epb : ProtoPolynomialEncoder) :
    ProtoPolyEncoderOwn block ptr .full epb ⊢
      ∃ₛ cap0 : Nat, ∃ₛ mid44 pad4 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧ mid44.length = 44 ∧ pad4.length = 4⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
        ptsTo (ptr + 8#64) .full mid44 ∗
        ptsTo (ptr + 0x34#64) .full pad4 ∗
        ProtoPolyEncHeap block epb cap0 mid44 := by
  unfold ProtoPolyEncoderOwn SpqrNestedByteVecOwn ProtoPolyEncHeap NestedVecHeap
  simp only [↓reduceIte]
  iStart as ⟨%pad4, %hp, ⟨%cap0, %buf0, %h0, hc0, hb0, hl0, hbuf0⟩,
    ⟨%cap1, %buf1, %h1, hc1, hb1, hl1, hbuf1⟩, hidx, hpad4⟩
  set mid44 := leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 epb.pts.length) ++
    leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 buf1 ++
    leBytes64 (BitVec.ofNat 64 epb.polys.length) ++ leBytes32 epb.idx
  have hc0_63 : cap0 < 2 ^ 63 := by omega
  iExists cap0; iExists mid44; iExists pad4
  iSplitL []; · iPureIntro; exact ⟨hp.1, hc0_63, by simp [mid44], hp.2⟩
  iSplitL [hc0]; · iExact hc0
  iSplitL [hb0 hl0 hc1 hb1 hl1 hidx]; · rw [protoEnc_mid44_pts]; iFrame!
  iSplitL [hpad4]; · iExact hpad4
  iExists buf0; iExists cap1; iExists buf1
  iSplitL []; · iPureIntro; exact ⟨hc0_63, rfl⟩
  iSplitL [hbuf0]; · iSplitL []; · iPureIntro; exact h0.2
                     iExact hbuf0
  iSplitL []; · iPureIntro; exact h1.2
  iExact hbuf1

theorem repack_protoPolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : ProtoPolynomialEncoder) (cap0 : Nat) (mid44 pad4 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (hpad : pad4.length = 4) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
      ptsTo (dst + 8#64) .full mid44 ∗
      ptsTo (dst + 0x34#64) .full pad4 ∗
      ProtoPolyEncHeap block epb cap0 mid44) ⊢
      ProtoPolyEncoderOwn block dst .full epb := by
  unfold ProtoPolyEncHeap NestedVecHeap ProtoPolyEncoderOwn SpqrNestedByteVecOwn
  iStart as [hc0 [hmid [hpad4 ⟨%buf0, %cap1, %buf1, %hp, [%h0 hbuf0], [%h1 hbuf1]⟩]]]
  rcases hp with ⟨_, rfl⟩
  iDestruct (Entails.of_eq (protoEnc_mid44_pts dst buf0 buf1 cap1 epb.pts.length epb.polys.length epb.idx))
    with [hmid] as [hb0 [hl0 [hc1 [hb1 [hl1 hidx]]]]]
  iExists pad4; iSplitL []; · iPureIntro; exact ⟨hdst, hpad⟩
  iSplitL [hc0 hb0 hl0 hbuf0]
  · iExists cap0; iExists buf0; simp only [↓reduceIte]
    iSplitL []; · iPureIntro; exact ⟨by omega, h0⟩
    iFrame!
  iSplitL [hc1 hb1 hl1 hbuf1]
  · iExists cap1; iExists buf1; simp only [↓reduceIte]
    iSplitL []; · iPureIntro; exact ⟨add_ofNat_bound hdst (by decide), h1⟩
    iFrame!
  iFrame!

/-- Pointer-independent heap ownership of `dpb : ProtoPolynomialDecoder` (`cap0` at `+0x00`, `25` B
`mid25` at `+0x08..+0x21`). -/
@[expose] def ProtoPolyDecHeap (block : BitVec 64 → Nat → SepProp)
    (dpb : ProtoPolynomialDecoder) (cap0 : Nat) (mid25 : List (BitVec 8)) : SepProp :=
  ∃ₛ buf0 : BitVec 64,
    ⌜cap0 < 2 ^ 63 ∧
      mid25 = leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
        leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys ++
        [if dpb.isComplete then 1#8 else 0#8]⌝ ∗
    NestedVecHeap block dpb.pts cap0 buf0

private theorem protoDec_mid25_pts (ptr buf0 : BitVec 64) (nPts : Nat)
    (ptsN polys : BitVec 32) (done : Bool) :
    ptsTo (ptr + 8#64) .full
      (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 nPts) ++
        leBytes32 ptsN ++ leBytes32 polys ++ [if done then 1#8 else 0#8]) =
      (ptsToU64 (ptr + 8#64) .full buf0 ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 nPts) ∗
        ptsToU32 (ptr + 0x18#64) .full ptsN ∗
        ptsToU32 (ptr + 0x1c#64) .full polys ∗
        ptsToU8 (ptr + 0x20#64) .full (if done then 1#8 else 0#8)) := by
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
    ptsTo_append (by simp), show (leBytes32 ptsN).length = 4 from rfl,
    ptsTo_append (by simp), show (leBytes32 polys).length = 4 from rfl]
  simp only [BitVec.add_assoc]; rfl

theorem unpack_protoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dpb : ProtoPolynomialDecoder) :
    ProtoPolyDecoderOwn block ptr .full dpb ⊢
      ∃ₛ cap0 : Nat, ∃ₛ mid25 pad7 : List (BitVec 8),
        ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧ mid25.length = 25 ∧ pad7.length = 7⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
        ptsTo (ptr + 8#64) .full mid25 ∗
        ptsTo (ptr + 0x21#64) .full pad7 ∗
        ProtoPolyDecHeap block dpb cap0 mid25 := by
  unfold ProtoPolyDecoderOwn SpqrNestedByteVecOwn ProtoPolyDecHeap NestedVecHeap
  simp only [↓reduceIte]
  iStart as ⟨%pad7, %hp, ⟨%cap0, %buf0, %h0, hc0, hb0, hl0, hbuf0⟩, hpn, hpo, hdone, hpad7⟩
  set mid25 := leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
    leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys ++ [if dpb.isComplete then 1#8 else 0#8]
  have hc0_63 : cap0 < 2 ^ 63 := by omega
  iExists cap0; iExists mid25; iExists pad7
  iSplitL []; · iPureIntro; exact ⟨hp.1, hc0_63, by simp [mid25], hp.2⟩
  iSplitL [hc0]; · iExact hc0
  iSplitL [hb0 hl0 hpn hpo hdone]; · rw [protoDec_mid25_pts]; iFrame!
  iSplitL [hpad7]; · iExact hpad7
  iExists buf0; iSplitL []; · iPureIntro; exact ⟨hc0_63, rfl⟩
  iSplitL []; · iPureIntro; exact h0.2
  iExact hbuf0

theorem repack_protoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dpb : ProtoPolynomialDecoder) (cap0 : Nat) (mid25 pad7 : List (BitVec 8))
    (hdst : dst.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad7.length = 7) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
      ptsTo (dst + 8#64) .full mid25 ∗
      ptsTo (dst + 0x21#64) .full pad7 ∗
      ProtoPolyDecHeap block dpb cap0 mid25) ⊢
      ProtoPolyDecoderOwn block dst .full dpb := by
  unfold ProtoPolyDecHeap NestedVecHeap ProtoPolyDecoderOwn SpqrNestedByteVecOwn
  iStart as [hc0 [hmid [hpad7 ⟨%buf0, %hp, [%h0 hbuf0]⟩]]]
  rcases hp with ⟨_, rfl⟩
  iDestruct (Entails.of_eq (protoDec_mid25_pts dst buf0 dpb.pts.length dpb.ptsNeeded dpb.polys dpb.isComplete))
    with [hmid] as [hb0 [hl0 [hpn [hpo hdone]]]]
  iExists pad7; iSplitL []; · iPureIntro; exact ⟨hdst, hpad⟩
  iSplitL [hc0 hb0 hl0 hbuf0]
  · iExists cap0; iExists buf0; simp only [↓reduceIte]
    iSplitL []; · iPureIntro; exact ⟨by omega, h0⟩
    iFrame!
  iFrame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
