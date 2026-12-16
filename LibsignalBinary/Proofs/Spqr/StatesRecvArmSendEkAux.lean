/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` `SendEk` Sub-Atom Entry & `Words63` Slice Splitters

Sub-atom entry wrapper and balanced `O(log N)` `ptsTo` slice splitters for
`Words63` used by `Cli.LinkSpqrPanicsEkCt2` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Entails ptsTo Reaches
  sepConj_mono_left
  word64OfBytesLE_append_leBytes64_zero word64OfBytesLE_append_leBytes64_eight
)
open AtomSep.Pure (
  leBytes128_append word64OfBytesLE_leBytes128_lo word64OfBytesLE_leBytes128_hi
  word64OfBytesLE_leBytes64
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  leBytes128_append64_simp ptsTo_merge_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  checkSubCodeAtom shiftAtomPl reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (Words8 Words63)

/-! ## Sub-Atom Entry Wrapper & Balanced `O(log N)` `ptsTo` Slice Splitters -/

theorem reaches_subAtom_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff))
    (hok : checkSubCodeAtom atom subAtom startOff = true)
    (hk :
      let plSub := shiftAtomPl pl atom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ {sym : String} {spec : AbiSpec},
        AbiCallOk onExit (pl.symAddr sym) ctx spec →
        AbiCallOk onExit (plSub.symAddr sym) ctxSub spec) →
      (∀ {calleeId : AtomId} {spec : AbiSpec},
        AbiCallOk onExit (pl.atomAddr calleeId) ctx spec →
        calleeId ≠ subAtom.id →
        AbiCallOk onExit (plSub.atomAddr calleeId) ctxSub spec) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post)
    (hperm : Pall ⊢ ctx ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit (pl.atomAddr atom.id + offBv) Pall post :=
  Reaches.mono_pre hperm (reaches_with_subAtom atom subAtom startOff localOff hcode hoff hok hk)

@[expose] def w8BytesB (c : Words8) : List (BitVec 8) :=
  ((leBytes64 c.w0 ++ leBytes64 c.w1) ++ (leBytes64 c.w2 ++ leBytes64 c.w3)) ++
  ((leBytes64 c.w4 ++ leBytes64 c.w5) ++ (leBytes64 c.w6 ++ leBytes64 c.w7))

@[simp] theorem w8BytesB_length (c : Words8) : (w8BytesB c).length = 64 := by
  dsimp only [w8BytesB]; simp

@[expose] def w63_s0 (c : Words63) : List (BitVec 8) := w8BytesB c.b0 ++ w8BytesB c.b1
@[expose] def w63_s1 (c : Words63) : List (BitVec 8) := w8BytesB c.b2 ++ w8BytesB c.b3
@[expose] def w63_s2 (c : Words63) : List (BitVec 8) := w8BytesB c.b4 ++ w8BytesB c.b5
@[expose] def w63_s3 (c : Words63) : List (BitVec 8) :=
  w8BytesB c.b6 ++
    (((leBytes64 c.w0 ++ leBytes64 c.w1) ++ (leBytes64 c.w2 ++ leBytes64 c.w3)) ++
      ((leBytes64 c.w4 ++ leBytes64 c.w5) ++ leBytes64 c.w6))

@[simp] theorem w63_s0_length (c : Words63) : (w63_s0 c).length = 128 := by
  dsimp only [w63_s0]; simp

@[simp] theorem w63_s1_length (c : Words63) : (w63_s1 c).length = 128 := by
  dsimp only [w63_s1]; simp

@[simp] theorem w63_s2_length (c : Words63) : (w63_s2 c).length = 128 := by
  dsimp only [w63_s2]; simp

@[simp] theorem w63_s3_length (c : Words63) : (w63_s3 c).length = 120 := by
  dsimp only [w63_s3]; simp

theorem ptsTo_words63_off (base : BitVec 64) (o0 o1 o2 o3 : Nat) (c : Words63)
    (ho1 : o0 + 128 = o1) (ho2 : o1 + 128 = o2) (ho3 : o2 + 128 = o3) :
    ptsTo (base + BitVec.ofNat 64 o0) .full c.toBytes =
      (ptsTo (base + BitVec.ofNat 64 o0) .full (w63_s0 c) ∗
       ptsTo (base + BitVec.ofNat 64 o1) .full (w63_s1 c) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full (w63_s2 c) ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full (w63_s3 c)) := by
  have hb : c.toBytes = w63_s0 c ++ (w63_s1 c ++ (w63_s2 c ++ w63_s3 c)) := by
    dsimp only [Words63.toBytes, Words8.toBytes, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
    simp only [List.append_assoc]
  rw [hb,
      ← ptsTo_merge_off base o0 o1 (w63_s0 c) _ (by simp [ho1]) (by simp),
      ← ptsTo_merge_off base o1 o2 (w63_s1 c) _ (by simp [ho2]) (by simp),
      ← ptsTo_merge_off base o2 o3 (w63_s2 c) (w63_s3 c) (by simp [ho3]) (by simp)]

theorem refold_words63_off (base : BitVec 64) (o0 o1 o2 o3 : Nat) (c : Words63)
    (ho1 : o0 + 128 = o1) (ho2 : o1 + 128 = o2) (ho3 : o2 + 128 = o3)
    {s0 s1 s2 s3 : List (BitVec 8)}
    (h0 : s0 = w63_s0 c := by rfl) (h1 : s1 = w63_s1 c := by rfl)
    (h2 : s2 = w63_s2 c := by rfl) (h3 : s3 = w63_s3 c := by rfl) :
    (ptsTo (base + BitVec.ofNat 64 o0) .full s0 ∗
     ptsTo (base + BitVec.ofNat 64 o1) .full s1 ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full s2 ∗
     ptsTo (base + BitVec.ofNat 64 o3) .full s3) ⊢
    ptsTo (base + BitVec.ofNat 64 o0) .full c.toBytes := by
  subst h0 h1 h2 h3
  exact Entails.of_eq (ptsTo_words63_off base o0 o1 o2 o3 c ho1 ho2 ho3).symm

theorem extract_append64_lo (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 0 64 = lo := by
  rw [← word64OfBytesLE_leBytes128_lo, leBytes128_append,
      word64OfBytesLE_append_leBytes64_zero]

theorem extract_append64_hi (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 64 64 = hi := by
  rw [← word64OfBytesLE_leBytes128_hi, leBytes128_append,
      word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]

theorem reaches_refold_words63 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o0 o1 o2 o3 : Nat) (c : Words63)
    (ho1 : o0 + 128 = o1) (ho2 : o1 + 128 = o2) (ho3 : o2 + 128 = o3)
    {s0 s1 s2 s3 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢
      (ptsTo (base + BitVec.ofNat 64 o0) .full s0 ∗
       ptsTo (base + BitVec.ofNat 64 o1) .full s1 ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full s2 ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full s3) ∗ rest := by
        sep_frame; try exact Entails.rfl)
    (h0 : s0 = w63_s0 c := by
      dsimp only [w63_s0, w8BytesB]
      try simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])
    (h1 : s1 = w63_s1 c := by
      dsimp only [w63_s1, w8BytesB]
      try simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])
    (h2 : s2 = w63_s2 c := by
      dsimp only [w63_s2, w8BytesB]
      try simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])
    (h3 : s3 = w63_s3 c := by
      dsimp only [w63_s3, w8BytesB]
      try simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])
    (hk : Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 o0) .full c.toBytes ∗ rest) post) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _
    (refold_words63_off base o0 o1 o2 o3 c ho1 ho2 ho3 h0 h1 h2 h3))) hk

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux
