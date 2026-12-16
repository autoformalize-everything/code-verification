/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.IPM
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::from_pb` Cloned `Vec<u8>` Combinators (`StatesFromPbEntry`)

Defines `ClonedVecBuf` join and cleanup combinators for inline `Vec<u8>` clones across
`States::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbEntry

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails emp ptsTo ptsToU64 ptsToUninit
  emp_sepConj pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_frame_l ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (pack_byteVec_hdr)

/-- Branch-joined ownership of a freshly cloned `Vec<u8>` backing buffer (`cap = bs.length`),
covering both `bs.length = 0` (`dstPtr = 1#64`) and `bs.length > 0` (`__rust_alloc` + `memcpy`). -/
@[expose] def ClonedVecBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dstPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜dstPtr ≠ 0#64 ∧ dstPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗
  if bs.length = 0 then emp
  else ptsTo dstPtr .full bs ∗ m.Block dstPtr bs.length

theorem clonedVecBuf_empty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bs : List (BitVec 8)) (h0 : bs.length = 0) :
    emp ⊢ ClonedVecBuf m 1#64 bs := by
  unfold ClonedVecBuf; simp only [h0, ↓reduceIte, Nat.add_zero]
  exact pure_sepConj_intro_left ⟨by decide, by decide, by decide⟩ Entails.rfl

theorem clonedVecBuf_nonempty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dstPtr : BitVec 64) (bs : List (BitVec 8))
    (hne0 : bs.length ≠ 0) (hptr : dstPtr ≠ 0#64)
    (hbnd : dstPtr.toNat + bs.length ≤ 2 ^ 64) (h63 : bs.length < 2 ^ 63) :
    (ptsTo dstPtr .full bs ∗ m.Block dstPtr bs.length) ⊢ ClonedVecBuf m dstPtr bs := by
  unfold ClonedVecBuf; simp only [hne0, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hptr, hbnd, h63⟩ Entails.rfl

theorem pack_cloned_byteVec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr dstPtr : BitVec 64) (bs : List (BitVec 8))
    (h24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full dstPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ClonedVecBuf m dstPtr bs) ⊢
      SpqrByteVecOwn m.Block hdrPtr .full bs := by
  unfold ClonedVecBuf
  iStart as [h0 [h1 [h2 [%hp hbuf]]]]
  rcases hp with ⟨hptr, hbnd, h63⟩
  have hpack := pack_byteVec_hdr m hdrPtr bs bs.length dstPtr h24 (Nat.le_refl _) h63 hptr hbnd
  by_cases h0z : bs.length = 0
  · simp only [h0z, ↓reduceIte] at hpack ⊢
    iApply (hpack); iFrame!
  · simp only [h0z, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj] at hpack ⊢
    iApply (hpack); iFrame!

theorem reclaim_clonedVecBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dstPtr : BitVec 64) (bs : List (BitVec 8)) :
    ClonedVecBuf m dstPtr bs ⊢
      |==> (⌜dstPtr ≠ 0#64 ∧ dstPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗
        if bs.length = 0 then emp
        else ptsToUninit dstPtr bs.length ∗ m.Block dstPtr bs.length) := by
  unfold ClonedVecBuf; apply pure_sepConj_elim_left; rintro ⟨hptr, hbnd, h63⟩
  by_cases h0 : bs.length = 0
  · rw [h0] at hbnd; simp only [h0, ↓reduceIte]
    exact Entails.trans (pure_sepConj_intro_left ⟨hptr, hbnd, by decide⟩ Entails.rfl) (bupd_intro _)
  · simp only [h0, ↓reduceIte]
    have hrec := m.reclaim_vec_prefix (ptr := dstPtr) (bs := bs) (req := bs.length)
      (Nat.le_refl _) (by omega)
    simp only [Nat.sub_self, ptsToUninit_zero, emp_sepConj] at hrec
    exact Entails.trans (pure_sepConj_intro_left ⟨hptr, hbnd, h63⟩ hrec) (bupd_frame_l _ _)

end LibsignalBinary.Proofs.Spqr.StatesFromPbEntry
