/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.StringGrowDecomp
public import VerifiedLibraries.Libcxx.Proofs.V4.StringAssignExtWp
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Body WP Proof for `basic_string<char>::__grow_by_and_replace`

Proves the complete `wpFnTerm` body theorem for `stringGrow_l1` (`cc = 0`, 16-byte `localAlloca`
at `[ab 0 .. ab 0 + 16)` storing `oldCapEven` at `+0` and `pNew` at `+8`), covering both SSO and
Long inputs, all three conditional memory copies (`memmove` prefix, `memcpy` inserted bytes,
`memmove` suffix), Long-mode `_ZdlPvm` reclamation, exact budget-slack preservation, and
`allocaRes stringGrow_l1.allocas ab` reclamation via `ptsTo_uninit_of_full` inside `|==>`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringGrowDecomp

/-! ## 1. Public Materialized Capacity-Bounded String Predicate -/

public section

/-- Materialized owning `std::string` at `strPtr` whose current usable capacity (`22` in SSO mode,
    `cap - 1` in Long mode) is at most `capBound`. Obtained by materializing SSO slack bytes at the
    `Reaches` boundary before entering `wpFnTerm`. -/
@[expose] def LibcxxStringCapLeMatAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (capBound : Nat) : SepProp :=
  (∃ₛ slack : List (BitVec 8), LibcxxStringSsoMatAt strPtr bs slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    ⌜cap - 1 ≤ capBound⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

end -- public section

/-! ## 2. Pure BitVec, Alloca, & Block 1 Capacity Chunk Helpers -/

private theorem assignGrowCap_le_double_le {curCap reqCap : Nat} (hle : curCap ≤ reqCap) :
    assignGrowCap curCap reqCap ≤ Pure.alignAllocSize (2 * reqCap) := by
  unfold assignGrowCap Pure.alignAllocSize Pure.alignUp8
  have hm : max reqCap (2 * curCap) ≤ 2 * reqCap := by omega
  split <;> split <;> omega

private theorem eval_grow_cap_bv_le {curCap reqCap : Nat}
    (hcur_ge : 22 ≤ curCap) (hcur_le : curCap ≤ reqCap)
    (hmax : Pure.alignAllocSize (2 * reqCap) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let curBv := BitVec.ofNat 64 curCap
    let lenBv := BitVec.ofNat 64 reqCap
    let dbl := curBv <<< 1
    let m := if (dbl.ule lenBv && !(lenBv - dbl == 0#64)) = true then lenBv else dbl
    let rounded := (m &&& 0xfffffffffffffff8#64) + 8#64
    let clamped := if ((0x7ffffffffffffff3#64 : BitVec 64).ule curBv &&
        !(curBv - 0x7ffffffffffffff3#64 == 0#64)) = true then
      0xfffffffffffffff8#64 else rounded
    (if (clamped - 24#64 == 0#64) = true then BitVec.zeroExtend 64 26#32 else clamped) =
      BitVec.ofNat 64 (assignGrowCap curCap reqCap) := by
  dsimp only
  have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hlen_lt_max : reqCap ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    have := Pure.alignAllocSize_ge (2 * reqCap); omega
  have hdbl : BitVec.ofNat 64 curCap <<< 1 = BitVec.ofNat 64 (2 * curCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]; omega
  rw [hdbl]
  have hm : (if ((BitVec.ofNat 64 (2 * curCap)).ule (BitVec.ofNat 64 reqCap) &&
        !(BitVec.ofNat 64 reqCap - BitVec.ofNat 64 (2 * curCap) == 0#64)) = true
      then BitVec.ofNat 64 reqCap else BitVec.ofNat 64 (2 * curCap)) =
      BitVec.ofNat 64 (max reqCap (2 * curCap)) := by
    have h1 : (BitVec.ofNat 64 (2 * curCap)).toNat = 2 * curCap := by
      rw [BitVec.toNat_ofNat]; omega
    have h2 : (BitVec.ofNat 64 reqCap).toNat = reqCap := by
      rw [BitVec.toNat_ofNat]; omega
    have hule : (BitVec.ofNat 64 (2 * curCap)).ule (BitVec.ofNat 64 reqCap) =
        decide (2 * curCap ≤ reqCap) := by
      rw [BitVec.ule, h1, h2]
    have hsub : (BitVec.ofNat 64 reqCap - BitVec.ofNat 64 (2 * curCap) == 0#64) =
        decide (reqCap = 2 * curCap) := by
      by_cases heq : reqCap = 2 * curCap
      · subst heq; simp
      · simp only [heq, decide_false, beq_eq_false_iff_ne]
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_sub, h1, h2] at this
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [h0] at this; omega
    rw [hule, hsub]
    by_cases h : 2 * curCap < reqCap
    · have hle' : 2 * curCap ≤ reqCap := by omega
      have hne' : reqCap ≠ 2 * curCap := by omega
      simp [hle', hne', Nat.max_eq_left hle']
    · have hge' : reqCap ≤ 2 * curCap := by omega
      by_cases heq : reqCap = 2 * curCap
      · subst heq; simp
      · have hnotle : ¬ (2 * curCap ≤ reqCap) := by omega
        simp [hnotle, Nat.max_eq_right hge']
  rw [hm]
  have hround : (BitVec.ofNat 64 (max reqCap (2 * curCap)) &&& 0xfffffffffffffff8#64) + 8#64 =
      BitVec.ofNat 64 (assignGrowCap curCap reqCap) := by
    rw [assignGrowCap_eq hcur_ge]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_and_not7_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hm_lt : max reqCap (2 * curCap) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm_lt, BitVec.toNat_ofNat]
    have hcap_lt : (max reqCap (2 * curCap) / 8 + 1) * 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hcap_lt]
    omega
  rw [hround]
  have hnot_hi : (0x7ffffffffffffff3#64 : BitVec 64).ule (BitVec.ofNat 64 curCap) = false := by
    rw [BitVec.ule]
    have h1 : (0x7ffffffffffffff3#64 : BitVec 64).toNat = 0x7ffffffffffffff3 := rfl
    rw [h1, BitVec.toNat_ofNat]; simp; omega
  rw [hnot_hi]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hne24 : (BitVec.ofNat 64 (assignGrowCap curCap reqCap) - 24#64 == 0#64) = false := by
    have hge := assignGrowCap_ge_48 (newLen := reqCap) hcur_ge
    have hle := assignGrowCap_le_double_le hcur_le
    rw [beq_eq_false_iff_ne]
    intro h
    have hto := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hto
    simp only [BitVec.toNat_ofNat] at hto
    omega
  rw [hne24]; rfl

private theorem alloca_split16 (ab : AllocaId → BitVec 64) :
    allocaRes stringGrow_l1.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) := by
  have h1 : stringGrow_l1.allocas = [{ size := 16, align := 16 }] := rfl
  rw [h1, allocaRes_singleton]
  have h16 : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) := by
    simpa using ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by decide)
  rw [h16]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem alloca_reclaim16 (ab : AllocaId → BitVec 64) (v0 v8 : BitVec 64)
    (hBound : (ab 0).toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 (ab 0) .full v0 ∗ ptsToU64 (ab 0 + 8#64) .full v8) ⊢
      |==> allocaRes stringGrow_l1.allocas ab := by
  rw [alloca_split16]
  have h0 : ptsToU64 (ab 0) .full v0 ⊢ |==> ptsToUninit (ab 0) 8 := by
    unfold ptsToU64
    simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (ab 0) (Arm64.leBytes64 v0)
  have h8 : ptsToU64 (ab 0 + 8#64) .full v8 ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 := by
    unfold ptsToU64
    simpa [AtomSep.Pure.leBytes64_length] using
      ptsTo_uninit_of_full (ab 0 + 8#64) (Arm64.leBytes64 v8)
  refine Entails.trans (sepConj_mono h0 h8) ?_
  refine goal_bupd_trans _ _ _ (bupd_frame_l _ _) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  exact pure_sepConj_intro_left hBound (by sep_perm)

private theorem uninit_split5 {ptr : BitVec 64} {nCopy nAdd nTail cap : Nat}
    (hlt : nCopy + nAdd + nTail < cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit ptr cap =
      (ptsToUninit ptr nCopy ∗
       ptsToUninit (ptr + BitVec.ofNat 64 nCopy) nAdd ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (nCopy + nAdd)) nTail ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (nCopy + nAdd + nTail)) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (nCopy + nAdd + nTail + 1))
         (cap - (nCopy + nAdd + nTail + 1))) := by
  rw [uninit_split3 hlt h64]
  have hA : ptsToUninit ptr (nCopy + nAdd + nTail) =
      (ptsToUninit ptr (nCopy + nAdd) ∗ ptsToUninit (ptr + BitVec.ofNat 64 (nCopy + nAdd)) nTail) :=
    ptsToUninit_add (by omega)
  have hB : ptsToUninit ptr (nCopy + nAdd) =
      (ptsToUninit ptr nCopy ∗ ptsToUninit (ptr + BitVec.ofNat 64 nCopy) nAdd) :=
    ptsToUninit_add (by omega)
  rw [hA, hB]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem ptsTo_split3_slice {base : BitVec 64} {bs : List (BitVec 8)} {nCopy nDel : Nat}
    (hle : nCopy + nDel ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take nCopy) ∗
       ptsTo (base + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
       ptsTo (base + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel))) := by
  have hsp : bs = bs.take nCopy ++ ((bs.drop nCopy).take nDel ++ bs.drop (nCopy + nDel)) := by
    have h1 := (List.take_append_drop nCopy bs).symm
    have h2 := (List.take_append_drop nDel (bs.drop nCopy)).symm
    rw [List.drop_drop] at h2
    rw [h2] at h1; exact h1
  have hlen1 : (bs.take nCopy).length = nCopy := by rw [List.length_take]; omega
  have hlen2 : ((bs.drop nCopy).take nDel).length = nDel := by
    rw [List.length_take, List.length_drop]; omega
  have hlen3 : (bs.drop (nCopy + nDel)).length = bs.length - (nCopy + nDel) := by
    rw [List.length_drop]
  calc ptsTo base .full bs
      = ptsTo base .full (bs.take nCopy ++ ((bs.drop nCopy).take nDel ++ bs.drop (nCopy + nDel))) :=
        congrArg (ptsTo base .full) hsp
    _ = ptsTo base .full (bs.take nCopy) ∗
        (ptsTo (base + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
         ptsTo (base + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel))) := by
        rw [ptsTo_append (by simp [hlen1, hlen2, hlen3]; omega), hlen1,
            ptsTo_append (by omega), hlen2, bv64_add_ofNat_assoc]
    _ = _ := Entails.antisymm (by sep_perm) (by sep_perm)

/-! ## 3. Shared Tail Block Lemmas -/

section Blocks

variable {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {post tailPost : List Val → SepProp}

private theorem grow_blk9_wp {strPtr newPtr : BitVec 64} {newSz newCap : Nat}
    {old0 old1 old2 : List (BitVec 8)} {P : SepProp}
    (h0 : old0.length = 8) (h1 : old1.length = 8) (h2 : old2.length = 8)
    (hPost : (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newSz) ∗
        ptsToU64 (strPtr + 16#64) .full newPtr ∗ P) ⊢ post []) :
    (ptsTo strPtr .full old0 ∗ ptsTo (strPtr + 8#64) .full old1 ∗
      ptsTo (strPtr + 16#64) .full old2 ∗ P) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        post tailPost onExit 9
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 newSz),
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newPtr] := by
  wp_erased_steps
  exact Entails.trans (by unfold ptsToU64; sep_perm) hPost

/-- Shared Block 1 exit branch (`nCopy == 0` -> Block 3 else Block 2 -> Block 3) through
    Blocks 2–7 (`memmove` prefix, `memcpy` inserted bytes, `memmove` suffix, NUL store). -/
private theorem grow_blk1_branch_to_7_wp
    {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {strPtr oldDataPtr newPtr pNew w0 w2 : BitVec 64}
    {nCopy nDel newCap : Nat} {P : SepProp}
    (hle : nCopy + nDel ≤ bs.length)
    (hOldLt64 : bs.length < 2 ^ 64)
    (hsrc64 : pNew.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrcLt64 : srcBs.length < 2 ^ 64)
    (hOldData64 : oldDataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hNew64 : newPtr.toNat + newCap ≤ 2 ^ 64)
    (hNewSzLt : nCopy + srcBs.length + (bs.length - (nCopy + nDel)) < newCap)
    (hMemmove : ∀ slice : List (BitVec 8), arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec .full slice))
    (hMemcpy : arm64V4Arch.hasCall envCtx 2 2 (memcpyBupdV4Spec dq srcBs))
    (hBlk7 :
      (ptsToU64 (ab 0 + 8#64) .full pNew ∗
        ptsTo pNew dq srcBs ∗
        ptsTo oldDataPtr .full (bs.take nCopy) ∗
        ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
        ptsTo newPtr .full (bs.take nCopy) ∗
        ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
        ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length + (bs.length - (nCopy + nDel)))) .full [0#8] ∗
        P) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        post tailPost onExit (if w0 &&& 1#64 == 0#64 then 9 else 8)
        (if w0 &&& 1#64 == 0#64 then
          [.int .w64 strPtr,
           .int .w64 (BitVec.ofNat 64 (nCopy + srcBs.length + (bs.length - (nCopy + nDel)))),
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newPtr]
        else
          [.int .w64 strPtr,
           .int .w64 (BitVec.ofNat 64 (nCopy + srcBs.length + (bs.length - (nCopy + nDel)))),
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newPtr, .int .w64 w2])) :
    (ptsToU64 (ab 0 + 8#64) .full pNew ∗
      ptsTo pNew dq srcBs ∗
      ptsTo oldDataPtr .full (bs.take nCopy) ∗
      ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
      ptsToUninit newPtr nCopy ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) (bs.length - (nCopy + nDel)) ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length + (bs.length - (nCopy + nDel)))) 1 ∗
      P) ⊢
    if (BitVec.ofNat 64 nCopy == 0#64) = true then
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        post tailPost onExit 3
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (BitVec.ofNat 64 nCopy), .int .w64 w0,
         .int .w64 (BitVec.ofNat 64 nDel), .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 oldDataPtr, .int .w64 (BitVec.ofNat 64 newCap),
         .int .w64 newPtr, .int .w64 w2]
    else
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        post tailPost onExit 2
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (BitVec.ofNat 64 nCopy), .int .w64 w0,
         .int .w64 (BitVec.ofNat 64 nDel), .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 oldDataPtr, .int .w64 (BitVec.ofNat 64 newCap),
         .int .w64 newPtr, .int .w64 w2] := by
  let nTail := bs.length - (nCopy + nDel)
  let newSz := nCopy + srcBs.length + nTail
  let F := ptsTo oldDataPtr .full (bs.take nCopy) ∗ ptsTo newPtr .full (bs.take nCopy) ∗ P
  have hRunBlk7 :
      (ptsToU64 (ab 0 + 8#64) .full pNew ∗ ptsTo pNew dq srcBs ∗
        ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
        ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        post tailPost onExit 7
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (BitVec.ofNat 64 nCopy), .int .w64 w0,
         .int .w64 (BitVec.ofNat 64 nTail),
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 newPtr, .int .w64 w2] := by
    have hNewSzEq : BitVec.ofNat 64 srcBs.length + BitVec.ofNat 64 nCopy + BitVec.ofNat 64 nTail =
        BitVec.ofNat 64 newSz := by
      dsimp only [newSz]; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_comm srcBs.length nCopy]
    wp_erased_steps
    rw [hNewSzEq]
    wp_erased_split hSso
    · have h7' := hBlk7; simp only [hSso, ↓reduceIte] at h7'
      exact Entails.trans (by dsimp only [F]; sep_perm) h7'
    · have h7' := hBlk7; simp only [hSso, Bool.false_eq_true, ↓reduceIte] at h7'
      exact Entails.trans (by dsimp only [F]; sep_perm) h7'
  have hRunBlk5 :
      (ptsToU64 (ab 0 + 8#64) .full pNew ∗ ptsTo pNew dq srcBs ∗
        ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) nTail ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        post tailPost onExit 5
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (BitVec.ofNat 64 nCopy), .int .w64 w0,
         .int .w64 (BitVec.ofNat 64 nDel), .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 oldDataPtr, .int .w64 (BitVec.ofNat 64 newCap),
         .int .w64 newPtr, .int .w64 w2] := by
    have hDelCopy : BitVec.ofNat 64 nDel + BitVec.ofNat 64 nCopy = BitVec.ofNat 64 (nCopy + nDel) := by
      rw [← BitVec.ofNat_add, Nat.add_comm]
    have hTailSub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (nCopy + nDel) =
        BitVec.ofNat 64 nTail := by
      dsimp only [nTail]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hOldLt64, Nat.mod_eq_of_lt (by omega : nCopy + nDel < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bs.length - (nCopy + nDel) < 2 ^ 64)]; omega
    wp_erased_steps
    rw [hDelCopy, hTailSub]
    wp_erased_split hTailEq
    · have hTail0 : nTail = 0 := by
        have hto := congrArg BitVec.toNat (beq_iff_eq.mp hTailEq)
        simp only [BitVec.toNat_ofNat] at hto; have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
      have hDropNil : bs.drop (nCopy + nDel) = [] := by rw [List.drop_eq_nil_iff]; omega
      have hUnNil : ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) nTail =
          ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) := by
        rw [hTail0, hDropNil, ptsToUninit_zero, ptsTo_nil]
      rw [hUnNil]; exact hRunBlk7
    · wp_erased_steps
      simp only [BitVec.zero_or, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine wpOps_call_ret64 (hMemmove (bs.drop (nCopy + nDel)))
        (F := ptsToU64 (ab 0 + 8#64) .full pNew ∗ ptsTo pNew dq srcBs ∗
          ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗ F)
        (postBody := fun rv =>
          ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
          ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
          ⌜rv = newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)⌝)
        (by
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
          have hlenEq : (bs.drop (nCopy + nDel)).length = (BitVec.ofNat 64 nTail).toNat := by
            rw [List.length_drop, BitVec.toNat_ofNat]; omega
          have hdst64 : (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)).toNat +
              (BitVec.ofNat 64 nTail).toNat ≤ 2 ^ 64 := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hsrc64' : (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)).toNat +
              (BitVec.ofNat 64 nTail).toNat ≤ 2 ^ 64 := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine Entails.trans (by sep_perm : _ ⊢
              (ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) nTail ∗
                ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel))) ∗ _)
            (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, hdst64, hsrc64'⟩
              (sepConj_mono (by
                have htEq : (BitVec.ofNat 64 nTail).toNat = nTail := by rw [BitVec.toNat_ofNat]; omega
                rw [htEq]; exact bupd_intro _) (Entails.refl _)))
              (Entails.refl _)))
        (fun rv => by
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
          exact Entails.refl _)
        (fun _ hne => memcpyBupdV4Spec_post_other hne)
        fun rv => ?_
      wp_erased_steps
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜rv = newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)⌝ ∗ _)
        (pure_sepConj_elim_left fun _ => hRunBlk7)
  have hBlk3 :
      (ptsToU64 (ab 0 + 8#64) .full pNew ∗ ptsTo pNew dq srcBs ∗
        ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) nTail ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        post tailPost onExit 3
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (BitVec.ofNat 64 nCopy), .int .w64 w0,
         .int .w64 (BitVec.ofNat 64 nDel), .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 oldDataPtr, .int .w64 (BitVec.ofNat 64 newCap),
         .int .w64 newPtr, .int .w64 w2] := by
    wp_erased_steps
    wp_erased_split hAddEq
    · have hAdd0 : srcBs = [] := by
        have hto := congrArg BitVec.toNat (beq_iff_eq.mp hAddEq)
        simp only [BitVec.toNat_ofNat] at hto; have : (0#64 : BitVec 64).toNat = 0 := rfl
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hUnNil : ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length =
          ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs := by
        rw [hAdd0, List.length_nil, ptsToUninit_zero, ptsTo_nil]
      rw [hUnNil]; exact hRunBlk5
    · wp_erased_steps
      simp only [BitVec.zero_or]
      refine wpOps_call_ret64 hMemcpy
        (F := ptsToU64 (ab 0 + 8#64) .full pNew ∗
          ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) nTail ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗ F)
        (postBody := fun rv =>
          ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗ ptsTo pNew dq srcBs ∗
          ⌜rv = newPtr + BitVec.ofNat 64 nCopy⌝)
        (by
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
          have hlenEq : srcBs.length = (BitVec.ofNat 64 srcBs.length).toNat := by
            rw [BitVec.toNat_ofNat]; omega
          have hdst64 : (newPtr + BitVec.ofNat 64 nCopy).toNat +
              (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hsrc64' : pNew.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
            rw [← hlenEq]; exact hsrc64
          refine Entails.trans (by sep_perm : _ ⊢
              (ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length ∗ ptsTo pNew dq srcBs) ∗ _)
            (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, hdst64, hsrc64'⟩
              (sepConj_mono (by rw [← hlenEq]; exact bupd_intro _) (Entails.refl _)))
              (Entails.refl _)))
        (fun rv => by
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
          exact Entails.refl _)
        (fun _ hne => memcpyBupdV4Spec_post_other hne)
        fun rv => ?_
      wp_erased_steps
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = newPtr + BitVec.ofNat 64 nCopy⌝ ∗ _)
        (pure_sepConj_elim_left fun _ => hRunBlk5)
  wp_erased_split hZero
  · have hnc0 : nCopy = 0 := by
      have hto := congrArg BitVec.toNat (beq_iff_eq.mp hZero)
      simp only [BitVec.toNat_ofNat] at hto; have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    have hUnNil : ptsToUninit newPtr nCopy = ptsTo newPtr .full (bs.take nCopy) := by
      rw [hnc0, List.take_zero, ptsToUninit_zero, ptsTo_nil]
    rw [hUnNil]
    exact Entails.trans (by dsimp only [F]; sep_perm) hBlk3
  · wp_erased_steps
    simp only [BitVec.zero_or]
    refine wpOps_call_ret64 (hMemmove (bs.take nCopy))
      (F := ptsToU64 (ab 0 + 8#64) .full pNew ∗ ptsTo pNew dq srcBs ∗
        ptsTo (oldDataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) nTail ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗ P)
      (postBody := fun rv => ptsTo newPtr .full (bs.take nCopy) ∗
        ptsTo oldDataPtr .full (bs.take nCopy) ∗ ⌜rv = newPtr⌝)
      (by
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
        have hlenEq : (bs.take nCopy).length = (BitVec.ofNat 64 nCopy).toNat := by
          rw [List.length_take, BitVec.toNat_ofNat]; omega
        have hdst64 : newPtr.toNat + (BitVec.ofNat 64 nCopy).toNat ≤ 2 ^ 64 := by
          rw [BitVec.toNat_ofNat]; omega
        have hsrc64' : oldDataPtr.toNat + (BitVec.ofNat 64 nCopy).toNat ≤ 2 ^ 64 := by
          rw [BitVec.toNat_ofNat]; omega
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit newPtr nCopy ∗ ptsTo oldDataPtr .full (bs.take nCopy)) ∗ _)
          (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, hdst64, hsrc64'⟩
            (sepConj_mono (by
              have hncEq : (BitVec.ofNat 64 nCopy).toNat = nCopy := by rw [BitVec.toNat_ofNat]; omega
              rw [hncEq]; exact bupd_intro _) (Entails.refl _)))
            (Entails.refl _)))
      (fun rv => by
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
        exact Entails.refl _)
      (fun _ hne => memcpyBupdV4Spec_post_other hne)
      fun rv => ?_
    wp_erased_steps
    refine Entails.trans (by dsimp only [F]; sep_perm : _ ⊢ ⌜rv = newPtr⌝ ∗ _)
      (pure_sepConj_elim_left fun _ => hBlk3)

end Blocks
/-! ## 4. SSO & Long Branch Proofs (`grow_sso_wp`, `grow_long_wp`) -/

private theorem heap_pack_budget {heap : Nat → Nat → SepProp}
    {physAvail maxPhysCost slotsAvail maxSlotsCost p s : Nat}
    (hp : physAvail - maxPhysCost ≤ p) (hs : slotsAvail - maxSlotsCost ≤ s) :
    heap p s ⊢
      (∃ₛ phys' slots', ⌜physAvail - maxPhysCost ≤ phys' ∧ slotsAvail - maxSlotsCost ≤ slots'⌝ ∗
        heap phys' slots') := by
  refine Entails.trans (pure_sepConj_intro_left (And.intro hp hs) (Entails.refl _)) ?_
  exact Entails.trans
    (sepExists_intro (fun slots' =>
      ⌜physAvail - maxPhysCost ≤ p ∧ slotsAvail - maxSlotsCost ≤ slots'⌝ ∗ heap p slots') s)
    (sepExists_intro (fun phys' =>
      ∃ₛ slots', ⌜physAvail - maxPhysCost ≤ phys' ∧ slotsAvail - maxSlotsCost ≤ slots'⌝ ∗
        heap phys' slots') p)

/-- Shared Block 9 postcondition packer: reclaims the 16-byte stack alloca inside `|==>`,
    reassembles `outBs ++ [0#8]`, and packs `LibcxxStringLongAt` + heap budget slack. -/
private theorem grow_pack_post {ab : AllocaId → BitVec 64}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {strPtr newPtr pNew v0 : BitVec 64}
    {nCopy nDel req newCap physAvail maxPhysCost slotsAvail maxSlotsCost physOut slotsOut : Nat}
    (hSlice : nCopy + nDel ≤ bs.length)
    (hAb64 : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hcapEven : newCap % 2 = 0) (hcapGe24 : 24 ≤ newCap) (hcapGtReq : req < newCap)
    (hNewSzLt : nCopy + srcBs.length + (bs.length - (nCopy + nDel)) < newCap)
    (hnpNe : newPtr ≠ 0#64) (hnpVa : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hPhysOut : physAvail - maxPhysCost ≤ physOut)
    (hSlotsOut : slotsAvail - maxSlotsCost ≤ slotsOut) :
    let nTail := bs.length - (nCopy + nDel)
    let newSz := nCopy + srcBs.length + nTail
    let outBs := bs.take nCopy ++ srcBs ++ bs.drop (nCopy + nDel)
    (ptsToU64 (ab 0) .full v0 ∗
      ptsToU64 (ab 0 + 8#64) .full pNew ∗
      ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newSz) ∗
      ptsToU64 (strPtr + 16#64) .full newPtr ∗
      ptsTo newPtr .full (bs.take nCopy) ∗
      ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
      ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
      ptsTo (newPtr + BitVec.ofNat 64 newSz) .full [0#8] ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1)) ∗
      block newPtr newCap ∗ ptsTo pNew dq srcBs ∗ heap physOut slotsOut) ⊢
      |==> (allocaRes stringGrow_l1.allocas ab ∗
        ⌜([] : List Val) = []⌝ ∗
        (∃ₛ cap' dataPtr', ⌜req < cap'⌝ ∗ LibcxxStringLongAt block strPtr outBs cap' dataPtr') ∗
        ptsTo pNew dq srcBs ∗
        (∃ₛ phys' slots', ⌜physAvail - maxPhysCost ≤ phys' ∧ slotsAvail - maxSlotsCost ≤ slots'⌝ ∗
          heap phys' slots')) := by
  intro nTail newSz outBs
  have hnp64 : newPtr.toNat + newCap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hnpVa; omega
  refine Entails.trans (Q := (ptsToU64 (ab 0) .full v0 ∗ ptsToU64 (ab 0 + 8#64) .full pNew) ∗
      (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newSz) ∗
        ptsToU64 (strPtr + 16#64) .full newPtr ∗
        ptsTo newPtr .full (bs.take nCopy) ∗
        ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
        ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 newSz) .full [0#8] ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1)) ∗
        block newPtr newCap ∗ ptsTo pNew dq srcBs ∗ heap physOut slotsOut))
    (by sep_perm)
    (Entails.trans (sepConj_mono (alloca_reclaim16 ab _ _ hAb64) (Entails.refl _))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  refine sepConj_mono (Entails.refl _) (pure_sepConj_intro_left rfl ?_)
  have hOutLen : outBs.length = newSz := by
    simp only [outBs, newSz, nTail, List.length_append, List.length_take, List.length_drop]; omega
  have hBuf : (ptsTo newPtr .full (bs.take nCopy) ∗
      ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
      ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
      ptsTo (newPtr + BitVec.ofNat 64 newSz) .full [0#8]) =
      ptsTo newPtr .full (outBs ++ [0#8]) := by
    have ht1 : (bs.take nCopy).length = nCopy := by rw [List.length_take]; omega
    have ht2 : (bs.take nCopy ++ srcBs).length = nCopy + srcBs.length := by
      rw [List.length_append, ht1]
    conv => rhs; rw [ptsTo_append (by simp [hOutLen]; omega), hOutLen]
    conv => rhs; arg 1; simp only [outBs]; rw [ptsTo_append (by simp [ht2]; omega), ht2,
      ptsTo_append (by simp [ht1]; omega), ht1]
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  refine Entails.trans (Q := LibcxxStringLongAt block strPtr outBs newCap newPtr ∗
      ptsTo pNew dq srcBs ∗ heap physOut slotsOut) ?_ ?_
  · refine Entails.trans (Q := (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 outBs.length) ∗
          ptsToU64 (strPtr + 16#64) .full newPtr ∗
          ptsTo newPtr .full (outBs ++ [0#8]) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (outBs.length + 1)) (newCap - (outBs.length + 1)) ∗
          block newPtr newCap) ∗
        ptsTo pNew dq srcBs ∗ heap physOut slotsOut)
      (by rw [hOutLen, ← hBuf]; sep_perm)
      (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven hcapGe24 (by rw [hOutLen]; exact hNewSzLt) hnpNe hnpVa)
        (Entails.refl _))
  · refine sepConj_mono ?_ (sepConj_mono (Entails.refl _) (heap_pack_budget hPhysOut hSlotsOut))
    refine Entails.trans (pure_sepConj_intro_left hcapGtReq (Entails.refl _)) ?_
    exact Entails.trans
      (sepExists_intro (fun dataPtr' => ⌜req < newCap⌝ ∗ LibcxxStringLongAt block strPtr outBs newCap dataPtr') newPtr)
      (sepExists_intro (fun cap' => ∃ₛ dataPtr', ⌜req < cap'⌝ ∗ LibcxxStringLongAt block strPtr outBs cap' dataPtr') newCap)

section GrowBranches

variable {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
  (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
  (dq : Dfrac) (bs srcBs : List (BitVec 8))
  (physAvail slotsAvail maxPhysCost maxSlotsCost : Nat)
  (strPtr oldCapBv deltaCapBv oldSzBv nCopyBv nDelBv nAddBv pNew : BitVec 64)
  (hOldSz : oldSzBv.toNat = bs.length)
  (hSlice : nCopyBv.toNat + nDelBv.toNat ≤ bs.length)
  (hAddSz : nAddBv.toNat = srcBs.length)
  (hReqGt22 : 22 < oldCapBv.toNat + deltaCapBv.toNat)
  (hReq64 : oldCapBv.toNat + deltaCapBv.toNat < 2 ^ 64)
  (hNewSzLeReq : bs.length - nDelBv.toNat + srcBs.length ≤ oldCapBv.toNat + deltaCapBv.toNat)
  (hMaxReq : Pure.alignAllocSize (2 * (oldCapBv.toNat + deltaCapBv.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ)
  (hPhysBound : ∀ c, oldCapBv.toNat + deltaCapBv.toNat < c →
    c ≤ Pure.alignAllocSize (2 * (oldCapBv.toNat + deltaCapBv.toNat)) →
    Mallocng.Pure.mallocPhysCost c ≤ maxPhysCost)
  (hSlotsBound : ∀ c, oldCapBv.toNat + deltaCapBv.toNat < c →
    Mallocng.Pure.mallocSlotsCost c ≤ maxSlotsCost)
  (hPhysAvail : maxPhysCost ≤ physAvail) (hSlotsAvail : maxSlotsCost ≤ slotsAvail)
  (hSrc64 : pNew.toNat + srcBs.length ≤ 2 ^ 64) (hSrcLt64 : srcBs.length < 2 ^ 64)
  (hAb64 : (ab 0).toNat + 16 ≤ 2 ^ 64)
  (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
  (hMemmove : ∀ slice : List (BitVec 8), arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec .full slice))
  (hMemcpy : arm64V4Arch.hasCall envCtx 2 2 (memcpyBupdV4Spec dq srcBs))

include hOldSz hSlice hAddSz hReqGt22 hReq64 hNewSzLeReq hMaxReq hPhysBound hSlotsBound
  hPhysAvail hSlotsAvail hSrc64 hSrcLt64 hAb64 hNew hMemmove hMemcpy

private abbrev growPost (ab : AllocaId → BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail maxPhysCost maxSlotsCost : Nat)
    (strPtr oldCapBv deltaCapBv nCopyBv nDelBv pNew : BitVec 64) (rets : List Val) : SepProp :=
  |==> (allocaRes stringGrow_l1.allocas ab ∗ ⌜rets = []⌝ ∗
    (∃ₛ cap' dataPtr', ⌜oldCapBv.toNat + deltaCapBv.toNat < cap'⌝ ∗
      LibcxxStringLongAt block strPtr
        (bs.take nCopyBv.toNat ++ srcBs ++ bs.drop (nCopyBv.toNat + nDelBv.toNat)) cap' dataPtr') ∗
    ptsTo pNew dq srcBs ∗
    (∃ₛ phys' slots', ⌜physAvail - maxPhysCost ≤ phys' ∧ slotsAvail - maxSlotsCost ≤ slots'⌝ ∗
      heap phys' slots'))

private theorem grow_sso_wp (slack : List (BitVec 8)) :
    (LibcxxStringSsoMatAt strPtr bs slack ∗ ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        (growPost ab heap block dq bs srcBs physAvail slotsAvail maxPhysCost maxSlotsCost
          strPtr oldCapBv deltaCapBv nCopyBv nDelBv pNew)
        (fun _ => ⌜False⌝) onExit
        [.int .w64 strPtr, .int .w64 oldCapBv, .int .w64 deltaCapBv, .int .w64 oldSzBv,
         .int .w64 nCopyBv, .int .w64 nDelBv, .int .w64 nAddBv, .int .w64 pNew] := by
  let req := oldCapBv.toNat + deltaCapBv.toNat
  let nCopy := nCopyBv.toNat
  let nDel := nDelBv.toNat
  let nTail := bs.length - (nCopy + nDel)
  let newSz := nCopy + srcBs.length + nTail
  let newCap := assignGrowCap 22 req
  let outBs := bs.take nCopy ++ srcBs ++ bs.drop (nCopy + nDel)
  let post := growPost ab heap block dq bs srcBs physAvail slotsAvail maxPhysCost maxSlotsCost
    strPtr oldCapBv deltaCapBv nCopyBv nDelBv pNew
  change _ ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
    post (fun _ => ⌜False⌝) onExit _
  unfold LibcxxStringSsoMatAt
  refine Entails.trans (Q := ⌜bs.length ≤ 22 ∧ slack.length = 22 - bs.length⌝ ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨holdLen, hslack⟩ => ?_)
  have h24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length holdLen hslack
  have hSsoEq := ssoMat_eq_ptsTo24 strPtr holdLen hslack
  refine Entails.trans (Q := ptsTo strPtr .full (ssoBytes24 bs slack) ∗
      (ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8))
    (by rw [← hSsoEq]; sep_perm) ?_
  have hStrVa : ptsTo strPtr .full (ssoBytes24 bs slack) ⊢ ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ := by
    have hne : ssoBytes24 bs slack ≠ [] := by intro h; simp [h] at h24
    have := ptsTo_va_bound (addr := strPtr) (dq := .full) (bs := ssoBytes24 bs slack) hne
    rwa [h24] at this
  refine Entails.trans (sepConj_mono (assert_pure_left hStrVa) (Entails.refl _)) ?_
  refine Entails.trans (Q := ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo strPtr .full (ssoBytes24 bs slack) ∗ ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8))
    (by sep_perm) (pure_sepConj_elim_left fun hStrVa => ?_)
  have hStr64 : strPtr.toNat + 24 ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hStrVa; omega
  have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hreqLeMax : req ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    have := Pure.alignAllocSize_ge (2 * (oldCapBv.toNat + deltaCapBv.toNat)); omega
  have hreqBv : deltaCapBv + oldCapBv = BitVec.ofNat 64 req := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]
  have hOldSzBv : oldSzBv = BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, hOldSz]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hNCopyBv : nCopyBv = BitVec.ofNat 64 nCopy := by
    apply BitVec.eq_of_toNat_eq; simp [nCopy]
  have hNDelBv : nDelBv = BitVec.ofNat 64 nDel := by
    apply BitVec.eq_of_toNat_eq; simp [nDel]
  have hNAddBv : nAddBv = BitVec.ofNat 64 srcBs.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, hAddSz]
    exact (Nat.mod_eq_of_lt hSrcLt64).symm
  have hovf : evalOvfPred .addU .w64 (deltaCapBv + oldCapBv) 9#64 = false := by
    rw [hreqBv]; simp only [evalOvfPred, BitVec.toNat_ofNat, W.bits]; simp; omega
  let w0 := Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0
  let w2 := Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16
  let b0 : BitVec 8 := BitVec.ofNat 8 (bs.length * 2)
  have hw0_and1 : w0 &&& 1#64 = 0#64 := ssoBytes24_word0_and1 holdLen hslack
  have hb0_and1 : b0.zeroExtend 32 &&& 1#32 = 0#32 := sso_b0_and1 holdLen
  wp_erased_steps
  wp_erased_steps
  refine Entails.trans (Q := ptsTo strPtr .full (ssoBytes24 bs slack) ∗
      (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 pNew) ∗
        ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 8))
    (by sep_perm)
    (wpOps_load_u64_slice (base := strPtr) (bs := ssoBytes24 bs slack) (idx := 0) (v := w0)
      (by simp [envGet]) (by omega) (ssoBytes24_read_u64 holdLen hslack (by omega)) ?_)
  refine wpOps_load_u8_slice (base := strPtr) (bs := ssoBytes24 bs slack) (idx := 0) (b := b0)
    (by simp [envGet]) (by omega) ssoBytes24_read0_u8 ?_
  have hCurBv : (if (BitVec.truncate 32 (BitVec.zeroExtend 64 b0) &&& 1#32 == 0#32) = true then
      BitVec.zeroExtend 64 22#32 else (w0 &&& 0xfffffffffffffffe#64) - 1#64) = BitVec.ofNat 64 22 := by
    have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 b0) = BitVec.zeroExtend 32 b0 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [htr, hb0_and1]; rfl
  have hHiMask : bvInsertBits 48 16 0xfffffffffffffff3#64 0x0000000000007fff#64 =
      0x7ffffffffffffff3#64 := by decide
  have hCapEval := eval_grow_cap_bv_le (curCap := 22) (reqCap := req) (by omega) (by omega) hMaxReq
  have hcapGtReq : req < newCap := assignGrowCap_gt_newLen 22 req
  have hcapLeBound : newCap ≤ Pure.alignAllocSize (2 * req) := assignGrowCap_le_double_le (by omega)
  have hcapReq : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ := Nat.le_trans hcapLeBound hMaxReq
  have hcapPhysLe : Mallocng.Pure.mallocPhysCost newCap ≤ maxPhysCost := hPhysBound newCap hcapGtReq hcapLeBound
  have hcapSlotsLe : Mallocng.Pure.mallocSlotsCost newCap ≤ maxSlotsCost := hSlotsBound newCap hcapGtReq
  have hcapPhys : Mallocng.Pure.mallocPhysCost newCap ≤ physAvail := Nat.le_trans hcapPhysLe hPhysAvail
  have hcapSlots : Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail := Nat.le_trans hcapSlotsLe hSlotsAvail
  have hcapGe48 : 48 ≤ newCap := assignGrowCap_ge_48 (by omega)
  have hcapEven : newCap % 2 = 0 := assignGrowCap_even 22 req
  have hNewSzLt : newSz < newCap := by omega
  have hNewCapMax : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
    rw [BitVec.toNat_ofNat]; omega
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost newCap
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
  wp_erased_steps
  simp only [hCurBv, hHiMask, hreqBv, BitVec.zero_or, hCapEval]
  refine wpOps_call_ret64 hNew
    (F := ptsTo (ab 0) .full (Arm64.leBytes64 (w0 &&& 0xfffffffffffffffe#64)) ∗
      ptsTo strPtr .full (ssoBytes24 bs slack) ∗
      ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 pNew) ∗
      ptsTo pNew dq srcBs)
    (postBody := fun newPtr =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap physMid slotsMid)
    (by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        Option.getD_some, cxxNewV4Spec]
      rw [hNewCapMax]
      refine Entails.trans (by sep_perm : _ ⊢ heap physAvail slotsAvail ∗ _)
        (sepConj_mono (pure_sepConj_intro_left ⟨hcapReq, hcapPhys, hcapSlots⟩ (Entails.refl _))
          (Entails.refl _)))
    (fun newPtr => by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        Option.getD_some, cxxNewV4Spec]
      rw [hNewCapMax]; exact Entails.refl _)
    (fun _ hne => cxxNewV4Spec_post_other hne)
    fun newPtr => ?_
  refine Entails.trans (Q :=
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      (ptsTo strPtr .full (ssoBytes24 bs slack) ∗
        ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap physMid slotsMid ∗
        ptsTo (ab 0) .full (Arm64.leBytes64 (w0 &&& 0xfffffffffffffffe#64)) ∗
        ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 pNew) ∗ ptsTo pNew dq srcBs))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hnpNe, _, hnpVa, hnp64⟩ => ?_)
  wp_erased_steps
  have hDec16 : Val.decodeLE MemW.w64 (List.take 8 (List.drop 16 (ssoBytes24 bs slack))) =
      .int .w64 w2 := by
    have hr := ssoBytes24_read_u64 holdLen hslack (off := 16) (by omega)
    unfold AtomSep.Pure.readSlice at hr
    rw [hr]
    simp [Val.decodeLE]; rfl
  simp only [hDec16, hw0_and1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Val.ty, BitVec.zero_or]
  rw [hOldSzBv, hNCopyBv, hNDelBv, hNAddBv]
  -- Unpack SSO string & split `bs` into 3 slices and `newPtr` into 5 uninit chunks
  rw [← ssoMat_eq_ptsTo24 strPtr holdLen hslack, ptsTo_split3_slice hSlice (by omega),
      uninit_split5 hNewSzLt (by omega)]
  have hOldData64 : (strPtr + 1#64).toNat + bs.length ≤ 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Entails.trans (Q := ptsToU64 (ab 0 + 8#64) .full pNew ∗
      ptsTo pNew dq srcBs ∗
      ptsTo (strPtr + 1#64) .full (bs.take nCopy) ∗
      ptsTo (strPtr + 1#64 + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
      ptsToUninit newPtr nCopy ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) nTail ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗
      (ptsToU64 (ab 0) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64 + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1)) ∗
        block newPtr newCap ∗ heap physMid slotsMid))
    (by unfold ptsToU64; sep_perm)
    (grow_blk1_branch_to_7_wp hSlice (by omega) hSrc64 hSrcLt64 hOldData64 hnp64 hNewSzLt
      hMemmove hMemcpy ?_)
  simp only [hw0_and1, beq_self_eq_true, ↓reduceIte]
  have hSplitSso : (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (strPtr + 1#64) .full (bs.take nCopy) ∗
      ptsTo (strPtr + 1#64 + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
      ptsTo (strPtr + 1#64 + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
      ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
      (ptsTo strPtr .full ((ssoBytes24 bs slack).take 8) ∗
       ptsTo (strPtr + 8#64) .full (((ssoBytes24 bs slack).drop 8).take 8) ∗
       ptsTo (strPtr + 16#64) .full ((ssoBytes24 bs slack).drop 16)) := by
    rw [← ptsTo24_split3 strPtr h24, ← hSsoEq, ptsTo_split3_slice hSlice (by omega)]
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  refine Entails.trans (Q := ptsTo strPtr .full ((ssoBytes24 bs slack).take 8) ∗
      ptsTo (strPtr + 8#64) .full (((ssoBytes24 bs slack).drop 8).take 8) ∗
      ptsTo (strPtr + 16#64) .full ((ssoBytes24 bs slack).drop 16) ∗
      (ptsToU64 (ab 0) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        ptsToU64 (ab 0 + 8#64) .full pNew ∗
        ptsTo pNew dq srcBs ∗
        ptsTo newPtr .full (bs.take nCopy) ∗
        ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
        ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 newSz) .full [0#8] ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1)) ∗
        block newPtr newCap ∗ heap physMid slotsMid))
    (by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full (bs.take nCopy) ∗
          ptsTo (strPtr + 1#64 + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
          ptsTo (strPtr + 1#64 + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗ _) ?_
      rw [hSplitSso]; sep_perm)
    (grow_blk9_wp (by rw [List.length_take, h24]; rfl)
      (by rw [List.length_take, List.length_drop, h24]; rfl)
      (by rw [List.length_drop, h24]) ?_)
  dsimp only [post, growPost]
  refine Entails.trans ?_
    (grow_pack_post (v0 := w0 &&& 0xfffffffffffffffe#64) (physOut := physMid) (slotsOut := slotsMid)
      hSlice hAb64 hcapEven (by omega) hcapGtReq hNewSzLt hnpNe hnpVa
      (by omega) (by omega))
  sep_perm

private theorem grow_long_wp
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall envCtx 3 3 (freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter))
    (cap : Nat) (dataPtr : BitVec 64)
    (hCapLe : cap - 1 ≤ oldCapBv.toNat + deltaCapBv.toNat) :
    (LibcxxStringLongAt block strPtr bs cap dataPtr ∗ ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        (growPost ab heap block dq bs srcBs physAvail slotsAvail maxPhysCost maxSlotsCost
          strPtr oldCapBv deltaCapBv nCopyBv nDelBv pNew)
        (fun _ => ⌜False⌝) onExit
        [.int .w64 strPtr, .int .w64 oldCapBv, .int .w64 deltaCapBv, .int .w64 oldSzBv,
         .int .w64 nCopyBv, .int .w64 nDelBv, .int .w64 nAddBv, .int .w64 pNew] := by
  let req := oldCapBv.toNat + deltaCapBv.toNat
  let nCopy := nCopyBv.toNat
  let nDel := nDelBv.toNat
  let nTail := bs.length - (nCopy + nDel)
  let newSz := nCopy + srcBs.length + nTail
  let newCap := assignGrowCap (cap - 1) req
  let outBs := bs.take nCopy ++ srcBs ++ bs.drop (nCopy + nDel)
  let post := growPost ab heap block dq bs srcBs physAvail slotsAvail maxPhysCost maxSlotsCost
    strPtr oldCapBv deltaCapBv nCopyBv nDelBv pNew
  change _ ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
    post (fun _ => ⌜False⌝) onExit _
  let w0 : BitVec 64 := BitVec.ofNat 64 cap ||| 1#64
  let b0 : BitVec 8 := w0.extractLsb' 0 8
  unfold LibcxxStringLongAt
  refine Entails.trans (Q := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
      dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
      (ptsToU64 strPtr .full w0 ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap ∗ ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8))
    (by sep_perm)
    (pure_sepConj_elim_left fun ⟨hcapEven, hcapGe24, holdLenLt, hdataNe, hdataVa⟩ => ?_)
  have hcap64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
  have hdata64 : dataPtr.toNat + cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
  have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hreqLeMax : req ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    have := Pure.alignAllocSize_ge (2 * (oldCapBv.toNat + deltaCapBv.toNat)); omega
  have hcapGtReq : req < newCap := assignGrowCap_gt_newLen (cap - 1) req
  have hcapLeBound : newCap ≤ Pure.alignAllocSize (2 * req) := assignGrowCap_le_double_le hCapLe
  have hcapReq : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ := Nat.le_trans hcapLeBound hMaxReq
  have hcapPhysLe : Mallocng.Pure.mallocPhysCost newCap ≤ maxPhysCost := hPhysBound newCap hcapGtReq hcapLeBound
  have hcapSlotsLe : Mallocng.Pure.mallocSlotsCost newCap ≤ maxSlotsCost := hSlotsBound newCap hcapGtReq
  have hcapPhys : Mallocng.Pure.mallocPhysCost newCap ≤ physAvail := Nat.le_trans hcapPhysLe hPhysAvail
  have hcapSlots : Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail := Nat.le_trans hcapSlotsLe hSlotsAvail
  have hcapGe48 : 48 ≤ newCap := assignGrowCap_ge_48 (by omega)
  have hcapEven' : newCap % 2 = 0 := assignGrowCap_even (cap - 1) req
  have hNewSzLt : newSz < newCap := by omega
  have hNewCapMax : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
    rw [BitVec.toNat_ofNat]; omega
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost newCap
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
  have hreqBv : deltaCapBv + oldCapBv = BitVec.ofNat 64 req := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]
  have hOldSzBv : oldSzBv = BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, hOldSz]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hNCopyBv : nCopyBv = BitVec.ofNat 64 nCopy := by
    apply BitVec.eq_of_toNat_eq; simp [nCopy]
  have hNDelBv : nDelBv = BitVec.ofNat 64 nDel := by
    apply BitVec.eq_of_toNat_eq; simp [nDel]
  have hNAddBv : nAddBv = BitVec.ofNat 64 srcBs.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, hAddSz]
    exact (Nat.mod_eq_of_lt hSrcLt64).symm
  have hovf : evalOvfPred .addU .w64 (deltaCapBv + oldCapBv) 9#64 = false := by
    rw [hreqBv]; simp only [evalOvfPred, BitVec.toNat_ofNat, W.bits]; simp; omega
  have hw0_and1 : w0 &&& 1#64 = 1#64 := long_w0_and1 cap
  have hb0_and1 : b0.zeroExtend 32 &&& 1#32 = 1#32 := long_b0_and1 cap
  have hcapMask : w0 &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap :=
    bv64_mask_even_long hcapEven hcap64
  have hcapSub1 : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hHiMask : bvInsertBits 48 16 0xfffffffffffffff3#64 0x0000000000007fff#64 =
      0x7ffffffffffffff3#64 := by decide
  have hCapEval := eval_grow_cap_bv_le (curCap := cap - 1) (reqCap := req) (by omega) hCapLe hMaxReq
  wp_erased_steps
  wp_erased_steps
  refine Entails.trans (Q := ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
      (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 pNew) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap ∗ ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 8))
    (by unfold ptsToU64; sep_perm)
    (wpOps_load_u8_slice (base := strPtr) (bs := Arm64.leBytes64 w0) (idx := 0) (b := b0)
      (by simp [envGet]) (by simp [Arm64.leBytes64])
      (by simp [AtomSep.Pure.readSlice, Arm64.leBytes64, b0]) ?_)
  have hCurBv : (if (BitVec.truncate 32 (BitVec.zeroExtend 64 b0) &&& 1#32 == 0#32) = true then
      BitVec.zeroExtend 64 22#32 else (w0 &&& 0xfffffffffffffffe#64) - 1#64) =
      BitVec.ofNat 64 (cap - 1) := by
    have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 b0) = BitVec.zeroExtend 32 b0 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [htr, hb0_and1, show (1#32 == 0#32) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, hcapMask, hcapSub1]
  wp_erased_steps
  simp only [hCurBv, hHiMask, hreqBv, BitVec.zero_or, hCapEval]
  rw [hcapMask]
  refine wpOps_call_ret64 hNew
    (F := ptsTo (ab 0) .full (Arm64.leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
      ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 pNew) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block dataPtr cap ∗ ptsTo pNew dq srcBs)
    (postBody := fun newPtr =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap physMid slotsMid)
    (by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        Option.getD_some, cxxNewV4Spec]
      rw [hNewCapMax]
      refine Entails.trans (by sep_perm : _ ⊢ heap physAvail slotsAvail ∗ _)
        (sepConj_mono (pure_sepConj_intro_left ⟨hcapReq, hcapPhys, hcapSlots⟩ (Entails.refl _))
          (Entails.refl _)))
    (fun newPtr => by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        Option.getD_some, cxxNewV4Spec]
      rw [hNewCapMax]; exact Entails.refl _)
    (fun _ hne => cxxNewV4Spec_post_other hne)
    fun newPtr => ?_
  refine Entails.trans (Q :=
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap physMid slotsMid ∗
        ptsTo (ab 0) .full (Arm64.leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
        ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 pNew) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap ∗ ptsTo pNew dq srcBs))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hnpNe, _, hnpVa, hnp64⟩ => ?_)
  wp_erased_steps
  simp only [hw0_and1, show (1#64 == 0#64) = false from rfl, Bool.not_false, ↓reduceIte,
    BitVec.zero_or]
  rw [hOldSzBv, hNCopyBv, hNDelBv, hNAddBv]
  have hDataSplit : ptsTo dataPtr .full (bs ++ [0#8]) =
      (ptsTo dataPtr .full (bs.take nCopy) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) := by
    rw [ptsTo_append (by simp; omega), ptsTo_split3_slice hSlice (by omega)]
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hDataSplit, uninit_split5 hNewSzLt (by omega)]
  refine Entails.trans (Q := ptsToU64 (ab 0 + 8#64) .full pNew ∗
      ptsTo pNew dq srcBs ∗
      ptsTo dataPtr .full (bs.take nCopy) ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗
      ptsToUninit newPtr nCopy ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) srcBs.length ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) nTail ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 newSz) 1 ∗
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 strPtr .full w0 ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo (dataPtr + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1)) ∗
        block newPtr newCap ∗ heap physMid slotsMid))
    (by unfold ptsToU64; sep_perm)
    (grow_blk1_branch_to_7_wp hSlice (by omega) hSrc64 hSrcLt64 (by omega) hnp64 hNewSzLt
      hMemmove hMemcpy ?_)
  simp only [hw0_and1, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  -- Block 8: load `cap` from `[ab 0 + 0]`, call `_ZdlPvm(dataPtr, cap)` -> Block 9
  wp_erased_steps
  simp only [BitVec.zero_or]
  refine wpOps_call_void (hDel dataPtr cap physMid slotsMid)
    (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 8#64) .full pNew ∗ ptsTo pNew dq srcBs ∗
      ptsToU64 strPtr .full w0 ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      ptsTo newPtr .full (bs.take nCopy) ∗
      ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
      ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
      ptsTo (newPtr + BitVec.ofNat 64 newSz) .full [0#8] ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1)) ∗
      block newPtr newCap)
    (postBody := heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
    (by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, freeBlockBupdV4Spec]
      have hOldBufUninit : (ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
          |==> ptsToUninit dataPtr cap :=
        ptsTo_merge_uninit (by simp) (by simp; omega) (by omega)
      refine Entails.trans (Q := ((ptsTo dataPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
          block dataPtr cap ∗ heap physMid slotsMid) ∗
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (ab 0 + 8#64) .full pNew ∗ ptsTo pNew dq srcBs ∗
            ptsToU64 strPtr .full w0 ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo newPtr .full (bs.take nCopy) ∗
            ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
            ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
            ptsTo (newPtr + BitVec.ofNat 64 newSz) .full [0#8] ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1)) ∗
            block newPtr newCap))
        (by rw [hDataSplit]; sep_perm)
        (sepConj_mono
          (pure_sepConj_intro_left ⟨rfl, hdataNe⟩
            (sepConj_mono hOldBufUninit (Entails.refl _)))
          (Entails.refl _)))
    (by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, freeBlockBupdV4Spec]
      exact Entails.refl _)
    (fun r rs => by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, freeBlockBupdV4Spec]
      exact Entails.refl _)
    ?_
  wp_erased_steps
  -- Block 9: write 3 Long header words -> `ret []`
  refine Entails.trans (Q := ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
      ptsTo (strPtr + 8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo (strPtr + 16#64) .full (Arm64.leBytes64 dataPtr) ∗
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 8#64) .full pNew ∗ ptsTo pNew dq srcBs ∗
        ptsTo newPtr .full (bs.take nCopy) ∗
        ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full srcBs ∗
        ptsTo (newPtr + BitVec.ofNat 64 (nCopy + srcBs.length)) .full (bs.drop (nCopy + nDel)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 newSz) .full [0#8] ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newSz + 1)) (newCap - (newSz + 1)) ∗
        block newPtr newCap ∗
        heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid))
    (by unfold ptsToU64; sep_perm)
    (grow_blk9_wp (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
      (AtomSep.Pure.leBytes64_length _) ?_)
  dsimp only [post, growPost]
  refine Entails.trans ?_
    (grow_pack_post (v0 := BitVec.ofNat 64 cap)
      (physOut := physMid + Mallocng.Pure.freePhysRefund cap) (slotsOut := slotsMid)
      hSlice hAb64 hcapEven' (by omega) hcapGtReq hNewSzLt hnpNe hnpVa
      (by omega) (by omega))
  sep_perm

end GrowBranches

/-! ## 5. Main `wpFnTerm` Body Proof (`stringGrow_wp`) -/

public section

/-- Complete V4 `.erased` `wpFnTerm` body proof for `stringGrow_l1`
    (`basic_string<char>::__grow_by_and_replace`), covering both SSO and Long inputs, all three
    conditional memory copies, Long-mode `_ZdlPvm`, exact budget-slack preservation, and full
    `allocaRes stringGrow_l1.allocas ab` reclamation inside `|==>`. -/
theorem stringGrow_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (physAvail slotsAvail maxPhysCost maxSlotsCost : Nat)
    (strPtr oldCapBv deltaCapBv oldSzBv nCopyBv nDelBv nAddBv pNew : BitVec 64)
    (hOldSz : oldSzBv.toNat = bs.length)
    (hSlice : nCopyBv.toNat + nDelBv.toNat ≤ bs.length)
    (hAddSz : nAddBv.toNat = srcBs.length)
    (hReqGt22 : 22 < oldCapBv.toNat + deltaCapBv.toNat)
    (hReq64 : oldCapBv.toNat + deltaCapBv.toNat < 2 ^ 64)
    (hNewSzLeReq : bs.length - nDelBv.toNat + srcBs.length ≤ oldCapBv.toNat + deltaCapBv.toNat)
    (hMaxReq : Pure.alignAllocSize (2 * (oldCapBv.toNat + deltaCapBv.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhysBound : ∀ c, oldCapBv.toNat + deltaCapBv.toNat < c →
      c ≤ Pure.alignAllocSize (2 * (oldCapBv.toNat + deltaCapBv.toNat)) →
      Mallocng.Pure.mallocPhysCost c ≤ maxPhysCost)
    (hSlotsBound : ∀ c, oldCapBv.toNat + deltaCapBv.toNat < c →
      Mallocng.Pure.mallocSlotsCost c ≤ maxSlotsCost)
    (hPhysAvail : maxPhysCost ≤ physAvail) (hSlotsAvail : maxSlotsCost ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemmove : ∀ slice : List (BitVec 8), arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec .full slice))
    (hMemcpy : arm64V4Arch.hasCall envCtx 2 2 (memcpyBupdV4Spec dq srcBs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall envCtx 3 3 (freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter)) :
    (LibcxxStringCapLeMatAt block strPtr bs (oldCapBv.toNat + deltaCapBv.toNat) ∗
      ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗ allocaRes stringGrow_l1.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringGrow_l1 ab
        (fun rets => |==> (allocaRes stringGrow_l1.allocas ab ∗
          ⌜rets = []⌝ ∗
          (∃ₛ cap' dataPtr', ⌜oldCapBv.toNat + deltaCapBv.toNat < cap'⌝ ∗
            LibcxxStringLongAt block strPtr
              (bs.take nCopyBv.toNat ++ srcBs ++ bs.drop (nCopyBv.toNat + nDelBv.toNat)) cap' dataPtr') ∗
          ptsTo pNew dq srcBs ∗
          (∃ₛ phys' slots', ⌜physAvail - maxPhysCost ≤ phys' ∧ slotsAvail - maxSlotsCost ≤ slots'⌝ ∗
            heap phys' slots')))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 strPtr, .int .w64 oldCapBv, .int .w64 deltaCapBv, .int .w64 oldSzBv,
         .int .w64 nCopyBv, .int .w64 nDelBv, .int .w64 nAddBv, .int .w64 pNew] := by
  have hSrcVa : (ptsTo pNew dq srcBs) ⊢
      ⌜pNew.toNat + srcBs.length ≤ 2 ^ 64 ∧ srcBs.length < 2 ^ 64⌝ := by
    by_cases hne : srcBs = []
    · rw [hne, List.length_nil, Nat.add_zero]
      exact pure_intro ⟨Nat.le_of_lt pNew.isLt, by decide⟩
    · refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => pure_intro ?_)
      unfold USER_VA_LIMIT at h; omega
  conv => lhs; rw [alloca_split16]
  refine Entails.trans (Q := ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
      (LibcxxStringCapLeMatAt block strPtr bs (oldCapBv.toNat + deltaCapBv.toNat) ∗
        ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8))
    (by sep_perm) (pure_sepConj_elim_left fun hAb64 => ?_)
  refine Entails.trans
    (sepConj_mono (Entails.refl _) (sepConj_mono (assert_pure_left hSrcVa) (Entails.refl _))) ?_
  refine Entails.trans (Q := ⌜pNew.toNat + srcBs.length ≤ 2 ^ 64 ∧ srcBs.length < 2 ^ 64⌝ ∗
      (LibcxxStringCapLeMatAt block strPtr bs (oldCapBv.toNat + deltaCapBv.toNat) ∗
        ptsTo pNew dq srcBs ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hSrc64, hSrcLt64⟩ => ?_)
  unfold LibcxxStringCapLeMatAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun slack =>
      grow_sso_wp heap block dq bs srcBs physAvail slotsAvail maxPhysCost maxSlotsCost
        strPtr oldCapBv deltaCapBv oldSzBv nCopyBv nDelBv nAddBv pNew
        hOldSz hSlice hAddSz hReqGt22 hReq64 hNewSzLeReq hMaxReq hPhysBound hSlotsBound
        hPhysAvail hSlotsAvail hSrc64 hSrcLt64 hAb64 hNew hMemmove hMemcpy slack
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun dataPtr => ?_
    refine Entails.trans (Q := ⌜cap - 1 ≤ oldCapBv.toNat + deltaCapBv.toNat⌝ ∗
        (LibcxxStringLongAt block strPtr bs cap dataPtr ∗ ptsTo pNew dq srcBs ∗
          heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8))
      (by sep_perm)
      (pure_sepConj_elim_left fun hCapLe =>
        grow_long_wp heap block dq bs srcBs physAvail slotsAvail maxPhysCost maxSlotsCost
          strPtr oldCapBv deltaCapBv oldSzBv nCopyBv nDelBv nAddBv pNew
          hOldSz hSlice hAddSz hReqGt22 hReq64 hNewSzLeReq hMaxReq hPhysBound hSlotsBound
          hPhysAvail hSlotsAvail hSrc64 hSrcLt64 hAb64 hNew hMemmove hMemcpy hDel cap dataPtr hCapLe)

end -- public section

end VerifiedLibraries.Libcxx
