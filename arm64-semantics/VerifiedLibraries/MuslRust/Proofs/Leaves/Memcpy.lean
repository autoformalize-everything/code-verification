/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.MemcpyDecomp
import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# `memcpy` (`MuslRust` AArch64 `src/string/aarch64/memcpy.S` V4 Shallow Proof)

Verifies `memcpyAtom` (`396` B, `99` insns, `stackNeed := 0`) across all size paths
(`n = 0`, `1..32`, `33..64`, `65..96`, `97..128`, and `n ≥ 129` destination-aligned 64-byte
loop + epilogue) via ProofLib V4 Shallow (`memcpy_l2` + `memcpy_lowerSound` `NoTpidr`) against
`memcpyUninitSpec` and `memcpySpec`, and registers `@[fn_spec "memcpy"]`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace VerifiedLibraries.MuslRust

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.Generated.MemcpyDecomp
open VerifiedLibraries.MuslRust.MemcpyTac VerifiedLibraries.MuslRust.V4

private abbrev w64Val (srcBs : List (BitVec 8)) (off : Nat) : Val :=
  sliceVal .w64 srcBs off

/-! ## 1. Pure Comparison, Alignment, & 97..128 Re-Anchoring Lemmas -/

private theorem ult_lit_true_to_le {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 n) = true) : c + 1 ≤ n := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn] at h
  have := of_decide_eq_true h; omega

private theorem ult_lit_false_to_le {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 n) = false) : n ≤ c := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn] at h
  have := of_decide_eq_false h; omega

private theorem ule_lit_true_to_le {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n).ule (BitVec.ofNat 64 c) = true) : n ≤ c := by
  rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn] at h
  exact of_decide_eq_true h

private theorem ule_lit_false_to_le {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n).ule (BitVec.ofNat 64 c) = false) : c + 1 ≤ n := by
  rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn] at h
  have := of_decide_eq_false h; omega

private theorem and8_zero_true_le7 {n : Nat} (hle : n ≤ 15)
    (h : ((BitVec.ofNat 64 n &&& 8#64) == 0#64) = true) : n ≤ 7 := by
  have hfin : ∀ k : Fin 16, ((BitVec.ofNat 64 k.val &&& 8#64) == 0#64) = true → k.val ≤ 7 := by decide
  exact hfin ⟨n, by omega⟩ h

private theorem and8_zero_false_ge8 {n : Nat} (hle : n ≤ 15)
    (h : ((BitVec.ofNat 64 n &&& 8#64) == 0#64) = false) : 8 ≤ n := by
  have hfin : ∀ k : Fin 16, ((BitVec.ofNat 64 k.val &&& 8#64) == 0#64) = false → 8 ≤ k.val := by decide
  exact hfin ⟨n, by omega⟩ h

private theorem and4_zero_true_le3 {n : Nat} (hle : n ≤ 7)
    (h : ((BitVec.ofNat 64 n &&& 4#64) == 0#64) = true) : n ≤ 3 := by
  have hfin : ∀ k : Fin 8, ((BitVec.ofNat 64 k.val &&& 4#64) == 0#64) = true → k.val ≤ 3 := by decide
  exact hfin ⟨n, by omega⟩ h

private theorem and4_zero_false_ge4 {n : Nat} (hle : n ≤ 7)
    (h : ((BitVec.ofNat 64 n &&& 4#64) == 0#64) = false) : 4 ≤ n := by
  have hfin : ∀ k : Fin 8, ((BitVec.ofNat 64 k.val &&& 4#64) == 0#64) = false → 4 ≤ k.val := by decide
  exact hfin ⟨n, by omega⟩ h

private theorem beq_zero_true_eq0 {n : Nat} (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n == 0#64) = true) : n = 0 := by
  have heq : BitVec.ofNat 64 n = 0#64 := LawfulBEq.eq_of_beq h
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at ht
  exact ht

private theorem beq_zero_false_pos {n : Nat} (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n == 0#64) = false) : 1 ≤ n := by
  apply Nat.pos_of_ne_zero
  intro hz; subst hz; simp at h

private theorem readSlice_append_adj {bs : List (BitVec 8)} {off w1 w2 : Nat} :
    AtomSep.Pure.readSlice bs off w1 ++ AtomSep.Pure.readSlice bs (off + w1) w2 =
      AtomSep.Pure.readSlice bs off (w1 + w2) := by
  unfold AtomSep.Pure.readSlice
  rw [List.take_add, List.drop_drop]

private theorem split_uninit_97_128_mid32 {dst : BitVec 64} {n : Nat}
    (hn_lo : 97 ≤ n) (hn_hi : n ≤ 128) :
    ptsToUninit dst n =
      (ptsToUninit dst (n - 64) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (n - 64)) 32 ∗
        ptsToUninit (dst + BitVec.ofNat 64 (n - 32)) 32) := by
  conv => lhs; rw [show n = (n - 64) + (32 + 32) by omega]
  rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
  simp only [AtomSep.atomAddr_add_off_add, show (n - 64) + 32 = n - 32 by omega]

private theorem merge_two_ptsTo8 {dst : BitVec 64} {srcBs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 16 ≤ srcBs.length) :
    (ptsTo (dst + BitVec.ofNat 64 off) .full (AtomSep.Pure.readSlice srcBs off 8) ∗
      ptsTo (dst + BitVec.ofNat 64 (off + 8)) .full (AtomSep.Pure.readSlice srcBs (off + 8) 8)) =
    ptsTo (dst + BitVec.ofNat 64 off) .full (AtomSep.Pure.readSlice srcBs off 16) := by
  have h1 : (AtomSep.Pure.readSlice srcBs off 8).length = 8 := AtomSep.Pure.readSlice_length (by omega)
  have h2 : (AtomSep.Pure.readSlice srcBs (off + 8) 8).length = 8 := AtomSep.Pure.readSlice_length (by omega)
  have happ := ptsTo_append (addr := dst + BitVec.ofNat 64 off) (dq := .full)
    (bs1 := AtomSep.Pure.readSlice srcBs off 8) (bs2 := AtomSep.Pure.readSlice srcBs (off + 8) 8)
    (by rw [h1, h2]; omega)
  rw [readSlice_append_adj, h1, AtomSep.atomAddr_add_off_add] at happ
  exact happ.symm

private theorem reanchor_97_128_u64 {dst : BitVec 64} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 97 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (ptsToUninit dst (srcBs.length - 64) ∗
      ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 64)) .full
        (AtomSep.Pure.readSlice srcBs (srcBs.length - 64) 8) ∗
      ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 56)) .full
        (AtomSep.Pure.readSlice srcBs (srcBs.length - 56) 8) ∗
      ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 48)) .full
        (AtomSep.Pure.readSlice srcBs (srcBs.length - 48) 8) ∗
      ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 40)) .full
        (AtomSep.Pure.readSlice srcBs (srcBs.length - 40) 8)) ⊢
      |==> (DstPrefix dst srcBs 64 0 ∗
        ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96))) := by
  have _ := hdst_bound
  let n := srcBs.length
  have hm1 : (ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 8) ∗
      ptsTo (dst + BitVec.ofNat 64 (n - 56)) .full (AtomSep.Pure.readSlice srcBs (n - 56) 8)) =
      ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 16) := by
    rw [show n - 56 = (n - 64) + 8 by omega]
    exact merge_two_ptsTo8 (by omega)
  have hm2 : (ptsTo (dst + BitVec.ofNat 64 (n - 48)) .full (AtomSep.Pure.readSlice srcBs (n - 48) 8) ∗
      ptsTo (dst + BitVec.ofNat 64 (n - 40)) .full (AtomSep.Pure.readSlice srcBs (n - 40) 8)) =
      ptsTo (dst + BitVec.ofNat 64 (n - 48)) .full (AtomSep.Pure.readSlice srcBs (n - 48) 16) := by
    rw [show n - 40 = (n - 48) + 8 by omega]
    exact merge_two_ptsTo8 (by omega)
  have hmerge32 :
      (ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 16) ∗
        ptsTo (dst + BitVec.ofNat 64 (n - 48)) .full (AtomSep.Pure.readSlice srcBs (n - 48) 16)) =
      ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 32) := by
    have h16a : (AtomSep.Pure.readSlice srcBs (n - 64) 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
    have h16b : (AtomSep.Pure.readSlice srcBs (n - 64 + 16) 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
    have h48 : (n - 64) + 16 = n - 48 := by omega
    have happ := ptsTo_append (addr := dst + BitVec.ofNat 64 (n - 64)) (dq := .full)
      (bs1 := AtomSep.Pure.readSlice srcBs (n - 64) 16)
      (bs2 := AtomSep.Pure.readSlice srcBs (n - 64 + 16) 16) (by rw [h16a, h16b]; omega)
    rw [readSlice_append_adj, h16a, AtomSep.atomAddr_add_off_add, h48] at happ
    exact happ.symm
  have hsplit32 :
      ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 32) =
      (ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) (128 - n)) ∗
        ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (n - 96))) := by
    have hslice : AtomSep.Pure.readSlice srcBs (n - 64) 32 =
        AtomSep.Pure.readSlice srcBs (n - 64) (128 - n) ++ AtomSep.Pure.readSlice srcBs 64 (n - 96) := by
      calc AtomSep.Pure.readSlice srcBs (n - 64) 32
        _ = AtomSep.Pure.readSlice srcBs (n - 64) ((128 - n) + (n - 96)) := by congr 1; omega
        _ = AtomSep.Pure.readSlice srcBs (n - 64) (128 - n) ++
              AtomSep.Pure.readSlice srcBs ((n - 64) + (128 - n)) (n - 96) := readSlice_append_adj.symm
        _ = _ := by rw [show (n - 64) + (128 - n) = 64 by omega]
    have hlen_l : (AtomSep.Pure.readSlice srcBs (n - 64) (128 - n)).length = 128 - n :=
      AtomSep.Pure.readSlice_length (by omega)
    have hlen_r : (AtomSep.Pure.readSlice srcBs 64 (n - 96)).length = n - 96 :=
      AtomSep.Pure.readSlice_length (by omega)
    rw [hslice]
    have happ := ptsTo_append (addr := dst + BitVec.ofNat 64 (n - 64)) (dq := .full)
      (bs1 := AtomSep.Pure.readSlice srcBs (n - 64) (128 - n))
      (bs2 := AtomSep.Pure.readSlice srcBs 64 (n - 96)) (by rw [hlen_l, hlen_r]; omega)
    rw [hlen_l, AtomSep.atomAddr_add_off_add, show (n - 64) + (128 - n) = 64 by omega] at happ
    exact happ
  have hu64 :
      (ptsToUninit dst (n - 64) ∗ ptsToUninit (dst + BitVec.ofNat 64 (n - 64)) (128 - n)) =
      DstPrefix dst srcBs 64 0 := by
    rw [← dstPrefix_zero]; symm
    conv => lhs; rw [show (64 : Nat) = (n - 64) + (128 - n) by omega]
    exact ptsToUninit_add (by omega)
  have hlen_l : (AtomSep.Pure.readSlice srcBs (n - 64) (128 - n)).length = 128 - n :=
    AtomSep.Pure.readSlice_length (by omega)
  refine Entails.trans (Q := ptsToUninit dst (n - 64) ∗
      ((ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 8) ∗
          ptsTo (dst + BitVec.ofNat 64 (n - 56)) .full (AtomSep.Pure.readSlice srcBs (n - 56) 8)) ∗
        (ptsTo (dst + BitVec.ofNat 64 (n - 48)) .full (AtomSep.Pure.readSlice srcBs (n - 48) 8) ∗
          ptsTo (dst + BitVec.ofNat 64 (n - 40)) .full (AtomSep.Pure.readSlice srcBs (n - 40) 8))))
    (by sep_perm) ?_
  rw [hm1, hm2, hmerge32, hsplit32]
  refine Entails.trans ?_
    (bupd_mono (P := (ptsToUninit dst (n - 64) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (n - 64)) (AtomSep.Pure.readSlice srcBs (n - 64) (128 - n)).length) ∗
      ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (n - 96)))
      (by rw [hlen_l, hu64]; exact Entails.rfl))
  sep_frame

private theorem combine_97_128 {dst : BitVec 64} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 97 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (DstPrefix dst srcBs 64 64 ∗
      ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32) =
    DstPrefix dst srcBs srcBs.length (srcBs.length - 32) := by
  have _ := hdst_bound
  unfold DstPrefix
  simp only [Nat.sub_self, ptsToUninit_zero, sepConj_emp,
    show srcBs.length - (srcBs.length - 32) = 32 by omega]
  have hlen64 : (srcBs.take 64).length = 64 := by simp; omega
  have hlen_r : (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)).length = srcBs.length - 96 :=
    AtomSep.Pure.readSlice_length (by omega)
  have happ := ptsTo_append (addr := dst) (dq := .full)
    (bs1 := srcBs.take 64) (bs2 := AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96))
    (by rw [hlen64, hlen_r]; omega)
  rw [hlen64, take_append_readSlice, show 64 + (srcBs.length - 96) = srcBs.length - 32 by omega] at happ
  change (ptsTo dst .full (srcBs.take 64) ∗
    ptsTo (dst + BitVec.ofNat 64 64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)) ∗
    ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32) = _
  rw [← sepConj_assoc, ← happ]

private theorem and_15_toNat_eq_mod (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 4 - 1) = x.toNat % 16
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

private theorem and_not15_eq_sub_and15 (x : BitVec 64) :
    x &&& 0xfffffffffffffff0#64 = x - (x &&& 15#64) := by
  have hmask : ∀ j : Fin 64,
      (0xfffffffffffffff0#64 : BitVec 64).getLsbD j.val = decide (4 ≤ j.val) := by decide
  have hlsl : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm := hmask ⟨i, hi⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and, hm]
    by_cases h4 : i < 4
    · simp [h4, show ¬ (4 ≤ i) by omega]
    · simp [h4, show 4 ≤ i by omega]
  have hsum : (x &&& 0xfffffffffffffff0#64) + (x &&& 15#64) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [hlsl, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, and_15_toNat_eq_mod]
    have hdiv : (x.toNat / 16) * 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
    rw [Nat.mod_eq_of_lt hdiv, show (x.toNat / 16) * 16 = 16 * (x.toNat / 16) by omega,
        Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]
  conv => rhs; arg 1; rw [← hsum]
  rw [BitVec.add_sub_cancel]

private theorem sub_low_eq_add_head_sub16 (base : BitVec 64) {low : Nat} (hlow : low < 16) :
    base - BitVec.ofNat 64 low = base + BitVec.ofNat 64 (16 - low) - 16#64 := by
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (16 - low) + BitVec.ofNat 64 low := by
    rw [← BitVec.ofNat_add, show (16 - low) + low = 16 by omega]
  rw [h16, ← BitVec.sub_sub, BitVec.add_sub_cancel]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [(Nat.sub_add_cancel hle).symm]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem x3_step_64 (base : BitVec 64) (curOff : Nat) :
    base + BitVec.ofNat 64 curOff - 16#64 + 64#64 =
      base + BitVec.ofNat 64 (curOff + 64) - 16#64 := by
  have h1 : (64#64 : BitVec 64) = 16#64 + 48#64 := rfl
  have hsum : (base + BitVec.ofNat 64 curOff - 16#64 + 64#64) + 16#64 =
      base + BitVec.ofNat 64 (curOff + 64) := by
    rw [h1, ← BitVec.add_assoc (base + BitVec.ofNat 64 curOff - 16#64), BitVec.sub_add_cancel,
        BitVec.add_assoc (base + _), show (48#64 : BitVec 64) + 16#64 = 64#64 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hsum, BitVec.add_sub_cancel]

private theorem extract_single_byte_ptsTo {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {idx : Nat} (hidx : idx < bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs ⊢ ptsTo (addr + BitVec.ofNat 64 idx) dq (AtomSep.Pure.readSlice bs idx 1) := by
  have hsplit : bs = bs.take idx ++ (AtomSep.Pure.readSlice bs idx 1 ++ bs.drop (idx + 1)) := by
    rw [← List.append_assoc, take_append_readSlice, List.take_append_drop]
  have hlen_t : (bs.take idx).length = idx := List.length_take_of_le (by omega)
  have hlen_s : (AtomSep.Pure.readSlice bs idx 1).length = 1 := AtomSep.Pure.readSlice_length (by omega)
  have hlen_d : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := List.length_drop
  conv => lhs; rw [hsplit]
  rw [ptsTo_append (by rw [hlen_t, List.length_append, hlen_s, hlen_d]; omega), hlen_t]
  rw [ptsTo_append (by rw [hlen_s, hlen_d]; omega)]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem len_add_low_lt_two_pow_64 {dst src : BitVec 64} {dq : Dfrac}
    {srcBs : List (BitVec 8)} {F : SepProp}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lt : srcBs.length < 2 ^ 64) (hn_16 : 16 ≤ srcBs.length) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 16)) ∗ F) ⊢
      ⌜srcBs.length + (dst &&& 15#64).toNat < 2 ^ 64⌝ := by
  by_cases hlt : srcBs.length + (dst &&& 15#64).toNat < 2 ^ 64
  · exact pure_intro hlt
  · have hmod := and_15_toNat_eq_mod dst
    have hlow_lt : (dst &&& 15#64).toNat < 16 := by rw [hmod]; exact Nat.mod_lt _ (by decide)
    have hlow_pos : 1 ≤ (dst &&& 15#64).toNat := by omega
    have hdst_pos : 1 ≤ dst.toNat := by
      cases hd : dst.toNat with
      | zero => rw [hd] at hmod; omega
      | succ _ => omega
    have hdst_le15 : dst.toNat ≤ 15 := by omega
    have hsrc_le15 : src.toNat ≤ 15 := by omega
    let i0 := 15 - dst.toNat
    let i1 := 15 - src.toNat
    have hlen_t16 : (srcBs.take 16).length = 16 := List.length_take_of_le hn_16
    have hi0_lt : i0 < (srcBs.take 16).length := by omega
    have hi1_lt : i1 < srcBs.length := by omega
    have haddr0 : dst + BitVec.ofNat 64 i0 = 15#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show i0 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show dst.toNat + i0 < 2 ^ 64 by omega)]
      show dst.toNat + (15 - dst.toNat) = 15; omega
    have haddr1 : src + BitVec.ofNat 64 i1 = 15#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show i1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show src.toNat + i1 < 2 ^ 64 by omega)]
      show src.toNat + (15 - src.toNat) = 15; omega
    have hext0 : ptsTo dst .full (srcBs.take 16) ⊢
        ptsTo 15#64 .full (AtomSep.Pure.readSlice (srcBs.take 16) i0 1) := by
      rw [← haddr0]; exact extract_single_byte_ptsTo hi0_lt (by rw [hlen_t16]; omega)
    have hext1 : ptsTo src dq srcBs ⊢ ptsTo 15#64 dq (AtomSep.Pure.readSlice srcBs i1 1) := by
      rw [← haddr1]; exact extract_single_byte_ptsTo hi1_lt (by omega)
    have hpos0 : 0 < (AtomSep.Pure.readSlice (srcBs.take 16) i0 1).length := by
      rw [AtomSep.Pure.readSlice_length (by omega)]; omega
    have hpos1 : 0 < (AtomSep.Pure.readSlice srcBs i1 1).length := by
      rw [AtomSep.Pure.readSlice_length (by omega)]; omega
    have hfalse : (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 16)) ∗ F) ⊢ ⌜False⌝ := by
      rw [memcpyWorld_interp_eq]
      unfold DstPrefix
      refine Entails.trans
        (Q := ptsTo dst .full (srcBs.take 16) ∗ ptsTo src dq srcBs)
        (Entails.trans (by sep_perm :
          ((ptsTo src dq srcBs ∗
              (ptsTo dst .full (srcBs.take 16) ∗ ptsToUninit (dst + 16#64) (srcBs.length - 16))) ∗ F) ⊢
            ((ptsTo dst .full (srcBs.take 16) ∗ ptsTo src dq srcBs) ∗
              (ptsToUninit (dst + 16#64) (srcBs.length - 16) ∗ F)))
          (sepConj_elim_left _ _)) ?_
      refine Entails.trans (sepConj_mono hext0 hext1) ?_
      exact ptsTo_disjoint_full hpos0 hpos1
    exact Entails.trans hfalse (pure_elim False.elim)

/-! ## 2. Medium-Size Blocks (`33 .. 128`: Blocks 12, 15, 14, 13, 11) -/

section MediumAndLargeBlocks

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {tailPost : List Val → SepProp}

/-- Block 12 (`+0xa8`): `33 ≤ n ≤ 64` stores and return. -/
private theorem memcpy_v4_blk12 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 33 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 64) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 12
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
         w64Val srcBs 0, w64Val srcBs 8, w64Val srcBs 16, w64Val srcBs 24,
         w64Val srcBs (srcBs.length - 32), w64Val srcBs (srcBs.length - 24),
         w64Val srcBs (srcBs.length - 16), w64Val srcBs (srcBs.length - 8)] := by
  wp_erased_enter_l2
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 0) (kNext := 8)
    (by simp [envGet, Val.as64]) rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 8) (kNext := 16)
    rfl rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := 16) rfl rfl rfl rfl hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 32) rfl rfl
    (by simp only [show srcBs.length - 32 + 8 = srcBs.length - 24 by omega]; rfl)
    (add_len_neg_lit (m := 32) rfl rfl (by omega) rfl) hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 16) rfl rfl
    (by simp only [show srcBs.length - 16 + 8 = srcBs.length - 8 by omega]; rfl)
    (add_len_neg_lit (m := 16) rfl rfl (by omega) rfl) hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  rw [show max (max (max 16 (16 + 16)) ((srcBs.length - 32) + 16))
        ((srcBs.length - 16) + 16) = srcBs.length by omega, dstPrefix_full]
  exact wpOps_ret_memcpy rfl

/-- Block 15 (`+0xe0`) for `65 ≤ n ≤ 96`: stores `[0, 64)` and `[n - 32, n)` directly. -/
private theorem memcpy_v4_blk15_65_96 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 65 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 96) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 15
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
         w64Val srcBs 0, w64Val srcBs 8, w64Val srcBs 16, w64Val srcBs 24,
         w64Val srcBs (srcBs.length - 32), w64Val srcBs (srcBs.length - 24),
         w64Val srcBs (srcBs.length - 16), w64Val srcBs (srcBs.length - 8),
         w64Val srcBs 32, w64Val srcBs 40, w64Val srcBs 48, w64Val srcBs 56] := by
  wp_erased_enter_l2
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 0) (kNext := 8)
    (by simp [envGet, Val.as64]) rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 8) (kNext := 16)
    rfl rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := 16) rfl rfl rfl rfl hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := 32) rfl rfl rfl rfl hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := 48) rfl rfl rfl rfl hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 32) rfl rfl
    (by simp only [show srcBs.length - 32 + 8 = srcBs.length - 24 by omega]; rfl)
    (add_len_neg_lit (m := 32) rfl rfl (by omega) rfl) hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 16) rfl rfl
    (by simp only [show srcBs.length - 16 + 8 = srcBs.length - 8 by omega]; rfl)
    (add_len_neg_lit (m := 16) rfl rfl (by omega) rfl) hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  rw [show max (max (max (max (max 16 (16 + 16)) (32 + 16)) (48 + 16))
        ((srcBs.length - 32) + 16)) ((srcBs.length - 16) + 16) = srcBs.length by omega, dstPrefix_full]
  exact wpOps_ret_memcpy rfl

/-- Block 15 (`+0xe0`) for `97 ≤ n ≤ 128`: re-anchors `[n - 64, n - 32)` via `wpOps_bupd_left_erased`,
    stores `[0, 64)`, combines to `DstPrefix dst srcBs n (n - 32)`, then stores `[n - 32, n)`. -/
private theorem memcpy_v4_blk15_97_128 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 97 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs
          (ptsToUninit dst (srcBs.length - 64) ∗
            ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 64)) .full
              (AtomSep.Pure.readSlice srcBs (srcBs.length - 64) 8) ∗
            ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 56)) .full
              (AtomSep.Pure.readSlice srcBs (srcBs.length - 56) 8) ∗
            ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 48)) .full
              (AtomSep.Pure.readSlice srcBs (srcBs.length - 48) 8) ∗
            ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 40)) .full
              (AtomSep.Pure.readSlice srcBs (srcBs.length - 40) 8) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 15
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
         w64Val srcBs 0, w64Val srcBs 8, w64Val srcBs 16, w64Val srcBs 24,
         w64Val srcBs (srcBs.length - 32), w64Val srcBs (srcBs.length - 24),
         w64Val srcBs (srcBs.length - 16), w64Val srcBs (srcBs.length - 8),
         w64Val srcBs 32, w64Val srcBs 40, w64Val srcBs 48, w64Val srcBs 56] := by
  have hReanch :
      (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs
          (ptsToUninit dst (srcBs.length - 64) ∗
            ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 64)) .full
              (AtomSep.Pure.readSlice srcBs (srcBs.length - 64) 8) ∗
            ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 56)) .full
              (AtomSep.Pure.readSlice srcBs (srcBs.length - 56) 8) ∗
            ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 48)) .full
              (AtomSep.Pure.readSlice srcBs (srcBs.length - 48) 8) ∗
            ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 40)) .full
              (AtomSep.Pure.readSlice srcBs (srcBs.length - 40) 8) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32)) ∗ emp) ⊢
      |==> (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs 64 0)) ∗
        (ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32)) := by
    have hr := reanchor_97_128_u64 hdst_bound hn_lo hn_hi
    simp only [shallow_interpWorld_sep, memcpyWorld]
    sep_frame
    exact Entails.trans (by sep_perm) hr
  wp_erased_enter_l2
  refine wpOps_bupd_left_erased hReanch ?_
  refine wpOps_store_dstPrefix_world (w := .w64) (m := 64) (offSlice := 0) (kNext := 8)
    (by simp [envGet, Val.as64]) rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w64) (m := 64) (offSlice := 8) (kNext := 16)
    rfl rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_stp_off_dstPrefix (m := 64) (offSlice := 16) rfl rfl rfl rfl hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (m := 64) (offSlice := 32) rfl rfl rfl rfl hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (m := 64) (offSlice := 48) rfl rfl rfl rfl hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  rw [show max (max (max 16 (16 + 16)) (32 + 16)) (48 + 16) = 64 by omega]
  refine Entails.trans
    (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length (srcBs.length - 32))) ∗ emp)
    (by simp only [shallow_interpWorld_sep, memcpyWorld]; rw [← combine_97_128 hdst_bound hn_lo hn_hi]; sep_perm) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 32) rfl rfl
    (by simp only [show srcBs.length - 32 + 8 = srcBs.length - 24 by omega]; rfl)
    (add_len_neg_lit (m := 32) rfl rfl (by omega) rfl) hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 16) rfl rfl
    (by simp only [show srcBs.length - 16 + 8 = srcBs.length - 8 by omega]; rfl)
    (add_len_neg_lit (m := 16) rfl rfl (by omega) rfl) hdst_bound
    (by omega) (by omega) (by omega) (by omega) ?_
  rw [show max (max (srcBs.length - 32) ((srcBs.length - 32) + 16)) ((srcBs.length - 16) + 16) =
        srcBs.length by omega, dstPrefix_full]
  exact wpOps_ret_memcpy rfl

private theorem wpOps_materialize_uninit_u64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    {mem : MemState} {uBase : BitVec 64} {uLen : Nat} {F : SepProp}
    {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hAddr : (envGet env addrVar).as64 = uBase)
    (hVal : envGet env valVar = w64Val srcBs offSlice)
    (hBnd : offSlice + 8 ≤ srcBs.length)
    (hLen : 8 ≤ uLen)
    (hCont :
      (Shallow.interpWorld (uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))
          ⟨(mem.alloc ⟨.mut, ⟨uBase, 8⟩⟩ (AtomSep.Pure.readSlice srcBs offSlice 8)).1,
            ⟨uBase + 8#64, uLen - 8⟩⟩ ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld (uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))
        ⟨mem, ⟨uBase, uLen⟩⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_materialize_uninit (w := .w64) (ws := ⟨mem, ⟨uBase, uLen⟩⟩) hAddr hLen ?_
  have hEnc : Val.encodeLE .w64 (envGet env valVar) = AtomSep.Pure.readSlice srcBs offSlice 8 := by
    rw [hVal]
    exact Val.encodeLE_decodeLE .w64 (AtomSep.Pure.readSlice_length hBnd)
  rw [hEnc]
  exact hCont

/-- Block 14 (`+0xd0`): `97 ≤ n ≤ 128` loads `[n - 64, n - 32)`, materializes the 4 qwords into
    `UninitRegion` via `wpOps_materialize_uninit`, and branches to Block 15. -/
private theorem memcpy_v4_blk14 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 97 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 14
        [.int .w64 dst, .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
         w64Val srcBs 0, w64Val srcBs 8, w64Val srcBs 16, w64Val srcBs 24,
         w64Val srcBs (srcBs.length - 32), w64Val srcBs (srcBs.length - 24),
         w64Val srcBs (srcBs.length - 16), w64Val srcBs (srcBs.length - 8),
         w64Val srcBs 32, w64Val srcBs 40, w64Val srcBs 48, w64Val srcBs 56] := by
  wp_erased_enter_l2
  refine wpOps_ldp_off_src (idx := srcBs.length - 64) hsrc_bound rfl
    (add_len_neg_lit (m := 64) rfl rfl (by omega) rfl) (by omega) ?_
  refine wpOps_ldp_off_src (idx := srcBs.length - 48) hsrc_bound rfl
    (add_len_neg_lit (m := 48) rfl rfl (by omega) rfl) (by omega) ?_
  let frameU : SepProp :=
    ptsToUninit dst (srcBs.length - 64) ∗ ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32
  have hEnterU :
      (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
          (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
        (Shallow.interpWorld (uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))
          ⟨memStateSingleImmut dq src srcBs, ⟨dst + BitVec.ofNat 64 (srcBs.length - 64), 32⟩⟩ ∗ frameU) := by
    rw [← dstPrefix_zero, split_uninit_97_128_mid32 hn_lo hn_hi]
    change ((Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq src srcBs) ∗
        (ptsToUninit dst (srcBs.length - 64) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 64)) 32 ∗
          ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32)) ∗ emp) ⊢
      ((Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq src srcBs) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 64)) 32) ∗ frameU)
    dsimp only [frameU]
    sep_perm
  refine Entails.trans hEnterU ?_
  wp_erased_pure
  refine wpOps_materialize_uninit_u64 (srcBs := srcBs) (offSlice := srcBs.length - 64)
    (add_len_neg_lit (m := 64) rfl rfl (by omega) rfl) rfl (by omega) (by omega) ?_
  rw [AtomSep.atomAddr_add_off_add, show srcBs.length - 64 + 8 = srcBs.length - 56 by omega]
  wp_erased_pure
  refine wpOps_materialize_uninit_u64 (srcBs := srcBs) (offSlice := srcBs.length - 56)
    (add_len_neg_lit_add (m := 64) (k := 8) rfl rfl (by omega) (by omega))
    rfl (by omega) (by omega) ?_
  rw [AtomSep.atomAddr_add_off_add, show srcBs.length - 56 + 8 = srcBs.length - 48 by omega]
  wp_erased_pure
  refine wpOps_materialize_uninit_u64 (srcBs := srcBs) (offSlice := srcBs.length - 48)
    (add_len_neg_lit (m := 48) rfl rfl (by omega) rfl) rfl (by omega) (by omega) ?_
  rw [AtomSep.atomAddr_add_off_add, show srcBs.length - 48 + 8 = srcBs.length - 40 by omega]
  wp_erased_pure
  refine wpOps_materialize_uninit_u64 (srcBs := srcBs) (offSlice := srcBs.length - 40)
    (add_len_neg_lit_add (m := 48) (k := 8) rfl rfl (by omega) (by omega))
    rfl (by omega) (by omega) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
  refine Entails.trans ?_ (memcpy_v4_blk15_97_128 hdst_bound hn_lo hn_hi)
  dsimp only [Shallow.interpWorld, Shallow.interp, Shallow.MemState.alloc,
    memStateSingleImmut, memStateOfEntries, Shallow.uninitRegionState,
    List.map, Option.map, List.append, List.nil_append, List.cons_append, List.length,
    shallowStateOfSep, memcpyWorld, frameU]
  simp only [Shallow.interpFrom, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
    arm64V4Arch_logic_emp, arm64Ipm_sepConj, arm64Ipm_ptsTo, arm64Ipm_ptsToUninit, arm64Ipm_emp,
    Nat.reduceSub, ptsToUninit_zero, reduceCtorEq, ↓reduceIte, beq_self_eq_true,
    show (0 == 0 + 1 + 1 + 1 + 1) = false from rfl,
    show (0 == 0 + 1 + 1 + 1) = false from rfl,
    show (0 == 0 + 1 + 1) = false from rfl,
    show (0 == 0 + 1) = false from rfl,
    show (0 + 1 == 0 + 1 + 1 + 1 + 1) = false from rfl,
    show (0 + 1 == 0 + 1 + 1 + 1) = false from rfl,
    show (0 + 1 == 0 + 1 + 1) = false from rfl,
    show (0 + 1 + 1 == 0 + 1 + 1 + 1 + 1) = false from rfl,
    show (0 + 1 + 1 == 0 + 1 + 1 + 1) = false from rfl,
    show (0 + 1 + 1 + 1 == 0 + 1 + 1 + 1 + 1) = false from rfl]
  sep_perm

/-- Block 13 (`+0xc0`): `65 ≤ n ≤ 128` loads `[32, 64)` and splits `≤ 96` vs `≥ 97`. -/
private theorem memcpy_v4_blk13 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 65 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 13
        [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
         w64Val srcBs 0, w64Val srcBs 8, w64Val srcBs 16, w64Val srcBs 24,
         w64Val srcBs (srcBs.length - 32), w64Val srcBs (srcBs.length - 24),
         w64Val srcBs (srcBs.length - 16), w64Val srcBs (srcBs.length - 8)] := by
  wp_erased_enter_l2
  refine wpOps_ldp_off_src (idx := 32) hsrc_bound rfl rfl (by omega) ?_
  refine wpOps_ldp_off_src (idx := 48) hsrc_bound rfl rfl (by omega) ?_
  wp_erased_pure
  wp_erased_split hcmp
  · exact memcpy_v4_blk15_65_96 hdst_bound hn_lo (ule_lit_true_to_le (by decide) (by omega) hcmp)
  · exact memcpy_v4_blk14 hdst_bound hsrc_bound (ule_lit_false_to_le (by decide) (by omega) hcmp) hn_hi

/-- Block 11 (`+0x90`): `33 ≤ n ≤ 128` loads head/tail 32B and splits `> 64` vs `≤ 64`. -/
private theorem memcpy_v4_blk11 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 33 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 11
        [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length)] := by
  wp_erased_enter_l2
  refine wpOps_load_src_world (w := .w64) (idx := 0) hsrc_bound (by simp [envGet, Val.as64])
    (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w64) (idx := 8) hsrc_bound rfl (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_ldp_off_src (idx := 16) hsrc_bound rfl rfl (by omega) ?_
  refine wpOps_ldp_off_src (idx := srcBs.length - 32) hsrc_bound rfl
    (add_len_neg_lit (m := 32) rfl rfl (by omega) rfl) (by omega) ?_
  refine wpOps_ldp_off_src (idx := srcBs.length - 16) hsrc_bound rfl
    (add_len_neg_lit (m := 16) rfl rfl (by omega) rfl) (by omega) ?_
  wp_erased_pure
  wp_erased_split hcmp
  · simp only [show srcBs.length - 32 + 8 = srcBs.length - 24 by omega,
               show srcBs.length - 16 + 8 = srcBs.length - 8 by omega]
    exact memcpy_v4_blk13 hdst_bound hsrc_bound (ult_lit_true_to_le (by decide) (by omega) hcmp) hn_hi
  · simp only [show srcBs.length - 32 + 8 = srcBs.length - 24 by omega,
               show srcBs.length - 16 + 8 = srcBs.length - 8 by omega]
    exact memcpy_v4_blk12 hdst_bound hn_lo (ult_lit_false_to_le (by decide) (by omega) hcmp)

/-! ## 3. Large-Size Blocks (`n ≥ 129`: Blocks 18, 17, 16) -/

/-- Block 18 (`+0x158`): final 64B flush + overlapping tail `[n - 64, n)` and return. -/
private theorem memcpy_v4_blk18 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (curOff k : Nat)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_64 : 64 ≤ srcBs.length) (hk_le : k ≤ srcBs.length)
    (hcur_le_k : curOff ≤ k) (hcur_bnd : curOff + 64 ≤ srcBs.length)
    (htail_cov : srcBs.length - 64 ≤ curOff + 64) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length k)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 18
        [.int .w64 dst,
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 curOff - 16#64),
         w64Val srcBs curOff, w64Val srcBs (curOff + 8),
         w64Val srcBs (curOff + 16), w64Val srcBs (curOff + 24),
         w64Val srcBs (curOff + 32), w64Val srcBs (curOff + 40),
         w64Val srcBs (curOff + 48), w64Val srcBs (curOff + 56)] := by
  wp_erased_enter_l2
  refine wpOps_ldp_off_src (idx := srcBs.length - 64) hsrc_bound rfl
    (add_len_neg_lit (m := 64) rfl rfl (by omega) rfl) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := curOff) rfl rfl rfl
    (add_sub16_add_lit (k := 16) (by omega) (by omega)) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_ldp_off_src (idx := srcBs.length - 48) hsrc_bound rfl
    (add_len_neg_lit (m := 48) rfl rfl (by omega) rfl) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := curOff + 16) rfl rfl
    (by simp only [show curOff + 16 + 8 = curOff + 24 by omega]; rfl)
    (add_sub16_add_lit (k := 32) (by omega) (by omega)) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_ldp_off_src (idx := srcBs.length - 32) hsrc_bound rfl
    (add_len_neg_lit (m := 32) rfl rfl (by omega) rfl) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := curOff + 32) rfl rfl
    (by simp only [show curOff + 32 + 8 = curOff + 40 by omega]; rfl)
    (add_sub16_add_lit (k := 48) (by omega) (by omega)) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_ldp_off_src (idx := srcBs.length - 16) hsrc_bound rfl
    (add_len_neg_lit (m := 16) rfl rfl (by omega) rfl) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := curOff + 48) rfl rfl
    (by simp only [show curOff + 48 + 8 = curOff + 56 by omega]; rfl)
    (add_sub16_add_lit (k := 64) (by omega) (by omega)) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  rw [show max (max (max (max k (curOff + 16)) (curOff + 16 + 16)) (curOff + 32 + 16)) (curOff + 48 + 16) = max k (curOff + 64) by omega]
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 64) rfl rfl rfl
    (add_len_neg_lit (m := 64) rfl rfl (by omega) rfl) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 48) rfl rfl rfl
    (add_len_neg_lit (m := 48) rfl rfl (by omega) rfl) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 32) rfl rfl rfl
    (add_len_neg_lit (m := 32) rfl rfl (by omega) rfl) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := srcBs.length - 16) rfl rfl rfl
    (add_len_neg_lit (m := 16) rfl rfl (by omega) rfl) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  rw [show max (max (max (max (max k (curOff + 64)) ((srcBs.length - 64) + 16)) ((srcBs.length - 48) + 16)) ((srcBs.length - 32) + 16)) ((srcBs.length - 16) + 16) = srcBs.length by omega, dstPrefix_full]
  exact wpOps_ret_memcpy rfl

/-- Single 64-byte pipelined iteration of Block 17 (`+0x130`). -/
private theorem memcpy_v4_blk17_step {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (curOff curRem k : Nat)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hk_le : k ≤ srcBs.length) (hcur_le_k : curOff ≤ k) (hk_le_cur64 : k ≤ curOff + 64)
    (hsum : curOff + 128 + curRem = srcBs.length)
    (hLoop : (64#64 : BitVec 64).ult (BitVec.ofNat 64 curRem) = true →
      (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
          (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length (curOff + 64))) ∗ emp) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
          (memcpyPost dst src dq srcBs) tailPost onExit 17
          [.int .w64 dst, .int .w64 (src + BitVec.ofNat 64 ((curOff + 64) + 48)),
           .int .w64 (BitVec.ofNat 64 curRem - 64#64),
           .int .w64 (src + BitVec.ofNat 64 srcBs.length),
           .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
           .int .w64 (dst + BitVec.ofNat 64 (curOff + 64) - 16#64),
           w64Val srcBs (curOff + 64), w64Val srcBs ((curOff + 64) + 8),
           w64Val srcBs ((curOff + 64) + 16), w64Val srcBs ((curOff + 64) + 24),
           w64Val srcBs ((curOff + 64) + 32), w64Val srcBs ((curOff + 64) + 40),
           w64Val srcBs ((curOff + 64) + 48), w64Val srcBs ((curOff + 64) + 56)])
    (hExit : (64#64 : BitVec 64).ult (BitVec.ofNat 64 curRem) = false →
      (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
          (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length (curOff + 64))) ∗ emp) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
          (memcpyPost dst src dq srcBs) tailPost onExit 18
          [.int .w64 dst,
           .int .w64 (src + BitVec.ofNat 64 srcBs.length),
           .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
           .int .w64 (dst + BitVec.ofNat 64 (curOff + 64) - 16#64),
           w64Val srcBs (curOff + 64), w64Val srcBs ((curOff + 64) + 8),
           w64Val srcBs ((curOff + 64) + 16), w64Val srcBs ((curOff + 64) + 24),
           w64Val srcBs ((curOff + 64) + 32), w64Val srcBs ((curOff + 64) + 40),
           w64Val srcBs ((curOff + 64) + 48), w64Val srcBs ((curOff + 64) + 56)]) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length k)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 17
        [.int .w64 dst, .int .w64 (src + BitVec.ofNat 64 (curOff + 48)),
         .int .w64 (BitVec.ofNat 64 curRem),
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 curOff - 16#64),
         w64Val srcBs curOff, w64Val srcBs (curOff + 8),
         w64Val srcBs (curOff + 16), w64Val srcBs (curOff + 24),
         w64Val srcBs (curOff + 32), w64Val srcBs (curOff + 40),
         w64Val srcBs (curOff + 48), w64Val srcBs (curOff + 56)] := by
  wp_erased_enter_l2
  refine wpOps_stp_off_dstPrefix (offSlice := curOff) rfl rfl rfl
    (add_sub16_add_lit (k := 16) (by omega) (by omega)) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_ldp_off_src (idx := curOff + 64) hsrc_bound rfl (add_off_add_lit (by omega)) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := curOff + 16) rfl rfl
    (by simp only [show curOff + 16 + 8 = curOff + 24 by omega]; rfl)
    (add_sub16_add_lit (k := 32) (by omega) (by omega)) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_ldp_off_src (idx := (curOff + 64) + 16) hsrc_bound rfl (add_off_add_lit (by omega)) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := curOff + 32) rfl rfl
    (by simp only [show curOff + 32 + 8 = curOff + 40 by omega]; rfl)
    (add_sub16_add_lit (k := 48) (by omega) (by omega)) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_ldp_off_src (idx := (curOff + 64) + 32) hsrc_bound rfl (add_off_add_lit (by omega)) (by omega) ?_
  refine wpOps_stp_off_dstPrefix (offSlice := curOff + 48) rfl rfl
    (by simp only [show curOff + 48 + 8 = curOff + 56 by omega]; rfl)
    (add_sub16_add_lit (k := 64) (by omega) (by omega)) hdst_bound (by omega) (by omega) (by omega) (by omega) ?_
  refine wpOps_ldp_off_src (idx := (curOff + 64) + 48) hsrc_bound rfl (add_off_add_lit (by omega)) (by omega) ?_
  wp_erased_pure
  rw [show max (max (max (max k (curOff + 16)) (curOff + 16 + 16)) (curOff + 32 + 16)) (curOff + 48 + 16) = curOff + 64 by omega]
  have hx1 : src + BitVec.ofNat 64 (curOff + 48) + 64#64 = src + BitVec.ofNat 64 ((curOff + 64) + 48) :=
    add_off_add_lit (by omega)
  have hx3 := x3_step_64 dst curOff
  wp_erased_split hcmp
  · rw [hx1, hx3]
    simp only [show (curOff + 64) + 16 + 8 = (curOff + 64) + 24 by omega,
               show (curOff + 64) + 32 + 8 = (curOff + 64) + 40 by omega,
               show (curOff + 64) + 48 + 8 = (curOff + 64) + 56 by omega]
    exact hLoop hcmp
  · rw [hx3]
    simp only [show (curOff + 64) + 16 + 8 = (curOff + 64) + 24 by omega,
               show (curOff + 64) + 32 + 8 = (curOff + 64) + 40 by omega,
               show (curOff + 64) + 48 + 8 = (curOff + 64) + 56 by omega]
    exact hExit hcmp

/-- Block 17 (`+0x130`) full loop by induction on `extra = (curRem - 1) / 64`. -/
private theorem memcpy_v4_blk17 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (extra curOff curRem k : Nat)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lt : srcBs.length < 2 ^ 64)
    (hk_le : k ≤ srcBs.length) (hcur_le_k : curOff ≤ k) (hk_le_cur64 : k ≤ curOff + 64)
    (hsum : curOff + 128 + curRem = srcBs.length)
    (hrem_lo : extra * 64 + 1 ≤ curRem) (hrem_hi : curRem ≤ (extra + 1) * 64) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length k)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 17
        [.int .w64 dst, .int .w64 (src + BitVec.ofNat 64 (curOff + 48)),
         .int .w64 (BitVec.ofNat 64 curRem),
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 curOff - 16#64),
         w64Val srcBs curOff, w64Val srcBs (curOff + 8),
         w64Val srcBs (curOff + 16), w64Val srcBs (curOff + 24),
         w64Val srcBs (curOff + 32), w64Val srcBs (curOff + 40),
         w64Val srcBs (curOff + 48), w64Val srcBs (curOff + 56)] := by
  induction extra generalizing curOff curRem k with
  | zero =>
    refine memcpy_v4_blk17_step curOff curRem k hdst_bound hsrc_bound hk_le hcur_le_k hk_le_cur64 hsum
      (fun hgt => ?_) (fun _ => ?_)
    · exfalso; have := ult_lit_true_to_le (c := 64) (by decide) (by omega) hgt; omega
    · exact memcpy_v4_blk18 (curOff + 64) (curOff + 64) hdst_bound hsrc_bound
        (by omega) (by omega) (by omega) (by omega) (by omega)
  | succ extra ih =>
    refine memcpy_v4_blk17_step curOff curRem k hdst_bound hsrc_bound hk_le hcur_le_k hk_le_cur64 hsum
      (fun _ => ?_) (fun hle => ?_)
    · rw [bv64_ofNat_sub (a := curRem) (b := 64) (by omega)]
      exact ih (curOff + 64) (curRem - 64) (curOff + 64)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exfalso; have := ult_lit_false_to_le (c := 64) (by decide) (by omega) hle; omega

/-- Block 16 (`+0x100`): `n ≥ 129` unaligned 16B head store, 16B destination alignment,
    64B preload, and dispatch to Block 18 (epilogue) or Block 17 (64B loop). -/
private theorem memcpy_v4_blk16 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 129 ≤ srcBs.length) (hn_lt : srcBs.length < 2 ^ 64) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 16
        [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length)] := by
  let n := srcBs.length
  let low := (dst &&& 15#64).toNat
  let head := 16 - low
  have hlow_lt : low < 16 := by
    change (dst &&& 15#64).toNat < 16; rw [and_15_toNat_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hx14_eq : dst &&& 15#64 = BitVec.ofNat 64 low := bv64_eq_ofNat_toNat _
  have hx3_eq : dst &&& 0xfffffffffffffff0#64 = dst - BitVec.ofNat 64 low := by
    rw [and_not15_eq_sub_and15, hx14_eq]
  have hx2_add : BitVec.ofNat 64 n + (dst &&& 15#64) = BitVec.ofNat 64 (n + low) := by
    rw [hx14_eq, ← BitVec.ofNat_add]
  wp_erased_enter_l2
  refine wpOps_load_src_world (w := .w64) (idx := 0) hsrc_bound (by simp [envGet, Val.as64])
    (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w64) (idx := 8) hsrc_bound rfl (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w64) (idx := head) hsrc_bound
    (by change src - (dst &&& 15#64) + 16#64 = _; rw [hx14_eq]; exact sub_low_add_lit (by omega) (by omega))
    (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w64) (idx := head + 8) hsrc_bound
    (by change src - (dst &&& 15#64) + 16#64 + 8#64 = _; rw [hx14_eq]; exact sub_low_add_lit_add (by omega) (by omega))
    (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 0) (kNext := 8)
    (by simp [envGet, Val.as64]) rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 8) (kNext := 16)
    rfl rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine Entails.trans (assert_pure_left (len_add_low_lt_two_pow_64 hdst_bound hsrc_bound hn_lt (by omega)))
    (pure_sepConj_elim_left fun hm_lt => ?_)
  refine wpOps_ldp_off_src (idx := head + 16) hsrc_bound rfl
    (by rw [hx14_eq]; exact sub_low_add_lit (by omega) (by omega)) (by omega) ?_
  refine wpOps_ldp_off_src (idx := head + 32) hsrc_bound rfl
    (by rw [hx14_eq]; exact sub_low_add_lit (by omega) (by omega)) (by omega) ?_
  refine wpOps_ldp_off_src (idx := head + 48) hsrc_bound rfl
    (by rw [hx14_eq]; exact sub_low_add_lit (by omega) (by omega)) (by omega) ?_
  wp_erased_pure
  have hx3_head : dst &&& 0xfffffffffffffff0#64 = dst + BitVec.ofNat 64 head - 16#64 := by
    rw [hx3_eq, sub_low_eq_add_head_sub16 dst hlow_lt]
  wp_erased_split hcmp
  · rw [hx2_add] at hcmp
    have hm_le144 : n + low ≤ 144 := ule_lit_true_to_le (c := 144) (by decide) hm_lt hcmp
    rw [hx3_head]
    simp only [show head + 16 + 8 = head + 24 by omega,
               show head + 32 + 8 = head + 40 by omega,
               show head + 48 + 8 = head + 56 by omega]
    exact memcpy_v4_blk18 head 16 hdst_bound hsrc_bound (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [hx2_add] at hcmp
    have hm_ge145 : 145 ≤ n + low := ule_lit_false_to_le (c := 144) (by decide) hm_lt hcmp
    let rem := (n + low) - 144
    let extra := (rem - 1) / 64
    have hx1_init : src - (dst &&& 15#64) + 64#64 = src + BitVec.ofNat 64 (head + 48) := by
      rw [hx14_eq]; exact sub_low_add_lit (by omega) (by omega)
    have hx2_init : BitVec.ofNat 64 n + (dst &&& 15#64) - 144#64 = BitVec.ofNat 64 rem := by
      rw [hx2_add]; exact bv64_ofNat_sub (by omega)
    rw [hx3_head, hx1_init, hx2_init]
    simp only [show head + 16 + 8 = head + 24 by omega,
               show head + 32 + 8 = head + 40 by omega,
               show head + 48 + 8 = head + 56 by omega]
    exact memcpy_v4_blk17 extra head rem 16 hdst_bound hsrc_bound hn_lt
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## 4. Entry Dispatch (`wpFnTerm` for `memcpy_l2`) -/

private theorem memcpy_v4_wp (dst src n : BitVec 64) (dq : Dfrac) (srcBs : List (BitVec 8))
    (hlen : srcBs.length = n.toNat)
    (hdst_bound : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + n.toNat ≤ 2 ^ 64) :
    (ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit [.int .w64 dst, .int .w64 src, .int .w64 n] := by
  have hn_lt : srcBs.length < 2 ^ 64 := hlen ▸ n.isLt
  have hn_eq : n = BitVec.ofNat 64 srcBs.length := hlen ▸ bv64_eq_ofNat_toNat n
  have hdst_b : dst.toNat + srcBs.length ≤ 2 ^ 64 := by rwa [hlen]
  have hsrc_b : src.toNat + srcBs.length ≤ 2 ^ 64 := by rwa [hlen]
  rw [← hlen, hn_eq]
  have hPack :
      (ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs) ⊢
        (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
          (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) := by
    rw [memcpyWorld_interp_eq, ← dstPrefix_zero, sepConj_emp]
    sep_perm
  refine Entails.trans hPack ?_
  change (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
      (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
      (memcpyPost dst src dq srcBs) tailPost onExit 0
      [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 srcBs.length)]
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_split hgt128
  · exact memcpy_v4_blk16 hdst_b hsrc_b (ult_lit_true_to_le (by decide) hn_lt hgt128) hn_lt
  · have h128 : srcBs.length ≤ 128 := ult_lit_false_to_le (by decide) hn_lt hgt128
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_split hgt32
    · exact memcpy_v4_blk11 hdst_b hsrc_b (ult_lit_true_to_le (by decide) hn_lt hgt32) h128
    · have h32 : srcBs.length ≤ 32 := ult_lit_false_to_le (by decide) hn_lt hgt32
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hlt16
      · have h15 : srcBs.length ≤ 15 := by
          have := ult_lit_true_to_le (c := srcBs.length) (n := 16) hn_lt (by decide) hlt16; omega
        wp_erased_enter_l2
        wp_erased_pure
        wp_erased_split hand8
        · have h7 : srcBs.length ≤ 7 := and8_zero_true_le7 h15 hand8
          wp_erased_enter_l2
          wp_erased_pure
          wp_erased_split hand4
          · have h3 : srcBs.length ≤ 3 := and4_zero_true_le3 h7 hand4
            wp_erased_enter_l2
            wp_erased_pure
            wp_erased_split hzero
            · have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero (beq_zero_true_eq0 hn_lt hzero)
              subst hnil
              rw [show DstPrefix dst [] [].length 0 = ptsTo dst .full [] by
                rw [← dstPrefix_zero, List.length_nil, ptsToUninit_zero, ptsTo_nil]]
              exact memcpy_v4_blk10
            · exact memcpy_v4_blk9 hdst_b hsrc_b (beq_zero_false_pos hn_lt hzero) h3
          · exact memcpy_v4_blk7 hdst_b hsrc_b (and4_zero_false_ge4 h7 hand4) h7
        · exact memcpy_v4_blk5 hdst_b hsrc_b (and8_zero_false_ge8 h15 hand8) h15
      · exact memcpy_v4_blk3 hdst_b hsrc_b
          (ult_lit_false_to_le (c := srcBs.length) (n := 16) hn_lt (by decide) hlt16) h32

end MediumAndLargeBlocks

/-! ## 5. Top-Level `memcpy` Atom & `@[fn_spec "memcpy"]` Contracts -/

private def memcpyUninitV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜srcBs.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗
        ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 rv] =>
        ptsTo dst .full srcBs ∗
        ptsTo src dq srcBs ∗
        ⌜rv = dst⌝
    | _, _ => ⌜False⌝

public section

/-- `memcpyAtom` satisfies `memcpyUninitSpec dq srcBs`. -/
theorem memcpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, symAddr := fun _ => 0#64 }
  refine abiCallOk_of_v4_noTpidr_noAllocas (envCtx := envCtx) (cc := memcpy_cc) (stackNeed := 0)
    (fn := memcpy_l2) (v4Spec := memcpyUninitV4Spec dq srcBs) rfl (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (memcpy_lowerSound onExit pl (CodeAtomLoaded memcpyAtom pl) envCtx (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr))) ?_
  intro args ab
  dsimp only [memcpyUninitV4Spec]
  split
  · rename_i dst src n
    refine pure_sepConj_elim_left fun ⟨hlen, hdst_b, hsrc_b⟩ => ?_
    have hPostEq : (fun rets =>
        match [Val.int W.w64 dst, Val.int W.w64 src, Val.int W.w64 n], rets with
        | [Val.int W.w64 dst, Val.int W.w64 src, Val.int W.w64 _], [Val.int W.w64 rv] =>
            ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rv = dst⌝
        | _, _ => ⌜False⌝) = memcpyPost dst src dq srcBs := by
      funext rets
      unfold memcpyPost
      cases rets with
      | nil => rfl
      | cons r rs => cases r with
          | int w _ => cases w <;> cases rs <;> rfl
          | _ => cases rs <;> rfl
    rw [hPostEq]
    exact memcpy_v4_wp dst src n dq srcBs hlen hdst_b hsrc_b
  · exact pure_elim False.elim

/-- `memcpyAtom` satisfies `memcpySpec dq dstBs srcBs`. -/
theorem memcpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memcpySpec]
  apply Reaches.assert_pure
    (φ := dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hdst_len, _⟩
  exact Reaches.bupd_left
    (Q := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜srcBs.length = rb.x2.toNat ∧
          rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs))
    (by rw [← hdst_len]; sep_frame)
    (memcpy_uninit_atom_ok onExit pl dq srcBs rb cap hsp hcap)

@[fn_spec "memcpy"]
theorem memcpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  rw [hsym]
  exact memcpy_uninit_atom_ok onExit pl dq srcBs

@[fn_spec "memcpy"]
theorem memcpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  rw [hsym]
  exact memcpy_atom_ok onExit pl dq dstBs srcBs

end -- public section

end VerifiedLibraries.MuslRust
