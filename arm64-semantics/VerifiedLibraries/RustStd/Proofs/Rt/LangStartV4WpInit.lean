/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.Rt.V4StepHelpers

/-!
# V4 WP Proof of `lang_start_internal` Init Prefix (`BLK 0 → ... → BLK 20`)

- **Layer / Role**: Untrusted proof leaf (`Role::Proof`, `0` TCB).
- **Purpose**: Proves the polymorphic V4 `wpBlockTerm` theorem stepping `langStart_l2` from
  entry (`BLK 0`) through TLS thread-ID init (`__aarch64_cas8_relax`), stdio `poll` + 3-iteration
  `POLLNVAL` loop (`BLK 24..27`), `SIGPIPE` ignore (`signal`), `sysconf(_SC_PAGESIZE)`,
  stack-overflow handler setup (`sigaction` × 4 + `make_handler`), and delivering the exact
  `BLK 20` continuation.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.RtV4

open Arm64
open AsmCore.Process
open AtomSep
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4

private theorem bitvec_add_ofInt_zero_init (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  change x + 0#64 = x; exact BitVec.add_zero x

private theorem or_6_eq_add_6_of_mod16 {a : BitVec 64} (hal : a.toNat % 16 = 0) :
    (a ||| 6#64) = a + 6#64 := by
  have hdisj : (a &&& 6#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt : i < 4
    · have hbit : a.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        have hq : a.toNat = 16 * (a.toNat / 16) := by omega
        rw [hq]
        have h16 : 16 = 2 ^ 4 := rfl
        rw [h16, Nat.mul_comm, Nat.testBit_mul_two_pow]
        simp [show ¬ (4 ≤ i) by omega]
      simp [hbit]
    · have h6 : (6#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        simp only [BitVec.toNat_ofNat]
        have hlt6 : 6 % 2 ^ 64 < 2 ^ i := by
          have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact Nat.testBit_lt_two_pow hlt6
      simp [h6]
  have hsum := BitVec.add_eq_or_of_and_eq_zero a 6#64 hdisj
  exact hsum.symm

private theorem bv_page_lo12_add_ofInt (base : BitVec 64) (off : Int) :
    ((base + BitVec.ofInt 64 off) &&& 0xfffffffffffff000#64) +
      ((base + BitVec.ofInt 64 off) &&& 0x0000000000000fff#64) =
      base + BitVec.ofInt 64 off :=
  bv_page_lo12_add (base + BitVec.ofInt 64 off)

private theorem encodeLE_w128_zero :
    Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by
  decide

private theorem decodeLE_w16_zero :
    Val.decodeLE .w16 [0#8, 0#8] = .int .w16 0#16 := rfl

private theorem split_alloca160 (a : BitVec 64) :
    ptsToUninit a 160 ⊢
      (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗
       ptsToUninit (a + 24#64) 8 ∗ ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 16 ∗
       ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16 ∗ ptsToUninit (a + 96#64) 16 ∗
       ptsToUninit (a + 112#64) 16 ∗ ptsToUninit (a + 128#64) 16 ∗ ptsToUninit (a + 144#64) 8 ∗
       ptsToUninit (a + 152#64) 8) := by
  have step : ∀ (off m n : Nat), m + n ≤ 160 →
      ptsToUninit (a + BitVec.ofNat 64 off) (m + n) =
        (ptsToUninit (a + BitVec.ofNat 64 off) m ∗ ptsToUninit (a + BitVec.ofNat 64 (off + m)) n) :=
    fun off m n h => ptsToUninit_split_at a off m n (by omega)
  have h0 : ptsToUninit a 160 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 152) :=
    ptsToUninit_add (addr := a) (m := 8) (n := 152) (by omega)
  rw [h0,
    show ptsToUninit (a + 8#64) 152 = (ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 144) from step 8 8 144 (by omega),
    show ptsToUninit (a + 16#64) 144 = (ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 136) from step 16 8 136 (by omega),
    show ptsToUninit (a + 24#64) 136 = (ptsToUninit (a + 24#64) 8 ∗ ptsToUninit (a + 32#64) 128) from step 24 8 128 (by omega),
    show ptsToUninit (a + 32#64) 128 = (ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 112) from step 32 16 112 (by omega),
    show ptsToUninit (a + 48#64) 112 = (ptsToUninit (a + 48#64) 16 ∗ ptsToUninit (a + 64#64) 96) from step 48 16 96 (by omega),
    show ptsToUninit (a + 64#64) 96 = (ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 80) from step 64 16 80 (by omega),
    show ptsToUninit (a + 80#64) 80 = (ptsToUninit (a + 80#64) 16 ∗ ptsToUninit (a + 96#64) 64) from step 80 16 64 (by omega),
    show ptsToUninit (a + 96#64) 64 = (ptsToUninit (a + 96#64) 16 ∗ ptsToUninit (a + 112#64) 48) from step 96 16 48 (by omega),
    show ptsToUninit (a + 112#64) 48 = (ptsToUninit (a + 112#64) 16 ∗ ptsToUninit (a + 128#64) 32) from step 112 16 32 (by omega),
    show ptsToUninit (a + 128#64) 32 = (ptsToUninit (a + 128#64) 16 ∗ ptsToUninit (a + 144#64) 16) from step 128 16 16 (by omega),
    show ptsToUninit (a + 144#64) 16 = (ptsToUninit (a + 144#64) 8 ∗ ptsToUninit (a + 152#64) 8) from step 144 8 8 (by omega)]
  sep_perm

private theorem merge_poll_ufds (a : BitVec 64) :
    (ptsTo a .full (leBytes64 0#64) ∗ ptsTo (a + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (a + 16#64) .full (leBytes64 2#64)) ⊢
      ptsTo a .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64) := by
  have h1 := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  have h2 := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 2#64) (by decide)
  rw [h2, h1]
  have hl1 : (leBytes64 0#64).length = 8 := rfl
  have hl2 : (leBytes64 0#64 ++ leBytes64 1#64).length = 16 := rfl
  rw [hl1, hl2]; sep_perm

private theorem split_poll_ufds_revents (a : BitVec 64) :
    ptsTo a .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64) ⊢
      (ptsTo a .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 6#64) .full [0#8, 0#8] ∗
       ptsTo (a + 8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 14#64) .full [0#8, 0#8] ∗
       ptsTo (a + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 22#64) .full [0#8, 0#8]) := by
  have h1 := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 2#64) (by decide)
  have h2 := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  have hs0 : ptsTo a .full (leBytes64 0#64) =
      (ptsTo a .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 6#64) .full [0#8, 0#8]) :=
    ptsTo_append (addr := a) (dq := .full) (bs1 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (bs2 := [0#8, 0#8]) (by decide)
  have hs1 : ptsTo (a + 8#64) .full (leBytes64 1#64) =
      (ptsTo (a + 8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 14#64) .full [0#8, 0#8]) := by
    have h := ptsTo_append (addr := a + 8#64) (dq := .full) (bs1 := [1#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (bs2 := [0#8, 0#8]) (by decide)
    have hadd : a + 8#64 + 6#64 = a + 14#64 := by rw [BitVec.add_assoc]; rfl
    change ptsTo (a + 8#64) .full ([1#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++ [0#8, 0#8]) = _
    rw [h]; change _ ∗ ptsTo (a + 8#64 + 6#64) .full [0#8, 0#8] = _; rw [hadd]
  have hs2 : ptsTo (a + 16#64) .full (leBytes64 2#64) =
      (ptsTo (a + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 22#64) .full [0#8, 0#8]) := by
    have h := ptsTo_append (addr := a + 16#64) (dq := .full) (bs1 := [2#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (bs2 := [0#8, 0#8]) (by decide)
    have hadd : a + 16#64 + 6#64 = a + 22#64 := by rw [BitVec.add_assoc]; rfl
    change ptsTo (a + 16#64) .full ([2#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++ [0#8, 0#8]) = _
    rw [h]; change _ ∗ ptsTo (a + 16#64 + 6#64) .full [0#8, 0#8] = _; rw [hadd]
  rw [h1, h2]
  change (ptsTo a .full (leBytes64 0#64) ∗ ptsTo (a + 8#64) .full (leBytes64 1#64)) ∗
      ptsTo (a + 16#64) .full (leBytes64 2#64) ⊢ _
  rw [hs0, hs1, hs2]; sep_perm

private theorem recombine_poll_ufds_for_zeroing (a : BitVec 64) :
    (ptsTo a .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 6#64) .full [0#8, 0#8] ∗
     ptsTo (a + 8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 14#64) .full [0#8, 0#8] ∗
     ptsTo (a + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 22#64) .full [0#8, 0#8]) ⊢
      (ptsTo a .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
       ptsTo (a + 16#64) .full (leBytes64 2#64)) := by
  have hs0 : ptsTo a .full (leBytes64 0#64) =
      (ptsTo a .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 6#64) .full [0#8, 0#8]) :=
    ptsTo_append (addr := a) (dq := .full) (bs1 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (bs2 := [0#8, 0#8]) (by decide)
  have hs1 : ptsTo (a + 8#64) .full (leBytes64 1#64) =
      (ptsTo (a + 8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 14#64) .full [0#8, 0#8]) := by
    have h := ptsTo_append (addr := a + 8#64) (dq := .full) (bs1 := [1#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (bs2 := [0#8, 0#8]) (by decide)
    have hadd : a + 8#64 + 6#64 = a + 14#64 := by rw [BitVec.add_assoc]; rfl
    change ptsTo (a + 8#64) .full ([1#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++ [0#8, 0#8]) = _
    rw [h]; change _ ∗ ptsTo (a + 8#64 + 6#64) .full [0#8, 0#8] = _; rw [hadd]
  have hs2 : ptsTo (a + 16#64) .full (leBytes64 2#64) =
      (ptsTo (a + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (a + 22#64) .full [0#8, 0#8]) := by
    have h := ptsTo_append (addr := a + 16#64) (dq := .full) (bs1 := [2#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (bs2 := [0#8, 0#8]) (by decide)
    have hadd : a + 16#64 + 6#64 = a + 22#64 := by rw [BitVec.add_assoc]; rfl
    change ptsTo (a + 16#64) .full ([2#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++ [0#8, 0#8]) = _
    rw [h]; change _ ∗ ptsTo (a + 16#64 + 6#64) .full [0#8, 0#8] = _; rw [hadd]
  have h12 := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [h12]
  change _ ⊢ (ptsTo a .full (leBytes64 0#64) ∗ ptsTo (a + 8#64) .full (leBytes64 1#64)) ∗
      ptsTo (a + 16#64) .full (leBytes64 2#64)
  rw [hs0, hs1, hs2]; sep_perm

private theorem bupd_uninit16_at16 (a : BitVec 64) :
    (ptsTo (a + 16#64) .full (leBytes64 2#64) ∗ ptsToUninit (a + 24#64) 8) ⊢
      |==> ptsToUninit (a + 16#64) 16 := by
  have hu : ptsTo (a + 16#64) .full (leBytes64 2#64) ⊢ |==> ptsToUninit (a + 16#64) 8 :=
    ptsTo_uninit_of_full (a + 16#64) (leBytes64 2#64)
  refine Entails.trans (sepConj_mono hu Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  have h := (ptsToUninit_add (addr := a + 16#64) (m := 8) (n := 8) (by omega)).symm
  have hadd : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [hadd] at h
  exact Entails.of_eq h

private theorem merge_zero152 (a : BitVec 64) :
    (ptsTo a .full (List.replicate 16 0#8) ∗
     ptsTo (a + 16#64) .full (List.replicate 16 0#8) ∗
     ptsTo (a + 32#64) .full (List.replicate 16 0#8) ∗
     ptsTo (a + 48#64) .full (List.replicate 16 0#8) ∗
     ptsTo (a + 64#64) .full (List.replicate 16 0#8) ∗
     ptsTo (a + 80#64) .full (List.replicate 16 0#8) ∗
     ptsTo (a + 96#64) .full (List.replicate 16 0#8) ∗
     ptsTo (a + 112#64) .full (List.replicate 16 0#8) ∗
     ptsTo (a + 128#64) .full (List.replicate 16 0#8) ∗
     ptsTo (a + 144#64) .full (leBytes64 0#64)) ⊢
      ptsTo a .full (List.replicate 152 0#8) := by
  have hrep : ∀ n m : Nat, List.replicate (n + m) (0#8 : BitVec 8) =
      List.replicate n 0#8 ++ List.replicate m 0#8 := fun n m => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
  have step : ∀ (k : Nat), k ≤ 136 →
      ptsTo (a + BitVec.ofNat 64 k) .full (List.replicate (16 + (152 - k - 16)) 0#8) =
        (ptsTo (a + BitVec.ofNat 64 k) .full (List.replicate 16 0#8) ∗
         ptsTo (a + BitVec.ofNat 64 (k + 16)) .full (List.replicate (152 - k - 16) 0#8)) := by
    intro k hk
    rw [hrep 16 (152 - k - 16), ptsTo_append (by simp; omega)]
    have hadd : a + BitVec.ofNat 64 k + BitVec.ofNat 64 (List.replicate 16 0#8).length =
        a + BitVec.ofNat 64 (k + 16) := by
      simp only [List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
  have h0 : ptsTo a .full (List.replicate 152 0#8) =
      (ptsTo a .full (List.replicate 16 0#8) ∗ ptsTo (a + 16#64) .full (List.replicate 136 0#8)) := by
    simpa [BitVec.add_zero] using step 0 (by omega)
  have h16 : ptsTo (a + 16#64) .full (List.replicate 136 0#8) =
      (ptsTo (a + 16#64) .full (List.replicate 16 0#8) ∗ ptsTo (a + 32#64) .full (List.replicate 120 0#8)) :=
    step 16 (by omega)
  have h32 : ptsTo (a + 32#64) .full (List.replicate 120 0#8) =
      (ptsTo (a + 32#64) .full (List.replicate 16 0#8) ∗ ptsTo (a + 48#64) .full (List.replicate 104 0#8)) :=
    step 32 (by omega)
  have h48 : ptsTo (a + 48#64) .full (List.replicate 104 0#8) =
      (ptsTo (a + 48#64) .full (List.replicate 16 0#8) ∗ ptsTo (a + 64#64) .full (List.replicate 88 0#8)) :=
    step 48 (by omega)
  have h64 : ptsTo (a + 64#64) .full (List.replicate 88 0#8) =
      (ptsTo (a + 64#64) .full (List.replicate 16 0#8) ∗ ptsTo (a + 80#64) .full (List.replicate 72 0#8)) :=
    step 64 (by omega)
  have h80 : ptsTo (a + 80#64) .full (List.replicate 72 0#8) =
      (ptsTo (a + 80#64) .full (List.replicate 16 0#8) ∗ ptsTo (a + 96#64) .full (List.replicate 56 0#8)) :=
    step 80 (by omega)
  have h96 : ptsTo (a + 96#64) .full (List.replicate 56 0#8) =
      (ptsTo (a + 96#64) .full (List.replicate 16 0#8) ∗ ptsTo (a + 112#64) .full (List.replicate 40 0#8)) :=
    step 96 (by omega)
  have h112 : ptsTo (a + 112#64) .full (List.replicate 40 0#8) =
      (ptsTo (a + 112#64) .full (List.replicate 16 0#8) ∗ ptsTo (a + 128#64) .full (List.replicate 24 0#8)) :=
    step 112 (by omega)
  have h128 : ptsTo (a + 128#64) .full (List.replicate 24 0#8) =
      (ptsTo (a + 128#64) .full (List.replicate 16 0#8) ∗ ptsTo (a + 144#64) .full (leBytes64 0#64)) := by
    have h := step 128 (by omega)
    have h8 : List.replicate 8 (0#8 : BitVec 8) = leBytes64 0#64 := rfl
    simpa [h8] using h
  rw [h0, h16, h32, h48, h64, h80, h96, h112, h128]
  sep_perm

private theorem merge_act152 (a h : BitVec 64) {mid tail : List (BitVec 8)}
    (hMid : mid.length = 128) (hTail : tail.length = 12) :
    (ptsTo a .full (leBytes64 h) ∗ ptsTo (a + 8#64) .full mid ∗
     ptsTo (a + 136#64) .full (leBytes32 0x08000004#32) ∗ ptsTo (a + 140#64) .full tail) ⊢
      ptsTo a .full (leBytes64 h ++ mid ++ leBytes32 0x08000004#32 ++ tail) := by
  have h1 := ptsTo_append (addr := a) (dq := .full)
    (bs1 := leBytes64 h ++ mid ++ leBytes32 0x08000004#32) (bs2 := tail)
    (by simp [leBytes64, leBytes32, hMid, hTail])
  have h2 := ptsTo_append (addr := a) (dq := .full)
    (bs1 := leBytes64 h ++ mid) (bs2 := leBytes32 0x08000004#32)
    (by simp [leBytes64, leBytes32, hMid])
  have h3 := ptsTo_append (addr := a) (dq := .full)
    (bs1 := leBytes64 h) (bs2 := mid)
    (by simp [leBytes64, hMid])
  rw [h1, h2, h3]
  have hl1 : (leBytes64 h).length = 8 := rfl
  have hl2 : (leBytes64 h ++ mid).length = 136 := by simp [leBytes64, hMid]
  have hl3 : (leBytes64 h ++ mid ++ leBytes32 0x08000004#32).length = 140 := by
    simp [leBytes64, leBytes32, hMid]
  rw [hl1, hl2, hl3]
  sep_perm

local macro "v4_skip_init" : tactic =>
  `(tactic| (
    refine wpOps_skipPure_eq rfl ?_
    dsimp only [stepPurePrefix, evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    try simp only [Val.asInt_int, bitvec_add_ofInt_zero_init]))

public section

/-- Polymorphic V4 WP theorem stepping `langStart_l2` from entry (`BLK 0`) through runtime
    initialization (`__aarch64_cas8_relax`, `poll` + 3-iteration `POLLNVAL` loop, `signal`,
    `sysconf`, `sigaction` × 4, `make_handler`) to `BLK 20`. -/
theorem langStart_wpInit_to_blk20
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {tp tlsOff unixBase sigHandlerAddr : BitVec 64}
    {mainDataPtr vtablePtr argcVal argvVal sigpipeVal : BitVec 64}
    {casPre casPost pollPre pollPost sigPre sigPost sysPre sysPost : SepProp}
    {saQ11Pre saQ11Post mkPre saS11Pre saS11Post saQ7Pre saQ7Post saS7Pre saS7Post : SepProp}
    {mkPost : BitVec 64 → SepProp}
    {frame : SepProp}
    {casSpec pollSpec sigSpec sysSpec saQ11Spec mkSpec saS11Spec saQ7Spec saS7Spec : V4CallSpec SepProp}
    (hSym10 : envCtx.symAddr 10 = tlsOff)
    (hSym11 : envCtx.symAddr 11 = unixBase)
    (hSym12 : envCtx.symAddr 12 = sigHandlerAddr)
    (hSigpipe0 : sigpipeVal.truncate 32 = 0#32)
    (hAb0Al : (ab 0).toNat % 16 = 0)
    -- Call 0: __aarch64_cas8_relax(0, 1, unixBase + 96) -> 0
    (hCasCall : envCtx.calls 0 16 casSpec)
    (hCasPre : (ptsTo (unixBase + 96#64) .full (leBytes64 0#64) ∗ casPre) ⊢
      casSpec.pre [.int .w64 0#64, .int .w64 1#64, .int .w64 (unixBase + 96#64)])
    (hCasPost : ∀ retVals,
      casSpec.post [.int .w64 0#64, .int .w64 1#64, .int .w64 (unixBase + 96#64)] retVals ⊢
      ⌜retVals = [.int .w64 0#64]⌝ ∗ casPost)
    -- Call 1: poll(ab 0, 3, 0) -> rPoll (rPoll.truncate 32 + 1 ≠ 0)
    (hPollCall : envCtx.calls 1 16 pollSpec)
    (hPollPre : (ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64) ∗ pollPre) ⊢
      pollSpec.pre [.int .w64 (ab 0), .int .w64 3#64, .int .w64 0#64])
    (hPollPost : ∀ retVals,
      pollSpec.post [.int .w64 (ab 0), .int .w64 3#64, .int .w64 0#64] retVals ⊢
      ∃ₛ rPoll : BitVec 64,
        ⌜retVals = [.int .w64 rPoll] ∧ rPoll.truncate 32 + 1#32 ≠ 0#32⌝ ∗
        ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64) ∗ pollPost)
    -- Call 2: signal(13, 1) -> oldHandler (oldHandler + 1 ≠ 0)
    (hSigCall : envCtx.calls 2 11 sigSpec)
    (hSigPre : sigPre ⊢ sigSpec.pre [.int .w64 13#64, .int .w64 1#64])
    (hSigPost : ∀ retVals,
      sigSpec.post [.int .w64 13#64, .int .w64 1#64] retVals ⊢
      ∃ₛ oldH : BitVec 64, ⌜retVals = [.int .w64 oldH] ∧ oldH + 1#64 ≠ 0#64⌝ ∗ sigPost)
    -- Call 3: sysconf(30) -> 4096
    (hSysCall : envCtx.calls 3 6 sysSpec)
    (hSysPre : sysPre ⊢ sysSpec.pre [.int .w64 30#64])
    (hSysPost : ∀ retVals,
      sysSpec.post [.int .w64 30#64] retVals ⊢
      ⌜retVals = [.int .w64 4096#64]⌝ ∗ sysPost)
    -- Call 4a: sigaction(11, 0, ab 0) -> 0, returning old11 (handler = 0)
    (hSaQ11Call : envCtx.calls 4 16 saQ11Spec)
    (hSaQ11Pre : (ptsTo (ab 0) .full (List.replicate 152 0#8) ∗ sigPost ∗ saQ11Pre) ⊢
      saQ11Spec.pre [.int .w64 11#64, .int .w64 0#64, .int .w64 (ab 0)])
    (hSaQ11Post : ∀ retVals,
      saQ11Spec.post [.int .w64 11#64, .int .w64 0#64, .int .w64 (ab 0)] retVals ⊢
      ∃ₛ (mid11 fl11 tail11 : List (BitVec 8)),
        ⌜retVals = [.int .w64 0#64] ∧ mid11.length = 128 ∧ fl11.length = 4 ∧ tail11.length = 12⌝ ∗
        ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full mid11 ∗
        ptsTo (ab 0 + 136#64) .full fl11 ∗ ptsTo (ab 0 + 140#64) .full tail11 ∗
        saQ11Post)
    -- Call 5: make_handler(1) -> mainAltStackPtr
    (hMkCall : envCtx.calls 5 6 mkSpec)
    (hMkPre : (ptsTo (unixBase + 4#64) .full [1#8] ∗ ptsTo (unixBase + 88#64) .full (leBytes64 4096#64) ∗ sysPost ∗ mkPre) ⊢
      mkSpec.pre [.int .w64 1#64])
    (hMkPost : ∀ retVals,
      mkSpec.post [.int .w64 1#64] retVals ⊢
      ∃ₛ mainAltStackPtr : BitVec 64,
        ⌜retVals = [.int .w64 mainAltStackPtr]⌝ ∗
        ptsTo (unixBase + 4#64) .full [1#8] ∗ ptsTo (unixBase + 88#64) .full (leBytes64 4096#64) ∗
        mkPost mainAltStackPtr)
    -- Call 4b: sigaction(11, ab 0, 0)
    (hSaS11Call : envCtx.calls 4 16 saS11Spec)
    (hSaS11Pre : ∀ (mid11 tail11 : List (BitVec 8)),
      mid11.length = 128 → tail11.length = 12 →
      (ptsTo (ab 0) .full (leBytes64 sigHandlerAddr ++ mid11 ++ leBytes32 0x08000004#32 ++ tail11) ∗
       saQ11Post ∗ saS11Pre) ⊢
      saS11Spec.pre [.int .w64 11#64, .int .w64 (ab 0), .int .w64 0#64])
    (hSaS11Post : ∀ retVals,
      saS11Spec.post [.int .w64 11#64, .int .w64 (ab 0), .int .w64 0#64] retVals ⊢
      ∃ₛ (rS11 : BitVec 64) (bsS11 : List (BitVec 8)),
        ⌜retVals = [.int .w64 rS11] ∧ bsS11.length = 152⌝ ∗
        ptsTo (ab 0) .full bsS11 ∗ saS11Post)
    -- Call 4c: sigaction(7, 0, ab 0) -> 0, returning old7 (handler = 0)
    (hSaQ7Call : envCtx.calls 4 16 saQ7Spec)
    (hSaQ7Pre : ∀ (bsS11 : List (BitVec 8)), bsS11.length = 152 →
      (ptsTo (ab 0) .full bsS11 ∗ saS11Post ∗ saQ7Pre) ⊢
      saQ7Spec.pre [.int .w64 7#64, .int .w64 0#64, .int .w64 (ab 0)])
    (hSaQ7Post : ∀ retVals,
      saQ7Spec.post [.int .w64 7#64, .int .w64 0#64, .int .w64 (ab 0)] retVals ⊢
      ∃ₛ (mid7 fl7 tail7 : List (BitVec 8)),
        ⌜retVals = [.int .w64 0#64] ∧ mid7.length = 128 ∧ fl7.length = 4 ∧ tail7.length = 12⌝ ∗
        ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full mid7 ∗
        ptsTo (ab 0 + 136#64) .full fl7 ∗ ptsTo (ab 0 + 140#64) .full tail7 ∗
        saQ7Post)
    -- Call 4d: sigaction(7, ab 0, 0)
    (hSaS7Call : envCtx.calls 4 16 saS7Spec)
    (hSaS7Pre : ∀ (mid7 tail7 : List (BitVec 8)),
      mid7.length = 128 → tail7.length = 12 →
      (ptsTo (ab 0) .full (leBytes64 sigHandlerAddr ++ mid7 ++ leBytes32 0x08000004#32 ++ tail7) ∗
       saQ7Post ∗ saS7Pre) ⊢
      saS7Spec.pre [.int .w64 7#64, .int .w64 (ab 0), .int .w64 0#64])
    (hSaS7Post : ∀ retVals,
      saS7Spec.post [.int .w64 7#64, .int .w64 (ab 0), .int .w64 0#64] retVals ⊢
      ∃ₛ (rS7 : BitVec 64) (actBs : List (BitVec 8)),
        ⌜retVals = [.int .w64 rS7] ∧ actBs.length = 152⌝ ∗
        ptsTo (ab 0) .full actBs ∗ saS7Post)
    -- Continuation at BLK 20
    (hBlk20 : ∀ (mainAltStackPtr : BitVec 64) (actBs : List (BitVec 8)), actBs.length = 152 →
      (ptsTo (ab 0) .full actBs ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
       ptsTo (tp + tlsOff) .full (leBytes64 1#64) ∗
       ptsTo (unixBase + 4#64) .full [1#8] ∗
       ptsTo (unixBase + 16#64) .full (leBytes64 1#64) ∗
       ptsTo (unixBase + 80#64) .full (leBytes64 mainAltStackPtr) ∗
       ptsTo (unixBase + 88#64) .full (leBytes64 4096#64) ∗
       casPost ∗ pollPost ∗ mkPost mainAltStackPtr ∗ saS7Post ∗ frame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } langStart_l2 ab
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ tailPost rets))
        onExit 20
        [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
         .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]) :
    (ptsToUninit (ab 0) 160 ∗
     ptsTo (tp + tlsOff) .full (leBytes64 0#64) ∗
     ptsTo (unixBase + 4#64) .full [0#8] ∗
     ptsTo (unixBase + 16#64) .full (leBytes64 0#64) ∗
     ptsTo (unixBase + 80#64) .full (leBytes64 0#64) ∗
     ptsTo (unixBase + 88#64) .full (leBytes64 0#64) ∗
     ptsTo (unixBase + 96#64) .full (leBytes64 0#64) ∗
     casPre ∗ pollPre ∗ sigPre ∗ sysPre ∗ saQ11Pre ∗ mkPre ∗
     saS11Pre ∗ saQ7Pre ∗ saS7Pre ∗ frame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } langStart_l2 ab
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ tailPost rets))
        onExit 0
        [.int .w64 mainDataPtr, .int .w64 vtablePtr, .int .w64 argcVal,
         .int .w64 argvVal, .int .w64 sigpipeVal] := by
  -- Split alloca 160 bytes upfront
  refine Entails.trans (sepConj_mono (split_alloca160 (ab 0)) Entails.rfl) ?_
  -- ===== BLK 0 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 0 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_init
  rw [hSym10, BitVec.zero_or, BitVec.zero_or, BitVec.zero_or, BitVec.zero_or, hSigpipe0]
  -- [14] load w64 (tp + tlsOff) -> 0#64
  refine Entails.trans (Q := ptsTo (tp + tlsOff) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (tp + tlsOff) .full (leBytes64 0#64) (.int .w64 0#64)
    (by rfl) (by rfl) (decodeLE_w64 _) ?_
  -- [15..16] 0 != 0 -> false
  v4_skip_init
  dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 tlsOff, .int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 0#64, .int .w64 tp, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 1 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 1 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_init
  rw [hSym11, bv_page_lo12_add_ofInt, BitVec.zero_or]
  -- [10] load w64 (unixBase + 96) -> 0#64
  refine Entails.trans (Q := ptsTo (unixBase + 96#64) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (unixBase + 96#64) .full (leBytes64 0#64) (.int .w64 0#64)
    (by rfl) (by rfl) (decodeLE_w64 _) ?_
  dsimp only [wpOps]
  refine wpTerm_br_eq
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 tlsOff, .int .w64 (unixBase + 96#64), .int .w64 0#64,
     .int .w64 tp, .int .w64 (ab 0 + 160#64)]
    (by rfl) ?_
  -- ===== BLK 2 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 2 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_init
  dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 tlsOff, .int .w64 (unixBase + 96#64), .int .w64 0#64,
     .int .w64 tp, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 3 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 3 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_init
  rw [BitVec.zero_or, BitVec.zero_or]
  -- [8] call 0 16 [0#64, 1#64, unixBase + 96#64]
  refine Entails.trans
    (Q := casSpec.pre [.int .w64 0#64, .int .w64 1#64, .int .w64 (unixBase + 96#64)] ∗ _)
    (Entails.trans (Q := (ptsTo (unixBase + 96#64) .full (leBytes64 0#64) ∗ casPre) ∗ _)
      (by sep_perm) (sepConj_mono hCasPre Entails.rfl)) ?_
  refine wpOps_call_eq casSpec _ (by rfl) hCasCall ?_
  intro retCas
  refine Entails.trans
    (Q := casSpec.post [.int .w64 0#64, .int .w64 1#64, .int .w64 (unixBase + 96#64)] retCas ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hCasPost retCas) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetCas => ?_
  subst hRetCas
  v4_skip_init
  rw [BitVec.zero_or]
  dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 tlsOff, .int .w64 tp, .int .w64 1#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 4 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 4 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_init
  -- [1] store w64 (tp + tlsOff) 1#64
  refine Entails.trans (Q := ptsTo (tp + tlsOff) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (tp + tlsOff) (leBytes64 0#64) (leBytes64 1#64)
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  dsimp only [wpOps]
  refine wpTerm_br_eq
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 1#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) ?_
  -- ===== BLK 5 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 5 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_init
  rw [hSym11, bv_page_lo12_add_ofInt]
  -- [7] store w64 (unixBase + 16) 1#64
  refine Entails.trans (Q := ptsTo (unixBase + 16#64) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (unixBase + 16#64) (leBytes64 0#64) (leBytes64 1#64)
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [8..11] pure -> ab 0, 0#64
  v4_skip_init
  -- [12] store w64 (ab 0) 0#64
  refine Entails.trans (Q := ptsToUninit (ab 0) 8 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w64) (ab 0) (leBytes64 0#64)
    (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [13..14] pure -> ab 0 + 8
  v4_skip_init
  -- [15] store w64 (ab 0 + 8) 1#64
  refine Entails.trans (Q := ptsToUninit (ab 0 + 8#64) 8 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w64) (ab 0 + 8#64) (leBytes64 1#64)
    (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [16..18] pure -> ab 0 + 16, 2#64
  v4_skip_init
  -- [19] store w64 (ab 0 + 16) 2#64
  refine Entails.trans (Q := ptsToUninit (ab 0 + 16#64) 8 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w64) (ab 0 + 16#64) (leBytes64 2#64)
    (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [20..26] pure -> poll args [ab 0, 3#64, 0#64]
  v4_skip_init
  -- [27] call 1 16 [ab 0, 3#64, 0#64]
  refine Entails.trans
    (Q := pollSpec.pre [.int .w64 (ab 0), .int .w64 3#64, .int .w64 0#64] ∗ _)
    (Entails.trans
      (Q := (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 1#64) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes64 2#64)) ∗ pollPre ∗ _)
      (by sep_perm)
      (Entails.trans (sepConj_mono (merge_poll_ufds (ab 0)) Entails.rfl)
        (Entails.trans (by sep_perm) (sepConj_mono hPollPre Entails.rfl)))) ?_
  refine wpOps_call_eq pollSpec _ (by rfl) hPollCall ?_
  intro retPoll
  refine Entails.trans
    (Q := pollSpec.post [.int .w64 (ab 0), .int .w64 3#64, .int .w64 0#64] retPoll ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hPollPost retPoll) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rPoll => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRetPoll, hPollOk⟩ => ?_
  subst hRetPoll
  -- Split ufds into revents w16 slices for the 3-iteration loop
  refine Entails.trans (Q := ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64) ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (split_poll_ufds_revents (ab 0)) Entails.rfl) ?_
  -- [28..32] pure -> (rPoll.truncate 32 + 1#32 != 0#32) = true
  v4_skip_init
  dsimp only [wpOps]
  have hPollBne : (rPoll.truncate 32 + 1#32 != 0#32) = true := by
    simp [bne_iff_ne, hPollOk]
  refine wpTerm_condBr_true
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 160#64)]
    (by change (rPoll.truncate 32 + 1#32 != 0#32) = true; exact hPollBne) (by rfl) ?_
  -- ===== BLK 24 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 24 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_init
  rw [or_6_eq_add_6_of_mod16 hAb0Al]
  dsimp only [wpOps]
  refine wpTerm_br_eq
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 6#64), .int .w64 8#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) ?_
  -- ===== Loop Iter 1: BLK 26 (8 ≠ 32) → BLK 27 (load ab 0 + 6) → BLK 25 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 26 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 6#64), .int .w64 8#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 27 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  refine Entails.trans (Q := ptsTo (ab 0 + 6#64) .full [0#8, 0#8] ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (ab 0 + 6#64) .full [0#8, 0#8] (.int .w16 0#16)
    (by rfl) (by rfl) decodeLE_w16_zero ?_
  v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_true
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 14#64), .int .w64 8#64, .int .w64 (ab 0 + 160#64)]
    (by rfl)
    (by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have h14 : ab 0 + 6#64 + 8#64 = ab 0 + 14#64 := by rw [BitVec.add_assoc]; rfl
      rw [h14]) ?_
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 25 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_br_eq
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 14#64), .int .w64 16#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) ?_
  -- ===== Loop Iter 2: BLK 26 (16 ≠ 32) → BLK 27 (load ab 0 + 14) → BLK 25 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 26 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 14#64), .int .w64 16#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 27 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  refine Entails.trans (Q := ptsTo (ab 0 + 14#64) .full [0#8, 0#8] ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (ab 0 + 14#64) .full [0#8, 0#8] (.int .w16 0#16)
    (by rfl) (by rfl) decodeLE_w16_zero ?_
  v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_true
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 22#64), .int .w64 16#64, .int .w64 (ab 0 + 160#64)]
    (by rfl)
    (by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have h22 : ab 0 + 14#64 + 8#64 = ab 0 + 22#64 := by rw [BitVec.add_assoc]; rfl
      rw [h22]) ?_
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 25 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_br_eq
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 22#64), .int .w64 24#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) ?_
  -- ===== Loop Iter 3: BLK 26 (24 ≠ 32) → BLK 27 (load ab 0 + 22) → BLK 25 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 26 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 22#64), .int .w64 24#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 27 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  refine Entails.trans (Q := ptsTo (ab 0 + 22#64) .full [0#8, 0#8] ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (ab 0 + 22#64) .full [0#8, 0#8] (.int .w16 0#16)
    (by rfl) (by rfl) decodeLE_w16_zero ?_
  v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_true
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 30#64), .int .w64 24#64, .int .w64 (ab 0 + 160#64)]
    (by rfl)
    (by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have h30 : ab 0 + 22#64 + 8#64 = ab 0 + 30#64 := by rw [BitVec.add_assoc]; rfl
      rw [h30]) ?_
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 25 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_br_eq
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 30#64), .int .w64 32#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) ?_
  -- ===== Loop Exit: BLK 26 (32 == 32) → BLK 7 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 26 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_true
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr, .int .w64 argcVal,
     .int .w64 0#64, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- Recombine poll ufds back to [0..16) + [16..24)
  refine Entails.trans
    (Q := (ptsTo (ab 0) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (ab 0 + 6#64) .full [0#8, 0#8] ∗
           ptsTo (ab 0 + 8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (ab 0 + 14#64) .full [0#8, 0#8] ∗
           ptsTo (ab 0 + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗ ptsTo (ab 0 + 22#64) .full [0#8, 0#8]) ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (recombine_poll_ufds_for_zeroing (ab 0)) Entails.rfl) ?_
  -- ===== BLK 7 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 7 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 1#64, .int .w64 0#64, .int .w64 mainDataPtr, .int .w64 argvVal,
     .int .w64 vtablePtr, .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 8 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 8 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_true
    [.int .w64 1#64, .int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 11 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 11 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  -- [2] call 2 11 [13#64, 1#64] (signal)
  refine Entails.trans (Q := sigSpec.pre [.int .w64 13#64, .int .w64 1#64] ∗ _)
    (Entails.trans (Q := sigPre ∗ _) (by sep_perm) (sepConj_mono hSigPre Entails.rfl)) ?_
  refine wpOps_call_eq sigSpec _ (by rfl) hSigCall ?_
  intro retSig
  refine Entails.trans (Q := sigSpec.post [.int .w64 13#64, .int .w64 1#64] retSig ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hSigPost retSig) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun oldH => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRetSig, hOldHOk⟩ => ?_
  subst hRetSig
  v4_skip_init; dsimp only [wpOps]
  have hSigEqF : (oldH + 1#64 == 0#64) = false := by simp [beq_eq_false_iff_ne, hOldHOk]
  refine wpTerm_condBr_false
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by change (oldH + 1#64 == 0#64) = false; exact hSigEqF) (by rfl) ?_
  -- ===== BLK 12 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 12 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  -- [2] call 3 6 [30#64] (sysconf)
  refine Entails.trans (Q := sysSpec.pre [.int .w64 30#64] ∗ _)
    (Entails.trans (Q := sysPre ∗ _) (by sep_perm) (sepConj_mono hSysPre Entails.rfl)) ?_
  refine wpOps_call_eq sysSpec _ (by rfl) hSysCall ?_
  intro retSys
  refine Entails.trans (Q := sysSpec.post [.int .w64 30#64] retSys ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hSysPost retSys) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetSys => ?_
  subst hRetSys
  v4_skip_init
  rw [hSym11, bv_page_lo12_add_ofInt]
  -- [12] store w64 (unixBase + 88) 4096#64
  refine Entails.trans (Q := ptsTo (unixBase + 88#64) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (unixBase + 88#64) (leBytes64 0#64) (leBytes64 4096#64)
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  v4_skip_init
  rw [hSym11, bv_page_lo12_add_ofInt]
  -- [22] load w64 (unixBase + 88) -> 4096#64 (discarded LDR XZR)
  refine Entails.trans (Q := ptsTo (unixBase + 88#64) .full (leBytes64 4096#64) ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (unixBase + 88#64) .full (leBytes64 4096#64) (.int .w64 4096#64)
    (by rfl) (by rfl) (decodeLE_w64 _) ?_
  -- [23..24] pure -> ab 0 + 144, 0#64
  v4_skip_init
  -- [25] store w64 (ab 0 + 144) 0#64
  refine Entails.trans (Q := ptsToUninit (ab 0 + 144#64) 8 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w64) (ab 0 + 144#64) (leBytes64 0#64)
    (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [26] allocaAddr 0 16
  v4_skip_init
  -- [27] store w128 (ab 0 + 16) 0#128 via bupd (merging ptsTo (ab 0 + 16) 8 + ptsToUninit (ab 0 + 24) 8)
  refine wpOps_store_bupd_entails_erased (A := arm64V4Arch) (w := .w128) (a := ab 0 + 16#64)
    (C := ptsTo (ab 0 + 16#64) .full (leBytes64 2#64) ∗ ptsToUninit (ab 0 + 24#64) 8)
    (hSplit := by rw [arm64V4Arch_logic_sepConj]; change _ ⊢ _; sep_perm)
    (hAddr := by rfl)
    (hRec := bupd_uninit16_at16 (ab 0)) ?_
  rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  -- Simplify encoded bytes for [27]
  change (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗ _) ⊢ _
  rw [encodeLE_w128_zero]
  -- [28..30] store w128 (ab 0 + 32)
  v4_skip_init
  refine Entails.trans (Q := ptsToUninit (ab 0 + 32#64) 16 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w128) (ab 0 + 32#64) (List.replicate 16 0#8)
    (by change ab 0 + 16#64 + 16#64 = ab 0 + 32#64; rw [BitVec.add_assoc]; rfl)
    (by change Val.encodeLE .w128 (.v128 0#128) = _; exact encodeLE_w128_zero) ?_
  -- [31..32] store w128 (ab 0 + 48)
  v4_skip_init
  refine Entails.trans (Q := ptsToUninit (ab 0 + 48#64) 16 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w128) (ab 0 + 48#64) (List.replicate 16 0#8)
    (by rfl) (by change Val.encodeLE .w128 (.v128 0#128) = _; exact encodeLE_w128_zero) ?_
  -- [33..35] store w128 (ab 0 + 64)
  v4_skip_init
  refine Entails.trans (Q := ptsToUninit (ab 0 + 64#64) 16 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w128) (ab 0 + 64#64) (List.replicate 16 0#8)
    (by change ab 0 + 48#64 + 16#64 = ab 0 + 64#64; rw [BitVec.add_assoc]; rfl)
    (by change Val.encodeLE .w128 (.v128 0#128) = _; exact encodeLE_w128_zero) ?_
  -- [36..37] store w128 (ab 0 + 80)
  v4_skip_init
  refine Entails.trans (Q := ptsToUninit (ab 0 + 80#64) 16 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w128) (ab 0 + 80#64) (List.replicate 16 0#8)
    (by rfl) (by change Val.encodeLE .w128 (.v128 0#128) = _; exact encodeLE_w128_zero) ?_
  -- [38..40] store w128 (ab 0 + 96)
  v4_skip_init
  refine Entails.trans (Q := ptsToUninit (ab 0 + 96#64) 16 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w128) (ab 0 + 96#64) (List.replicate 16 0#8)
    (by change ab 0 + 80#64 + 16#64 = ab 0 + 96#64; rw [BitVec.add_assoc]; rfl)
    (by change Val.encodeLE .w128 (.v128 0#128) = _; exact encodeLE_w128_zero) ?_
  -- [41..42] store w128 (ab 0 + 112)
  v4_skip_init
  refine Entails.trans (Q := ptsToUninit (ab 0 + 112#64) 16 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w128) (ab 0 + 112#64) (List.replicate 16 0#8)
    (by rfl) (by change Val.encodeLE .w128 (.v128 0#128) = _; exact encodeLE_w128_zero) ?_
  -- [43..45] store w128 (ab 0 + 128)
  v4_skip_init
  refine Entails.trans (Q := ptsToUninit (ab 0 + 128#64) 16 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w128) (ab 0 + 128#64) (List.replicate 16 0#8)
    (by change ab 0 + 112#64 + 16#64 = ab 0 + 128#64; rw [BitVec.add_assoc]; rfl)
    (by change Val.encodeLE .w128 (.v128 0#128) = _; exact encodeLE_w128_zero) ?_
  -- [46..47] store w128 (ab 0) overwriting leBytes64 0#64 ++ leBytes64 1#64
  v4_skip_init
  refine Entails.trans (Q := ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (ab 0) (leBytes64 0#64 ++ leBytes64 1#64) (List.replicate 16 0#8)
    (by rfl) (by rfl) (by change Val.encodeLE .w128 (.v128 0#128) = _; exact encodeLE_w128_zero) ?_
  -- [48] call 4 16 [11#64, 0#64, ab 0] (sigaction query SIGSEGV)
  refine Entails.trans
    (Q := saQ11Spec.pre [.int .w64 11#64, .int .w64 0#64, .int .w64 (ab 0)] ∗ _)
    (Entails.trans
      (Q := (ptsTo (ab 0) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 16#64) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 32#64) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 48#64) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 64#64) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 80#64) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 96#64) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 112#64) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 128#64) .full (List.replicate 16 0#8) ∗
             ptsTo (ab 0 + 144#64) .full (leBytes64 0#64)) ∗ (sigPost ∗ saQ11Pre) ∗ _)
      (by sep_perm)
      (Entails.trans (sepConj_mono (merge_zero152 (ab 0)) Entails.rfl)
        (Entails.trans (by sep_perm) (sepConj_mono hSaQ11Pre Entails.rfl)))) ?_
  refine wpOps_call_eq saQ11Spec _ (by rfl) hSaQ11Call ?_
  intro retQ11
  refine Entails.trans
    (Q := saQ11Spec.post [.int .w64 11#64, .int .w64 0#64, .int .w64 (ab 0)] retQ11 ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hSaQ11Post retQ11) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mid11 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun fl11 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tail11 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRetQ11, hMid11, hFl11, hTail11⟩ => ?_
  subst hRetQ11
  -- [49..50] load w64 (ab 0) -> 0#64
  v4_skip_init
  refine Entails.trans (Q := ptsTo (ab 0) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (ab 0) .full (leBytes64 0#64) (.int .w64 0#64)
    (by rfl) (by rfl) (decodeLE_w64 _) ?_
  -- [51..52] 0 == 0 -> true -> BLK 14
  v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_true
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 14 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 14 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  rw [hSym11, bv_page_lo12_add_ofInt]
  -- [7] load w8 (unixBase + 4) -> 0#8
  refine Entails.trans (Q := ptsTo (unixBase + 4#64) .full [0#8] ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (unixBase + 4#64) .full [0#8] (.int .w8 0#8)
    (by rfl) (by rfl) (decodeLE_w8 _) ?_
  v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 15 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 15 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  rw [hSym11]
  -- [4] storeAtm w8 release (unixBase + 4) 1#8
  refine Entails.trans (Q := ptsTo (unixBase + 4#64) .full [0#8] ∗ _) (by sep_perm) ?_
  refine wpOps_storeAtm_full_eq (unixBase + 4#64) [0#8] [1#8]
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w8]) ?_
  v4_skip_init
  -- [7] call 5 6 [1#64] (make_handler)
  refine Entails.trans (Q := mkSpec.pre [.int .w64 1#64] ∗ _)
    (Entails.trans
      (Q := (ptsTo (unixBase + 4#64) .full [1#8] ∗ ptsTo (unixBase + 88#64) .full (leBytes64 4096#64) ∗ sysPost ∗ mkPre) ∗ _)
      (by sep_perm) (sepConj_mono hMkPre Entails.rfl)) ?_
  refine wpOps_call_eq mkSpec _ (by rfl) hMkCall ?_
  intro retMk
  refine Entails.trans (Q := mkSpec.post [.int .w64 1#64] retMk ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hMkPost retMk) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mainAltStackPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetMk => ?_
  subst hRetMk
  v4_skip_init
  rw [hSym11, bv_page_lo12_add_ofInt]
  -- [15] store w64 (unixBase + 80) mainAltStackPtr
  refine Entails.trans (Q := ptsTo (unixBase + 80#64) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (unixBase + 80#64) (leBytes64 0#64) (leBytes64 mainAltStackPtr)
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  dsimp only [wpOps]
  refine wpTerm_br_eq
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by rfl) ?_
  -- ===== BLK 16 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 16 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  -- [14] store w32 (ab 0 + 136) 0x08000004#32
  refine Entails.trans (Q := ptsTo (ab 0 + 136#64) .full fl11 ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (ab 0 + 136#64) fl11 (leBytes32 0x08000004#32)
    (by rfl) hFl11
    (by change Val.encodeLE .w32 (.int .w32 (bvInsertBits 16 16 4#32 2048#32)) = _; decide) ?_
  v4_skip_init
  rw [hSym12]
  -- [17] store w64 (ab 0) sigHandlerAddr
  refine Entails.trans (Q := ptsTo (ab 0) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (ab 0) (leBytes64 0#64) (leBytes64 sigHandlerAddr)
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [18] call 4 16 [11#64, ab 0, 0#64] (sigaction set SIGSEGV)
  refine Entails.trans
    (Q := saS11Spec.pre [.int .w64 11#64, .int .w64 (ab 0), .int .w64 0#64] ∗ _)
    (Entails.trans
      (Q := (ptsTo (ab 0) .full (leBytes64 sigHandlerAddr) ∗ ptsTo (ab 0 + 8#64) .full mid11 ∗
             ptsTo (ab 0 + 136#64) .full (leBytes32 0x08000004#32) ∗
             ptsTo (ab 0 + 140#64) .full tail11) ∗ (saQ11Post ∗ saS11Pre) ∗ _)
      (by sep_perm)
      (Entails.trans (sepConj_mono (merge_act152 (ab 0) sigHandlerAddr hMid11 hTail11) Entails.rfl)
        (Entails.trans (by sep_perm) (sepConj_mono (hSaS11Pre mid11 tail11 hMid11 hTail11) Entails.rfl)))) ?_
  refine wpOps_call_eq saS11Spec _ (by rfl) hSaS11Call ?_
  intro retS11
  refine Entails.trans
    (Q := saS11Spec.post [.int .w64 11#64, .int .w64 (ab 0), .int .w64 0#64] retS11 ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hSaS11Post retS11) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rS11 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bsS11 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRetS11, hBsS11⟩ => ?_
  subst hRetS11
  -- [19..24] pure -> sigaction query SIGBUS
  v4_skip_init
  -- [25] call 4 16 [7#64, 0#64, ab 0] (sigaction query SIGBUS)
  refine Entails.trans
    (Q := saQ7Spec.pre [.int .w64 7#64, .int .w64 0#64, .int .w64 (ab 0)] ∗ _)
    (Entails.trans (Q := (ptsTo (ab 0) .full bsS11 ∗ saS11Post ∗ saQ7Pre) ∗ _)
      (by sep_perm) (sepConj_mono (hSaQ7Pre bsS11 hBsS11) Entails.rfl)) ?_
  refine wpOps_call_eq saQ7Spec _ (by rfl) hSaQ7Call ?_
  intro retQ7
  refine Entails.trans
    (Q := saQ7Spec.post [.int .w64 7#64, .int .w64 0#64, .int .w64 (ab 0)] retQ7 ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hSaQ7Post retQ7) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mid7 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun fl7 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tail7 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRetQ7, hMid7, hFl7, hTail7⟩ => ?_
  subst hRetQ7
  -- [26..27] load w64 (ab 0) -> 0#64
  v4_skip_init
  refine Entails.trans (Q := ptsTo (ab 0) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (ab 0) .full (leBytes64 0#64) (.int .w64 0#64)
    (by rfl) (by rfl) (decodeLE_w64 _) ?_
  -- [28..29] 0 != 0 -> false -> BLK 17
  v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_false
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 17 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 17 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  rw [hSym11, bv_page_lo12_add_ofInt]
  -- [7] load w8 (unixBase + 4) -> 1#8
  refine Entails.trans (Q := ptsTo (unixBase + 4#64) .full [1#8] ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (unixBase + 4#64) .full [1#8] (.int .w8 1#8)
    (by rfl) (by rfl) (decodeLE_w8 _) ?_
  v4_skip_init; dsimp only [wpOps]
  refine wpTerm_condBr_true
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by rfl) (by rfl) ?_
  -- ===== BLK 19 =====
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 19 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]; v4_skip_init
  -- [14] store w32 (ab 0 + 136) 0x08000004#32
  refine Entails.trans (Q := ptsTo (ab 0 + 136#64) .full fl7 ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (ab 0 + 136#64) fl7 (leBytes32 0x08000004#32)
    (by rfl) hFl7
    (by change Val.encodeLE .w32 (.int .w32 (bvInsertBits 16 16 4#32 2048#32)) = _; decide) ?_
  v4_skip_init
  rw [hSym12]
  -- [17] store w64 (ab 0) sigHandlerAddr
  refine Entails.trans (Q := ptsTo (ab 0) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (ab 0) (leBytes64 0#64) (leBytes64 sigHandlerAddr)
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [18] call 4 16 [7#64, ab 0, 0#64] (sigaction set SIGBUS)
  refine Entails.trans
    (Q := saS7Spec.pre [.int .w64 7#64, .int .w64 (ab 0), .int .w64 0#64] ∗ _)
    (Entails.trans
      (Q := (ptsTo (ab 0) .full (leBytes64 sigHandlerAddr) ∗ ptsTo (ab 0 + 8#64) .full mid7 ∗
             ptsTo (ab 0 + 136#64) .full (leBytes32 0x08000004#32) ∗
             ptsTo (ab 0 + 140#64) .full tail7) ∗ (saQ7Post ∗ saS7Pre) ∗ _)
      (by sep_perm)
      (Entails.trans (sepConj_mono (merge_act152 (ab 0) sigHandlerAddr hMid7 hTail7) Entails.rfl)
        (Entails.trans (by sep_perm) (sepConj_mono (hSaS7Pre mid7 tail7 hMid7 hTail7) Entails.rfl)))) ?_
  refine wpOps_call_eq saS7Spec _ (by rfl) hSaS7Call ?_
  intro retS7
  refine Entails.trans
    (Q := saS7Spec.post [.int .w64 7#64, .int .w64 (ab 0), .int .w64 0#64] retS7 ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hSaS7Post retS7) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rS7 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun actBs => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRetS7, hActLen⟩ => ?_
  subst hRetS7
  dsimp only [wpOps]
  refine wpTerm_br_eq
    [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
     .int .w64 argcVal, .int .w64 (ab 0 + 160#64)]
    (by rfl) ?_
  -- Deliver BLK 20
  refine Entails.trans ?_ (hBlk20 mainAltStackPtr actBs hActLen)
  sep_perm

end

end VerifiedLibraries.RustStd.RtV4
