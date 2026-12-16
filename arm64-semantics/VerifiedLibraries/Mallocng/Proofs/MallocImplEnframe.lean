/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplEnframeBase
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Shared V4 In-Band Framing & Return Tail (`BLK 20 -> 41 -> 47 -> 48/49 -> 50..54`, `MallocImplEnframe`)

Completes the shared `__libc_malloc_impl` V4 tail used by both the slotted path (`sc < 48`) and
the individual-`mmap` path (`sc = 63`):
1. `step_ib_blk49`: `BLK 49 -> 52/50 -> 51/54 -> 52 -> 53` — writes IB `idx`/`offset16`, slack
   footer (`remSlack = 0`, `1..4`, `5`, `≥ 6`), and returns `p`, running an arbitrary `|==>`
   hook right before the first store (`wpOps_store_bupd_uninit_w8`).
2. `step_ib_blk47`: `BLK 47 -> 48/49 -> ... -> 53` — handles both `off = 0` and `1 ≤ off`
   (writing outer `0xe0` cycling header and splitting `enframePayloadSep zeroInit`).
3. `mallocImpl_enframe_blk20_at` & `mallocImpl_enframe_blk20_zero_single_mmap_at`: top-level V4
   enframe entrypoints from `BLK 20` over `groupSepAt vg g` -> `groupSepAt vg g'` + payload.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.ErasedSteps

/-! ## 1. Payload Splitting Helpers -/

private def enframePayloadSep : Bool → BitVec 64 → Nat → SepProp
  | true, addr, n => ptsTo addr .full (List.replicate n 0#8)
  | false, addr, n => ptsToUninit addr n

private theorem ptsTo_zero_split_enf (addr : BitVec 64) (m n : Nat)
    (hbnd : addr.toNat + (m + n) ≤ 2 ^ 64) :
    ptsTo addr .full (List.replicate (m + n) 0#8) =
      (ptsTo addr .full (List.replicate m 0#8) ∗
        ptsTo (addr + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := by
  have hrep : List.replicate (m + n) (0#8 : BitVec 8) =
      List.replicate m 0#8 ++ List.replicate n 0#8 := by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih (by omega)]
  rw [hrep, ptsTo_append (addr := addr) (dq := .full)
    (bs1 := List.replicate m 0#8) (bs2 := List.replicate n 0#8) (by simp; omega)]
  simp only [List.length_replicate]

private theorem ptsTo_zero_to_uninit_enf (addr : BitVec 64) (n : Nat) :
    ptsTo addr .full (List.replicate n 0#8) ⊢ |==> ptsToUninit addr n := by
  simpa only [List.length_replicate] using ptsTo_uninit_of_full addr (List.replicate n 0#8)

private theorem enf_bupd_sep_right {P Q Q' : SepProp} (h : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P ∗ Q') :=
  Entails.trans (sepConj_mono_right P h) (bupd_frame_l P Q')

private theorem enf_bupd_sep_both {P P' Q Q' : SepProp}
    (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj P' Q')

private theorem enframePayload_split_off0 (zeroInit : Bool) (p pEnd : BitVec 64)
    (req remSlack : Nat)
    (hpEnd : p + BitVec.ofNat 64 req = pEnd)
    (hbnd : p.toNat + (req + remSlack) ≤ 2 ^ 64) :
    enframePayloadSep zeroInit p (req + remSlack) ⊢
      |==> (enframePayloadSep zeroInit p req ∗ ptsToUninit pEnd remSlack) := by
  cases zeroInit
  · dsimp only [enframePayloadSep]
    rw [ptsToUninit_add (by omega : req + remSlack ≤ 2 ^ 64), hpEnd]
    exact bupd_intro _
  · dsimp only [enframePayloadSep]
    rw [ptsTo_zero_split_enf p req remSlack hbnd, hpEnd]
    exact enf_bupd_sep_right (ptsTo_zero_to_uninit_enf pEnd remSlack)

private theorem enframePayload_split_off_pos (zeroInit : Bool) (slot p pEnd : BitVec 64)
    (stride off req remSlack : Nat)
    (hoff1 : 1 ≤ off)
    (hsum : 16 * off + req + remSlack = stride - 4)
    (hp : p = slot + BitVec.ofNat 64 (16 * off))
    (hpEnd : p + BitVec.ofNat 64 req = pEnd)
    (hbnd : slot.toNat + (stride - 4) < 2 ^ 64) :
    enframePayloadSep zeroInit slot (stride - 4) ⊢
      |==> (ptsToUninit slot (16 * off - 4) ∗
            ptsToUninit (p - 4#64) 1 ∗
            ptsToUninit (p - 3#64) 1 ∗
            ptsToUninit (p - 2#64) 2 ∗
            enframePayloadSep zeroInit p req ∗
            ptsToUninit pEnd remSlack) := by
  have hb4 : BitVec.ofNat 64 (16 * off) - 4#64 = BitVec.ofNat 64 (16 * off - 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      simp [Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64)]; omega))]
    simp [Nat.mod_eq_of_lt (by omega : 16 * off - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64)]
  have ha_p4 : slot + BitVec.ofNat 64 (16 * off - 4) = p - 4#64 := by
    rw [hp, bv_add_sub4, hb4]
  have hp_tn : p.toNat = slot.toNat + 16 * off := by
    rw [hp, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : slot.toNat + 16 * off < 2 ^ 64)]
  have hp4_tn : (p - 4#64).toNat = slot.toNat + (16 * off - 4) := by
    rw [← ha_p4, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * off - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : slot.toNat + (16 * off - 4) < 2 ^ 64)]
  have hp3_tn : (p - 3#64).toNat = slot.toNat + (16 * off - 3) := by
    rw [← (bv_sub_steps p).1, BitVec.toNat_add, hp4_tn]
    simp [Nat.mod_eq_of_lt (by omega : slot.toNat + (16 * off - 4) + 1 < 2 ^ 64)]; omega
  have hp2_tn : (p - 2#64).toNat = slot.toNat + (16 * off - 2) := by
    rw [← (bv_sub_steps p).2.1, BitVec.toNat_add, hp3_tn]
    simp [Nat.mod_eq_of_lt (by omega : slot.toNat + (16 * off - 3) + 1 < 2 ^ 64)]; omega
  have hlen_eq : stride - 4 = (16 * off - 4) + (1 + (1 + (2 + (req + remSlack)))) := by omega
  cases zeroInit
  · dsimp only [enframePayloadSep]
    rw [hlen_eq, ptsToUninit_add (by omega), ha_p4,
      ptsToUninit_add (by omega), (bv_sub_steps p).1,
      ptsToUninit_add (by omega), (bv_sub_steps p).2.1,
      ptsToUninit_add (by omega), (bv_sub_steps p).2.2.1,
      ptsToUninit_add (by omega), hpEnd]
    exact bupd_intro _
  · dsimp only [enframePayloadSep]
    rw [hlen_eq, ptsTo_zero_split_enf slot _ _ (by omega), ha_p4,
      ptsTo_zero_split_enf (p - 4#64) 1 _ (by omega), (bv_sub_steps p).1,
      ptsTo_zero_split_enf (p - 3#64) 1 _ (by omega), (bv_sub_steps p).2.1,
      ptsTo_zero_split_enf (p - 2#64) 2 _ (by omega), (bv_sub_steps p).2.2.1,
      ptsTo_zero_split_enf p req remSlack (by omega), hpEnd]
    exact enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ _)
      (enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ _)
        (enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ _)
          (enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ _)
            (enf_bupd_sep_right (ptsTo_zero_to_uninit_enf _ _)))))

/-! ## 2. `BLK 49 -> 50/52 -> 51/54 -> 52 -> 53` -/

private theorem bv64_add_sub_cancel (a b : BitVec 64) : (a + b) + (0#64 - b) = a := by bv_omega

private theorem enf_blk49_arith {g : Pure.GroupDesc} {idx off req : Nat}
    (hidx_le : idx ≤ g.lastIdx)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hfit : 16 * off + req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - (16 * off + req) < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT) :
    let slot := g.slotAddr idx
    let slotEnd := g.slotEndAddr idx
    let p := slot + BitVec.ofNat 64 (16 * off)
    let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    ((p - (g.groupAddr + 16#64)) >>> 4 = BitVec.ofNat 64 offset16) ∧
    (slotEnd - p = BitVec.ofNat 64 (req + remSlack)) ∧
    (pEnd + BitVec.ofNat 64 remSlack = slotEnd) ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack) = BitVec.ofNat 64 remSlack) ∧
    ((BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) == BitVec.truncate 32 (BitVec.ofNat 64 req)) =
      decide (remSlack = 0)) ∧
    ((BitVec.truncate 32 (BitVec.ofNat 64 remSlack)).sle 4#32 = decide (remSlack ≤ 4)) := by
  intro slot slotEnd p pEnd remSlack offset16
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm1_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
    Nat.mul_le_mul_right g.stride (by omega)
  have hsm : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
  have hstr_mod16 : g.stride % 16 = 0 := groupStride_mod16 hsc_cases
  have hslot_tn : slot.toNat = g.groupAddr.toNat + 16 + idx * g.stride := by
    dsimp only [slot, Pure.GroupDesc.slotAddr]
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) < 2 ^ 64)]; omega
  have hp_tn : p.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    dsimp only [p]
    simp [BitVec.toNat_add, hslot_tn, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + 16 + idx * g.stride + 16 * off < 2 ^ 64)]
  have hslotEnd_tn : slotEnd.toNat = g.groupAddr.toNat + 12 + (idx + 1) * g.stride := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr]
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]; omega
  have hsub_x2 : (p - (g.groupAddr + 16#64)) >>> 4 = BitVec.ofNat 64 offset16 := by
    have hdiff : p - (g.groupAddr + 16#64) = BitVec.ofNat 64 (idx * g.stride + 16 * off) := by
      apply BitVec.eq_of_toNat_eq
      have hg16 : (g.groupAddr + 16#64).toNat = g.groupAddr.toNat + 16 := by
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + 16 < 2 ^ 64)]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hp_tn, hg16]
      simp [Nat.mod_eq_of_lt (by omega : idx * g.stride + 16 * off < 2 ^ 64)]; omega
    rw [hdiff]; apply BitVec.eq_of_toNat_eq
    have h16 : g.stride = (g.stride / 16) * 16 := by omega
    have hdiv : (idx * g.stride + 16 * off) / 16 = offset16 := by
      rw [h16, ← Nat.mul_assoc]; dsimp only [offset16]; omega
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdiv,
      Nat.mod_eq_of_lt (by omega : idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
  have hsub_x3 : slotEnd - p = BitVec.ofNat 64 (req + remSlack) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hslotEnd_tn, hp_tn]
    simp [Nat.mod_eq_of_lt (by omega : req + remSlack < 2 ^ 64)]
    dsimp only [remSlack]; omega
  have hend_eq : pEnd + BitVec.ofNat 64 remSlack = slotEnd := by
    dsimp only [pEnd, slot, slotEnd, Pure.GroupDesc.slotAddr, Pure.GroupDesc.slotEndAddr]
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off + req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off + req + remSlack < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64)]
    dsimp only [remSlack]; omega
  have hze_rem : BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack) = BitVec.ofNat 64 remSlack := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
  have hbeq : (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) ==
      BitVec.truncate 32 (BitVec.ofNat 64 req)) = decide (remSlack = 0) := by
    by_cases h0 : remSlack = 0
    · simp [h0]
    · have hne : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) ≠
          BitVec.truncate 32 (BitVec.ofNat 64 req) := fun heq => by
        have hsub := congrArg (· - BitVec.truncate 32 (BitVec.ofNat 64 req)) heq
        rw [tr32_add_sub_cancel, BitVec.sub_self] at hsub
        have htn := congrArg BitVec.toNat hsub
        simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)] at htn; omega
      rw [beq_false_of_ne hne]; simp [h0]
  have hsle : (BitVec.truncate 32 (BitVec.ofNat 64 remSlack)).sle 4#32 = decide (remSlack ≤ 4) := by
    rw [tr32_ofNat64]
    have htoInt : (BitVec.ofNat 32 remSlack).toInt = (remSlack : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32),
        show 2 * remSlack < 2 ^ 32 by omega, ↓reduceIte]
    have h4 : (4#32 : BitVec 32).toInt = 4 := rfl
    simp only [BitVec.sle, htoInt, h4]
    exact decide_eq_decide.mpr (by omega)
  exact ⟨hsub_x2, hsub_x3, hend_eq, hze_rem, hbeq, hsle⟩

/-- V4 `BLK 49 -> 50/52 -> 51/54 -> 52 -> 53`: runs an arbitrary `|==>` update `hBupd` right before
    the first store (`[p - 3] := idx`), writes `[p - 2] := offset16` and the slack footer, and
    returns `p`. -/
private theorem step_ib_blk49 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P_pre R : SepProp} {g : Pure.GroupDesc} {idx off req : Nat}
    (hlast : g.lastIdx < 32)
    (hidx_le : idx ≤ g.lastIdx)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hfit : 16 * off + req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - (16 * off + req) < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hBupd :
      let slot := g.slotAddr idx
      let p := slot + BitVec.ofNat 64 (16 * off)
      let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
      let remSlack := (g.stride - 4) - (16 * off + req)
      P_pre ⊢ |==> (ptsTo (p - 4#64) .full [0#8] ∗
        ptsToUninit (p - 3#64) 1 ∗
        ptsToUninit (p - 2#64) 2 ∗
        ptsToUninit pEnd remSlack ∗ R))
    (hpost :
      let slot := g.slotAddr idx
      let slotEnd := g.slotEndAddr idx
      let p := slot + BitVec.ofNat 64 (16 * off)
      let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      (ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotSuffixSep pEnd slotEnd remSlack ∗ R) ⊢
      post [.int .w64 p]) :
    let slot := g.slotAddr idx
    let slotEnd := g.slotEndAddr idx
    let p := slot + BitVec.ofNat 64 (16 * off)
    P_pre ⊢ miWp envCtx cfg ab post tailPost onExit 49
      [.int .w64 p,
       .int .w64 (BitVec.ofNat 64 req),
       .int .w64 (g.groupAddr + 16#64),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 0#64,
       .int .w64 slotEnd] := by
  dsimp only
  let slot := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let p := slot + BitVec.ofNat 64 (16 * off)
  let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  have hidx32 : idx < 32 := by omega
  have hidx256 : idx < 256 := by omega
  have hneg3 := (bv_sub_steps p).2.2.2.2.2.2.1
  have hneg2 := (bv_sub_steps p).2.2.2.2.2.2.2
  have hand_idx : BitVec.truncate 32 (BitVec.ofNat 64 idx) &&& 0xff#32 = BitVec.ofNat 32 idx :=
    and32_ff_ofNat_lt256 hidx256
  have htr8_idx : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 idx) &&& 0xff#32) =
      BitVec.ofNat 8 idx := by rw [hand_idx, tr8_ofNat32_lt256 hidx256]
  have hze64_idx : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx) &&& 0xff#32) =
      BitVec.ofNat 64 idx := by
    rw [hand_idx]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  have ⟨hsub_x2, hsub_x3, hend_eq, hze_rem, hbeq, hsle⟩ :=
    enf_blk49_arith hidx_le hsc_cases hfit hrem_lt hva
  have htr16_off : BitVec.truncate 16 ((p - (g.groupAddr + 16#64)) >>> 4) =
      BitVec.ofNat 16 offset16 := by rw [hsub_x2, tr16_ofNat64]
  have htag0 : remSlack = 0 → (0#64 : BitVec 64) = BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5) :=
    fun h0 => by simp [Pure.ibHdrTag5, h0]
  have hrem_pEnd : ∀ (h1 : 1 ≤ remSlack),
      slotEnd + BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) = pEnd :=
    fun h1 => by
      rw [tr32_ofNat64, sxtw_neg_ofNat h1 hrem_lt]
      dsimp only [slotEnd, pEnd, remSlack]
      rw [← hend_eq]; exact bv64_add_sub_cancel _ _
  have hrem_split : ∀ (h1 : 1 ≤ remSlack),
      ptsToUninit pEnd remSlack = (ptsToUninit pEnd 1 ∗ ptsToUninit (pEnd + 1#64) (remSlack - 1)) :=
    fun h1 => by
      have hs : remSlack = 1 + (remSlack - 1) := by omega
      have h64 : 1 + (remSlack - 1) ≤ 2 ^ 64 := by omega
      conv => lhs; rw [hs, ptsToUninit_add h64]
  have hsuf_le4 : ∀ (h1 : 1 ≤ remSlack) (h4 : remSlack ≤ 4),
      (ptsToU8 pEnd .full 0#8 ∗ ptsToUninit (pEnd + 1#64) (remSlack - 1)) =
      activeSlotSuffixSep pEnd slotEnd remSlack := fun h1 h4 => by
    unfold activeSlotSuffixSep ptsToU8
    have hne0 : (remSlack == 0) = false := beq_false_of_ne (by omega)
    simp only [hne0, h4, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  mi_v4_pures
  let r0 : SepProp :=
    ptsTo (p - 4#64) .full [0#8] ∗
    ptsToUninit (p - 2#64) 2 ∗
    ptsToUninit pEnd remSlack ∗ R
  refine wpOps_store_bupd_uninit_w8 (addr := p - 3#64) (R := r0) (newV := BitVec.ofNat 8 idx)
    (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg3)
    (by dsimp only [mi_envGet_zero]; rw [htr8_idx])
    (Entails.trans hBupd (bupd_mono (by dsimp only [r0, slot, p, pEnd, remSlack]; sep_perm))) ?_
  mi_v4_pures
  let r1 : SepProp :=
    ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗
    ptsTo (p - 4#64) .full [0#8] ∗
    ptsToUninit pEnd remSlack ∗ R
  refine Entails.trans (Q := ptsToUninit (p - 2#64) 2 ∗ r1)
    (by dsimp only [r0, r1]; sep_perm)
    (wpOps_store_uninit_u16_erased (newV := BitVec.ofNat 16 offset16)
      (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg2)
      (by dsimp only [mi_envGet_zero]; rw [htr16_off]) ?_)
  mi_v4_pures
  apply wpOps_nil_erased
  refine wpTerm_condBr_eq
    (c := decide (remSlack = 0))
    (tVals := [.int .w64 p, .int .w64 (BitVec.ofNat 64 idx), .int .w64 0#64])
    (fVals := [.int .w64 p, .int .w64 (BitVec.ofNat 64 remSlack), .int .w64 slotEnd])
    (by dsimp only [mi_envGet_zero, Val.asBool]; rw [hsub_x3, hbeq])
    (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; rw [hze64_idx])
    (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
        rw [hsub_x3, tr32_add_sub_cancel, hze_rem])
    ?_
  by_cases hrem0 : remSlack = 0
  · simp only [show decide (remSlack = 0) = true from decide_eq_true hrem0, ↓reduceIte]
    have hsuf0 : ptsToUninit pEnd remSlack = activeSlotSuffixSep pEnd slotEnd remSlack := by
      simp [activeSlotSuffixSep, hrem0]
    have hargs52 : ([Val.int .w64 p, .int .w64 (BitVec.ofNat 64 idx), .int .w64 0#64] : List Val) =
        [.int .w64 p, .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5))] := by rw [htag0 hrem0]
    rw [hargs52]
    refine Entails.trans ?_
      (step_ret_blk52 (oldB := BitVec.ofNat 8 idx) (R := activeSlotSuffixSep pEnd slotEnd remSlack ∗ R) hidx32 hpost)
    dsimp only [r1, ptsToU16]; rw [hsuf0]; sep_perm
  · simp only [show decide (remSlack = 0) = false from decide_eq_false hrem0,
      Bool.false_eq_true, ↓reduceIte]
    have hrem1 : 1 ≤ remSlack := Nat.pos_of_ne_zero hrem0
    wp_erased_enter_l2
    mi_v4_pures
    let r2 : SepProp :=
      ptsToU16 (p - 2#64) .full (BitVec.ofNat 16 offset16) ∗
      ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗
      ptsTo (p - 4#64) .full [0#8] ∗
      ptsToUninit (pEnd + 1#64) (remSlack - 1) ∗ R
    refine Entails.trans (Q := ptsToUninit pEnd 1 ∗ r2)
      (by dsimp only [r1, r2]; rw [hrem_split hrem1]; sep_perm)
      (wpOps_store_uninit_u8_erased (newV := 0#8)
        (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hrem_pEnd hrem1) rfl ?_)
    mi_v4_pures
    apply wpOps_nil_erased
    refine wpTerm_condBr_eq
      (c := decide (remSlack ≤ 4))
      (tVals := [.int .w64 p, .int .w64 (BitVec.ofNat 64 remSlack)])
      (fVals := [.int .w64 p, .int .w64 (BitVec.ofNat 64 remSlack), .int .w64 slotEnd])
      (by dsimp only [mi_envGet_zero, Val.asBool]; exact hsle)
      rfl rfl ?_
    by_cases h4le : remSlack ≤ 4
    · simp only [show decide (remSlack ≤ 4) = true from decide_eq_true h4le, ↓reduceIte]
      refine Entails.trans ?_
        (step_ib_blk54 (R := activeSlotSuffixSep pEnd slotEnd remSlack ∗ R) hidx32 hrem1 h4le hpost)
      rw [← hsuf_le4 hrem1 h4le]; dsimp only [r2, ptsToU16]; sep_perm
    · simp only [show decide (remSlack ≤ 4) = false from decide_eq_false h4le,
        Bool.false_eq_true, ↓reduceIte]
      have h5 : 5 ≤ remSlack := Nat.lt_of_not_ge h4le
      refine Entails.trans ?_
        (step_ib_blk51 (R := R) hidx32 h5 hrem_lt hend_eq hpost)
      dsimp only [r2, ptsToU16, ptsToU8]; sep_perm

/-! ## 3. `BLK 47 -> 48/49 -> ... -> 53` & Top-Level V4 Enframe Entrypoints -/

private theorem enf_blk47_arith {g : Pure.GroupDesc} {idx off req : Nat}
    (hidx_le : idx ≤ g.lastIdx) (hoff : off ≤ 255) (hfit : 16 * off + req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT) :
    let slot := g.slotAddr idx
    let p := slot + BitVec.ofNat 64 (16 * off)
    let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
    (slot.toNat + (g.stride - 4) < 2 ^ 64) ∧
    (p + BitVec.ofNat 64 req = pEnd) ∧
    ((BitVec.truncate 32 (BitVec.ofNat 64 off) == 0#32) = decide (off = 0)) ∧
    (slot + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 off) <<< 4) = p) := by
  intro slot p pEnd
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm1_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
    Nat.mul_le_mul_right g.stride (by omega)
  have hsm : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
  have hslot_tn : slot.toNat = g.groupAddr.toNat + 16 + idx * g.stride := by
    dsimp only [slot, Pure.GroupDesc.slotAddr]
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) < 2 ^ 64)]; omega
  have hpEnd : p + BitVec.ofNat 64 req = pEnd := by
    dsimp only [p, pEnd]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off + req < 2 ^ 64)]
  have hbeq : (BitVec.truncate 32 (BitVec.ofNat 64 off) == 0#32) = decide (off = 0) := by
    rw [tr32_ofNat64]
    by_cases h0 : off = 0
    · simp [h0]
    · have hne : BitVec.ofNat 32 off ≠ 0#32 := fun heq => by
        have htn := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)] at htn; omega
      simp [h0, hne]
  have hlsl : (BitVec.truncate 32 (BitVec.ofNat 64 off)) <<< 4 = BitVec.ofNat 32 (16 * off) := by
    rw [tr32_ofNat64]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off * 16 < 2 ^ 32)]; omega
  have hp_sx : slot + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 off) <<< 4) = p := by
    rw [hlsl, sxtw32_pos (by omega : 16 * off < 2 ^ 31)]
  exact ⟨by omega, hpEnd, hbeq, hp_sx⟩

/-- V4 `BLK 47 -> 48/49 -> ... -> 53`: frames `[slot - 4 .. slotEnd)` into `slotSep g (.userAlloc 0 req off, idx)`
    plus caller payload `enframePayloadSep zeroInit p req` and returns `p`. -/
private theorem step_ib_blk47 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {R : SepProp} {g : Pure.GroupDesc} {idx off req : Nat}
    {b3 : BitVec 8} {o2 : Option (BitVec 16)} (zeroInit : Bool := false)
    (hlast : g.lastIdx < 32)
    (hidx_le : idx ≤ g.lastIdx)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hoff : off ≤ 255)
    (hfit : 16 * off + req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - (16 * off + req) < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hpost :
      let slot := g.slotAddr idx
      let p := slot + BitVec.ofNat 64 (16 * off)
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        slotSep g (.userAlloc 0 req off, idx) ∗
        enframePayloadSep zeroInit p req ∗ R) ⊢
      post [.int .w64 p]) :
    let slot := g.slotAddr idx
    (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (slot - 4#64) .full [0#8] ∗
      slotHdr3OutSep slot b3 o2 ∗
      enframePayloadSep zeroInit slot (g.stride - 4) ∗ R) ⊢
      miWp envCtx cfg ab post tailPost onExit 47
        [.int .w64 slot,
         .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (g.groupAddr + 16#64),
         .int .w64 (BitVec.ofNat 64 off),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 0#64,
         .int .w64 (g.slotEndAddr idx)] := by
  dsimp only
  let slot := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let p := slot + BitVec.ofNat 64 (16 * off)
  let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
  let remSlack := (g.stride - 4) - (16 * off + req)
  let baseOffUnits := idx * (g.stride / 16)
  let offset16 := baseOffUnits + off
  have ⟨hslot_bnd, hpEnd_eq, hbeq, hp_sx⟩ := enf_blk47_arith hidx_le hoff hfit hva
  have hslot_merge_post :
      (enframeOuterPrefixSep slot off ∗
        ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotSuffixSep pEnd slotEnd remSlack) =
      slotSep g (.userAlloc 0 req off, idx) := by
    dsimp only [slotSep, p, pEnd, slot, slotEnd, remSlack, baseOffUnits, offset16]
    rw [← sepConj_assoc, enframeOuterPrefixSep_merge]
  have hneg3_sl := (bv_sub_steps slot).2.2.2.2.2.2.1
  have hneg2_sl := (bv_sub_steps slot).2.2.2.2.2.2.2
  have hneg4_p := (bv_sub_steps p).2.2.2.2.2.1
  have htr16_off := tr16_ofNat64 off
  have hstr_off0 : off = 0 → g.stride - 4 = req + remSlack := fun h0 => by
    dsimp only [remSlack]; omega
  have hsum_pos : 1 ≤ off → 16 * off + req + remSlack = g.stride - 4 := fun _ => by
    dsimp only [remSlack]; omega
  wp_erased_enter_l2
  mi_v4_pures
  apply wpOps_nil_erased
  refine wpTerm_condBr_eq
    (c := decide (off = 0))
    (tVals := [.int .w64 slot,
               .int .w64 (BitVec.ofNat 64 req),
               .int .w64 (g.groupAddr + 16#64),
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 0#64,
               .int .w64 slotEnd])
    (fVals := [.int .w64 slot,
               .int .w64 (BitVec.ofNat 64 req),
               .int .w64 (BitVec.ofNat 64 off),
               .int .w64 g.metaAddr,
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 0#64,
               .int .w64 slotEnd])
    (by dsimp only [mi_envGet_zero, Val.asBool]; exact hbeq) rfl rfl ?_
  by_cases hoff0 : off = 0
  · simp only [show decide (off = 0) = true from decide_eq_true hoff0, ↓reduceIte]
    have hp_eq : p = slot := by dsimp only [p]; simp [hoff0]
    have hpre0 : enframeOuterPrefixSep slot off = emp := by simp [enframeOuterPrefixSep, hoff0]
    have hsp0 := enframePayload_split_off0 zeroInit slot pEnd req remSlack
      (by rw [← hp_eq]; exact hpEnd_eq) (by rw [← hstr_off0 hoff0]; exact Nat.le_of_lt hslot_bnd)
    have hb0 := enf_bupd_sep_both (slotHdr3OutSep_bupd_uninit slot b3 o2) hsp0
    have hargs49 :
        ([Val.int .w64 slot, .int .w64 (BitVec.ofNat 64 req), .int .w64 (g.groupAddr + 16#64),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 0#64, .int .w64 slotEnd] : List Val) =
        [.int .w64 p, .int .w64 (BitVec.ofNat 64 req), .int .w64 (g.groupAddr + 16#64),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 0#64, .int .w64 slotEnd] := by
      rw [hp_eq]
    rw [hargs49]
    refine step_ib_blk49
      (R := enframeOuterPrefixSep slot off ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        enframePayloadSep zeroInit p req ∗ R)
      hlast hidx_le hsc_cases hfit hrem_lt hva
      (by
        dsimp only
        have hrem_eq : g.stride - 4 - (16 * off + req) = remSlack := rfl
        have h1 : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = slot := hp_eq
        have h2 : g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) = pEnd := rfl
        rw [h1, h2, hrem_eq, hpre0]
        refine Entails.trans (Q := (slotHdr3OutSep slot b3 o2 ∗ enframePayloadSep zeroInit slot (req + remSlack)) ∗
            (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsTo (slot - 4#64) .full [0#8] ∗ R))
          (by rw [← hstr_off0 hoff0]; sep_perm) ?_
        refine Entails.trans (Entails.trans (sepConj_mono_left _ hb0) (bupd_frame_r _ _)) (bupd_mono ?_)
        rw [hp_eq]; sep_perm)
      (by
        dsimp only; refine Entails.trans ?_ hpost
        dsimp only [p, pEnd, slot, slotEnd, remSlack, baseOffUnits, offset16] at hslot_merge_post ⊢
        rw [← hslot_merge_post]; sep_perm)
  · simp only [show decide (off = 0) = false from decide_eq_false hoff0,
      Bool.false_eq_true, ↓reduceIte]
    have hoff1 : 1 ≤ off := Nat.pos_of_ne_zero hoff0
    have hsp_pos := enframePayload_split_off_pos zeroInit slot p pEnd g.stride off req remSlack
      hoff1 (hsum_pos hoff1) rfl hpEnd_eq hslot_bnd
    have hb_pos := enf_bupd_sep_both (slotHdr3OutSep_bupd_uninit slot b3 o2) hsp_pos
    have houter_merge :
        (ptsTo (slot - 4#64) .full [0#8] ∗
          ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
          ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 off) ∗
          ptsToUninit slot (16 * off - 4)) =
        enframeOuterPrefixSep slot off := by
      have hm2 := ptsTo_append (addr := slot - 3#64) (dq := .full)
        (bs1 := [0xe0#8]) (bs2 := leBytes16 (BitVec.ofNat 16 off)) (by simp [leBytes16])
      have hm1 := ptsTo_append (addr := slot - 4#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := [0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) (by simp [leBytes16])
      dsimp only [List.length] at hm1 hm2
      dsimp only [ptsToU8, ptsToU16, enframeOuterPrefixSep]
      simp only [beq_false_of_ne hoff0, Bool.false_eq_true, ↓reduceIte]
      have hdr_eq : [0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off) =
          [0#8] ++ ([0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) := rfl
      rw [hdr_eq, hm1, (bv_sub_steps slot).1, hm2, (bv_sub_steps slot).2.1]; sep_perm
    wp_erased_enter_l2
    mi_v4_pures
    let r48_0 : SepProp :=
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (slot - 4#64) .full [0#8] ∗
      ptsToUninit (slot - 2#64) 2 ∗
      ptsToUninit slot (16 * off - 4) ∗
      ptsToUninit (p - 4#64) 1 ∗
      ptsToUninit (p - 3#64) 1 ∗
      ptsToUninit (p - 2#64) 2 ∗
      enframePayloadSep zeroInit p req ∗
      ptsToUninit pEnd remSlack ∗ R
    refine wpOps_store_bupd_uninit_w8 (addr := slot - 3#64) (R := r48_0) (newV := 0xe0#8)
      (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg3_sl)
      rfl
      (by
        refine Entails.trans (Q := (slotHdr3OutSep slot b3 o2 ∗ enframePayloadSep zeroInit slot (g.stride - 4)) ∗
            (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsTo (slot - 4#64) .full [0#8] ∗ R))
          (by sep_perm) ?_
        refine Entails.trans (Entails.trans (sepConj_mono_left _ hb_pos) (bupd_frame_r _ _)) (bupd_mono ?_)
        dsimp only [r48_0]; sep_perm) ?_
    mi_v4_pures
    let r48_1 : SepProp :=
      ptsToU8 (slot - 3#64) .full 0xe0#8 ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (slot - 4#64) .full [0#8] ∗
      ptsToUninit slot (16 * off - 4) ∗
      ptsToUninit (p - 4#64) 1 ∗
      ptsToUninit (p - 3#64) 1 ∗
      ptsToUninit (p - 2#64) 2 ∗
      enframePayloadSep zeroInit p req ∗
      ptsToUninit pEnd remSlack ∗ R
    refine Entails.trans (Q := ptsToUninit (slot - 2#64) 2 ∗ r48_1)
      (by dsimp only [r48_0, r48_1]; sep_perm)
      (wpOps_store_uninit_u16_erased (newV := BitVec.ofNat 16 off)
        (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg2_sl)
        (by dsimp only [mi_envGet_zero]; rw [htr16_off]) ?_)
    mi_v4_pures
    let r48_2 : SepProp :=
      enframeOuterPrefixSep slot off ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToUninit (p - 3#64) 1 ∗
      ptsToUninit (p - 2#64) 2 ∗
      enframePayloadSep zeroInit p req ∗
      ptsToUninit pEnd remSlack ∗ R
    refine Entails.trans (Q := ptsToUninit (p - 4#64) 1 ∗ r48_2)
      (by dsimp only [r48_1, r48_2]; rw [← houter_merge]; sep_perm)
      (wpOps_store_uninit_u8_erased (newV := 0#8)
        (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; rw [hp_sx, hneg4_p]) rfl ?_)
    mi_v4_pures
    let r48_3 : SepProp :=
      ptsTo (p - 4#64) .full [0#8] ∗
      enframeOuterPrefixSep slot off ∗
      ptsToUninit (p - 3#64) 1 ∗
      ptsToUninit (p - 2#64) 2 ∗
      enframePayloadSep zeroInit p req ∗
      ptsToUninit pEnd remSlack ∗ R
    refine Entails.trans (Q := ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ r48_3)
      (by dsimp only [r48_2, r48_3, ptsToU8]; sep_perm)
      (wpOps_load_u64_erased rfl ?_)
    mi_v4_pures
    apply wpOps_nil_erased
    refine mi_wpTerm_br_eq
      (argVals := [.int .w64 p,
                   .int .w64 (BitVec.ofNat 64 req),
                   .int .w64 (g.groupAddr + 16#64),
                   .int .w64 (BitVec.ofNat 64 idx),
                   .int .w64 0#64,
                   .int .w64 slotEnd])
      (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; rw [hp_sx]) ?_
    refine step_ib_blk49
      (R := enframeOuterPrefixSep slot off ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        enframePayloadSep zeroInit p req ∗ R)
      hlast hidx_le hsc_cases hfit hrem_lt hva
      (by dsimp only [r48_3]; exact Entails.trans (by sep_perm) (bupd_intro _))
      (by
        dsimp only; refine Entails.trans ?_ hpost
        dsimp only [p, pEnd, slot, slotEnd, remSlack, baseOffUnits, offset16] at hslot_merge_post ⊢
        rw [← hslot_merge_post]; sep_perm)

/-- Top-level V4 enframe tail (`BLK 20 -> 53`) over `groupSepAt vg g` with free slot `idx`:
    unlocks `__malloc_lock`, computes stride, cycles offset `off`, writes IB header & slack footer,
    and returns `p = g.slotAddr idx + 16 * off` with `groupSepAt vg g' ∗ ptsToUninit p req`. -/
theorem mallocImpl_enframe_blk20_at {vg : VaGranularity} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {ctx F : SepProp} [SepPersistent ctx]
    {g : Pure.GroupDesc} {idx req allocId : Nat} {v19 : BitVec 64}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hpl : MallocngPlacement pl)
    (henv : MallocImplEnvOk pl envCtx)
    (hunl : envCtx.calls miSymUnlock miCcUnlock (mallocLockNoopV4Spec (pl.atomAddr malloc_lockAtom.id)))
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hlast : g.lastIdx < 32)
    (hmp52 : g.mapPages < 2 ^ 52)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hidx_le : idx ≤ g.lastIdx)
    (hidx_len : idx < g.slots.length)
    (hsl_free : g.slots[idx]'hidx_len = .free hdr3)
    (hfit0 : req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - req < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hpost : ∀ off : Nat,
      let p := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      let g' := { g with slots := g.slots.set idx (.userAlloc allocId req off) }
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSepAt vg g' ∗ ptsToUninit p req ∗ F) ⊢ post [.int .w64 p]) :
    (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      groupSepAt vg g ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 20
        [.int .w64 (BitVec.ofNat 64 req),
         .int .w64 v19,
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)] := by
  have hrem_of : ∀ off : Nat, (g.stride - 4) - (16 * off + req) < 2 ^ 31 := fun _ => by omega
  rw [groupSepAt_eq_enframe vg g hidx_len, hsl_free, slotSep_free_eq_hdr3]
  refine Entails.trans (Q := ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        slotHdr3Sep (g.slotAddr idx) hdr3 ∗
        ptsToUninit (g.slotAddr idx) (g.stride - 4) ∗
        groupSepEnframeRestAt vg g idx ∗ F)) (by sep_perm) ?_
  refine step_unlock_stride_blk20 hpl henv hunl hsc_ro hlast hmp52 hsc_cases ?_
  refine Entails.trans (Q := ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
      slotHdr3Sep (g.slotAddr idx) hdr3 ∗
      (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        ptsToUninit (g.slotAddr idx) (g.stride - 4) ∗
        groupSepEnframeRestAt vg g idx ∗ F)) (by sep_perm) ?_
  refine step_cycling_blk41 hidx_le hfit0 hva fun off b3 o2 hoff255 hfit' => ?_
  have hsl_id : slotSep g (.userAlloc 0 req off, idx) = slotSep g (.userAlloc allocId req off, idx) := rfl
  have hg_set := groupSepAt_set_slot vg g hidx_len (.userAlloc allocId req off)
  refine Entails.trans (Q := ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
      slotHdr3OutSep (g.slotAddr idx) b3 o2 ∗
      enframePayloadSep false (g.slotAddr idx) (g.stride - 4) ∗
      (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        groupSepEnframeRestAt vg g idx ∗ F))
    (by dsimp only [enframePayloadSep]; sep_perm) ?_
  refine step_ib_blk47 (zeroInit := false) hlast hidx_le hsc_cases hoff255 hfit' (hrem_of off) hva ?_
  dsimp only [enframePayloadSep]
  refine Entails.trans ?_ (hpost off hoff255 hfit')
  rw [hsl_id, ← hg_set]; sep_perm

/-- Zero-preserving V4 enframe tail (`BLK 20 -> 53`) for a freshly `mmap`-ed single-slot group
    (`g.lastIdx = 0`, `0 < g.mapPages`, either `g.sc = 63` or trimmed `g.sc < 48`): keeps the
    returned `[p, p + req)` payload zero-filled (`ptsTo p .full (List.replicate req 0#8)`). -/
theorem mallocImpl_enframe_blk20_zero_single_mmap_at {vg : VaGranularity} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {ctx F : SepProp} [SepPersistent ctx]
    {g : Pure.GroupDesc} {req allocId : Nat} {v19 : BitVec 64}
    (hpl : MallocngPlacement pl)
    (henv : MallocImplEnvOk pl envCtx)
    (hunl : envCtx.calls miSymUnlock miCcUnlock (mallocLockNoopV4Spec (pl.atomAddr malloc_lockAtom.id)))
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsc_ok : g.sc < 48 ∨ g.sc = Pure.MMAP_SC)
    (hlast0 : g.lastIdx = 0)
    (hmp_pos : 0 < g.mapPages)
    (hstr_eq : g.stride = g.mapPages * 4096 - 16)
    (hmp52 : g.mapPages < 2 ^ 52)
    (h0_len : 0 < g.slots.length)
    (hfit0 : req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - req < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hpost : ∀ off : Nat,
      let p := g.slotAddr 0 + BitVec.ofNat 64 (16 * off)
      let g' := { g with slots := g.slots.set 0 (.userAlloc allocId req off) }
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSepAt vg g' ∗ ptsTo p .full (List.replicate req 0#8) ∗ F) ⊢ post [.int .w64 p]) :
    (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      ptsTo (g.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
      ptsTo (g.groupAddr + 16#64) .full (List.replicate (g.mapPages * 4096 - 20) 0#8) ∗
      groupSepEnframeRestAt vg g 0 ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 20
        [.int .w64 (BitVec.ofNat 64 req),
         .int .w64 v19,
         .int .w64 (BitVec.ofNat 64 0),
         .int .w64 (pl.atomAddr malloc_lockAtom.id &&& 0xfffffffffffff000#64),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 0)] := by
  have hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages) := by
    rcases hsc_ok with h48 | h63; exact Or.inl h48; exact Or.inr ⟨h63, hlast0, hmp_pos⟩
  have hlast32 : g.lastIdx < 32 := by omega
  have h0_le : 0 ≤ g.lastIdx := Nat.zero_le _
  have hsl0 : g.slotAddr 0 = g.groupAddr + 16#64 := by
    unfold Pure.GroupDesc.slotAddr; simp
  have hstr_sub4 : g.stride - 4 = g.mapPages * 4096 - 20 := by omega
  have hrem_of : ∀ off : Nat, (g.stride - 4) - (16 * off + req) < 2 ^ 31 := fun _ => by omega
  have hhdr_eq :
      ptsTo (g.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) =
      (ptsTo (g.slotAddr 0 - 4#64) .full [0#8] ∗ slotHdr3Sep (g.slotAddr 0) (some (0#8, 0#16))) := by
    have h12 : g.slotAddr 0 - 4#64 = g.groupAddr + 12#64 := by rw [hsl0]; bv_omega
    have h13 : g.slotAddr 0 - 3#64 = g.groupAddr + 13#64 := by rw [hsl0]; bv_omega
    have h14 : g.slotAddr 0 - 2#64 = g.groupAddr + 14#64 := by rw [hsl0]; bv_omega
    have hm1 := ptsTo_append (addr := g.groupAddr + 12#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := [0#8] ++ leBytes16 0#16) (by simp [leBytes16])
    have hm2 := ptsTo_append (addr := g.groupAddr + 13#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := leBytes16 0#16) (by simp [leBytes16])
    dsimp only [List.length] at hm1 hm2
    unfold slotHdr3Sep ptsToU8 ptsToU16
    have heq : ([0#8, 0#8] ++ leBytes16 0#16) = [0#8] ++ ([0#8] ++ leBytes16 0#16) := rfl
    rw [heq, hm1, show (g.groupAddr + 12#64) + BitVec.ofNat 64 1 = g.groupAddr + 13#64 by bv_omega,
      hm2, show (g.groupAddr + 13#64) + BitVec.ofNat 64 1 = g.groupAddr + 14#64 by bv_omega,
      h12, h13, h14]
  refine Entails.trans (Q := ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (g.slotAddr 0 - 4#64) .full [0#8] ∗
        slotHdr3Sep (g.slotAddr 0) (some (0#8, 0#16)) ∗
        ptsTo (g.slotAddr 0) .full (List.replicate (g.stride - 4) 0#8) ∗
        groupSepEnframeRestAt vg g 0 ∗ F))
    (by rw [hhdr_eq, ← hsl0, ← hstr_sub4]; sep_perm) ?_
  refine step_unlock_stride_blk20 hpl henv hunl hsc_ro hlast32 hmp52 hsc_cases ?_
  refine Entails.trans (Q := ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (g.slotAddr 0 - 4#64) .full [0#8] ∗
      slotHdr3Sep (g.slotAddr 0) (some (0#8, 0#16)) ∗
      (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        ptsTo (g.slotAddr 0) .full (List.replicate (g.stride - 4) 0#8) ∗
        groupSepEnframeRestAt vg g 0 ∗ F)) (by sep_perm) ?_
  refine step_cycling_blk41 h0_le hfit0 hva fun off b3 o2 hoff255 hfit' => ?_
  have hsl_id : slotSep g (.userAlloc 0 req off, 0) = slotSep g (.userAlloc allocId req off, 0) := rfl
  have hg_set := groupSepAt_set_slot vg g h0_len (.userAlloc allocId req off)
  refine Entails.trans (Q := ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (g.slotAddr 0 - 4#64) .full [0#8] ∗
      slotHdr3OutSep (g.slotAddr 0) b3 o2 ∗
      enframePayloadSep true (g.slotAddr 0) (g.stride - 4) ∗
      (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        groupSepEnframeRestAt vg g 0 ∗ F))
    (by dsimp only [enframePayloadSep]; sep_perm) ?_
  refine step_ib_blk47 (zeroInit := true) hlast32 h0_le hsc_cases hoff255 hfit' (hrem_of off) hva ?_
  dsimp only [enframePayloadSep]
  refine Entails.trans ?_ (hpost off hoff255 hfit')
  rw [hsl_id, ← hg_set]; sep_perm

end VerifiedLibraries.Mallocng
end
