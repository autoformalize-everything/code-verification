/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedMid
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Zero-Slack Parent `enframe` & Child Canary Tail (`AllocSlotNewNestedTail`)

Proves `alloc_slot+0x790 .. 0x8bc -> 0x4a4` (`blk 99..111 -> blk 65`) in ProofLib V4 for nested
child-group creation:
1. `step_enframe_nested_v4`: parent slot address computation, zero-slack cycling check with
   uninit-load RMWs (`blk 99..104`), `.nestedGroup` header write and `[m + 32]` uninit-load flag
   mask (`blk 106, 109 -> blk 110`).
2. `step_8a0_to_4a4_nested_v4`: child-slot canary loop (`blk 110`, `i = 0 .. cnt - 1`), final
   child end-canary store (`i = cnt`, handling both `12 + cnt * stride < pg.stride - 4` and
   exact-fit `12 + cnt * stride = pg.stride - 4` via `slotEndCanary_extract`), and `blk 111 -> 65`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

/-! ## 1. Zero-Slack Parent `enframe` (`blk 99..106, 109 -> blk 110`) -/

private theorem bv_trunc32_zext64_nt (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem blk99_pIdx_sxtw {pIdx : Nat} (hpIdx : pIdx < 32) :
    BitVec.sshiftRight (BitVec.ofNat 64 pIdx <<< 32) 32 =
      BitVec.ofNat 64 pIdx :=
  (by decide : ∀ k : Fin 32,
    BitVec.sshiftRight (BitVec.ofNat 64 k.val <<< 32) 32 =
      BitVec.ofNat 64 k.val) ⟨pIdx, hpIdx⟩

private theorem blk102_sxtw_c {c : Nat} (hc : c < 256) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c)) = BitVec.ofNat 64 c := by
  have hmsb : (BitVec.truncate 32 (BitVec.ofNat 64 c)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 32)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 32)]

private theorem blk106_off16_bv {pSc pIdx : Nat} (hpSc : pSc ≤ 23) (hpIdx : pIdx < 32)
    (ga : BitVec 64) :
    BitVec.truncate 16 (((ga + BitVec.ofNat 64 (16 + pIdx * Pure.sizeClassStride pSc)) - (ga + 16#64)) >>> 4) =
      BitVec.ofNat 16 (pIdx * (Pure.sizeClassStride pSc / 16)) := by
  have hsub : (ga + BitVec.ofNat 64 (16 + pIdx * Pure.sizeClassStride pSc)) - (ga + 16#64) =
      BitVec.ofNat 64 (pIdx * Pure.sizeClassStride pSc) := by
    have h16 : BitVec.ofNat 64 (16 + pIdx * Pure.sizeClassStride pSc) =
        16#64 + BitVec.ofNat 64 (pIdx * Pure.sizeClassStride pSc) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.ofNat_add]
    rw [h16, ← BitVec.add_assoc]; bv_omega
  rw [hsub]
  exact (by decide : ∀ (p : Fin 24) (k : Fin 32),
    BitVec.truncate 16 (BitVec.ofNat 64 (k.val * Pure.sizeClassStride p.val) >>> 4) =
      BitVec.ofNat 16 (k.val * (Pure.sizeClassStride p.val / 16))) ⟨pSc, by omega⟩ ⟨pIdx, hpIdx⟩

private theorem blk109_hdr_byte_bv {pIdx : Nat} (hpIdx : pIdx < 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      ((BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 8 (BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 + (BitVec.truncate 32 (BitVec.ofNat 64 pIdx) &&& 0x1f#32))))) &&& 0x1f#32) ||| 0xffffffc0#32)) =
    BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8 :=
  (by decide : ∀ k : Fin 32,
    BitVec.truncate 8 (BitVec.zeroExtend 64
      ((BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 8 (BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 + (BitVec.truncate 32 (BitVec.ofNat 64 k.val) &&& 0x1f#32))))) &&& 0x1f#32) ||| 0xffffffc0#32)) =
    BitVec.ofNat 8 (k.val % 32) ||| 0xc0#8) ⟨pIdx, hpIdx⟩

private theorem blk109_mask_hi52 (w_raw : BitVec 64) :
    ((w_raw &&& 0xfff#64) &&& 0xfffffffffffff000#64) = 0#64 := by
  rw [BitVec.and_assoc, show (0xfff#64 : BitVec 64) &&& 0xfffffffffffff000#64 = 0#64 from rfl, BitVec.and_zero]

/-- Steps `alloc_slot+0x790 .. 0x8a0` (`blk 99..106, 109 -> blk 110`) in ProofLib V4:
    computes `slot = pg.slotAddr pIdx`, performs zero-slack cycling (`blk 99..104`) via
    `ShallowHelpers.wpOps_cons_load_uninit_w{8,16}_erased`, writes the `.nestedGroup` header
    (`blk 106, 109`), clears the upper 52 bits of `[m + 32]` via
    `ShallowHelpers.wpOps_cons_load_uninit_w64_erased`, and enters the canary loop `blk 110`. -/
theorem step_enframe_nested_v4
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {F : SepProp} {pg : Pure.GroupDesc} {m : BitVec 64}
    {gid pSc pIdx cnt mc : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    {x21 x22 x23 x24 x28 : BitVec 64}
    (hpSc : pSc ≤ 23) (hpIdx : pIdx < 32) (hcnt31 : cnt ≤ 31)
    (hpg_str : pg.stride = Pure.sizeClassStride pSc)
    (hcont : ∀ w_flags0 : BitVec 64,
      (w_flags0 &&& 0xfffffffffffff000#64) = 0#64 →
      (ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
        slotSep pg (.nestedGroup gid (pg.stride - 4) 0, pIdx) ∗
        ptsToU64 (m + 32#64) .full w_flags0 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 110
          [.int .w64 (pg.slotAddr pIdx), .int .w64 (pg.slotAddr pIdx + 12#64),
            .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (cnt + 1)),
            .int .w64 m, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22,
            .int .w64 x23, .int .w64 x24, .int .w64 x28]) :
    (ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
      ptsTo (pg.slotAddr pIdx - 4#64) .full [0#8] ∗
      (match hdr3 with
        | none => ptsToUninit (pg.slotAddr pIdx - 3#64) 1 ∗ ptsToUninit (pg.slotAddr pIdx - 2#64) 2
        | some (b3, off16) =>
            ptsToU8 (pg.slotAddr pIdx - 3#64) .full b3 ∗ ptsToU16 (pg.slotAddr pIdx - 2#64) .full off16) ∗
      ptsToUninit (m + 32#64) 8 ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 99
        [.int .w64 (BitVec.ofNat 64 pIdx),
          .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 mc)),
          .int .w64 (BitVec.ofNat 64 (pg.stride - 4)),
          .int .w64 (BitVec.ofNat 64 (pg.stride - 4)),
          .int .w64 (BitVec.ofNat 64 pg.stride),
          .int .w64 pg.metaAddr, .int .w64 m, .int .w64 (BitVec.ofNat 64 cnt),
          .int .w64 x21, .int .w64 x22, .int .w64 x23, .int .w64 x24, .int .w64 x28] := by
  let slot := pg.slotAddr pIdx
  have hsub4 : slot + 0xfffffffffffffffc#64 = slot - 4#64 := by bv_omega
  have hsub3 : slot + 0xfffffffffffffffd#64 = slot - 3#64 := by bv_omega
  have hsub2 : slot + 0xfffffffffffffffe#64 = slot - 2#64 := by bv_omega
  have hstr4_bv : BitVec.ofNat 64 pg.stride - 4#64 = BitVec.ofNat 64 (pg.stride - 4) := by
    rw [hpg_str]
    exact (by decide : ∀ p : Fin 24,
      BitVec.ofNat 64 (Pure.sizeClassStride p.val) - 4#64 =
        BitVec.ofNat 64 (Pure.sizeClassStride p.val - 4)) ⟨pSc, by omega⟩
  have hslot_eq : pg.groupAddr + 16#64 + BitVec.ofNat 64 pIdx * BitVec.ofNat 64 pg.stride = slot := by
    dsimp only [slot, Pure.GroupDesc.slotAddr]; rw [hpg_str]
    have hmul : BitVec.ofNat 64 pIdx * BitVec.ofNat 64 (Pure.sizeClassStride pSc) =
        BitVec.ofNat 64 (pIdx * Pure.sizeClassStride pSc) :=
      (by decide : ∀ (p : Fin 24) (k : Fin 32),
        BitVec.ofNat 64 k.val * BitVec.ofNat 64 (Pure.sizeClassStride p.val) =
          BitVec.ofNat 64 (k.val * Pure.sizeClassStride p.val)) ⟨pSc, by omega⟩ ⟨pIdx, hpIdx⟩
    rw [hmul, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.ofNat_add]
  -- Helper for `blk 106 -> blk 109 -> blk 110`
  have hgo_106 : ∀ (b3 : BitVec 8) (opt16 : Option (BitVec 16)),
      (ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
        ptsTo (slot - 4#64) .full [0#8] ∗
        ptsToU8 (slot - 3#64) .full b3 ∗
        (match opt16 with | none => ptsToUninit (slot - 2#64) 2 | some v => ptsToU16 (slot - 2#64) .full v) ∗
        ptsToUninit (m + 32#64) 8 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 106
          [.int .w64 slot, .int .w64 (BitVec.ofNat 64 pIdx), .int .w64 (pg.groupAddr + 16#64),
            .int .w64 (BitVec.ofNat 64 (pg.stride - 4)), .int .w64 0#64,
            .int .w64 (slot + (BitVec.ofNat 64 pg.stride - 4#64)),
            .int .w64 m, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22,
            .int .w64 x23, .int .w64 x24, .int .w64 x28] := by
    intro b3 opt16
    have hgo_109 :
        (ptsToU8 (slot - 3#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pIdx) &&& 0xff#32))) ∗
          ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (pIdx * (pg.stride / 16))) ∗
          ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
          ptsTo (slot - 4#64) .full [0#8] ∗
          ptsToUninit (m + 32#64) 8 ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 109
            [.int .w64 slot, .int .w64 (BitVec.ofNat 64 pIdx), .int .w64 0#64,
              .int .w64 m, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22,
              .int .w64 x23, .int .w64 x24, .int .w64 x28] := by
      wp_erased_enter
      wp_erased_pure
      rw [hsub3]
      wp_erased_store
      wp_erased_pure
      refine Entails.trans
        (Q := ptsToUninit (m + 32#64) 8 ∗
          (ptsToU8 (slot - 3#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 64
            (BitVec.truncate 32 0#64 + (BitVec.truncate 32 (BitVec.ofNat 64 pIdx) &&& 0x1f#32)))) ∗
          ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 (pIdx * (pg.stride / 16))) ∗
          ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
          ptsTo (slot - 4#64) .full [0#8] ∗ F))
        (by rw [bv_trunc32_zext64_nt]; sep_frame)
        (ShallowHelpers.wpOps_cons_load_uninit_w64_erased rfl fun w_raw => ?_)
      wp_erased_pure
      wp_erased_store
      wp_erased_pure
      rw [hsub3]
      wp_erased_load
      wp_erased_pure
      rw [hsub3]
      wp_erased_store
      wp_erased_term
      have hcnt1_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt) + 1#32) =
          BitVec.ofNat 64 (cnt + 1) :=
        (by decide : ∀ c : Fin 32,
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val) + 1#32) =
            BitVec.ofNat 64 (c.val + 1)) ⟨cnt, by omega⟩
      have h0_bv : BitVec.zeroExtend 64 0#32 = 0#64 := rfl
      rw [hcnt1_bv, h0_bv]
      refine Entails.trans ?_ (hcont (w_raw &&& 0xfff#64) (blk109_mask_hi52 w_raw))
      rw [bv_trunc32_zext64_nt, blk109_hdr_byte_bv hpIdx, ← nestedSlot_reassemble pg gid pIdx]
      change _ ⊢ _ ∗ (ptsTo (slot - 4#64) .full [0#8] ∗ ptsToU8 (slot - 3#64) .full _ ∗ ptsToU16 (slot - 2#64) .full _) ∗ _
      sep_frame
    wp_erased_enter
    wp_erased_pure
    rw [hsub3]
    wp_erased_store
    wp_erased_pure
    rw [hsub2]
    have hsub_slot : slot + (BitVec.ofNat 64 pg.stride - 4#64) - slot = BitVec.ofNat 64 (pg.stride - 4) := by
      rw [hstr4_bv]; bv_omega
    have hoff : BitVec.truncate 16 ((slot - (pg.groupAddr + 16#64)) >>> 4) =
        BitVec.ofNat 16 (pIdx * (pg.stride / 16)) := by
      dsimp only [slot, Pure.GroupDesc.slotAddr]; rw [hpg_str]
      exact blk106_off16_bv hpSc hpIdx pg.groupAddr
    have hpIdx_mask : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pIdx) &&& 0xff#32) =
        BitVec.ofNat 64 pIdx :=
      (by decide : ∀ k : Fin 32,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val) &&& 0xff#32) =
          BitVec.ofNat 64 k.val) ⟨pIdx, hpIdx⟩
    cases opt16 with
    | none =>
      dsimp only
      refine Entails.trans
        (Q := ptsToUninit (slot - 2#64) 2 ∗
          (ptsToU8 (slot - 3#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pIdx) &&& 0xff#32))) ∗
          ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
          ptsTo (slot - 4#64) .full [0#8] ∗
          ptsToUninit (m + 32#64) 8 ∗ F))
        (by sep_frame)
        (ShallowHelpers.wpOps_store_uninit_u16_erased rfl rfl ?_)
      wp_erased_pure
      wp_erased_term
      rw [hsub_slot, BitVec.sub_self]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hoff, hpIdx_mask]
      refine Entails.trans ?_ hgo_109
      rw [hpIdx_mask]; sep_frame
    | some v16 =>
      dsimp only
      wp_erased_store
      wp_erased_pure
      wp_erased_term
      rw [hsub_slot, BitVec.sub_self]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hoff, hpIdx_mask]
      refine Entails.trans ?_ hgo_109
      rw [hpIdx_mask]; sep_frame
  -- Helper for `blk 101 -> blk 102 -> (blk 104 | blk 103 -> blk 104) -> blk 106`
  have hgo_101 : ∀ (c : Nat) (b3 : BitVec 8) (opt16 : Option (BitVec 16)), c < 256 →
      (ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
        ptsTo (slot - 4#64) .full [0#8] ∗
        ptsToU8 (slot - 3#64) .full b3 ∗
        (match opt16 with | none => ptsToUninit (slot - 2#64) 2 | some v => ptsToU16 (slot - 2#64) .full v) ∗
        ptsToUninit (m + 32#64) 8 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 101
          [.int .w64 slot, .int .w64 (BitVec.ofNat 64 pIdx), .int .w64 (BitVec.ofNat 64 c),
            .int .w64 0#64, .int .w64 (pg.groupAddr + 16#64),
            .int .w64 (BitVec.ofNat 64 (pg.stride - 4)), .int .w64 pg.metaAddr,
            .int .w64 (slot + (BitVec.ofNat 64 pg.stride - 4#64)), .int .w64 0#64,
            .int .w64 m, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22,
            .int .w64 x23, .int .w64 x24, .int .w64 x28] := by
    intro c b3 opt16 hc_lt
    have hpts4 : ptsTo (slot - 4#64) .full [0#8] = ptsToU8 (slot - 4#64) .full 0#8 := rfl
    rw [hpts4]
    wp_erased_enter
    wp_erased_pure
    rw [hsub4]
    wp_erased_load
    wp_erased_pure
    wp_erased_term
    simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 0#8) != 0#32) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    -- `blk 102`: compare `0#64 ≥u c`
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [blk102_sxtw_c hc_lt]
    have hgo_104 :
        (ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗ ptsToU8 (slot - 4#64) .full 0#8 ∗
          ptsToU8 (slot - 3#64) .full b3 ∗
          (match opt16 with | none => ptsToUninit (slot - 2#64) 2 | some v => ptsToU16 (slot - 2#64) .full v) ∗
          ptsToUninit (m + 32#64) 8 ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 104
            [.int .w64 slot, .int .w64 (BitVec.ofNat 64 pIdx), .int .w64 0#64,
              .int .w64 (pg.groupAddr + 16#64), .int .w64 (BitVec.ofNat 64 (pg.stride - 4)),
              .int .w64 0#64, .int .w64 pg.metaAddr,
              .int .w64 (slot + (BitVec.ofNat 64 pg.stride - 4#64)),
              .int .w64 m, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22,
              .int .w64 x23, .int .w64 x24, .int .w64 x28] := by
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      simp only [show (BitVec.truncate 32 0#64 == 0#32) = true from rfl, ↓reduceIte]
      refine Entails.trans ?_ (hgo_106 b3 opt16)
      rw [hpts4]; sep_frame
    by_cases hc0 : c = 0
    · subst hc0
      simp only [show BitVec.ule 0#64 0#64 = true from rfl, ↓reduceIte]
      exact hgo_104
    · have hule_f : BitVec.ule (BitVec.ofNat 64 c) 0#64 = false := by
        change decide ((BitVec.ofNat 64 c).toNat ≤ 0) = false
        exact decide_eq_false (by simp [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]; omega)
      simp only [hule_f, Bool.false_eq_true, ↓reduceIte]
      -- `blk 103`: mask `c` with `slack = 0` -> yields `0`, branch `0 < 0` is `false` -> `blk 104`
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      simp only [bv_trunc32_zext64_nt]
      have hmask_eq : (BitVec.truncate 32 (BitVec.ofNat 64 c) &&&
          BitVec.truncate 32 ((0#64 ||| 0#64 >>> 5) ||| ((0#64 ||| 0#64 >>> 5) >>> 2) |||
            (((0#64 ||| 0#64 >>> 5) ||| ((0#64 ||| 0#64 >>> 5) >>> 2)) >>> 4))) = 0#32 := by
        simp
      rw [hmask_eq]
      simp only [show BitVec.zeroExtend 64 0#32 = 0#64 from rfl,
        show BitVec.ule 0#64 0#64 = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show BitVec.signExtend 64 0#32 = 0#64 from rfl]
      exact hgo_104
  -- `blk 99`: load `pg.groupAddr`, compute `slot`, `slack = 0`, `c0 = mc % 256`, uninit-load `slot - 3`
  wp_erased_enter
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  have hslack0 : BitVec.ofNat 64 pg.stride - BitVec.ofNat 64 (pg.stride - 4) - 4#64 = 0#64 := by
    rw [← hstr4_bv]; bv_omega
  rw [blk99_pIdx_sxtw hpIdx, hslot_eq, hsub3, hslack0]
  have hc0_eq : BitVec.zeroExtend 64 (BitVec.ofNat 32 mc &&& 0xff#32) =
      BitVec.ofNat 64 (mc % 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    change (mc % 2 ^ 32 &&& 255) % 2 ^ 64 = mc % 256 % 2 ^ 64
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 256 < 2 ^ 64))]
  have hc1_lt_of : ∀ off16 : BitVec 16,
      (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 off16) + 1#32) &&& 0xff#32)).toNat < 256 := by
    intro off16
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and]
    change (_ &&& 255) % 2 ^ 64 < 256
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 256 < 2 ^ 64))]
    exact Nat.mod_lt _ (by decide)
  cases hdr3 with
  | none =>
    dsimp only
    refine Entails.trans
      (Q := ptsToUninit (slot - 3#64) 1 ∗
        (ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
          ptsTo (slot - 4#64) .full [0#8] ∗
          ptsToUninit (slot - 2#64) 2 ∗ ptsToUninit (m + 32#64) 8 ∗ F))
      (by sep_frame)
      (ShallowHelpers.wpOps_cons_load_uninit_w8_erased rfl fun b3 => ?_)
    wp_erased_pure
    wp_erased_term
    rw [bv_trunc32_zext64_nt, hc0_eq]
    cases hb3_z : (BitVec.truncate 32 (BitVec.zeroExtend 64 b3) == 0#32)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      rw [hsub2]
      refine Entails.trans
        (Q := ptsToUninit (slot - 2#64) 2 ∗
          (ptsToU8 (slot - 3#64) .full b3 ∗
            ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
            ptsTo (slot - 4#64) .full [0#8] ∗ ptsToUninit (m + 32#64) 8 ∗ F))
        (by sep_frame)
        (ShallowHelpers.wpOps_cons_load_uninit_w16_erased rfl fun off16 => ?_)
      wp_erased_pure
      wp_erased_term
      rw [bv_trunc32_zext64_nt]
      have hc1_lt := hc1_lt_of off16
      generalize hc1_eq : BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 off16) + 1#32) &&& 0xff#32) = c1_bv
      rw [hc1_eq] at hc1_lt
      have hc1_bv : c1_bv = BitVec.ofNat 64 c1_bv.toNat := BitVec.eq_of_toNat_eq (by simp)
      rw [hc1_bv]
      refine Entails.trans ?_ (hgo_101 c1_bv.toNat b3 (some off16) hc1_lt)
      dsimp only [slot]; sep_frame
    · simp only [↓reduceIte]
      refine Entails.trans ?_ (hgo_101 (mc % 256) b3 none (Nat.mod_lt _ (by decide)))
      dsimp only [slot]; sep_frame
  | some p =>
    rcases p with ⟨b3, off16⟩
    dsimp only
    wp_erased_load
    wp_erased_pure
    wp_erased_term
    rw [bv_trunc32_zext64_nt, hc0_eq]
    cases hb3_z : (BitVec.truncate 32 (BitVec.zeroExtend 64 b3) == 0#32)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      rw [hsub2]
      wp_erased_load
      wp_erased_pure
      wp_erased_term
      rw [bv_trunc32_zext64_nt]
      have hc1_lt := hc1_lt_of off16
      generalize hc1_eq : BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 off16) + 1#32) &&& 0xff#32) = c1_bv
      rw [hc1_eq] at hc1_lt
      have hc1_bv : c1_bv = BitVec.ofNat 64 c1_bv.toNat := BitVec.eq_of_toNat_eq (by simp)
      rw [hc1_bv]
      refine Entails.trans ?_ (hgo_101 c1_bv.toNat b3 (some off16) hc1_lt)
      dsimp only [slot]; sep_frame
    · simp only [↓reduceIte]
      refine Entails.trans ?_ (hgo_101 (mc % 256) b3 (some off16) (Nat.mod_lt _ (by decide)))
      dsimp only [slot]; sep_frame

/-! ## 2. Child-Slot Canary Tail (`blk 110 -> blk 111 -> blk 65`) -/

private theorem newGroupBodyTailSep_nested_lt {vg : VaGranularity} (childG : Pure.GroupDesc)
    (hmp0 : childG.mapPages = 0)
    (hlt : 12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes) :
    let cnt := childG.lastIdx + 1
    let endAll := childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)
    newGroupBodyTailSepAt vg childG =
      (sepList (slotSep childG) childG.slots.zipIdx ∗
       ptsTo endAll .full [0#8] ∗
       ptsToUninit (endAll + 1#64) (childG.nestedBytes - (13 + cnt * childG.stride))) := by
  unfold newGroupBodyTailSepAt
  simp [isTrimmedSingleMmapGroup, hmp0, hlt]

private theorem newGroupBodyTailSep_nested_ge {vg : VaGranularity} (childG : Pure.GroupDesc)
    (hmp0 : childG.mapPages = 0)
    (hnlt : ¬ (12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes)) :
    newGroupBodyTailSepAt vg childG = sepList (slotSep childG) childG.slots.zipIdx := by
  unfold newGroupBodyTailSepAt
  simp [isTrimmedSingleMmapGroup, hmp0, hnlt]

/-- Steps `alloc_slot+0x8a0 .. 0x8bc -> 0x4a4` (`blk 110 -> blk 111 -> blk 65`) in ProofLib V4:
    runs the child-slot canary loop (`i = 0 .. cnt - 1`), writes the final end-canary (`i = cnt`),
    reassembles `st3.groups.set pPos pg'` and `newGroupBodyTailSepAt vg childG`, and jumps to `blk 65`. -/
theorem step_8a0_to_4a4_nested_v4 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {F : SepProp} {st3 : Pure.MallocngState} {pPos pIdx sc cnt : Nat}
    {m x21 x22 x23 x28 : BitVec 64}
    (hinv3 : Pure.MallocngStateInv st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdx : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (hcnt31 : cnt ≤ 31)
    (hpg_str_hi : (st3.groups[pPos]'hpPos).stride ≤ 4096)
    (hfit : 12 + cnt * Pure.sizeClassStride sc ≤ (st3.groups[pPos]'hpPos).stride - 4)
    (hcont :
      let pg := st3.groups[pPos]'hpPos
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) }
      let childG := Pure.mkNestedChildGroup st3 pg pIdx 0 m sc (cnt - 1) (pg.stride - 4)
      (sepList (groupSepAt vg) (st3.groups.set pPos pg') ∗
        ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
        ptsToUninit (childG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg childG ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 65
          [.int .w64 childG.groupAddr, .int .w64 (BitVec.ofNat 64 (cnt - 1)),
            .int .w64 (BitVec.ofNat 64 (cnt - 1)), .int .w64 m, .int .w64 x21,
            .int .w64 x22, .int .w64 x23, .int .w64 x28]) :
    let pg := st3.groups[pPos]'hpPos
    let pg_pop : Pure.GroupDesc := { pg with availMask := Pure.popLowestBit32 pg.availMask }
    (slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
      ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) ∗
      groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗
      sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
      groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 110
        [.int .w64 (pg.slotAddr pIdx), .int .w64 (pg.slotAddr pIdx + 12#64),
          .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (cnt + 1)),
          .int .w64 m, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22,
          .int .w64 x23, .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 x28] := by
  intro pg pg_pop
  change pg.stride ≤ 4096 at hpg_str_hi
  change 12 + cnt * Pure.sizeClassStride sc ≤ pg.stride - 4 at hfit
  let pg' : Pure.GroupDesc := { pg with
    availMask := Pure.popLowestBit32 pg.availMask
    slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) }
  let childG := Pure.mkNestedChildGroup st3 pg pIdx 0 m sc (cnt - 1) (pg.stride - 4)
  have hc_ga : childG.groupAddr = pg.slotAddr pIdx := by
    dsimp only [childG, Pure.mkNestedChildGroup]
    rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]
  have hc_str : childG.stride = Pure.sizeClassStride sc := by
    dsimp only [Pure.GroupDesc.stride, Pure.groupStride, childG, Pure.mkNestedChildGroup]; simp [hsc]
  have hc_str_lo : 16 ≤ childG.stride := by rw [hc_str]; exact (Pure.sizeClassStride_bounds hsc).1
  have hc_cnt : childG.lastIdx + 1 = cnt := by dsimp only [childG, Pure.mkNestedChildGroup]; omega
  have hc_slots : childG.slots = List.replicate cnt (.free none) := by
    dsimp only [childG, Pure.mkNestedChildGroup]; rw [show cnt - 1 + 1 = cnt by omega]
  have hfit_c : 12 + cnt * childG.stride ≤ pg.stride - 4 := by rw [hc_str]; exact hfit
  have hc_str_hi : childG.stride ≤ 2048 := by
    have h2 : 2 * childG.stride ≤ cnt * childG.stride := Nat.mul_le_mul_right _ hcnt2
    omega
  let endAll := childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)
  have hsplit_body : ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) =
      (ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
        ptsToUninit (childG.groupAddr + 9#64) 3 ∗
        ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride)) (cnt * childG.stride) ∗
        ptsToUninit endAll ((pg.stride - 4) - (12 + cnt * childG.stride))) := by
    rw [← hc_ga]
    conv => lhs; rw [show pg.stride - 4 =
      8 + (1 + (3 + (cnt * childG.stride + ((pg.stride - 4) - (12 + cnt * childG.stride))))) by omega]
    rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    change ptsToUninit childG.groupAddr 8 ∗ (ptsToUninit (childG.groupAddr + 8#64) 1 ∗
      (ptsToUninit (childG.groupAddr + 8#64 + 1#64) 3 ∗
        (ptsToUninit (childG.groupAddr + 8#64 + 1#64 + 3#64) (cnt * childG.stride) ∗
          ptsToUninit (childG.groupAddr + 8#64 + 1#64 + 3#64 + BitVec.ofNat 64 (cnt * childG.stride)) _))) = _
    have ha9 : childG.groupAddr + 8#64 + 1#64 = childG.groupAddr + 9#64 := by rw [BitVec.add_assoc]; rfl
    have ha12 : childG.groupAddr + 9#64 + 3#64 = childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride) := by
      simp only [Nat.zero_mul, Nat.add_zero, BitVec.add_assoc]; rfl
    have haEnd : childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride) + BitVec.ofNat 64 (cnt * childG.stride) =
        endAll := by dsimp only [endAll]; rw [bv64_add_ofNat_nb]; congr 2; omega
    rw [ha9, ha12, haEnd]
  have hparent_reasm :
      (slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
        groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗
        sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
        groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos)) =
      sepList (groupSepAt vg) (st3.groups.set pPos pg') := by
    have hgrp := groupSepAt_replace_slot (vg := vg) pg_pop pIdx hpIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0)
    have hset := sepList_set (groupSepAt vg) st3.groups pPos hpPos pg'
    have heq_pg' : { pg_pop with slots := pg_pop.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) } = pg' := rfl
    rw [heq_pg'] at hgrp
    change (slotSep pg_pop (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
      groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg_pop ∗
      sepList (slotSep pg_pop) (Pure.eraseAt pg_pop.slots.zipIdx pIdx) ∗
      groupTailSepAt vg pg_pop ∗ sepList (groupSepAt vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1))) = _
    rw [← hset, ← hgrp]; ac_rfl
  -- Helper for `blk 111 -> blk 65`
  have hgo_111 :
      (sepList (groupSepAt vg) (st3.groups.set pPos pg') ∗
        ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
        ptsToUninit (childG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg childG ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 111
          [.int .w64 childG.groupAddr, .int .w64 m, .int .w64 (BitVec.ofNat 64 cnt),
            .int .w64 x21, .int .w64 x22, .int .w64 x23, .int .w64 x28] := by
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    have hcm1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt) - 1#32) =
        BitVec.ofNat 64 (cnt - 1) :=
      (by decide : ∀ c : Fin 32, 2 ≤ c.val →
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val) - 1#32) =
          BitVec.ofNat 64 (c.val - 1)) ⟨cnt, by omega⟩ hcnt2
    have hcm1_or : BitVec.zeroExtend 64 (0#32 ||| (BitVec.truncate 32 (BitVec.ofNat 64 cnt) - 1#32)) =
        BitVec.ofNat 64 (cnt - 1) := by rw [BitVec.zero_or, hcm1]
    rw [bv_trunc32_zext64_nt, hcm1, hcm1_or]
    exact hcont
  have hdone_cond :
      (!((BitVec.truncate 32 (BitVec.ofNat 64 cnt) + 1#32) - BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1)) == 0#32)) =
      false :=
    (by decide : ∀ c : Fin 32,
      (!((BitVec.truncate 32 (BitVec.ofNat 64 c.val) + 1#32) -
        BitVec.truncate 32 (BitVec.ofNat 64 (c.val + 1)) == 0#32)) = false) ⟨cnt, by omega⟩
  rw [hsplit_body, ← hc_ga, ← hc_str,
    show childG.groupAddr + 12#64 = childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride) by simp]
  refine Entails.trans ?_
    (step_child_slot_canaries_v4 (childG := childG) (cnt := cnt) hcnt31 hc_str_lo hc_str_hi cnt 0
      (ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
        ptsToUninit (childG.groupAddr + 9#64) 3 ∗
        ptsToUninit endAll ((pg.stride - 4) - (12 + cnt * childG.stride)) ∗
        slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
        groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗
        sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
        groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F)
      (by omega) ?_)
  · sep_frame
  · have hslots_eq : sepList (slotSep childG) ((List.replicate cnt (Pure.SlotStatus.free none)).zipIdx 0) =
        sepList (slotSep childG) childG.slots.zipIdx := by rw [hc_slots]
    rw [hslots_eq]
    by_cases hlt : 12 + cnt * childG.stride < pg.stride - 4
    · have hsp_tail : ptsToUninit endAll ((pg.stride - 4) - (12 + cnt * childG.stride)) =
          (ptsToUninit endAll 1 ∗ ptsToUninit (endAll + 1#64) ((pg.stride - 4) - (13 + cnt * childG.stride))) := by
        conv => lhs; rw [show (pg.stride - 4) - (12 + cnt * childG.stride) =
          1 + ((pg.stride - 4) - (13 + cnt * childG.stride)) by omega]
        exact ptsToUninit_add (by omega)
      rw [hsp_tail]
      wp_erased_enter
      wp_erased_pure
      refine Entails.trans
        (Q := ptsToUninit endAll 1 ∗
          (sepList (slotSep childG) childG.slots.zipIdx ∗
            ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
            ptsToUninit (childG.groupAddr + 9#64) 3 ∗
            ptsToUninit (endAll + 1#64) ((pg.stride - 4) - (13 + cnt * childG.stride)) ∗
            slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
            groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗
            sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
            groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F))
        (by sep_frame)
        (ShallowHelpers.wpOps_store_uninit_u8_erased rfl rfl ?_)
      wp_erased_pure
      wp_erased_term
      rw [bv_trunc32_zext64_nt, hdone_cond]; simp only [Bool.false_eq_true, ↓reduceIte]
      have htail_eq := newGroupBodyTailSep_nested_lt (vg := vg) childG rfl (by rw [hc_cnt]; exact hlt)
      dsimp only at htail_eq; rw [hc_cnt] at htail_eq
      refine Entails.trans ?_ hgo_111
      rw [htail_eq, ← hparent_reasm]; dsimp only [endAll, childG, Pure.mkNestedChildGroup]
      change _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ ptsToU8 _ .full (BitVec.truncate 8 0#64) ∗ _) ∗ _
      sep_frame
    · have heq_fit : 12 + cnt * childG.stride = pg.stride - 4 := by omega
      have hzero_tail : ptsToUninit endAll ((pg.stride - 4) - (12 + cnt * childG.stride)) = emp := by
        rw [heq_fit, Nat.sub_self, ptsToUninit_zero]
      have hend_slot : pg.slotEndAddr pIdx = endAll := by
        dsimp only [endAll]; rw [hc_ga, heq_fit]
        unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr
        rw [bv64_add_ofNat_nb]; congr 2; rw [Nat.succ_mul]; omega
      obtain ⟨Rest, hRest⟩ := slotEndCanary_extract (vg := vg) hinv3 hpPos hpIdx
      have hRestF : (sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗ groupTailSepAt vg pg ∗
          sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F) =
          (ptsToU8 endAll .full 0#8 ∗ Rest ∗ F) := by
        rw [← hend_slot]
        exact Eq.trans (by dsimp only [pg]; ac_rfl) (Eq.trans (congrArg (· ∗ F) hRest) (by dsimp only [pg]; ac_rfl))
      rw [hzero_tail, hRestF]
      wp_erased_enter
      wp_erased_pure
      refine Entails.trans
        (Q := ptsToU8 endAll .full 0#8 ∗
          (sepList (slotSep childG) childG.slots.zipIdx ∗
            ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
            ptsToUninit (childG.groupAddr + 9#64) 3 ∗ emp ∗
            slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
            groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗ Rest ∗ F))
        (by sep_frame)
        (ShallowHelpers.wpOps_store_u8_erased rfl rfl ?_)
      wp_erased_pure
      wp_erased_term
      rw [bv_trunc32_zext64_nt, hdone_cond]; simp only [Bool.false_eq_true, ↓reduceIte]
      have htail_eq := newGroupBodyTailSep_nested_ge (vg := vg) childG rfl (by rw [hc_cnt]; exact hlt)
      refine Entails.trans ?_ hgo_111
      rw [htail_eq, ← hparent_reasm, hRest, hend_slot]
      change _ ⊢ (_ ∗ _ ∗ _ ∗ (ptsToU8 endAll .full (BitVec.truncate 8 0#64) ∗ Rest)) ∗ _
      sep_frame

end VerifiedLibraries.Mallocng

end
