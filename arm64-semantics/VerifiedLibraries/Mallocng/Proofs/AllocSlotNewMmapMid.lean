/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCnt
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Count Overrides & Page-Aligned Length (`AllocSlotNewMmapMid`)

Verifies `alloc_slot+0x3f0 .. 0x43c` + `0x558 .. 0x62c` (`blk 60..62, 70..85 -> blk 63`) in
ProofLib V4:
- `step_5e4_v4`: request-based single-slot / 16 KiB override (`blk 82..85 -> blk 63`).
- `step_override_v4`: neighbor-class usage check (`blk 60, 70 -> blk 61`) and small-usage
  `sc % 4` overrides (`blk 61..62, 71..81 -> blk 63`), establishing `RootMmapPre`,
  `RootMmapChoice`, and `RootCntInUseGuard`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

/-! ## 1. Override Choice Predicates & Arithmetic Helpers -/

private theorem prod_add16_le_1m {sc cnt : Nat} (hsc : sc < 48)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) :
    cnt * Pure.sizeClassStride sc + 16 ≤ 1048576 := by
  have h16 : Pure.sizeClassStride sc % 16 = 0 :=
    (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val % 16 = 0) ⟨sc, hsc⟩
  have hm : (cnt * Pure.sizeClassStride sc) % 16 = 0 := by
    rw [Nat.mul_mod, h16, Nat.mul_zero]
  omega

private theorem smull_stride_cnt {sc cnt : Nat} (hsc : sc < 48) (hcnt : cnt ≤ 32) :
    (BitVec.truncate 32 (BitVec.ofNat 64 (Pure.sizeClassStride sc))).signExtend 64 *
      (BitVec.truncate 32 (BitVec.ofNat 64 cnt)).signExtend 64 =
    BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) :=
  (by decide : ∀ (s : Fin 48) (c : Fin 33),
    (BitVec.truncate 32 (BitVec.ofNat 64 (Pure.sizeClassStride s.val))).signExtend 64 *
      (BitVec.truncate 32 (BitVec.ofNat 64 c.val)).signExtend 64 =
    BitVec.ofNat 64 (c.val * Pure.sizeClassStride s.val)) ⟨sc, hsc⟩ ⟨cnt, by omega⟩

/-- Outcome of `alloc_slot+0x5e4 .. 0x62c` (`step_5e4_v4`). -/
@[expose] def Post5e4Choice (sc req cnt cnt' pgLen : Nat) : Prop :=
  (Arm64.Process.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
    cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20)) ∨
  (Pure.sizeClassStride sc + 16 ≤ Arm64.Process.pageAlignUp (req + 20) ∧
    ((cnt' = cnt ∧ pgLen = Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)) ∨
      (16384 ≤ Arm64.Process.pageAlignUp (req + 20) ∧
        cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20))))

/-- Reachable slot-count override values from `alloc_slot+0x400 .. 0x5e0` (`Pure.GuardedCntOverride`). -/
abbrev RootCntOverride (sc cnt c : Nat) : Prop :=
  Pure.GuardedCntOverride sc cnt c

/-- Hardware entry guard of `alloc_slot+0x570`: either `cnt' = cnt`, or `0x570` was entered under
    `effUsage < 4 * cnt`, or single-slot `req`-sized `mmap` (`0x5e4..0x62c`) was chosen. -/
@[expose] def RootCntInUseGuard (sc req cnt cnt' pgLen : Nat) (effUsage : BitVec 64) : Prop :=
  cnt' = cnt ∨
  (effUsage.toNat < 4 * cnt ∧
    Pure.isGuardedCntOverride sc cnt cnt' = true ∧
    pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride sc + 16)) ∨
  (cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
    (pgLen < Pure.sizeClassStride sc + 16 ∨
      (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen)))

private theorem RootCntInUseGuard.of_post5e4_eq {sc req cnt cnt' pgLen : Nat} {effUsage : BitVec 64}
    (hp : Post5e4Choice sc req cnt cnt' pgLen) :
    RootCntInUseGuard sc req cnt cnt' pgLen effUsage := by
  rcases hp with ⟨hlt, rfl, hpg⟩ | ⟨hge, ⟨rfl, _⟩ | ⟨h16k, rfl, hpg⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inl (hpg ▸ hlt)⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inr ⟨hpg ▸ hge, hpg ▸ h16k⟩⟩)

private theorem RootCntInUseGuard.of_post5e4_lt {sc req cnt c cnt' pgLen : Nat} {effUsage : BitVec 64}
    (hlt_u : effUsage.toNat < 4 * cnt)
    (hov : RootCntOverride sc cnt c)
    (hp : Post5e4Choice sc req c cnt' pgLen) :
    RootCntInUseGuard sc req cnt cnt' pgLen effUsage := by
  rcases hp with ⟨hlt, rfl, hpg⟩ | ⟨hge, ⟨rfl, hpg⟩ | ⟨h16k, rfl, hpg⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inl (hpg ▸ hlt)⟩)
  · exact Or.inr (Or.inl ⟨hlt_u, hov.to_isGuarded, hpg⟩)
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inr ⟨hpg ▸ hge, hpg ▸ h16k⟩⟩)

/-- Full `(cnt', pgLen)` selection relation established at `alloc_slot+0x43c` (`blk 63`). -/
@[expose] def RootMmapChoice (sc req cnt cnt' pgLen : Nat) (x5 : BitVec 64) : Prop :=
  (¬ (cnt ≤ 7 ∧ x5 = 0#64) ∧
    cnt' = cnt ∧ pgLen = Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)) ∨
  (Arm64.Process.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
    cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20)) ∨
  (Pure.sizeClassStride sc + 16 ≤ Arm64.Process.pageAlignUp (req + 20) ∧
    ((∃ c, RootCntOverride sc cnt c ∧
        cnt' = c ∧ pgLen = Arm64.Process.pageAlignUp (c * Pure.sizeClassStride sc + 16)) ∨
      (16384 ≤ Arm64.Process.pageAlignUp (req + 20) ∧
        cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20))))

private theorem RootMmapChoice.of_post5e4 {sc req cnt c cnt' pgLen : Nat} {x5 : BitVec 64}
    (hov : RootCntOverride sc cnt c) (hp : Post5e4Choice sc req c cnt' pgLen) :
    RootMmapChoice sc req cnt cnt' pgLen x5 := by
  rcases hp with hlt | ⟨hge, h1 | h2⟩
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr ⟨hge, Or.inl ⟨c, hov, h1.1, h1.2⟩⟩)
  · exact Or.inr (Or.inr ⟨hge, Or.inr h2⟩)

private theorem bv64_not_ule_imp_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (!BitVec.ule (BitVec.ofNat 64 b) (BitVec.ofNat 64 a)) = true) : a < b := by
  have hf : BitVec.ule (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) = false := by
    cases h' : BitVec.ule (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) <;> simp_all
  have hnot : ¬ (BitVec.ofNat 64 b).toNat ≤ (BitVec.ofNat 64 a).toNat := by
    simpa [BitVec.ule] using hf
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnot
  omega

private theorem bv64_not_ule_false_imp_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (!BitVec.ule (BitVec.ofNat 64 b) (BitVec.ofNat 64 a)) = false) : b ≤ a := by
  have ht : BitVec.ule (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) = true := by
    cases h' : BitVec.ule (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) <;> simp_all
  have hle : (BitVec.ofNat 64 b).toNat ≤ (BitVec.ofNat 64 a).toNat := by
    simpa [BitVec.ule] using ht
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hle
  omega

private theorem bv64_ule_imp_gt {a b : BitVec 64}
    (h : (!(BitVec.ule b a && !(a - b == 0#64))) = false) : b.toNat < a.toNat := by
  have ht : (BitVec.ule b a && !(a - b == 0#64)) = true := by
    cases h' : (BitVec.ule b a && !(a - b == 0#64)) <;> simp_all
  rw [Bool.and_eq_true] at ht
  have hle : b.toNat ≤ a.toNat := by simpa [BitVec.ule] using ht.1
  have hne : a - b ≠ 0#64 := by
    intro heq; rw [heq] at ht; simp at ht
  have hne' : a.toNat ≠ b.toNat := by
    intro heq; apply hne; apply BitVec.eq_of_toNat_eq; rw [BitVec.eq_of_toNat_eq heq, BitVec.sub_self]
  omega

private theorem bv32_trunc_zext (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv64_ugt_true_imp_gt {a b : BitVec 64}
    (h : (BitVec.ule b a && !(a - b == 0#64)) = true) : b.toNat < a.toNat := by
  rw [Bool.and_eq_true] at h
  have hle : b.toNat ≤ a.toNat := by simpa [BitVec.ule] using h.1
  have hne : a - b ≠ 0#64 := by
    intro heq; rw [heq] at h; simp at h
  have hne' : a.toNat ≠ b.toNat := by
    intro heq; apply hne; apply BitVec.eq_of_toNat_eq; rw [BitVec.eq_of_toNat_eq heq, BitVec.sub_self]
  omega

/-! ## 2. Request-Based Override (`blk 82..85 -> blk 63`) -/

set_option maxRecDepth 2000 in
/-- Steps `alloc_slot+0x5e4 .. 0x62c` (`blk 82..85 -> blk 63`) establishing `RootMmapPre` and
    `Post5e4Choice`. -/
theorem step_5e4_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : SepProp} {sc req cnt : Nat} {x2 x19 x21 x22 x23 : BitVec 64}
    (hsc7 : 7 ≤ sc) (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (hcont : ∀ (cnt' pgLen : Nat),
      RootMmapPre sc req cnt' pgLen →
      Post5e4Choice sc req cnt cnt' pgLen →
      P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 63
        [.int .w64 x19, .int .w64 (BitVec.ofNat 64 cnt'), .int .w64 x21, .int .w64 x22,
          .int .w64 x23, .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
          .int .w64 (BitVec.ofNat 64 pgLen)]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 82
      [.int .w64 x2, .int .w64 (0x1000#64 - 1#64), .int .w64 4096#64, .int .w64 x19,
        .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22, .int .w64 x23,
        .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 (BitVec.ofNat 64 req),
        .int .w64 (BitVec.ofNat 64 (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)))] := by
  have hm_thresh : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hpg_req := pageAlignUp_bv64 (m := req) (k := 20) (by omega) (by omega)
  have hstr_max : Pure.sizeClassStride sc ≤ 131056 :=
    (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 131056) ⟨sc, hsc⟩
  have hpg_req_le : Arm64.Process.pageAlignUp (req + 20) ≤ 135168 := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hpg_req_ge : 4096 ≤ Arm64.Process.pageAlignUp (req + 20) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hadd_str : BitVec.ofNat 64 (Pure.sizeClassStride sc) + 0x10#64 =
      BitVec.ofNat 64 (Pure.sizeClassStride sc + 16) :=
    (by decide : ∀ s : Fin 48, BitVec.ofNat 64 (Pure.sizeClassStride s.val) + 0x10#64 =
      BitVec.ofNat 64 (Pure.sizeClassStride s.val + 16)) ⟨sc, hsc⟩
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  have hpg_rw : ((0xffffffffffffffec#64 - BitVec.ofNat 64 req) &&& (0x1000#64 - 1#64)) +
      (BitVec.ofNat 64 req + 0x14#64) =
      BitVec.ofNat 64 (Arm64.Process.pageAlignUp (req + 20)) := by
    simpa [show (0xffffffffffffffec#64 : BitVec 64) = 0#64 - BitVec.ofNat 64 20 from rfl,
      show (0x14#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl] using hpg_req
  rw [hpg_rw, hadd_str]
  cases hlo_str : !BitVec.ule (BitVec.ofNat 64 (Pure.sizeClassStride sc + 16))
      (BitVec.ofNat 64 (Arm64.Process.pageAlignUp (req + 20)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hge_str : Pure.sizeClassStride sc + 16 ≤ Arm64.Process.pageAlignUp (req + 20) :=
      bv64_not_ule_false_imp_le (by omega) (by omega) hlo_str
    -- `blk 83`: check `pgReq < 4096 <<< 2` (`16384`)
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    have h16k : (4096#64 : BitVec 64) <<< 2 = BitVec.ofNat 64 16384 := rfl
    rw [h16k]
    cases hlo_16k : !BitVec.ule (BitVec.ofNat 64 16384) (BitVec.ofNat 64 (Arm64.Process.pageAlignUp (req + 20)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge_16k : 16384 ≤ Arm64.Process.pageAlignUp (req + 20) :=
        bv64_not_ule_false_imp_le (by omega) (by decide) hlo_16k
      have hreq_gt : 12288 < req + 20 := by
        unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at hge_16k; omega
      have hsc28 : 28 ≤ sc :=
        (by decide : ∀ s : Fin 48, 12273 ≤ Pure.sizeClassStride s.val → 28 ≤ s.val) ⟨sc, hsc⟩ (by dsimp only; omega)
      -- `blk 84`: select `(cnt, pgLen)` or `(1, pgReq)` based on `BitVec.ule`
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      have hc20 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt)) = BitVec.ofNat 64 cnt :=
        (by decide : ∀ c : Fin 33, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) =
          BitVec.ofNat 64 c.val) ⟨cnt, by omega⟩
      cases hcs : BitVec.ule _ x2
      · simp only [Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 1 from rfl]
        exact hcont 1 (Arm64.Process.pageAlignUp (req + 20))
          ⟨hsc7, hsc, by omega, by omega, Or.inr ⟨rfl, hsc28, rfl⟩⟩
          (Or.inr ⟨hge_str, Or.inr ⟨hge_16k, rfl, rfl⟩⟩)
      · simp only [↓reduceIte, hc20]
        exact hcont cnt (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16))
          ⟨hsc7, hsc, hcnt1, hcnt32, Or.inl ⟨hprod, rfl, hc1_27⟩⟩
          (Or.inr ⟨hge_str, Or.inl ⟨rfl, rfl⟩⟩)
    · simp only [↓reduceIte]
      exact hcont cnt (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16))
        ⟨hsc7, hsc, hcnt1, hcnt32, Or.inl ⟨hprod, rfl, hc1_27⟩⟩
        (Or.inr ⟨hge_str, Or.inl ⟨rfl, rfl⟩⟩)
  · simp only [↓reduceIte]
    have hlt_str : Arm64.Process.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 :=
      bv64_not_ule_imp_lt (by omega) (by omega) hlo_str
    have hsc28 : 28 ≤ sc :=
      (by decide : ∀ s : Fin 48, 4080 < Pure.sizeClassStride s.val → 28 ≤ s.val) ⟨sc, hsc⟩ (by dsimp only; omega)
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [BitVec.zero_or, show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 1 from rfl]
    exact hcont 1 (Arm64.Process.pageAlignUp (req + 20))
      ⟨hsc7, hsc, by omega, by omega, Or.inr ⟨rfl, hsc28, rfl⟩⟩
      (Or.inl ⟨hlt_str, rfl, rfl⟩)

/-! ## 3. Count Overrides & Neighbor-Class Usage (`blk 60..62, 70..81 -> blk 63`) -/

private theorem step_40c_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : SepProp} {sc req cnt : Nat} {effUsage x2 x5 x19 x21 x22 x23 : BitVec 64}
    (hsc7 : 7 ≤ sc) (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (hcont : ∀ (cnt' pgLen : Nat),
      RootMmapPre sc req cnt' pgLen →
      RootMmapChoice sc req cnt cnt' pgLen x5 →
      RootCntInUseGuard sc req cnt cnt' pgLen effUsage →
      P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 63
        [.int .w64 x19, .int .w64 (BitVec.ofNat 64 cnt'), .int .w64 x21, .int .w64 x22,
          .int .w64 x23, .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
          .int .w64 (BitVec.ofNat 64 pgLen)]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 62
      [.int .w64 x2, .int .w64 4096#64, .int .w64 x5, .int .w64 x19,
        .int .w64 (BitVec.ofNat 64 cnt), .int .w64 x21, .int .w64 x22, .int .w64 x23,
        .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 (BitVec.ofNat 64 req),
        .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))] := by
  have hpg := pageAlignUp_bv64 (m := cnt * Pure.sizeClassStride sc) (k := 16)
    (by omega) (prod_add16_le_1m hsc hprod)
  have hsmull := smull_stride_cnt hsc hcnt32
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  rw [hsmull]
  have hpg_rw : ((0xfffffffffffffff0#64 - BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)) &&& (4096#64 - 1#64)) +
      (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) + 0x10#64) =
      BitVec.ofNat 64 (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)) := by
    simpa [show (0xfffffffffffffff0#64 : BitVec 64) = 0#64 - BitVec.ofNat 64 16 from rfl,
      show (4096#64 : BitVec 64) - 1#64 = 0x1000#64 - 1#64 from rfl,
      show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl] using hpg
  rw [hpg_rw]
  have hgt7 :
      (!(BitVec.truncate 32 (BitVec.ofNat 64 cnt) - 7#32 == 0#32) &&
        !((BitVec.truncate 32 (BitVec.ofNat 64 cnt) - 7#32).slt 0#32 !=
          evalOvfPred OvfPred.subS W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 cnt)) 7#32)) =
      decide (7 < cnt) :=
    (by decide : ∀ c : Fin 33,
      (!(BitVec.truncate 32 (BitVec.ofNat 64 c.val) - 7#32 == 0#32) &&
        !((BitVec.truncate 32 (BitVec.ofNat 64 c.val) - 7#32).slt 0#32 !=
          evalOvfPred OvfPred.subS W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) 7#32)) =
      decide (7 < c.val)) ⟨cnt, by omega⟩
  rw [hgt7, bv32_trunc_zext, bv32_trunc_zext]
  by_cases h5e4 : (!((if decide (7 < cnt) = true then 0#32 else 1#32) &&& (BitVec.truncate 32 x5 ^^^ 1#32) == 0#32)) = true
  · simp only [h5e4, ↓reduceIte]
    exact step_5e4_v4 hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27 fun cnt' pgLen hpre hp =>
      hcont cnt' pgLen hpre (RootMmapChoice.of_post5e4 (Or.inl rfl) hp) (RootCntInUseGuard.of_post5e4_eq hp)
  · simp only [h5e4]
    have hnot : ¬ (cnt ≤ 7 ∧ x5 = 0#64) := by
      rintro ⟨hc7, hx5_0⟩
      apply h5e4
      have hgt7_f : decide (7 < cnt) = false := decide_eq_false (by omega)
      simp [hgt7_f, hx5_0]
    exact hcont cnt (Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16))
      ⟨hsc7, hsc, hcnt1, hcnt32, Or.inl ⟨hprod, rfl, hc1_27⟩⟩
      (Or.inl ⟨hnot, rfl, rfl⟩) (Or.inl rfl)

private theorem step_override_400_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : SepProp} {sc req cnt : Nat} {x2 x5 x7 x19 x22 x23 : BitVec 64}
    (hsc7 : 7 ≤ sc) (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (hcont : ∀ (cnt' pgLen : Nat),
      RootMmapPre sc req cnt' pgLen →
      RootMmapChoice sc req cnt cnt' pgLen x5 →
      RootCntInUseGuard sc req cnt cnt' pgLen x2 →
      P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 63
        [.int .w64 x19, .int .w64 (BitVec.ofNat 64 cnt'), .int .w64 (BitVec.ofNat 64 sc), .int .w64 x22,
          .int .w64 x23, .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
          .int .w64 (BitVec.ofNat 64 pgLen)]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 61
      [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)), .int .w64 x2, .int .w64 4096#64,
        .int .w64 x5, .int .w64 (BitVec.ofNat 64 (4 * cnt)), .int .w64 x7, .int .w64 x19,
        .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc), .int .w64 x22,
        .int .w64 x23, .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
        .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))] := by
  have hgo_62 :
      P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 62
        [.int .w64 x2, .int .w64 4096#64, .int .w64 x5, .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc), .int .w64 x22,
          .int .w64 x23, .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
          .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))] :=
    step_40c_v4 (effUsage := x2) hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27 hcont
  have hgo_81 : ∀ (c' : Nat),
      x2.toNat < 4 * cnt → RootCntOverride sc cnt c' →
      (c' = 2 ∨ c' = 3 ∨ c' = 5) → c' * Pure.sizeClassStride sc ≤ 0xfffff →
      P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 81
        [.int .w64 (BitVec.ofNat 64 c'), .int .w64 x2, .int .w64 4096#64, .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 c'), .int .w64 (BitVec.ofNat 64 sc), .int .w64 x22,
          .int .w64 x23, .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
          .int .w64 (BitVec.ofNat 64 req)] := by
    intro c' hlt_u hov hc' hprod'
    have hmul_c : BitVec.ofNat 64 (Pure.sizeClassStride sc) * BitVec.ofNat 64 c' =
        BitVec.ofNat 64 (c' * Pure.sizeClassStride sc) :=
      (by decide : ∀ (s : Fin 48) (k : Fin 6),
        BitVec.ofNat 64 (Pure.sizeClassStride s.val) * BitVec.ofNat 64 k.val =
          BitVec.ofNat 64 (k.val * Pure.sizeClassStride s.val)) ⟨sc, hsc⟩ ⟨c', by omega⟩
    have hpg' := pageAlignUp_bv64 (m := c' * Pure.sizeClassStride sc) (k := 16)
      (by omega) (prod_add16_le_1m hsc hprod')
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    rw [hmul_c]
    have hpg_rw : ((0xfffffffffffffff0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc)) &&& (4096#64 - 1#64)) +
        (BitVec.ofNat 64 (c' * Pure.sizeClassStride sc) + 0x10#64) =
        BitVec.ofNat 64 (Arm64.Process.pageAlignUp (c' * Pure.sizeClassStride sc + 16)) := by
      simpa [show (0xfffffffffffffff0#64 : BitVec 64) = 0#64 - BitVec.ofNat 64 16 from rfl,
        show (4096#64 : BitVec 64) - 1#64 = 0x1000#64 - 1#64 from rfl,
        show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl] using hpg'
    rw [hpg_rw]
    exact step_5e4_v4 hsc7 hsc hreq_lt hreq_sc (by omega) (by omega) hprod' (by omega)
      fun cnt' pgLen hpre hp =>
        hcont cnt' pgLen hpre (RootMmapChoice.of_post5e4 hov hp) (RootCntInUseGuard.of_post5e4_lt hlt_u hov hp)
  -- `blk 61`: ccmp `x7 != 0` then `x2 < 4 * cnt`
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  cases h570 : !(if (!(BitVec.truncate 32 x7 - 0#32 == 0#32)) = true then
      BitVec.ule (BitVec.ofNat 64 (4 * cnt)) x2 else true)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hgo_62
  · simp only [↓reduceIte]
    have hlt_u : x2.toNat < 4 * cnt := by
      have hule_f : BitVec.ule (BitVec.ofNat 64 (4 * cnt)) x2 = false := by
        split at h570
        · simp at h570; exact h570
        · simp at h570
      have hnot : ¬ (BitVec.ofNat 64 (4 * cnt)).toNat ≤ x2.toNat := by simpa [BitVec.ule] using hule_f
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * cnt < 2 ^ 64)] at hnot
      omega
    -- `blk 71`: branch on `sc % 4 == 1`
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    have hm1_iff : ((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 3#32) - 1#32 == 0#32) = decide (sc % 4 = 1) :=
      (by decide : ∀ s : Fin 48,
        ((BitVec.truncate 32 (BitVec.ofNat 64 s.val) &&& 3#32) - 1#32 == 0#32) = decide (s.val % 4 = 1)) ⟨sc, hsc⟩
    rw [bv32_trunc_zext, hm1_iff]
    by_cases hmod1 : sc % 4 = 1
    · simp only [hmod1, decide_true, ↓reduceIte]
      -- `blk 77`: compare `cnt * stride > 4096 <<< 3` (`32768`)
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      cases hls1 : !(BitVec.ule (4096#64 <<< 3) (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)) &&
          !(BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) - (4096#64 <<< 3) == 0#64))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hgt : 32768 < cnt * Pure.sizeClassStride sc := by
          have := bv64_ule_imp_gt hls1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt * Pure.sizeClassStride sc < 2 ^ 64)] at this
          exact this
        -- `blk 78`: set `c' = 2`, jump to `blk 81`
        wp_erased_enter
        wp_erased_pure
        wp_erased_term
        exact hgo_81 2 hlt_u (Or.inr (Or.inl ⟨hmod1, hgt, rfl⟩)) (Or.inl rfl)
          (cnt_override_570_prod hsc (Or.inr (Or.inl ⟨hmod1, rfl⟩)))
      · simp only [↓reduceIte]
        exact hgo_62
    · simp only [hmod1, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- `blk 72`: branch on `sc % 4 == 2`
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      have hm2_iff : ((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 3#32) - 2#32 == 0#32) = decide (sc % 4 = 2) :=
        (by decide : ∀ s : Fin 48,
          ((BitVec.truncate 32 (BitVec.ofNat 64 s.val) &&& 3#32) - 2#32 == 0#32) = decide (s.val % 4 = 2)) ⟨sc, hsc⟩
      rw [bv32_trunc_zext, hm2_iff]
      by_cases hmod2 : sc % 4 = 2
      · simp only [hmod2, decide_true, ↓reduceIte]
        -- `blk 79`: compare `cnt * stride > 4096 <<< 2` (`16384`)
        wp_erased_enter
        wp_erased_pure
        wp_erased_term
        cases hls2 : !(BitVec.ule (4096#64 <<< 2)
            (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)) &&
            !(BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) - (4096#64 <<< 2) == 0#64))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hgt : 16384 < cnt * Pure.sizeClassStride sc := by
            have := bv64_ule_imp_gt hls2
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt * Pure.sizeClassStride sc < 2 ^ 64)] at this
            exact this
          -- `blk 80`: set `c' = 3`, jump to `blk 81`
          wp_erased_enter
          wp_erased_pure
          wp_erased_term
          exact hgo_81 3 hlt_u (Or.inr (Or.inr (Or.inl ⟨hmod2, hgt, rfl⟩))) (Or.inr (Or.inl rfl))
            (cnt_override_570_prod hsc (Or.inr (Or.inr ⟨hmod2, rfl⟩)))
        · simp only [↓reduceIte]
          exact hgo_62
      · simp only [hmod2, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- `blk 73`: branch on `sc % 4 != 0`
        wp_erased_enter
        wp_erased_pure
        wp_erased_term
        have hnz_iff : ((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 3#32) != 0#32) = decide (sc % 4 ≠ 0) :=
          (by decide : ∀ s : Fin 48,
            ((BitVec.truncate 32 (BitVec.ofNat 64 s.val) &&& 3#32) != 0#32) = decide (s.val % 4 ≠ 0)) ⟨sc, hsc⟩
        rw [bv32_trunc_zext, hnz_iff]
        by_cases hmod0 : sc % 4 = 0
        · simp only [hmod0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- `blk 74`: compare `cnt * stride > 4096 <<< 3` (`32768`) -> `blk 80` (`c' = 3`) | `blk 75`
          wp_erased_enter
          wp_erased_pure
          wp_erased_term
          cases hhi3 : BitVec.ule (4096#64 <<< 3) (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)) &&
              !(BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) - (4096#64 <<< 3) == 0#64)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            -- `blk 75`: compare `cnt * stride > 4096 <<< 1` (`8192`) -> `blk 76` (`c' = 5`) | `blk 62`
            wp_erased_enter
            wp_erased_pure
            wp_erased_term
            cases hls0 : !(BitVec.ule (4096#64 <<< 1) (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)) &&
                !(BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) - (4096#64 <<< 1) == 0#64))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hgt : 8192 < cnt * Pure.sizeClassStride sc := by
                have := bv64_ule_imp_gt hls0
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt * Pure.sizeClassStride sc < 2 ^ 64)] at this
                exact this
              -- `blk 76`: set `c' = 5`, jump to `blk 81`
              wp_erased_enter
              wp_erased_pure
              wp_erased_term
              exact hgo_81 5 hlt_u (Or.inr (Or.inr (Or.inr ⟨hmod0, Or.inr ⟨hgt, rfl⟩⟩))) (Or.inr (Or.inr rfl))
                (cnt_override_570_prod hsc (Or.inl ⟨hmod0, Or.inr rfl⟩))
            · simp only [↓reduceIte]
              exact hgo_62
          · simp only [↓reduceIte]
            have hgt : 32768 < cnt * Pure.sizeClassStride sc := by
              have := bv64_ugt_true_imp_gt hhi3
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt * Pure.sizeClassStride sc < 2 ^ 64)] at this
              exact this
            wp_erased_enter
            wp_erased_pure
            wp_erased_term
            exact hgo_81 3 hlt_u (Or.inr (Or.inr (Or.inr ⟨hmod0, Or.inl ⟨hgt, rfl⟩⟩))) (Or.inr (Or.inl rfl))
              (cnt_override_570_prod hsc (Or.inl ⟨hmod0, Or.inl rfl⟩))
        · simp only [hmod0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          exact hgo_62

/-- Steps `alloc_slot+0x3f0 .. 0x43c` + `0x558 .. 0x62c` (`blk 60..62, 70..85 -> blk 63`) in V4,
    establishing `RootMmapPre`, `RootMmapChoice`, and `RootCntInUseGuard`. -/
theorem step_override_v4 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {sc req cnt physB slotsB : Nat} {st3 : Pure.MallocngState}
    {F : SepProp} {x5 x7 x19 x23 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hsc7 : 7 ≤ sc) (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (hcont : ∀ (cnt' pgLen : Nat),
      RootMmapPre sc req cnt' pgLen →
      RootMmapChoice sc req cnt cnt' pgLen x5 →
      RootCntInUseGuard sc req cnt cnt' pgLen (Pure.rootCntOverrideUsageBv st3 sc) →
      (allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 63
          [.int .w64 x19, .int .w64 (BitVec.ofNat 64 cnt'), .int .w64 (BitVec.ofNat 64 sc),
            .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)), .int .w64 x23,
            .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 (BitVec.ofNat 64 pgLen)]) :
    (allocMetaStateSepAt vg pl st3 physB slotsB ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 60
        [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)),
          .int .w64 (st3.usageByClass.getD sc 0#64), .int .w64 4096#64, .int .w64 x5,
          .int .w64 (BitVec.ofNat 64 (4 * cnt)), .int .w64 x7, .int .w64 x19,
          .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)), .int .w64 x23,
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)), .int .w64 (BitVec.ofNat 64 req),
          .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc))] := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hsymCtx : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  have hev_iff :
      (!((if (!(BitVec.truncate 32 (BitVec.ofNat 64 sc) - 31#32 == 0#32) &&
            !((BitVec.truncate 32 (BitVec.ofNat 64 sc) - 31#32).slt 0#32 !=
              evalOvfPred OvfPred.subS W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) 31#32)) = true
          then 0#32 else 1#32) &&& ~~~BitVec.truncate 32 (BitVec.ofNat 64 sc) == 0#32)) =
      decide (sc < 32 ∧ sc % 2 = 0) :=
    (by decide : ∀ s : Fin 48,
      (!((if (!(BitVec.truncate 32 (BitVec.ofNat 64 s.val) - 31#32 == 0#32) &&
            !((BitVec.truncate 32 (BitVec.ofNat 64 s.val) - 31#32).slt 0#32 !=
              evalOvfPred OvfPred.subS W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 s.val)) 31#32)) = true
          then 0#32 else 1#32) &&& ~~~BitVec.truncate 32 (BitVec.ofNat 64 s.val) == 0#32)) =
      decide (s.val < 32 ∧ s.val % 2 = 0)) ⟨sc, hsc⟩
  rw [bv32_trunc_zext, hev_iff]
  by_cases hev : sc < 32 ∧ sc % 2 = 0
  · simp only [decide_eq_true hev, ↓reduceIte]
    have hsc1_lt : sc + 1 < 48 := by omega
    have hsxtw1 : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) + 1#32))) <<< 3 =
        BitVec.ofNat 64 (8 * (sc + 1)) :=
      (by decide : ∀ s : Fin 48, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) + 1#32))) <<< 3 =
        BitVec.ofNat 64 (8 * (s.val + 1))) ⟨sc, hsc⟩
    have ha_u1 : ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * (sc + 1)) =
        (ctxAddr + BitVec.ofNat 64 (8 * (sc + 1))) + 0x1d0#64 := by
      rw [(by decide : ∀ s : Fin 48, BitVec.ofNat 64 (0x1d0 + 8 * s.val) =
        BitVec.ofNat 64 (8 * s.val) + 0x1d0#64) ⟨sc + 1, hsc1_lt⟩, BitVec.add_assoc]
    rw [allocMetaStateSep_eq_usage_split pl st3 hsc1_lt physB slotsB, hmca, ha_u1]
    -- `blk 70`: load `usage_by_class[sc + 1]` and add to `x2`
    wp_erased_enter
    wp_erased_pure
    rw [hsymCtx, bv64_pageOf_add_lo12', hsxtw1]
    wp_erased_load
    wp_erased_pure
    wp_erased_term
    have hsum : st3.usageByClass.getD sc 0#64 + st3.usageByClass.getD (sc + 1) 0#64 =
        Pure.rootCntOverrideUsageBv st3 sc := by
      dsimp only [Pure.rootCntOverrideUsageBv]; simp [hev]
    rw [hsum]
    refine Entails.trans (Q := allocMetaStateSepAt vg pl st3 physB slotsB ∗ F)
      (by rw [allocMetaStateSep_eq_usage_split pl st3 hsc1_lt physB slotsB, hmca, ha_u1]; sep_frame) ?_
    exact step_override_400_v4 hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27 hcont
  · simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte]
    have hsame : st3.usageByClass.getD sc 0#64 = Pure.rootCntOverrideUsageBv st3 sc := by
      dsimp only [Pure.rootCntOverrideUsageBv]; simp [hev]
    rw [hsame]
    exact step_override_400_v4 hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27 hcont

end VerifiedLibraries.Mallocng

end
