/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCnt
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotActivateBase
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotRingBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Shared Group Initialization & Root Consolidation Invariants (`AllocSlotNewMmapBase`)

Provides:
1. Standalone preservation theorems for the consolidation invariants (`hsc0_act`, `hlast0_sc`,
   `hsc48_stride`) across `insertRootMmapGroupState`.
2. `newGroupBodyTailSepAt` and bitfield packing helpers (`packMetaFlags_merge_u16`, `init_4a4_bv`,
   `bfxil_active_byte`).
3. `allocSlot_group_init_v4`: shared ProofLib V4 verification of `alloc_slot+0x4a4 .. 0x524` +
   `0x8cc .. 0x924` (`blk 65 -> 113 -> 115 -> 118 -> 31`), shared by both root `mmap`
   (`AllocSlotNewMmap`) and nested child group creation (`AllocSlotNewNested`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.MuslRust

/-! ## 1. Consolidation Invariant Preservation Lemmas -/

/-- `insertRootMmapGroupState` preserves `g.sc = 0 → g.activeIdx = g.lastIdx` (`0 < sc`). -/
theorem insertRootMmapGroupState_sc0_act {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)} (hsc_pos : 0 < sc)
    (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    let newG := Pure.mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    ∀ g ∈ (Pure.insertRootMmapGroupState st sc newG).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  dsimp only [Pure.insertRootMmapGroupState]; intro g hmem h0
  rcases List.mem_append.mp hmem with hin | hnew
  · exact h g hin h0
  · simp only [List.mem_singleton] at hnew; subst hnew; dsimp only [Pure.mkRootMmapGroup] at h0; omega

/-- `insertRootMmapGroupState` preserves `28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)` on single-slot
    `mmap` groups (`sc = 27` with `inUse = 0` produces `cnt = 1, mapPages = 1`). -/
theorem insertRootMmapGroupState_last0_sc27 {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hl0_new : lastIdx = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1))
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    let newG := Pure.mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    ∀ g ∈ (Pure.insertRootMmapGroupState st sc newG).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  dsimp only [Pure.insertRootMmapGroupState]; intro g hmem h48 hl0 hmp
  rcases List.mem_append.mp hmem with hin | hnew
  · exact h g hin h48 hl0 hmp
  · simp only [List.mem_singleton] at hnew; subst hnew; dsimp only [Pure.mkRootMmapGroup] at hl0; exact hl0_new hl0

/-- `insertRootMmapGroupState` preserves `28 ≤ g.sc` when `lastIdx = 0 → 28 ≤ sc`. -/
theorem insertRootMmapGroupState_last0_sc {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)} (hl0_new : lastIdx = 0 → 28 ≤ sc)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    let newG := Pure.mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    ∀ g ∈ (Pure.insertRootMmapGroupState st sc newG).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  dsimp only [Pure.insertRootMmapGroupState]; intro g hmem h48 hl0 hmp
  rcases List.mem_append.mp hmem with hin | hnew
  · exact h g hin h48 hl0 hmp
  · simp only [List.mem_singleton] at hnew; subst hnew; dsimp only [Pure.mkRootMmapGroup] at hl0; exact hl0_new hl0

/-- `insertRootMmapGroupState` preserves `g.sc < 48 → g.stride < 2 ^ 31`. -/
theorem insertRootMmapGroupState_sc48_stride {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)} (hmp_lt : mapPages * 4096 < 2 ^ 31)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    let newG := Pure.mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    ∀ g ∈ (Pure.insertRootMmapGroupState st sc newG).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  dsimp only [Pure.insertRootMmapGroupState]; intro g hmem h48
  rcases List.mem_append.mp hmem with hin | hnew
  · exact h g hin h48
  · simp only [List.mem_singleton] at hnew; subst hnew
    dsimp only [Pure.GroupDesc.stride, Pure.mkRootMmapGroup] at h48 ⊢
    unfold Pure.groupStride; split
    · split
      · omega
      · have := (Pure.sizeClassStride_bounds h48).2; omega
    · omega

/-! ## 2. Shared Group Body Predicate & Bitfield Helpers -/

/-- Spatial body + end-canary + backing-tail predicate of `groupSepAt vg newG` beyond `[g, g + 12)`.
    When `isTrimmedSingleMmapGroup newG = true`, slot 0 is preserved as freshly `mmap`-ed zero bytes
    `[g + 12 .. g + mapPages * 4096 - 4)` for zero-preserving `enframe` / `calloc`. -/
@[expose, irreducible] def newGroupBodyTailSepAt (vg : VaGranularity) (newG : Pure.GroupDesc) : SepProp :=
  let cnt := newG.lastIdx + 1
  let endAll := newG.groupAddr + BitVec.ofNat 64 (12 + cnt * newG.stride)
  (if isTrimmedSingleMmapGroup newG then
     ptsTo (newG.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
     ptsTo (newG.groupAddr + 16#64) .full (List.replicate (newG.mapPages * 4096 - 20) 0#8)
   else
     sepList (slotSep newG) newG.slots.zipIdx) ∗
  (if 0 < newG.mapPages then
    let mapBytes := newG.mapPages * 4096
    ptsTo endAll .full [0#8] ∗
    ptsToUninit (endAll + 1#64) (mapBytes - (13 + cnt * newG.stride)) ∗
    anonRange newG.groupAddr mapBytes ∗
    vmaTokenAt vg newG.groupAddr mapBytes
  else if 12 + cnt * newG.stride < newG.nestedBytes then
    ptsTo endAll .full [0#8] ∗
    ptsToUninit (endAll + 1#64) (newG.nestedBytes - (13 + cnt * newG.stride))
  else emp)

abbrev newGroupBodyTailSep (newG : Pure.GroupDesc) : SepProp :=
  newGroupBodyTailSepAt .gib64 newG

/-- Writing the low 16 bits `(w2_lo | (w21_old & 0xf000))` over a 64-bit word whose upper 52 bits
    already hold `mapPages <<< 12` yields `packMetaFlags lastIdx true sc mapPages`. -/
theorem packMetaFlags_merge_u16 {lastIdx sc mapPages : Nat} {w0 : BitVec 64}
    (hlast : lastIdx < 32) (hsc : sc < 48) (hmp : mapPages < 2 ^ 52)
    (hw0 : (w0 &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 mapPages <<< 12) :
    let lo16 : BitVec 16 := BitVec.truncate 16
      (((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 sc <<< 6)) |||
        (BitVec.zeroExtend 32 (BitVec.truncate 16 w0) &&& 0xfffff000#32))
    leBytes16 lo16 ++ (leBytes64 w0).drop 2 =
      leBytes64 (Pure.packMetaFlags lastIdx true sc mapPages) := by
  intro lo16
  let pf := Pure.packMetaFlags lastIdx true sc mapPages
  have hmp_mod : mapPages % 2 ^ 52 = mapPages := Nat.mod_eq_of_lt hmp
  have hw_lo16 : BitVec.truncate 16 w0 &&& 0xf000#16 = BitVec.ofNat 16 (mapPages % 16) <<< 12 := by
    have htr_and : BitVec.truncate 16 (w0 &&& 0xfffffffffffff000#64) = BitVec.truncate 16 w0 &&& 0xf000#16 := by
      ext i hi; simp [BitVec.truncate]
    rw [← htr_and, hw0]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hlo16_eq : lo16 = BitVec.truncate 16 pf := by
    have hlo_w : BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 w0) &&& 0xfffff000#32) =
        BitVec.truncate 16 w0 &&& 0xf000#16 := by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
    have htr_or32 : ∀ a b : BitVec 32, BitVec.truncate 16 (a ||| b) = BitVec.truncate 16 a ||| BitVec.truncate 16 b :=
      fun a b => by ext i hi; simp [BitVec.truncate]
    have htr_or64 : ∀ a b : BitVec 64, BitVec.truncate 16 (a ||| b) = BitVec.truncate 16 a ||| BitVec.truncate 16 b :=
      fun a b => by ext i hi; simp [BitVec.truncate]
    have hpf_sh : BitVec.truncate 16 (BitVec.ofNat 64 mapPages <<< 12) = BitVec.ofNat 16 (mapPages % 16) <<< 12 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    dsimp only [lo16, pf]; unfold Pure.packMetaFlags; simp only [↓reduceIte]
    rw [htr_or32, hlo_w, hw_lo16, htr_or64, hpf_sh]; congr 1
    exact (by decide : ∀ (l : Fin 32) (s : Fin 48),
      BitVec.truncate 16 ((BitVec.ofNat 32 l.val &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 s.val <<< 6)) =
        BitVec.truncate 16 (BitVec.ofNat 64 (l.val % 32) ||| 0x20#64 ||| (BitVec.ofNat 64 (s.val % 64) <<< 6)))
      ⟨lastIdx, hlast⟩ ⟨sc, hsc⟩
  have hshr16 : w0 >>> 16 = pf >>> 16 := by
    have hw_shr : w0 >>> 16 = (w0 &&& 0xfffffffffffff000#64) >>> 16 := by
      ext i hi; rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
      by_cases h48 : i < 48
      · rw [(by decide : ∀ k : Fin 48, (0xfffffffffffff000#64 : BitVec 64).getLsbD (16 + k.val) = true) ⟨i, h48⟩, Bool.and_true]
      · rw [BitVec.getLsbD_of_ge w0 (16 + i) (by omega), Bool.false_and]
    have hpf_shr : pf >>> 16 = (BitVec.ofNat 64 mapPages <<< 12) >>> 16 := by
      have hlo0 : (BitVec.ofNat 64 (lastIdx % 32) ||| 0x20#64 ||| (BitVec.ofNat 64 (sc % 64) <<< 6)) >>> 16 = 0#64 :=
        (by decide : ∀ (l : Fin 32) (s : Fin 48),
          (BitVec.ofNat 64 (l.val % 32) ||| 0x20#64 ||| (BitVec.ofNat 64 (s.val % 64) <<< 6)) >>> 16 = 0#64)
          ⟨lastIdx, hlast⟩ ⟨sc, hsc⟩
      ext i hi; rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      dsimp only [pf]; unfold Pure.packMetaFlags
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, ↓reduceIte]
      have h0 := congrArg (fun x : BitVec 64 => x.getLsbD i) hlo0
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0
      rw [h0, Bool.false_or]
    rw [hw_shr, hw0, hpf_shr]
  have hextr_hi : ∀ (v : BitVec 64) (k : Nat), 16 ≤ k →
      v.extractLsb' k 8 = (v >>> 16).extractLsb' (k - 16) 8 := fun v k hk => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 16 + (k - 16) = k by omega]
  have hdrop_eq : (leBytes64 w0).drop 2 = (leBytes64 pf).drop 2 := by
    unfold leBytes64; simp only [List.drop]
    rw [hextr_hi w0 16 (by omega), hextr_hi w0 24 (by omega), hextr_hi w0 32 (by omega),
        hextr_hi w0 40 (by omega), hextr_hi w0 48 (by omega), hextr_hi w0 56 (by omega),
        hextr_hi pf 16 (by omega), hextr_hi pf 24 (by omega), hextr_hi pf 32 (by omega),
        hextr_hi pf 40 (by omega), hextr_hi pf 48 (by omega), hextr_hi pf 56 (by omega), hshr16]
  have hb0 : pf.extractLsb' 0 8 = (BitVec.truncate 16 pf).extractLsb' 0 8 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', BitVec.truncate]
  have hb1 : pf.extractLsb' 8 8 = (BitVec.truncate 16 pf).extractLsb' 8 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.truncate, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]; omega
  dsimp only [pf] at hlo16_eq hdrop_eq hb0 hb1
  rw [hlo16_eq, hdrop_eq]
  unfold leBytes64 leBytes16; simp [BitVec.truncate] at hb0 hb1 ⊢; exact ⟨hb0.symm, hb1.symm⟩

theorem init_4a4_bv {activeIdx lastIdx sc : Nat}
    (hsc : sc < 48) (hact_le : activeIdx ≤ lastIdx) (hlast : lastIdx < 32) :
    ((2#32 <<< (BitVec.ofNat 32 activeIdx).toNat) - 1#32 = Pure.fullSlotMask32 activeIdx) ∧
    ((2#32 <<< (BitVec.ofNat 32 lastIdx).toNat) + ~~~Pure.fullSlotMask32 activeIdx =
      (Pure.fullSlotMask32 lastIdx &&& ~~~Pure.fullSlotMask32 activeIdx)) ∧
    (((BitVec.truncate 32 (BitVec.ofNat 64 lastIdx) &&& 0x1f#32) ||| 0x20#32) |||
        (BitVec.ofNat 32 sc <<< 6) =
      ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 sc <<< 6))) ∧
    (Pure.fullSlotMask32 activeIdx - 1#32 = Pure.popLowestBit32 (Pure.fullSlotMask32 activeIdx)) := by
  have h12 : ∀ (a l : Fin 32), a.val ≤ l.val →
      ((2#32 <<< (BitVec.ofNat 32 a.val).toNat) - 1#32 = Pure.fullSlotMask32 a.val) ∧
      ((2#32 <<< (BitVec.ofNat 32 l.val).toNat) + ~~~Pure.fullSlotMask32 a.val =
        (Pure.fullSlotMask32 l.val &&& ~~~Pure.fullSlotMask32 a.val)) ∧
      (Pure.fullSlotMask32 a.val - 1#32 = Pure.popLowestBit32 (Pure.fullSlotMask32 a.val)) := by decide
  obtain ⟨ha, hf, hp⟩ := h12 ⟨activeIdx, by omega⟩ ⟨lastIdx, hlast⟩ hact_le
  have h3 : ∀ (l : Fin 32) (s : Fin 48),
      (((BitVec.truncate 32 (BitVec.ofNat 64 l.val) &&& 0x1f#32) ||| 0x20#32) ||| (BitVec.ofNat 32 s.val <<< 6) =
      ((BitVec.ofNat 32 l.val &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 s.val <<< 6))) := by decide
  exact ⟨ha, hf, h3 ⟨lastIdx, hlast⟩ ⟨sc, hsc⟩, hp⟩

private theorem bfxil_active_byte_fin (a : Fin 32) (k : Fin 8) (bit : Bool) :
    ((bit && (224#8)[k.val] || (BitVec.ofNat 8 a.val)[k.val] && (31#8)[k.val]) &&
      (31#8)[k.val]) = (BitVec.ofNat 8 (a.val % 32))[k.val] := by
  revert a k bit; decide

theorem bfxil_active_byte {activeIdx : Nat} (hact : activeIdx < 32) (b0 : BitVec 8) :
    let w3 : BitVec 32 := (BitVec.zeroExtend 32 b0 &&& 0xffffffe0#32) |||
      (BitVec.ofNat 32 activeIdx &&& 0x1f#32)
    (BitVec.truncate 8 w3 &&& 0x1f#8) = BitVec.ofNat 8 (activeIdx % 32) := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  exact bfxil_active_byte_fin ⟨activeIdx, hact⟩ ⟨i, hi⟩ (b0[i])

private theorem insertBits_active_byte {activeIdx : Nat} (hact : activeIdx < 32) (b0 : BitVec 8) :
    let abOut : BitVec 8 := BitVec.truncate 8 (BitVec.zeroExtend 64
      (bvInsertBits 0 5 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0))
        (BitVec.truncate 32 (BitVec.ofNat 64 activeIdx))))
    abOut &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, bvInsertBits_getLsbD 0 5 _ _ (show i < 32 by omega)]
  by_cases h5 : i < 5
  · have hmask : (0x1f#8 : BitVec 8).getLsbD i = true :=
      (by decide : ∀ k : Fin 5, (0x1f#8 : BitVec 8).getLsbD k.val = true) ⟨i, h5⟩
    have hlt : 0 ≤ i ∧ i < 0 + 5 := ⟨Nat.zero_le _, h5⟩
    simp only [hlt, and_self, ↓reduceIte, Nat.sub_zero, hmask, Bool.and_true,
      show i < 32 by omega, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, hi,
      show i < 64 by omega]
    rw [Nat.mod_eq_of_lt hact]
  · have hmask : (0x1f#8 : BitVec 8).getLsbD i = false :=
      (by decide : ∀ k : Fin 8, ¬ k.val < 5 → (0x1f#8 : BitVec 8).getLsbD k.val = false) ⟨i, hi⟩ h5
    have hzero : (BitVec.ofNat 8 (activeIdx % 32)).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      have h1 : activeIdx % 32 < 32 := Nat.mod_lt _ (by decide)
      have h2 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.testBit_lt_two_pow (by omega)
    rw [hmask, Bool.and_false, hzero]

/-! ## 3. Shared Group-Init & Empty-Ring Enqueue (`blk 65 -> 113 -> 115 -> 118 -> 31`) -/

/-- Shared V4 group-init & empty-ring enqueue tail (`alloc_slot+0x4a4 .. 0x524` +
    `0x8cc .. 0x924` -> `allocSlot_epilogue_v4`), used by both root `mmap` (`AllocSlotNewMmap`)
    and nested child group creation (`AllocSlotNewNested`). -/
theorem allocSlot_group_init_v4 {vg : VaGranularity} {fastSmall : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc req : Nat} {st0 st_in st' : Pure.MallocngState}
    {prevGroups : List Pure.GroupDesc} {newG : Pure.GroupDesc} {w_flags0 x21 : BitVec 64}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hsc : sc < 48)
    (hprev : newG.prevMeta = newG.metaAddr) (hnext : newG.nextMeta = newG.metaAddr)
    (hfreeable : newG.freeable = true) (hg_sc : newG.sc = sc)
    (hact_le : newG.activeIdx ≤ newG.lastIdx) (hlast : newG.lastIdx < 32) (hmp52 : newG.mapPages < 2 ^ 52)
    (hav_eq : newG.availMask = Pure.fullSlotMask32 newG.activeIdx)
    (hfm_eq : newG.freedMask = Pure.fullSlotMask32 newG.lastIdx &&& ~~~Pure.fullSlotMask32 newG.activeIdx)
    (hw_flags : (w_flags0 &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 newG.mapPages <<< 12)
    (hx21 : (BitVec.truncate 32 x21 &&& 0x3f#32) = BitVec.ofNat 32 sc)
    (husg_len : st_in.usageByClass.length = 48) (hring_in : st_in.activeRings[sc]? = some [])
    (hgrps' : st'.groups = prevGroups ++ [newG]) (hok : Pure.AllocSlotPostOk sc req st' prevGroups.length)
    (hmono : Pure.AllocSlotMetaMono st0 st')
    (hring' : st'.activeRings[sc]? = some [newG.groupId])
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?) (htbl : st'.allocTable = st0.allocTable)
    (hact_head : activeHeadMetaAddr st' sc = newG.metaAddr)
    (hnon_act : mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) st' sc physBudget' slotsBudget' =
      mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId)
        { st_in with usageByClass := (st_in.usageByClass.set sc
            (st_in.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1))) }
        sc physBudget' slotsBudget')
    (hextra : AllocSlotExtraPost fastSmall sc req st0 st' prevGroups.length
      physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let m := newG.metaAddr
    (ctx ∗ allocaRes allocSlotFn.allocas ab ∗
      allocMetaStateSepAt vg pl st_in physBudget' slotsBudget' ∗ sepList (groupSepAt vg) prevGroups ∗
      ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
      ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗ ptsToUninit (m + 28#64) 4 ∗
      ptsToU64 (m + 32#64) .full w_flags0 ∗
      ptsToUninit newG.groupAddr 8 ∗ ptsToUninit (newG.groupAddr + 8#64) 1 ∗
      ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        onExit 65
        [.int .w64 newG.groupAddr,
          .int .w64 (BitVec.ofNat 64 newG.activeIdx),
          .int .w64 (BitVec.ofNat 64 newG.lastIdx),
          .int .w64 m, .int .w64 x21,
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (BitVec.ofNat 64 (newG.lastIdx + 1))] := by
  intro m
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hsymCtx : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
  have htz : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x :=
    fun x => by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  have husg_off : (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * sc) :=
    (by decide : ∀ s : Fin 48, (BitVec.ofNat 64 s.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * s.val)) ⟨sc, hsc⟩
  have hsh1 : (BitVec.truncate 32 (BitVec.ofNat 64 newG.activeIdx)).toNat % 32 = (BitVec.ofNat 32 newG.activeIdx).toNat :=
    (by decide : ∀ a : Fin 32, (BitVec.truncate 32 (BitVec.ofNat 64 a.val)).toNat % 32 = (BitVec.ofNat 32 a.val).toNat) ⟨newG.activeIdx, by omega⟩
  have hsh2 : (BitVec.truncate 32 (BitVec.ofNat 64 newG.lastIdx)).toNat % 32 = (BitVec.ofNat 32 newG.lastIdx).toNat :=
    (by decide : ∀ l : Fin 32, (BitVec.truncate 32 (BitVec.ofNat 64 l.val)).toNat % 32 = (BitVec.ofNat 32 l.val).toNat) ⟨newG.lastIdx, hlast⟩
  obtain ⟨hav_bv, hfm_bv, hlo_bv, hpop_bv⟩ := init_4a4_bv hsc hact_le hlast
  let st₁ : Pure.MallocngState := { st_in with usageByClass := (st_in.usageByClass.set sc
    (st_in.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1))) }
  rw [allocMetaStateSep_eq_usage_split pl st_in hsc physBudget' slotsBudget', hmca]
  rw [ptsToU64_eq_u16_rest (m + 32#64) .full w_flags0, show (m + 32#64) + 2#64 = m + 34#64 by bv_omega]
  -- `blk 65`: initialize `m` & `group` fields, update `usage_by_class[sc]`, uninit-load byte 8
  wp_erased_enter
  wp_erased_pure
  rw [hsymCtx, bv64_pageOf_add_lo12', husg_off, hx21]
  simp only [htz]
  rw [hsh1, hav_bv]
  wp_erased_load
  wp_erased_pure
  simp only [htz]
  rw [husg_off, hsh2]
  wp_erased_store
  wp_erased_pure
  simp only [htz]
  wp_erased_store
  wp_erased_pure
  simp only [htz]
  wp_erased_store
  wp_erased_pure
  simp only [htz]
  rw [hlo_bv]
  wp_erased_load
  wp_erased_pure
  simp only [htz]
  rw [BitVec.zero_or, hfm_bv]
  wp_erased_store
  wp_erased_store
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  -- Uninit-load bitfield RMW at `group + 8` (`op[77]`):
  refine Entails.trans (by sep_frame; exact Entails.rfl)
    (ShallowHelpers.wpOps_cons_load_uninit_w8_erased rfl fun b0 => ?_)
  wp_erased_pure
  wp_erased_store
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  simp only [htz]
  rw [hpop_bv]
  wp_erased_store
  wp_erased_pure
  wp_erased_store
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `blk 113`: check `m->prev == 0` -> `blk 115`
  wp_erased_enter
  wp_erased_load
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Fold `st₁` usage & switch to active-ring split for `blk 115`
  have husg_set_self : st₁.usageByClass.getD sc 0#64 =
      st_in.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1) := by
    dsimp only [st₁]; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  have hnon_usg : mallocCtxNonUsageSepAt vg pl st₁ sc physBudget' slotsBudget' =
      mallocCtxNonUsageSepAt vg pl st_in sc physBudget' slotsBudget' := by
    unfold mallocCtxNonUsageSepAt; dsimp only; let ca := pl.atomAddr malloc_contextAtom.id
    rw [mallocCtxHeadSep_congr (st := st_in) (st' := st₁) ca rfl rfl,
        mallocCtxMidSep_congr (st := st_in) (st' := st₁) ca rfl rfl rfl rfl rfl rfl rfl rfl,
        mallocCtxActiveSep_congr (st := st_in) (st' := st₁) ca rfl rfl,
        mallocCtxUnmapSep_congr (st := st_in) (st' := st₁) ca rfl,
        mallocCtxBouncesSep_congr (st := st_in) (st' := st₁) ca rfl,
        mallocCtxTailSep_congr (st := st_in) (st' := st₁) ca rfl rfl rfl rfl rfl rfl rfl rfl,
        mallocCtxUsageRestSep_congr (st := st_in) (st' := st₁) ca fun j hj => by
          simp only [st₁, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]]
  -- `blk 115`: load `ctx.active[sc] = 0` -> `blk 118`
  wp_erased_enter
  wp_erased_pure
  rw [active_addr_lsl3 ctxAddr hsc]
  have hst1_switch :
      (ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
          (st_in.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1)) ∗
        mallocCtxNonUsageSepAt vg pl st_in sc physBudget' slotsBudget') ⊢
      (ptsToU64 (ctxAddr + BitVec.ofNat 64 (80 + 8 * sc)) .full 0#64 ∗
        mallocCtxNonActiveSepAt vg ctxAddr st₁ sc physBudget' slotsBudget') := by
    rw [← husg_set_self, ← hnon_usg, ← hmca,
      ← allocMetaStateSep_eq_usage_split pl st₁ hsc physBudget' slotsBudget',
      allocMetaStateSepAt_eq_active_split pl st₁ hsc physBudget' slotsBudget',
      activeHeadMetaAddr_of_nil (st := st₁) hring_in]
    exact Entails.rfl
  refine Entails.trans (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hst1_switch)) ?_
  wp_erased_load
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `blk 118`: enqueue `m` into empty active ring, jump to `blk 31` with `x0 = 0`
  wp_erased_enter
  wp_erased_store
  wp_erased_pure
  wp_erased_store
  wp_erased_pure
  rw [active_addr_lsl3 ctxAddr hsc]
  wp_erased_store
  wp_erased_term
  -- Reassemble `groupSepPoppedForSlotAt vg newG` and `allocMetaStateSepAt vg pl st'`
  have hflags_bytes : ptsToU16 (m + 32#64) .full
      (BitVec.truncate 16 (BitVec.zeroExtend 64
        (((BitVec.ofNat 32 newG.lastIdx &&& 0x1f#32) ||| 0x20#32 ||| (BitVec.ofNat 32 sc <<< 6)) |||
          (BitVec.zeroExtend 32 (BitVec.truncate 16 w_flags0) &&& 0xfffff000#32)))) ∗
      ptsTo (m + 34#64) .full ((leBytes64 w_flags0).drop 2) =
      ptsToU64 (m + 32#64) .full (Pure.packMetaFlags newG.lastIdx true sc newG.mapPages) := by
    unfold ptsToU16 ptsToU64
    rw [← show (m + 32#64) + BitVec.ofNat 64 (leBytes16 _).length = m + 34#64 by simp,
        ← ptsTo_append (by simp)]
    congr 1
    have htr16 : ∀ x : BitVec 32, BitVec.truncate 16 (BitVec.zeroExtend 64 x) = BitVec.truncate 16 x :=
      fun x => by ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
    rw [htr16]
    exact packMetaFlags_merge_u16 hlast hsc hmp52 hw_flags
  have htr32_u16 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 16 w_flags0)) =
      BitVec.zeroExtend 32 (BitVec.truncate 16 w_flags0) := by
    ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  let abOut : BitVec 8 := BitVec.truncate 8 (BitVec.zeroExtend 64
    (bvInsertBits 0 5 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0))
      (BitVec.truncate 32 (BitVec.ofNat 64 newG.activeIdx))))
  have hex_ab : ptsToU8 (newG.groupAddr + 8#64) .full abOut ⊢
      (∃ₛ activeByte : BitVec 8,
        ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (newG.activeIdx % 32)⌝ ∗
        ptsTo (newG.groupAddr + 8#64) .full [activeByte]) :=
    Entails.trans (pure_sepConj_intro_left (insertBits_active_byte (by omega) b0) (Entails.refl _))
      (sepExists_intro (fun activeByte : BitVec 8 =>
        ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (newG.activeIdx % 32)⌝ ∗
        ptsTo (newG.groupAddr + 8#64) .full [activeByte]) abOut)
  have hgPos : prevGroups.length < st'.groups.length := by rw [hgrps', List.length_append]; simp
  have hg_at : st'.groups[prevGroups.length]'hgPos = newG := by simp [hgrps']
  have hpost_grps : allocSlotGroupsPostSepAt vg st' prevGroups.length =
      (sepList (groupSepAt vg) prevGroups ∗ groupSepPoppedForSlotAt vg newG) :=
    allocSlotGroupsPostSepAt_eq_append_singleton vg st' prevGroups newG hgrps'
  have hnewG_pop : groupSepPoppedForSlotAt vg newG =
      (ptsToU64 m .full m ∗ ptsToU64 (m + 8#64) .full m ∗
        ptsToU64 (m + 16#64) .full newG.groupAddr ∗
        ptsToU32 (m + 24#64) .full (Pure.popLowestBit32 (Pure.fullSlotMask32 newG.activeIdx)) ∗
        ptsToU32 (m + 28#64) .full (Pure.fullSlotMask32 newG.lastIdx &&& ~~~Pure.fullSlotMask32 newG.activeIdx) ∗
        ptsToU64 (m + 32#64) .full (Pure.packMetaFlags newG.lastIdx true sc newG.mapPages) ∗
        ptsToU64 newG.groupAddr .full m ∗
        (∃ₛ activeByte : BitVec 8,
          ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (newG.activeIdx % 32)⌝ ∗
          ptsTo (newG.groupAddr + 8#64) .full [activeByte]) ∗
        ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG) := by
    unfold groupSepPoppedForSlotAt groupSepPoppedAt groupSepAt newGroupBodyTailSepAt
    by_cases htr : isTrimmedSingleMmapGroup newG = true
    · have hmp_pos : 0 < newG.mapPages := (by simpa [isTrimmedSingleMmapGroup] using htr :
        newG.sc < 48 ∧ newG.lastIdx = 0 ∧ 0 < newG.mapPages ∧ _).2.2.1
      simp only [htr, ↓reduceIte, hmp_pos]
      have hstr_eq : ({ newG with availMask := Pure.popLowestBit32 newG.availMask }).stride = newG.stride := rfl
      rw [hstr_eq]
      dsimp only [m]
      rw [hprev, hnext, hfreeable, hg_sc, hav_eq, hfm_eq]
      sep_perm
    · simp only [htr, Bool.false_eq_true, ↓reduceIte]
      rw [slotSep_with_availMask]
      have hstr_eq : ({ newG with availMask := Pure.popLowestBit32 newG.availMask }).stride = newG.stride := rfl
      rw [hstr_eq]
      dsimp only [m]
      rw [hprev, hnext, hfreeable, hg_sc, hav_eq, hfm_eq]
  obtain ⟨_, hmask_ne, hctz0, _⟩ := Pure.newGroupMask_props hact_le hlast
  refine Entails.trans ?_
    (allocSlot_epilogue_v4 (vg := vg) (pl := pl) (sc := sc) (req := req) (st := st0)
      (st' := st') (gPos := prevGroups.length) (physBudget := physBudget) (slotsBudget := slotsBudget)
      (physBudget' := physBudget') (slotsBudget' := slotsBudget') (fastSmall := fastSmall)
      (F := ctx ∗ F) hgPos hok hmono (by rw [hg_at]; exact hring') hring_lt htbl
      (by rw [hg_at, hav_eq]; exact hmask_ne)
      (by rw [hg_at, hav_eq, hctz0]; rfl)
      hextra hphys_hi hslots_hi hphys_cap)
  rw [allocMetaStateSepAt_eq_active_split pl st' hsc physBudget' slotsBudget',
    hact_head, hnon_act, hpost_grps, hnewG_pop, htr32_u16, ← hflags_bytes]
  refine Entails.trans (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hex_ab)) (by sep_frame)

end VerifiedLibraries.Mallocng

end
