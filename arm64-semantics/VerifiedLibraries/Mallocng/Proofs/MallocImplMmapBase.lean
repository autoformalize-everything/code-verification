/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplEnframe
public import VerifiedLibraries.Mallocng.Proofs.AllocMeta
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Individual-`mmap` Base Helpers & `seq` Advance (`MallocImplMmapBase`)

Base invariants, spatial splitting helpers, `unmap_seq` zeroing loop (`BLK 32`), and
`seq` advance (`BLK 26 -> 27 / 31 -> 32 -> 33 -> 28`) for the `sc = 63` individual-`mmap` path
of `__libc_malloc_impl`:
1. Consolidation preservation lemmas `insertMmap63GroupState_sc0_act`,
   `insertMmap63GroupState_last0_sc`, and `insertMmap63GroupState_sc48_stride`.
2. `step_seq_advance_blk26`: V4 `ctx.seq` increment and 32-byte `ctx.unmap_seq` zeroing loop.
3. `mmap63_zero_page_to_slices`: slices zero-filled `mmap` pages into `groupSep` components.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.ErasedSteps

/-! ## 1. Consolidation Invariant Preservation Across `insertMmap63GroupState` -/

theorem insertMmap63GroupState_sc0_act {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hsc0 : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    let newG := Pure.mkMmap63Group st metaAddr groupAddr mapPages req off
    ∀ g ∈ (Pure.insertMmap63GroupState st newG).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  dsimp only
  intro grp hmem h0
  rw [Pure.insertMmap63GroupState] at hmem
  rcases List.mem_append.mp hmem with hin | hnew
  · exact hsc0 grp hin h0
  · simp only [List.mem_singleton] at hnew
    subst hnew
    rfl

theorem insertMmap63GroupState_last0_sc {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hlast0 : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    let newG := Pure.mkMmap63Group st metaAddr groupAddr mapPages req off
    ∀ g ∈ (Pure.insertMmap63GroupState st newG).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  dsimp only
  intro grp hmem h48 hl0 hmp
  rw [Pure.insertMmap63GroupState] at hmem
  rcases List.mem_append.mp hmem with hin | hnew
  · exact hlast0 grp hin h48 hl0 hmp
  · simp only [List.mem_singleton] at hnew
    subst hnew
    simp [Pure.mkMmap63Group, Pure.MMAP_SC] at h48

theorem insertMmap63GroupState_sc48_stride {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hstr : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    let newG := Pure.mkMmap63Group st metaAddr groupAddr mapPages req off
    ∀ g ∈ (Pure.insertMmap63GroupState st newG).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  dsimp only
  intro grp hmem h48
  rw [Pure.insertMmap63GroupState] at hmem
  rcases List.mem_append.mp hmem with hin | hnew
  · exact hstr grp hin h48
  · simp only [List.mem_singleton] at hnew
    subst hnew
    simp [Pure.mkMmap63Group, Pure.MMAP_SC] at h48

/-! ## 2. Spatial Zero-Page Splitting & `sc = 63` `packMetaFlags` Arithmetic -/

private theorem ptsTo_zero_split (addr : BitVec 64) (m n : Nat)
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

theorem need_locks_zero_of_libcCtx {libcAddr auxvPtr : BitVec 64} {secureByte : BitVec 8} :
    LibcPostInitCtx libcAddr auxvPtr secureByte ⊢ ptsTo (libcAddr + 3#64) .discarded [0#8] := by
  have happ := ptsTo_append (addr := libcAddr + 2#64) (dq := .discarded)
    (bs1 := [secureByte]) (bs2 := [0#8]) (by simp)
  have ha3 : (libcAddr + 2#64) + BitVec.ofNat 64 ([secureByte].length) = libcAddr + 3#64 := by
    dsimp only [List.length]; bv_omega
  unfold LibcPostInitCtx
  rw [show ([secureByte, 0#8] : List (BitVec 8)) = [secureByte] ++ [0#8] from rfl, happ, ha3]
  sep_frame

theorem mmap63_packMetaFlags_eq {req : Nat} (hreq : req ≤ Pure.MAX_MALLOC_REQ) :
    let mapPages := Arm64.pageAlignUp (req + 20) / 4096
    (((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) ||| 0xfe0#64) =
      Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages := by
  intro mapPages
  have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hadd : BitVec.ofNat 64 req + 0x1013#64 = BitVec.ofNat 64 (req + 4115) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : req + 4115 < 2 ^ 64 := by omega
    omega
  have hmp_eq : mapPages = (req + 4115) / 4096 := by
    dsimp only [mapPages]
    unfold Arm64.pageAlignUp PAGE_SIZE
    omega
  have hand : (BitVec.ofNat 64 (req + 4115) &&& 0xfffffffffffff000#64) =
      (BitVec.ofNat 64 mapPages <<< 12) := by
    rw [hmp_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hi12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by
        revert hi12; decide +revert
      simp [hm, hi12]
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
        revert hi12 hi; decide +revert
      have htb : Nat.testBit ((req + 4115) / 4096) (i - 12) = Nat.testBit (req + 4115) i := by
        rw [show (4096 : Nat) = 2 ^ 12 from rfl, Nat.testBit_div_two_pow]
        congr 1; omega
      rw [hm, Bool.and_true]
      simp only [hi12, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_ofNat,
        hi, show i - 12 < 64 by omega, decide_true, htb]
  have hlo : (BitVec.ofNat 64 (0 % 32) ||| (if true then 0x20#64 else 0#64) |||
      (BitVec.ofNat 64 (Pure.MMAP_SC % 64) <<< 6)) = 0xfe0#64 := rfl
  unfold Pure.packMetaFlags
  rw [hadd, hand, hlo, BitVec.or_comm]

theorem mallocCtxSep_insertMmap63 (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (newG : Pure.GroupDesc) (hinv : Pure.MallocngStateInv st) :
    mallocCtxSep ctxAddr (Pure.insertMmap63GroupState st newG) = mallocCtxSep ctxAddr st := by
  have hact : (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr (Pure.insertMmap63GroupState st newG) sc)) =
      (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
        (activeHeadMetaAddr st sc)) := by
    funext sc
    congr 1
    unfold activeHeadMetaAddr Pure.insertMmap63GroupState
    dsimp only
    by_cases hsc : sc < st.activeRings.length
    · have hring_eq : st.activeRings.getD sc [] = st.activeRings[sc]'hsc := by
        simp [List.getD, hsc]
      rw [hring_eq]
      cases hhd : (st.activeRings[sc]'hsc).head? with
      | none => rfl
      | some gid =>
        dsimp only
        have hmem_gid : gid ∈ st.activeRings[sc]'hsc := List.mem_of_head? hhd
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, hrings, _, _, _⟩ := hinv
        obtain ⟨_, hmem_grp, _, _⟩ := hrings sc hsc
        obtain ⟨g, hg_mem, hg_id, _⟩ := hmem_grp gid hmem_gid
        rw [List.find?_append]
        cases hf : st.groups.find? (fun x => x.groupId == gid) with
        | some x => rfl
        | none =>
          exfalso
          have hfalse := List.find?_eq_none.mp hf g hg_mem
          simp [hg_id] at hfalse
    · have hnil : st.activeRings.getD sc [] = [] := by
        simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hsc)]
      rw [hnil]; rfl
  unfold mallocCtxSep
  rw [hact]
  rfl

/-! ## 3. `unmap_seq[0..31]` Zeroing Loop (`BLK 32`) & `seq` Advance (`BLK 26 -> 28`) -/

private def sepRangeFrom (f : Nat → SepProp) (k : Nat) : Nat → SepProp
  | 0 => emp
  | rem + 1 => f k ∗ sepRangeFrom f (k + 1) rem

private theorem sepRangeFrom_succ_right (f : Nat → SepProp) (k rem : Nat) :
    sepRangeFrom f k (rem + 1) = (sepRangeFrom f k rem ∗ f (k + rem)) := by
  induction rem generalizing k with
  | zero => simp [sepRangeFrom, emp_sepConj, sepConj_emp]
  | succ r ih =>
    change f k ∗ sepRangeFrom f (k + 1) (r + 1) = (f k ∗ sepRangeFrom f (k + 1) r) ∗ f (k + (r + 1))
    rw [ih (k + 1), show k + 1 + r = k + (r + 1) by omega, sepConj_assoc]

private theorem sepRangeFrom_zero_eq_sepList (f : Nat → SepProp) (n : Nat) :
    sepRangeFrom f 0 n = sepList f (List.range n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sepRangeFrom_succ_right f 0 m, Nat.zero_add, ih, List.range_succ, sepList_append]
    dsimp only [sepList]; rw [sepConj_emp]

private theorem mmap_seq_u32_eq_ff_iff (s : BitVec 8) :
    (BitVec.zeroExtend 32 s == 0xff#32) = (s == 0xff#8) := by
  by_cases h : s = 0xff#8
  · subst h; rfl
  · have h1 : (s == 0xff#8) = false := beq_false_of_ne h
    have h2 : BitVec.zeroExtend 32 s ≠ 0xff#32 := by bv_omega
    rw [h1, beq_false_of_ne h2]

private theorem mmap_seq_inc8 (s : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 s) + 1#32) = s + 1#8 := by
  bv_omega

private theorem mmap_unmapSeq_step_addr (ctxAddr : BitVec 64) (k : Nat) :
    ctxAddr + BitVec.ofNat 64 (0x350 + k) + 1#64 = ctxAddr + BitVec.ofNat 64 (0x350 + (k + 1)) := by
  bv_omega

private theorem mmap_unmapSeq_ne (ctxAddr : BitVec 64) (k : Nat) (hk : k + 1 < 32) :
    ((ctxAddr + 0x370#64) != (ctxAddr + BitVec.ofNat 64 (0x350 + k) + 1#64)) = true := by
  have hne : ctxAddr + 0x370#64 ≠ ctxAddr + BitVec.ofNat 64 (0x350 + k) + 1#64 := by bv_omega
  exact bne_iff_ne.mpr hne

private theorem mmap_unmapSeq_eq31 (ctxAddr : BitVec 64) :
    ((ctxAddr + 0x370#64) != (ctxAddr + BitVec.ofNat 64 (0x350 + 31) + 1#64)) = false := by
  have heq : ctxAddr + 0x370#64 = ctxAddr + BitVec.ofNat 64 (0x350 + 31) + 1#64 := by bv_omega
  rw [heq]; simp [bne]

private theorem mmap_nat_k31 {k : Nat} (h : k + 1 = 32) : k = 31 := by omega
private theorem mmap_nat_step_lt {k r : Nat} (h : k + (r + 1 + 1) = 32) :
    k + 1 < 32 ∧ (k + 1) + (r + 1) = 32 := by omega

private theorem step_zero_unmap_seq_blk32 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {unmapSeq : List (BitVec 8)}
    {x19 x20 x21 x24 : BitVec 64}
    (rem' k : Nat) (hk_sum : k + (rem' + 1) = 32)
    {F : SepProp}
    (hcont :
      (sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
          BitVec.ofNat 64 (0x350 + i)) .full [0#8]) k (rem' + 1) ∗ F) ⊢
        miWp envCtx cfg ab post tailPost onExit 33
          [.int .w64 x20,
           .int .w64 x19,
           .int .w64 x21,
           .int .w64 x24,
           .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)]) :
    (sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
        BitVec.ofNat 64 (0x350 + i)) .full [unmapSeq.getD i 0#8]) k (rem' + 1) ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 32
        [.int .w64 x20,
         .int .w64 x19,
         .int .w64 x21,
         .int .w64 x24,
         .int .w64 (pl.atomAddr malloc_contextAtom.id + 0x370#64),
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64),
         .int .w64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + k))] := by
  induction rem' generalizing k F with
  | zero =>
    have hk31 : k = 31 := mmap_nat_k31 hk_sum
    subst hk31
    have hcond := mmap_unmapSeq_eq31 (pl.atomAddr malloc_contextAtom.id)
    wp_erased_enter_l2
    mi_v4_pures
    let rSt : SepProp := emp ∗ F
    refine Entails.trans (Q := ptsToU8 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + 31))
        .full (unmapSeq.getD 31 0#8) ∗ rSt)
      (by unfold sepRangeFrom ptsToU8 rSt; sep_perm) ?_
    refine wpOps_store_u8_erased (P := rSt) (addr := pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + 31))
      rfl rfl ?_
    mi_v4_pures
    apply wpOps_nil_erased
    refine wpTerm_condBr_eq (c := false)
      (by simp only [mi_envGet_zero]; exact hcond)
      rfl
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans (by dsimp only [sepRangeFrom]; unfold ptsToU8 rSt; sep_perm) hcont
  | succ r ih =>
    have ⟨hk_lt, hk_next⟩ := mmap_nat_step_lt hk_sum
    have hcond := mmap_unmapSeq_ne (pl.atomAddr malloc_contextAtom.id) k hk_lt
    have hstep := mmap_unmapSeq_step_addr (pl.atomAddr malloc_contextAtom.id) k
    wp_erased_enter_l2
    mi_v4_pures
    let rSt : SepProp :=
      sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
          BitVec.ofNat 64 (0x350 + i)) .full [unmapSeq.getD i 0#8]) (k + 1) (r + 1) ∗ F
    refine Entails.trans (Q := ptsToU8 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + k))
        .full (unmapSeq.getD k 0#8) ∗ rSt)
      (by
        change ((ptsTo _ .full _ ∗ sepRangeFrom _ (k + 1) (r + 1)) ∗ F) ⊢ _
        unfold ptsToU8 rSt; sep_perm) ?_
    refine wpOps_store_u8_erased (P := rSt) (addr := pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + k))
      rfl rfl ?_
    mi_v4_pures
    apply wpOps_nil_erased
    refine wpTerm_condBr_eq (c := true)
      (by simp only [mi_envGet_zero]; exact hcond)
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hstep]; rfl)
      rfl ?_
    simp only [↓reduceIte]
    refine Entails.trans (Q :=
      sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
          BitVec.ofNat 64 (0x350 + i)) .full [unmapSeq.getD i 0#8]) (k + 1) (r + 1) ∗
        (ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + k)) .full [0#8] ∗ F))
      (by unfold rSt ptsToU8; sep_perm) ?_
    refine ih (k + 1) hk_next (F := ptsTo (pl.atomAddr malloc_contextAtom.id +
        BitVec.ofNat 64 (0x350 + k)) .full [0#8] ∗ F) ?_
    exact Entails.trans (by
      change (sepRangeFrom _ (k + 1) (r + 1) ∗ ptsTo _ .full [0#8] ∗ F) ⊢
        ((ptsTo _ .full [0#8] ∗ sepRangeFrom _ (k + 1) (r + 1)) ∗ F)
      sep_perm) hcont

@[irreducible] def mmapCtxHeadSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsToU64 ctxAddr .full st.secret ∗
  ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone)

@[irreducible] def mmapCtxMidArrSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
  ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
    (activeHeadMetaAddr st sc)) (List.range 48) ∗
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
    (st.usageByClass.getD sc 0#64)) (List.range 48)

@[irreducible] def mmap63_unmapSeqSep (ctxAddr : BitVec 64) (unmapSeq : List (BitVec 8)) : SepProp :=
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
    [unmapSeq.getD i 0#8]) (List.range 32)

@[irreducible] def mmapCtxBouncesSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + i)) .full
    [st.bounces.getD i 0#8]) (List.range 32)

@[irreducible] def mmap63_seqByteSep (ctxAddr : BitVec 64) (seq : BitVec 8) : SepProp :=
  ptsTo (ctxAddr + 0x390#64) .full [seq]

@[irreducible] def mmapCtxEndSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsTo (ctxAddr + 0x391#64) .full (List.replicate 7 0#8) ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk

theorem mallocCtxSep_eq_mmapParts (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    mallocCtxSep ctxAddr st =
      (mmapCtxHeadSep ctxAddr st ∗
        ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        mmapCtxMidArrSep ctxAddr st ∗
        mmap63_unmapSeqSep ctxAddr st.unmapSeq ∗
        mmapCtxBouncesSep ctxAddr st ∗
        mmap63_seqByteSep ctxAddr st.seq ∗
        mmapCtxEndSep ctxAddr st) := by
  unfold mallocCtxSep mmapCtxHeadSep mmapCtxMidArrSep mmap63_unmapSeqSep
    mmapCtxBouncesSep mmap63_seqByteSep mmapCtxEndSep
  simp only [sepConj_assoc]

@[irreducible] def mallocCtxSeqRest (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  mmapCtxHeadSep ctxAddr st ∗
  mmapCtxMidArrSep ctxAddr st ∗
  mmapCtxBouncesSep ctxAddr st ∗
  mmapCtxEndSep ctxAddr st

theorem mallocCtxSep_eq_seqFields (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    mallocCtxSep ctxAddr st =
      (ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        mmap63_unmapSeqSep ctxAddr st.unmapSeq ∗
        mmap63_seqByteSep ctxAddr st.seq ∗
        mallocCtxSeqRest ctxAddr st) := by
  rw [mallocCtxSep_eq_mmapParts]
  unfold mallocCtxSeqRest
  sep_perm

@[expose] def advanceSeqState (st : Pure.MallocngState) : Pure.MallocngState :=
  match st.seq == 0xff#8 with
  | true => { st with unmapSeq := List.replicate 32 0#8, seq := 1#8 }
  | false => { st with seq := st.seq + 1#8 }

theorem mallocCtxSeqRest_advanceSeq (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    mallocCtxSeqRest ctxAddr (advanceSeqState st) = mallocCtxSeqRest ctxAddr st := by
  unfold advanceSeqState mallocCtxSeqRest mmapCtxHeadSep mmapCtxMidArrSep
    mmapCtxBouncesSep mmapCtxEndSep
  cases st.seq == 0xff#8 <;> rfl

theorem mallocCtxSeqRest_with_mmapCounter (ctxAddr : BitVec 64) (st : Pure.MallocngState) (mc : Nat) :
    mallocCtxSeqRest ctxAddr { st with mmapCounter := mc } = mallocCtxSeqRest ctxAddr st := by
  unfold mallocCtxSeqRest mmapCtxHeadSep mmapCtxMidArrSep mmapCtxBouncesSep mmapCtxEndSep
  rfl

theorem advanceSeqState_inv {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    Pure.MallocngStateInv (advanceSeqState st) ∧
    (advanceSeqState st).allocTable = st.allocTable ∧
    (advanceSeqState st).metaAreas = st.metaAreas ∧
    (advanceSeqState st).groups = st.groups := by
  have hinv0 := hinv
  obtain ⟨_, hmc, _, _, husg, hunm, hbnc, _⟩ := hinv0
  unfold advanceSeqState
  cases hff : st.seq == 0xff#8
  · dsimp only
    have hup := Pure.updateAuxCounters_inv hinv hmc husg hunm hbnc (seq' := st.seq + 1#8)
    exact ⟨hup.1, hup.2, rfl, rfl⟩
  · dsimp only
    have hup := Pure.updateAuxCounters_inv hinv hmc husg
      (show (List.replicate 32 0#8).length = 32 from rfl) hbnc (seq' := 1#8)
    exact ⟨hup.1, hup.2, rfl, rfl⟩

theorem advanceSeqState_nextAllocId (st : Pure.MallocngState) :
    (advanceSeqState st).nextAllocId = st.nextAllocId := by
  unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl

theorem advanceSeqState_to_allocMetaStateSepAt (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physB slotsB : Nat) :
    (mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).unmapSeq ∗
      mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).seq ∗
      ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      mallocCtxSeqRest (pl.atomAddr malloc_contextAtom.id) st ∗
      brkOwn st.brkStart st.brkCur ∗
      ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      physMem physB ∗
      vaSlotsAt vg slotsB) ⊢
    allocMetaStateSepAt vg pl (advanceSeqState st) physB slotsB := by
  have hrest := (mallocCtxSeqRest_advanceSeq (pl.atomAddr malloc_contextAtom.id) st).symm
  have hmc : st.mmapCounter = (advanceSeqState st).mmapCounter := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  have hbrk : brkOwn st.brkStart st.brkCur =
      brkOwn (advanceSeqState st).brkStart (advanceSeqState st).brkCur := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  have hpn : protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) =
      protNoneRange (advanceSeqState st).availMetaAreaBrk (4096 * (advanceSeqState st).availMetaAreas) := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  have hma : sepList (metaAreaSep st.secret) st.metaAreas =
      sepList (metaAreaSep (advanceSeqState st).secret) (advanceSeqState st).metaAreas := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  have hfm : sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx =
      sepList (freeMetaNodeSep (advanceSeqState st).freeMetaRing) (advanceSeqState st).freeMetaRing.zipIdx := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> rfl
  rw [hrest, hmc, hbrk, hpn, hma, hfm]
  unfold allocMetaStateSepAt
  rw [mallocCtxSep_eq_seqFields (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st)]
  sep_perm

theorem advanceSeqState_to_allocMetaStateSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (physB slotsB : Nat) :
    (mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).unmapSeq ∗
      mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).seq ∗
      ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      mallocCtxSeqRest (pl.atomAddr malloc_contextAtom.id) st ∗
      brkOwn st.brkStart st.brkCur ∗
      ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      physMem physB ∗
      vaSlots slotsB) ⊢
    allocMetaStateSep pl (advanceSeqState st) physB slotsB := by
  simpa [vaSlotsAt_gib64, allocMetaStateSepAt_gib64] using
    advanceSeqState_to_allocMetaStateSepAt .gib64 pl st physB slotsB

private theorem mmap63_unmapSeqSep_eq_range (ctxAddr : BitVec 64) (unmapSeq : List (BitVec 8)) :
    mmap63_unmapSeqSep ctxAddr unmapSeq =
      sepRangeFrom (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
        [unmapSeq.getD i 0#8]) 0 32 := by
  unfold mmap63_unmapSeqSep
  exact (sepRangeFrom_zero_eq_sepList _ 32).symm

private theorem mmap63_unmapSeqSep_zero_eq_range (ctxAddr : BitVec 64) :
    sepRangeFrom (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full [0#8]) 0 32 =
      mmap63_unmapSeqSep ctxAddr (List.replicate 32 0#8) := by
  have hrep0 : ∀ n k, (List.replicate n (0#8 : BitVec 8)).getD k 0#8 = 0#8 := by
    intro n; induction n with
    | zero => intro k; rfl
    | succ n ih => intro k; cases k with | zero => rfl | succ k => exact ih k
  have hgetd0 : (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full [0#8]) =
      (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
        [(List.replicate 32 (0#8 : BitVec 8)).getD i 0#8]) := by
    funext i; rw [hrep0 32 i]
  rw [sepRangeFrom_zero_eq_sepList, hgetd0]
  unfold mmap63_unmapSeqSep; rfl

/-- V4 `BLK 26 -> 27 / (31 -> 32 -> 33) -> 28`: advances `ctx.seq` (zeroing `ctx.unmap_seq[0..31]`
    on wrap from `0xff` to `1`) and arrives at `BLK 28` with `[x19, x20, x21, x24, ctxPage]`. -/
theorem step_seq_advance_blk26 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState} {F : SepProp}
    {x19 x20 x21 x24 : BitVec 64}
    (henv : MallocImplEnvOk pl envCtx)
    (hcont :
      (mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).unmapSeq ∗
        mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) (advanceSeqState st).seq ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 28
        [.int .w64 x20,
         .int .w64 x19,
         .int .w64 x21,
         .int .w64 x24,
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)]) :
    (mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) st.unmapSeq ∗
      mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) st.seq ∗ F) ⊢
    miWp envCtx cfg ab post tailPost onExit 26
      [.int .w64 x20, .int .w64 x19, .int .w64 x21, .int .w64 x24] := by
  have hctx_sym : envCtx.symAddr miSymMallocContext = pl.atomAddr malloc_contextAtom.id := henv.symCtx
  have hctx_add : (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) +
      (pl.atomAddr malloc_contextAtom.id &&& 0xfff#64) = pl.atomAddr malloc_contextAtom.id :=
    bv64_add_page_lo12 _
  have hcond_eq := mmap_seq_u32_eq_ff_iff st.seq
  have hinc8 := mmap_seq_inc8 st.seq
  have hseq_def : ∀ s, mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) s =
      ptsToU8 (pl.atomAddr malloc_contextAtom.id + 0x390#64) .full s := by
    intro s; unfold mmap63_seqByteSep ptsToU8; rfl
  wp_erased_enter_l2
  mi_v4_pures
  let rSeq : SepProp := mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) st.unmapSeq ∗ F
  refine Entails.trans (Q := ptsToU8 (pl.atomAddr malloc_contextAtom.id + 0x390#64) .full st.seq ∗ rSeq)
    (by rw [hseq_def st.seq]; unfold rSeq; sep_perm) ?_
  refine wpOps_load_u8_erased (P := rSeq) (addr := pl.atomAddr malloc_contextAtom.id + 0x390#64)
    (by simp only [mi_envGet_zero, hctx_sym, hctx_add]) ?_
  mi_v4_pures
  apply wpOps_nil_erased
  cases hff : st.seq == 0xff#8
  · -- False: BLK 27 (`seq := seq + 1`) -> BLK 28
    refine wpTerm_condBr_eq (c := false)
      (by simp only [mi_envGet_zero, hcond_eq, hff])
      rfl
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hctx_sym, hctx_add]; rfl) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    mi_v4_pures
    refine wpOps_store_u8_erased (P := rSeq) (addr := pl.atomAddr malloc_contextAtom.id + 0x390#64)
      rfl rfl ?_
    apply wpOps_nil_erased
    refine mi_wpTerm_br_eq (by
      simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
    refine Entails.trans ?_ hcont
    unfold advanceSeqState rSeq
    rw [hff]
    dsimp only
    rw [hseq_def (st.seq + 1#8), hinc8]
    sep_perm
  · -- True: BLK 31 -> BLK 32 loop -> BLK 33 (`seq := 1`) -> BLK 28
    refine wpTerm_condBr_eq (c := true)
      (by simp only [mi_envGet_zero, hcond_eq, hff])
      (by simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero, hctx_sym, hctx_add]; rfl)
      rfl ?_
    simp only [↓reduceIte]
    wp_erased_enter_l2
    mi_v4_pures
    apply wpOps_nil_erased
    refine mi_wpTerm_br_eq (by
      simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
    refine Entails.trans (Q :=
      sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
          BitVec.ofNat 64 (0x350 + i)) .full [st.unmapSeq.getD i 0#8]) 0 32 ∗
        (ptsToU8 (pl.atomAddr malloc_contextAtom.id + 0x390#64) .full st.seq ∗ F))
      (by unfold rSeq; rw [mmap63_unmapSeqSep_eq_range]; sep_perm) ?_
    refine step_zero_unmap_seq_blk32 (unmapSeq := st.unmapSeq) 31 0 rfl
      (F := ptsToU8 (pl.atomAddr malloc_contextAtom.id + 0x390#64) .full st.seq ∗ F) ?_
    wp_erased_enter_l2
    mi_v4_pures
    let r33 : SepProp :=
      sepRangeFrom (fun i => ptsTo (pl.atomAddr malloc_contextAtom.id +
          BitVec.ofNat 64 (0x350 + i)) .full [0#8]) 0 32 ∗ F
    refine Entails.trans (Q := ptsToU8 (pl.atomAddr malloc_contextAtom.id + 0x390#64) .full st.seq ∗ r33)
      (by unfold r33; sep_perm) ?_
    refine wpOps_store_u8_erased (P := r33) (addr := pl.atomAddr malloc_contextAtom.id + 0x390#64)
      (by simp only [mi_envGet_succ, mi_envGet_zero, hctx_sym, hctx_add]) rfl ?_
    apply wpOps_nil_erased
    refine mi_wpTerm_br_eq (by
      simp only [envGetList, List.map, mi_envGet_succ, mi_envGet_zero]; rfl) ?_
    refine Entails.trans ?_ hcont
    unfold advanceSeqState r33
    rw [hff]
    dsimp only
    rw [mmap63_unmapSeqSep_zero_eq_range, hseq_def 1#8]
    sep_perm

/-! ## 4. Zero-Page Slicing Into `sc = 63` `groupSep` Components -/

private theorem ptsTo_zero_to_uninit (addr : BitVec 64) (n : Nat) :
    ptsTo addr .full (List.replicate n 0#8) ⊢ |==> ptsToUninit addr n := by
  simpa only [List.length_replicate] using ptsTo_uninit_of_full addr (List.replicate n 0#8)

theorem mmap63_sep_apply_left {A A' R Q : SepProp} (h : A ⊢ A') (hrest : (A' ∗ R) ⊢ Q) :
    (A ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono_left R h) hrest

theorem mmap63_bupd_sep_left {P P' Q : SepProp} (h : P ⊢ |==> P') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q) :=
  Entails.trans (sepConj_mono_left Q h) (bupd_frame_r P' Q)

theorem mmap63_bupd_sep_right {P Q Q' : SepProp} (h : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P ∗ Q') :=
  Entails.trans (sepConj_mono_right P h) (bupd_frame_l P Q')

theorem mmap63_bupd_sep_both {P P' Q Q' : SepProp}
    (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj P' Q')

theorem mmap63_zero_page_to_slices_zero (grpAddr : BitVec 64) (mapPages : Nat)
    (hmp : 1 ≤ mapPages)
    (hva : grpAddr.toNat + mapPages * 4096 ≤ USER_VA_LIMIT) :
    ptsTo grpAddr .full (List.replicate (mapPages * 4096) 0#8) ⊢
      |==> (ptsToUninit grpAddr 8 ∗
            ptsTo (grpAddr + 8#64) .full [0#8] ∗
            ptsToUninit (grpAddr + 9#64) 3 ∗
            ptsTo (grpAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
            ptsTo (grpAddr + 16#64) .full (List.replicate (mapPages * 4096 - 20) 0#8) ∗
            ptsTo (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) .full [0#8] ∗
            ptsToUninit (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) + 1#64) 3) := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hlen_eq : mapPages * 4096 = 8 + (1 + (3 + (4 + ((mapPages * 4096 - 20) + (1 + 3))))) := by
    omega
  conv => lhs; rw [hlen_eq]
  rw [ptsTo_zero_split grpAddr 8 _ (by omega)]
  rw [ptsTo_zero_split (grpAddr + BitVec.ofNat 64 8) 1 _ (by bv_omega)]
  rw [show (grpAddr + BitVec.ofNat 64 8) + BitVec.ofNat 64 1 = grpAddr + 9#64 by bv_omega]
  rw [ptsTo_zero_split (grpAddr + 9#64) 3 _ (by bv_omega)]
  rw [show (grpAddr + 9#64) + BitVec.ofNat 64 3 = grpAddr + 12#64 by bv_omega]
  rw [ptsTo_zero_split (grpAddr + 12#64) 4 _ (by bv_omega)]
  rw [show (grpAddr + 12#64) + BitVec.ofNat 64 4 = grpAddr + 16#64 by bv_omega]
  rw [ptsTo_zero_split (grpAddr + 16#64) (mapPages * 4096 - 20) (1 + 3) (by bv_omega)]
  have hend_eq : (grpAddr + 16#64) + BitVec.ofNat 64 (mapPages * 4096 - 20) =
      grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) := by bv_omega
  rw [hend_eq]
  rw [ptsTo_zero_split (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) 1 3 (by bv_omega)]
  have h1 : List.replicate 1 (0#8 : BitVec 8) = [0#8] := rfl
  have h4 : List.replicate 4 (0#8 : BitVec 8) = [0#8, 0#8] ++ leBytes16 0#16 := rfl
  have hb8 : grpAddr + BitVec.ofNat 64 8 = grpAddr + 8#64 := rfl
  have hb1 : BitVec.ofNat 64 1 = 1#64 := rfl
  rw [hb8, hb1, h1, h4]
  exact mmap63_bupd_sep_both (ptsTo_zero_to_uninit _ 8)
    (mmap63_bupd_sep_right (mmap63_bupd_sep_both (ptsTo_zero_to_uninit _ 3)
      (mmap63_bupd_sep_right (mmap63_bupd_sep_right
        (mmap63_bupd_sep_right (ptsTo_zero_to_uninit _ 3))))))

theorem mmap63_zero_page_to_slices (grpAddr : BitVec 64) (mapPages : Nat)
    (hmp : 1 ≤ mapPages)
    (hva : grpAddr.toNat + mapPages * 4096 ≤ USER_VA_LIMIT) :
    ptsTo grpAddr .full (List.replicate (mapPages * 4096) 0#8) ⊢
      |==> (ptsToUninit grpAddr 8 ∗
            ptsTo (grpAddr + 8#64) .full [0#8] ∗
            ptsToUninit (grpAddr + 9#64) 3 ∗
            ptsTo (grpAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
            ptsToUninit (grpAddr + 16#64) (mapPages * 4096 - 20) ∗
            ptsTo (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) .full [0#8] ∗
            ptsToUninit (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) + 1#64) 3) :=
  Entails.trans (mmap63_zero_page_to_slices_zero grpAddr mapPages hmp hva)
    (Entails.trans
      (bupd_mono (mmap63_bupd_sep_right (mmap63_bupd_sep_right (mmap63_bupd_sep_right
        (mmap63_bupd_sep_right (mmap63_bupd_sep_left (ptsTo_zero_to_uninit _ _)))))))
      (Entails.of_eq (bupd_trans _)))

end VerifiedLibraries.Mallocng

end
