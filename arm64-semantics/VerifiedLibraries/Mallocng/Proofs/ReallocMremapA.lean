/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import ProofLib.Core.V4.Core.IR

/-!
# `__libc_realloc` `MMAP_SC` Relocatable-Slice `mremap` Contract & Pure Helpers (`ReallocMremapA`)

Provides:
1. `RelocatableSlice`, `mmapPrefixAt`, and `mmapOldSuffixAt` for materializing/relocating `MMAP_SC`
   group slices across `__mremap(MREMAP_MAYMOVE)`.
2. `mremapMmapPrefixSpecAt` and `mremapMmapPrefix_ok_at`: wraps `deps.mremap_maymove_vma_large_ok`
   into an `AbiCallOk` contract operating directly on `mmapPrefixAt` / `mmapOldSuffixAt` so the
   V4 `blk 53` call site needs zero post-call `|==>` or slice materialization.
3. Pure bitfield, alignment, and budget helpers for `blk 45 .. blk 53`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open VerifiedLibraries.MuslRust

/-! ## 1. Compositional Slice Materialization & Relocation -/

public theorem bupd_left_mr {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono_left R h) (bupd_frame_r Q R)

public theorem bupd_both_mr {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

/-- A `len`-byte spatial predicate `P : BitVec 64 → SepProp` that can be materialized into a
    single `ptsTo base .full bs` (`bs.length = len`) via `Reaches.materialize_uninit` and
    reconstructed at any base `b'` (`b'.toNat + len ≤ 2 ^ 64`) via `|==>`. -/
public structure RelocatableSlice (onExit : ProcessOutcome → Prop)
    (P : BitVec 64 → SepProp) (len : Nat) : Prop where
  run : ∀ {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp},
    ∀ base : BitVec 64, base.toNat + len ≤ 2 ^ 64 →
      (∀ bs : List (BitVec 8), bs.length = len →
        (∀ b' : BitVec 64, b'.toNat + len ≤ 2 ^ 64 → ptsTo b' .full bs ⊢ |==> P b') →
        Reaches onExit pc (ptsTo base .full bs ∗ R) post) →
      Reaches onExit pc (P base ∗ R) post

private theorem relocatable_emp {onExit : ProcessOutcome → Prop} :
    RelocatableSlice onExit (fun _ => emp) 0 := by
  constructor; intro pc R post base _ hk
  have hnil : ∀ b : BitVec 64, ptsTo b .full ([] : List (BitVec 8)) = emp := fun b => ptsTo_nil b .full
  rw [← hnil base]
  exact hk [] rfl fun b' _ => by rw [hnil b']; exact bupd_intro emp

private theorem relocatable_ptsTo {onExit : ProcessOutcome → Prop} (bs0 : List (BitVec 8)) :
    RelocatableSlice onExit (fun b => ptsTo b .full bs0) bs0.length := by
  constructor; intro pc R post base _ hk
  exact hk bs0 rfl fun b' _ => bupd_intro _

private theorem relocatable_uninit {onExit : ProcessOutcome → Prop} (n : Nat) :
    RelocatableSlice onExit (fun b => ptsToUninit b n) n := by
  constructor; intro pc R post base _ hk
  exact AtomSep.Reaches.materialize_uninit base n fun bs hbs =>
    hk bs hbs fun b' _ => hbs ▸ ptsTo_uninit_of_full b' bs

private theorem relocatable_congr {onExit : ProcessOutcome → Prop}
    {P Q : BitVec 64 → SepProp} {len : Nat}
    (hP : RelocatableSlice onExit P len)
    (heq : ∀ b : BitVec 64, b.toNat + len ≤ 2 ^ 64 → P b = Q b) :
    RelocatableSlice onExit Q len := by
  constructor; intro pc R post base hbase hk
  rw [← heq base hbase]
  exact hP.run base hbase fun bs hbs hrec =>
    hk bs hbs fun b' hb' => heq b' hb' ▸ hrec b' hb'

private theorem relocatable_append {onExit : ProcessOutcome → Prop}
    {P1 P2 : BitVec 64 → SepProp} {n1 n2 : Nat}
    (h1 : RelocatableSlice onExit P1 n1) (h2 : RelocatableSlice onExit P2 n2) :
    RelocatableSlice onExit (fun b => P1 b ∗ P2 (b + BitVec.ofNat 64 n1)) (n1 + n2) := by
  constructor; intro pc R post base hbase hk
  have hb1 : base.toNat + n1 ≤ 2 ^ 64 := by omega
  have hb2 : (base + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; have := (base + BitVec.ofNat 64 n1).isLt; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + n1 < 2 ^ 64)]; omega
  refine Reaches.mono_pre (show (P1 base ∗ P2 (base + BitVec.ofNat 64 n1)) ∗ R ⊢
    P1 base ∗ (P2 (base + BitVec.ofNat 64 n1) ∗ R) by sep_frame) ?_
  refine h1.run base hb1 fun bs1 hbs1 hrec1 => ?_
  refine Reaches.mono_pre (show ptsTo base .full bs1 ∗ (P2 (base + BitVec.ofNat 64 n1) ∗ R) ⊢
    P2 (base + BitVec.ofNat 64 n1) ∗ (ptsTo base .full bs1 ∗ R) by sep_frame) ?_
  refine h2.run (base + BitVec.ofNat 64 n1) hb2 fun bs2 hbs2 hrec2 => ?_
  have hap : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have hjoin : ptsTo (base + BitVec.ofNat 64 n1) .full bs2 ∗ (ptsTo base .full bs1 ∗ R) ⊢
      ptsTo base .full (bs1 ++ bs2) ∗ R := by
    rw [ptsTo_append hap, hbs1]; sep_frame
  refine Reaches.mono_pre hjoin (hk (bs1 ++ bs2) (by simp [hbs1, hbs2]) fun b' hb' => ?_)
  have hb'1 : b'.toNat + n1 ≤ 2 ^ 64 := by omega
  have hb'2 : (b' + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; have := (b' + BitVec.ofNat 64 n1).isLt; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b'.toNat + n1 < 2 ^ 64)]; omega
  rw [ptsTo_append hap, hbs1]
  exact bupd_both_mr (hrec1 b' hb'1) (hrec2 (b' + BitVec.ofNat 64 n1) hb'2)

@[expose] public def mmapPrefixAt (metaAddr : BitVec 64) (activeByte : BitVec 8)
    (remSlack off : Nat) (bs : List (BitVec 8)) (b : BitVec 64) : SepProp :=
  ptsToU64 b .full metaAddr ∗
  ptsTo (b + 8#64) .full [activeByte] ∗
  ptsToUninit (b + 9#64) 3 ∗
  activeSlotOuterPrefixSep (b + 16#64) off ∗
  ptsTo ((b + 16#64 + BitVec.ofNat 64 (16 * off)) - 4#64) .full (Pure.ibHeaderBytes 0 remSlack off) ∗
  ptsTo (b + 16#64 + BitVec.ofNat 64 (16 * off)) .full bs

private theorem relocatable_mmapPrefixAt {onExit : ProcessOutcome → Prop}
    (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off : Nat) (bs : List (BitVec 8)) :
    RelocatableSlice onExit (mmapPrefixAt metaAddr activeByte remSlack off bs)
      (16 + 16 * off + bs.length) := by
  have hhdr : RelocatableSlice onExit
      (fun b => ptsToU64 b .full metaAddr ∗ ptsTo (b + 8#64) .full [activeByte] ∗
        ptsToUninit (b + 9#64) 3) 12 := by
    refine relocatable_congr
      (relocatable_append (relocatable_append (relocatable_ptsTo (leBytes64 metaAddr))
        (relocatable_ptsTo [activeByte])) (relocatable_uninit 3)) fun b _ => ?_
    dsimp only [ptsToU64, leBytes64, List.length]
    have h81 : (8#64 : BitVec 64) + 1#64 = 9#64 := rfl
    change (ptsTo b .full (leBytes64 metaAddr) ∗ ptsTo (b + 8#64) .full [activeByte]) ∗
      ptsToUninit (b + (8#64 + 1#64)) 3 = _
    rw [h81]; exact Entails.antisymm (by sep_frame) (by sep_frame)
  have houter : RelocatableSlice onExit (fun b12 => activeSlotOuterPrefixSep (b12 + 4#64) off)
      (16 * off) := by
    by_cases hoff0 : off = 0
    · subst hoff0
      refine relocatable_congr relocatable_emp fun b12 _ => ?_
      unfold activeSlotOuterPrefixSep; simp
    · have hlen4 : ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)).length = 4 := by simp [leBytes16]
      have h1 : RelocatableSlice onExit
          (fun b12 => ptsTo b12 .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) ∗
            ptsToUninit (b12 + 4#64) (16 * off - 4)) (4 + (16 * off - 4)) := by
        have := relocatable_append (onExit := onExit)
          (relocatable_ptsTo ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)))
          (relocatable_uninit (16 * off - 4))
        simpa only [hlen4] using this
      rw [show 16 * off = 4 + (16 * off - 4) by omega]
      refine relocatable_congr h1 fun b12 _ => ?_
      unfold activeSlotOuterPrefixSep
      simp only [beq_false_of_ne hoff0, Bool.false_eq_true, ↓reduceIte]
      have : (b12 + 4#64) - 4#64 = b12 := by bv_omega
      rw [this]
  have hib : RelocatableSlice onExit
      (fun bIb => ptsTo bIb .full (Pure.ibHeaderBytes 0 remSlack off) ∗
        ptsTo (bIb + 4#64) .full bs) (4 + bs.length) := by
    have hlen_ib : (Pure.ibHeaderBytes 0 remSlack off).length = 4 := by
      unfold Pure.ibHeaderBytes; simp [leBytes16]
    have := relocatable_append (onExit := onExit)
      (relocatable_ptsTo (Pure.ibHeaderBytes 0 remSlack off))
      (relocatable_ptsTo bs)
    simpa only [hlen_ib] using this
  have htot := relocatable_append (relocatable_append hhdr houter) hib
  rw [show 16 + 16 * off + bs.length = (12 + 16 * off) + (4 + bs.length) by omega]
  refine relocatable_congr htot fun b _ => ?_
  unfold mmapPrefixAt
  have ha1 : (b + 12#64) + 4#64 = b + 16#64 := by bv_omega
  have ha2 : b + BitVec.ofNat 64 (12 + 16 * off) = (b + 16#64 + BitVec.ofNat 64 (16 * off)) - 4#64 := by
    rw [BitVec.ofNat_add]; bv_omega
  have ha3 : ((b + 16#64 + BitVec.ofNat 64 (16 * off)) - 4#64) + 4#64 =
      b + 16#64 + BitVec.ofNat 64 (16 * off) := by bv_omega
  change ((ptsToU64 b .full metaAddr ∗ ptsTo (b + 8#64) .full [activeByte] ∗ ptsToUninit (b + 9#64) 3) ∗
    activeSlotOuterPrefixSep ((b + 12#64) + 4#64) off) ∗
    (ptsTo (b + BitVec.ofNat 64 (12 + 16 * off)) .full (Pure.ibHeaderBytes 0 remSlack off) ∗
      ptsTo ((b + BitVec.ofNat 64 (12 + 16 * off)) + 4#64) .full bs) = _
  rw [ha1, ha2, ha3]; exact Entails.antisymm (by sep_frame) (by sep_frame)

private theorem relocatable_activeSlotSuffix {onExit : ProcessOutcome → Prop} (remSlack : Nat) :
    RelocatableSlice onExit
      (fun pEnd => activeSlotSuffixSep pEnd (pEnd + BitVec.ofNat 64 remSlack) remSlack) remSlack := by
  by_cases hr0 : remSlack = 0
  · subst hr0
    refine relocatable_congr relocatable_emp fun pEnd _ => ?_
    unfold activeSlotSuffixSep; simp
  · by_cases hr4 : remSlack ≤ 4
    · have h1 := relocatable_append (onExit := onExit)
        (relocatable_ptsTo [0#8]) (relocatable_uninit (remSlack - 1))
      rw [show remSlack = 1 + (remSlack - 1) by omega]
      refine relocatable_congr h1 fun pEnd _ => ?_
      unfold activeSlotSuffixSep
      have : ¬(1 + (remSlack - 1) == 0) = true := by simp
      have hle : 1 + (remSlack - 1) ≤ 4 := by omega
      simp [this, hle]
    · by_cases hr5 : remSlack = 5
      · subst hr5
        have hlen5 : ([0#8] ++ leBytes32 5#32).length = 5 := by simp [leBytes32]
        have h5 := hlen5 ▸ relocatable_ptsTo (onExit := onExit) ([0#8] ++ leBytes32 5#32)
        refine relocatable_congr h5 fun pEnd _ => ?_
        have hp5 : pEnd + 5#64 - 5#64 = pEnd := by bv_omega
        unfold activeSlotSuffixSep; simp [hp5]
      · have hlen5 : ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack)).length = 5 := by simp [leBytes32]
        have h6 := relocatable_append (onExit := onExit)
          (relocatable_append (onExit := onExit) (relocatable_ptsTo [0#8]) (relocatable_uninit (remSlack - 6)))
          (hlen5 ▸ relocatable_ptsTo (onExit := onExit) ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack)))
        have hlen_eq : (1 + (remSlack - 6)) + 5 = remSlack := by omega
        rw [← hlen_eq]
        refine relocatable_congr h6 fun pEnd _ => ?_
        rw [hlen_eq]; unfold activeSlotSuffixSep
        simp only [beq_false_of_ne hr0, hr4, beq_false_of_ne hr5, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton]
        have ha : pEnd + BitVec.ofNat 64 (1 + (remSlack - 6)) =
            (pEnd + BitVec.ofNat 64 remSlack) - 5#64 := by
          have hsub : 1 + (remSlack - 6) + 5 = remSlack := by omega
          conv => rhs; rw [← hsub, BitVec.ofNat_add]
          bv_omega
        rw [ha]; exact Entails.antisymm (by sep_frame) (by sep_frame)

@[expose] public def mmapOldSuffixAt (uninitReq remSlack : Nat) (bSuf : BitVec 64) : SepProp :=
  ptsToUninit bSuf uninitReq ∗
  activeSlotSuffixSep (bSuf + BitVec.ofNat 64 uninitReq)
    (bSuf + BitVec.ofNat 64 (uninitReq + remSlack)) remSlack ∗
  ptsTo (bSuf + BitVec.ofNat 64 (uninitReq + remSlack)) .full [0#8] ∗
  ptsToUninit (bSuf + BitVec.ofNat 64 (uninitReq + remSlack) + 1#64) 3

private theorem relocatable_mmapOldSuffixAt {onExit : ProcessOutcome → Prop} (uninitReq remSlack : Nat) :
    RelocatableSlice onExit (mmapOldSuffixAt uninitReq remSlack) (uninitReq + remSlack + 4) := by
  have htail4 : RelocatableSlice onExit
      (fun e => ptsTo e .full [0#8] ∗ ptsToUninit (e + 1#64) 3) 4 :=
    relocatable_append (relocatable_ptsTo [0#8]) (relocatable_uninit 3)
  have htot := relocatable_append
    (relocatable_append (relocatable_uninit uninitReq) (relocatable_activeSlotSuffix remSlack)) htail4
  refine relocatable_congr htot fun bSuf _ => ?_
  unfold mmapOldSuffixAt
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Entails.antisymm (by sep_frame) (by sep_frame)

/-! ## 2. `AbiCallOk` Wrapper for `__mremap` over `mmapPrefixAt` + `mmapOldSuffixAt` -/

/-- `AbiSpec` for `__mremap(base, oldLen, newLen, MREMAP_MAYMOVE)` operating directly on
    `mmapPrefixAt` + `mmapOldSuffixAt` so V4 `blk 53` requires zero post-call materialization. -/
@[expose] public def mremapMmapPrefixSpecAt (vg : VaGranularity) (metaAddr : BitVec 64)
    (activeByte : BitVec 8) (remSlack off uninitReq kRem : Nat)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    let delta := vmaTokenSlotCost vg newPg - vmaTokenSlotCost vg oldPg
    let prefLen := 16 + 16 * off + bs.length
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      oldPg ≤ newPg ∧ newPg ≤ vg.maxLargeVmaBytes ∧
      2 ≤ kRem + delta ∧ vg.largeMmapReserve newPg ≤ kRem + delta ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      prefLen + (uninitReq + remSlack + 4) = oldPg ∧
      rb.x3.truncate 32 = 1#32⌝ ∗
    mmapPrefixAt metaAddr activeByte remSlack off bs rb.x0 ∗
    mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
    anonRange rb.x0 oldPg ∗
    vmaTokenAt vg rb.x0 oldPg ∗
    physMem (newPg - oldPg) ∗
    vaSlotsAt vg (kRem + delta) ∗
    ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    let delta := vmaTokenSlotCost vg newPg - vmaTokenSlotCost vg oldPg
    let prefLen := 16 + 16 * off + bs.length
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧ rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      mmapPrefixAt metaAddr activeByte remSlack off bs rb'.x0 ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 prefLen) (newPg - prefLen) ∗
      anonRange rb'.x0 newPg ∗
      vmaTokenAt vg rb'.x0 newPg ∗
      vaSlotsAt vg kRem) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      mmapPrefixAt metaAddr activeByte remSlack off bs rb.x0 ∗
      mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
      anonRange rb.x0 oldPg ∗
      vmaTokenAt vg rb.x0 oldPg ∗
      physMem (newPg - oldPg) ∗
      vaSlotsAt vg (kRem + delta)))

/-- Proves `AbiCallOk` for `mremapMmapPrefixSpecAt` directly from `deps.mremap_maymove_vma_large_ok`
    using `RelocatableSlice` + `Reaches.bupd_post` (zero machine stepping). -/
public theorem mremapMmapPrefix_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off uninitReq kRem : Nat)
    (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "__mremap") ctx
      (mremapMmapPrefixSpecAt vg metaAddr activeByte remSlack off uninitReq kRem bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [mremapMmapPrefixSpecAt]
  let oldPg := Arm64.pageAlignUp rb.x1.toNat
  let newPg := Arm64.pageAlignUp rb.x2.toNat
  let delta := vmaTokenSlotCost vg newPg - vmaTokenSlotCost vg oldPg
  let prefLen := 16 + 16 * off + bs.length
  let sufLen := uninitReq + remSlack + 4
  refine Reaches.assert_pure
    (φ := rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      oldPg ≤ newPg ∧ newPg ≤ vg.maxLargeVmaBytes ∧
      2 ≤ kRem + delta ∧ vg.largeMmapReserve newPg ≤ kRem + delta ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧ prefLen + sufLen = oldPg ∧ rb.x3.truncate 32 = 1#32)
    (by sep_frame) ?_
  rintro ⟨hbase_pg, hx1_pos, hx2_pos, hle_pg, hnew_vma, hk2, hres_le, hbase_va, hlen_tot, hx3_1⟩
  have hva_lt64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hbase_pref : rb.x0.toNat + prefLen ≤ 2 ^ 64 := by omega
  have hbSuf_bnd : (rb.x0 + BitVec.ofNat 64 prefLen).toNat + sufLen ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prefLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : rb.x0.toNat + prefLen < 2 ^ 64)]; omega
  refine Reaches.mono_pre (show _ ⊢ mmapPrefixAt metaAddr activeByte remSlack off bs rb.x0 ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
        mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
        anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗
        physMem (newPg - oldPg) ∗ vaSlotsAt vg (kRem + delta) ∗ ErrnoOwn) by sep_frame) ?_
  refine (relocatable_mmapPrefixAt metaAddr activeByte remSlack off bs).run rb.x0 hbase_pref
    fun bsPref hbsPref hrecPref => ?_
  refine Reaches.mono_pre (show _ ⊢ mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗ ptsTo rb.x0 .full bsPref ∗
        anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗
        physMem (newPg - oldPg) ∗ vaSlotsAt vg (kRem + delta) ∗ ErrnoOwn) by sep_frame) ?_
  refine (relocatable_mmapOldSuffixAt uninitReq remSlack).run (rb.x0 + BitVec.ofNat 64 prefLen) hbSuf_bnd
    fun bsSuf hbsSuf hrecSuf => ?_
  let fullBs := bsPref ++ bsSuf
  have hfull_len : fullBs.length = oldPg := by simp [fullBs, hbsPref, hbsSuf]; exact hlen_tot
  have hap_full : bsPref.length + bsSuf.length ≤ 2 ^ 64 := by omega
  have hjoin_full : (ptsTo rb.x0 .full bsPref ∗ ptsTo (rb.x0 + BitVec.ofNat 64 prefLen) .full bsSuf) =
      ptsTo rb.x0 .full fullBs := by
    dsimp only [fullBs]; rw [ptsTo_append hap_full, hbsPref]
  have hok_mr := AbiCallOk.mono_ctx hdeps (deps.mremap_maymove_vma_large_ok fullBs kRem)
  rw [hpl.sym_mremap_alias]
  have hcall := hok_mr rb 144 hsp (Nat.le_refl _)
  refine Reaches.bupd_post (Reaches.conseq ?_ (fun pc' => ?_) hcall)
  · dsimp only [mremapMaymoveVmaLargeSpecAt]
    have hp' : rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
        oldPg ≤ newPg ∧ newPg ≤ vg.maxLargeVmaBytes ∧
        2 ≤ kRem + delta ∧ vg.largeMmapReserve newPg ≤ kRem + delta ∧
        rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧ oldPg ≤ oldPg ∧ rb.x3.truncate 32 = 1#32 :=
      ⟨hbase_pg, hx1_pos, hx2_pos, hle_pg, hnew_vma, hk2, hres_le, hbase_va, Nat.le_refl _, hx3_1⟩
    rw [hfull_len, Nat.sub_self, ptsToUninit_zero, ← hjoin_full]
    sep_frame
  · -- Postcondition conversion under `|==>`
    dsimp only [mremapMaymoveVmaLargeSpecAt]
    rw [hfull_len]
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine sepExists_elim fun rb'_reg => ?_
    refine pure_sepConj_elim_left fun hcs => ?_
    refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn) ∗
      ((⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
          rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
        ptsTo rb'_reg.x0 .full fullBs ∗
        ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 oldPg) (newPg - oldPg) ∗
        anonRange rb'_reg.x0 newPg ∗ vmaTokenAt vg rb'_reg.x0 newPg ∗ vaSlotsAt vg kRem) ∨ₛ
       (⌜rb'_reg.x0 = -1#64⌝ ∗
        ptsTo rb.x0 .full fullBs ∗ ptsToUninit (rb.x0 + BitVec.ofNat 64 oldPg) (oldPg - oldPg) ∗
        anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗
        physMem (newPg - oldPg) ∗ vaSlotsAt vg (kRem + delta))) by sep_frame) ?_
    rw [sepOr_sepConj_right]
    refine sepOr_elim ?_ ?_
    · -- Success branch
      refine Entails.trans (show _ ⊢ ⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
          rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
        ((ptsTo rb'_reg.x0 .full fullBs ∗ ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 oldPg) (newPg - oldPg)) ∗
         (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
          anonRange rb'_reg.x0 newPg ∗ vmaTokenAt vg rb'_reg.x0 newPg ∗ vaSlotsAt vg kRem)) by sep_frame) ?_
      refine pure_sepConj_elim_left fun ⟨hne1, hmin, hpg, hva⟩ => ?_
      have hnb_pref : rb'_reg.x0.toNat + prefLen ≤ 2 ^ 64 := by omega
      have hsplit_nb : ptsTo rb'_reg.x0 .full fullBs =
          (ptsTo rb'_reg.x0 .full bsPref ∗ ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full bsSuf) := by
        dsimp only [fullBs]; rw [ptsTo_append hap_full, hbsPref]
      have hdemote :
          (ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full bsSuf ∗
            ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 oldPg) (newPg - oldPg)) ⊢
          |==> ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (newPg - prefLen) := by
        have hu1 : ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full bsSuf ⊢
            |==> ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) sufLen := by
          dsimp only [sufLen]; rw [← hbsSuf]; exact ptsTo_uninit_of_full _ _
        have ha : (rb'_reg.x0 + BitVec.ofNat 64 prefLen) + BitVec.ofNat 64 sufLen =
            rb'_reg.x0 + BitVec.ofNat 64 oldPg := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, hlen_tot]
        refine Entails.trans (bupd_left_mr hu1) (bupd_mono ?_)
        rw [← ha, ← ptsToUninit_add (by omega : sufLen + (newPg - oldPg) ≤ 2 ^ 64),
          show sufLen + (newPg - oldPg) = newPg - prefLen by omega]
        exact Entails.rfl
      have hboth := bupd_both_mr (hrecPref rb'_reg.x0 hnb_pref) hdemote
      rw [hsplit_nb]
      refine Entails.trans (show _ ⊢ ((ptsTo rb'_reg.x0 .full bsPref ∗
          (ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full bsSuf ∗
            ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 oldPg) (newPg - oldPg))) ∗
          (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
            anonRange rb'_reg.x0 newPg ∗ vmaTokenAt vg rb'_reg.x0 newPg ∗ vaSlotsAt vg kRem)) by sep_frame) ?_
      refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
      refine pure_sepConj_intro_left hpc' ?_
      refine Entails.trans ?_ (sepExists_intro _ rb'_reg)
      refine pure_sepConj_intro_left hcs ?_
      refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn) ∗
        (⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
            rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
          mmapPrefixAt metaAddr activeByte remSlack off bs rb'_reg.x0 ∗
          ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (newPg - prefLen) ∗
          anonRange rb'_reg.x0 newPg ∗ vmaTokenAt vg rb'_reg.x0 newPg ∗ vaSlotsAt vg kRem) by
        have hp : rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
            rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT :=
          ⟨hne1, hmin, hpg, hva⟩
        sep_frame) ?_
      dsimp only [oldPg, newPg, delta, prefLen]
      simp only [sepConj_assoc]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _)))
    · -- `MAP_FAILED` branch
      refine Entails.trans (show _ ⊢ ⌜rb'_reg.x0 = -1#64⌝ ∗
        (ptsTo rb.x0 .full fullBs ∗
         (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 oldPg) (oldPg - oldPg) ∗
          anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗
          physMem (newPg - oldPg) ∗ vaSlotsAt vg (kRem + delta))) by sep_frame) ?_
      refine pure_sepConj_elim_left fun hneg1 => ?_
      rw [Nat.sub_self, ptsToUninit_zero, ← hjoin_full]
      have hboth := bupd_both_mr (hrecPref rb.x0 hbase_pref) (hrecSuf (rb.x0 + BitVec.ofNat 64 prefLen) hbSuf_bnd)
      refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
      refine pure_sepConj_intro_left hpc' ?_
      refine Entails.trans ?_ (sepExists_intro _ rb'_reg)
      refine pure_sepConj_intro_left hcs ?_
      refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn) ∗
        (⌜rb'_reg.x0 = -1#64⌝ ∗
          mmapPrefixAt metaAddr activeByte remSlack off bs rb.x0 ∗
          mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
          anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗
          physMem (newPg - oldPg) ∗ vaSlotsAt vg (kRem + delta)) by sep_frame) ?_
      dsimp only [oldPg, newPg, delta, prefLen]
      simp only [sepConj_assoc]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))

/-! ## 3. Pure Bitfield, Alignment, & Budget Helpers for `blk 45 .. blk 53` -/

public theorem bvInsertBits_packMetaFlags_pages {lastIdx sc oldPages newPages : Nat} {freeable : Bool}
    (_hnew52 : newPages < 2 ^ 52) :
    bvInsertBits 12 52 (Pure.packMetaFlags lastIdx freeable sc oldPages) (BitVec.ofNat 64 newPages) =
      Pure.packMetaFlags lastIdx freeable sc newPages := by
  unfold bvInsertBits Pure.packMetaFlags
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases hi12 : i < 12
  · simp [hi12]
  · have hm : (2 ^ 52 - 1).testBit (i - 12) = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    have hli : (lastIdx % 32).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : lastIdx % 32 < 2 ^ 12)
        (Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ i)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12)
          (Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ i)))
    have hsc6 : (sc % 64).testBit (i - 6) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : sc % 64 < 2 ^ 6)
        (Nat.pow_le_pow_right (by decide) (by omega : 6 ≤ i - 6)))
    simp [hi12, hm, hli, hfr, hsc6, show ¬(i < 6) by omega, show i - 12 < 64 by omega]

public theorem neg32_sxtw_mremap {slotEnd : BitVec 64} {n : Nat}
    (hn_lo : 1 ≤ n) (hn_hi : n < 4096) :
    slotEnd + ((0#32 - BitVec.ofNat 32 n).signExtend 64) = slotEnd - BitVec.ofNat 64 n :=
  neg32_sxtw_add hn_lo (by omega)

public theorem ibHeaderBytes0_split (ptr : BitVec 64) (remSlack off : Nat) :
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 remSlack off) =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
       ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off))) :=
  ibHeaderBytes_split_b3 ptr 0 remSlack off

public theorem ubfiz32_mremap_le4 {s : Nat} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    BitVec.truncate W.w8.bits
      ((BitVec.truncate W.w32.bits
        (BitVec.zeroExtend W.w64.bits
          ((BitVec.truncate W.w32.bits (BitVec.ofNat 64 s) &&& 7#32) <<<
            ((5#32 : BitVec 32).toNat % W.w32.bits)))) + 0#32) =
    Pure.ibHdrByte 0 s := by
  have hm5 : (5#32 : BitVec 32).toNat % W.w32.bits = 5 := by
    change (5#32 : BitVec 32).toNat % 32 = 5; decide
  rw [hm5]
  change BitVec.truncate 8
    (BitVec.truncate 32 (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 s) &&& 7#32) <<< 5)) + 0#32) = _
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, Pure.ibHdrByte, Pure.ibHdrTag5]

public theorem groupHdr_pull_activeByte (groupAddr metaAddr : BitVec 64) (activeIdx : Nat) (R : SepProp) :
    ((ptsToU64 groupAddr .full metaAddr ∗
      (∃ₛ activeByte : BitVec 8,
        ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32)⌝ ∗
        ptsTo (groupAddr + 8#64) .full [activeByte]) ∗
      ptsToUninit (groupAddr + 9#64) 3) ∗ R) ⊢
    ∃ₛ activeByte : BitVec 8,
      ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32)⌝ ∗
      (ptsToU64 groupAddr .full metaAddr ∗
       ptsTo (groupAddr + 8#64) .full [activeByte] ∗
       ptsToUninit (groupAddr + 9#64) 3 ∗ R) := by
  refine Entails.trans (show _ ⊢
    (∃ₛ activeByte : BitVec 8,
      ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (activeIdx % 32)⌝ ∗
      ptsTo (groupAddr + 8#64) .full [activeByte]) ∗
    (ptsToU64 groupAddr .full metaAddr ∗ ptsToUninit (groupAddr + 9#64) 3 ∗ R) by sep_frame) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun ab => by sep_frame

public theorem mmapSame_collapse_uninit {ptr slotEnd : BitVec 64} {bsLen oldReq remSlack off oldLen : Nat}
    (hlen_bs : bsLen ≤ oldReq) (hrem64 : remSlack ≤ 2 ^ 64)
    (ho64 : (oldReq - bsLen) + (remSlack + 4) ≤ 2 ^ 64)
    (hlen_eq : (oldReq - bsLen) + (remSlack + (1 + 3)) = oldLen - (16 + 16 * off + bsLen))
    (hpEnd_add : (ptr + BitVec.ofNat 64 oldReq) + BitVec.ofNat 64 remSlack = slotEnd) :
    (ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldReq - bsLen) ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) slotEnd remSlack ∗
      ptsTo slotEnd .full [0#8] ∗
      ptsToUninit (slotEnd + 1#64) 3) ⊢
    |==> ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldLen - (16 + 16 * off + bsLen)) := by
  have hc1 := activeSlotSuffixSep_to_uninit (ptr + BitVec.ofNat 64 oldReq) slotEnd hrem64 hpEnd_add
  have hc2 : ptsTo slotEnd .full [0#8] ⊢ |==> ptsToUninit slotEnd 1 := ptsTo_uninit_of_full slotEnd [0#8]
  have hboth := bupd_both_mr hc1 hc2
  refine Entails.trans (show _ ⊢
    (activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) slotEnd remSlack ∗ ptsTo slotEnd .full [0#8]) ∗
    (ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldReq - bsLen) ∗ ptsToUninit (slotEnd + 1#64) 3) by sep_frame) ?_
  refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
  have ha_req : (ptr + BitVec.ofNat 64 bsLen) + BitVec.ofNat 64 (oldReq - bsLen) = ptr + BitVec.ofNat 64 oldReq := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bsLen + (oldReq - bsLen) = oldReq by omega]
  have hmerge4 :
      (ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldReq - bsLen) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 oldReq) remSlack ∗
        ptsToUninit slotEnd 1 ∗ ptsToUninit (slotEnd + 1#64) 3) =
      ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldLen - (16 + 16 * off + bsLen)) := by
    rw [← ptsToUninit_add (by decide : 1 + 3 ≤ 2 ^ 64), ← hpEnd_add,
      ← ptsToUninit_add (by omega), ← ha_req, ← ptsToUninit_add ho64, hlen_eq]
  rw [← hmerge4]; sep_frame

public theorem page_align_4115 (a b : Nat) :
    (a + 4115 + 16 * b) / 4096 * 4096 = Pure.mmapAllocPageBytes a (16 * b) := by
  unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; congr 2; omega

public theorem pageAlignUp_mul_4096 (k : Nat) : Arm64.pageAlignUp (k * 4096) = k * 4096 := by
  unfold Arm64.pageAlignUp; simp [Arm64.PAGE_SIZE]; omega

public theorem nat_le_sum_of_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hm
    · simp only [List.sum_cons]; omega
    · have := ih hm; simp only [List.sum_cons]; omega

public theorem mremap_cap_le {m sum newLen oldLen physAvail physExtra cap : Nat}
    (hcap : m + sum + physAvail + physExtra ≤ cap) (hg_le : oldLen ≤ sum)
    (hle_len : oldLen ≤ newLen) (hd : newLen - oldLen ≤ physAvail) :
    m + (sum + newLen - oldLen) + (physAvail - (newLen - oldLen)) + physExtra ≤ cap := by omega

public theorem mremap_phys_rem_le {a b c d : Nat} (h1 : d + c ≤ b) (h2 : b ≤ a) :
    a - b + c ≤ a - d := by omega

end VerifiedLibraries.Mallocng
