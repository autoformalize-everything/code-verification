/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Generated.V4.HbClearV4

/-!
# Machine Verification of `hashbrown_clear` (`CaseStudies.Hashbrown.Proofs.V4.Clear`)

Verifies `hashbrown_clear(&mut map)` against `hbClearSpec` via ProofLib V4 `Shallow`
(`HbClearV4.hbClear_lowerSoundWith` + `abiCallOk_of_regionLiftTerm_noTpidrWith_noAllocas` +
`WorldState SepProp` + `memsetSummary` + `wpOps_call_world_summary`):
- Fast path (`items == 0`): returns immediately without calling `memset`, preserving `entries`.
- Non-empty path (`items ≠ 0`): frames Origin 0 (`RawMapHdr`) by `rfl` across `memset` on Origin 1
  (`ctrl`) via `V4CallSpec.ofShallowSummaryAt` / `InstOk.of_params1_mut`, recomputes
  `growth_left = fullCapacity buckets`, and stores `(growth_left, 0)` into Origin 0 while framing
  Origin 1 (`ctrl`) by `rfl`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbClearV4

/-! ## 1. Pure & Spatial Helper Lemmas -/

private def AllocMeta (h : RawMapHdr) (buckets : Nat) : Prop :=
  let allocBase := h.ctrl - BitVec.ofNat 64 (16 * buckets)
  let req := tableAllocBytes buckets
  h.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
  h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
  h.items = BitVec.ofNat 64 h.items.toNat ∧
  allocBase ≠ 0#64 ∧ allocBase.toNat % 16 = 0 ∧
  h.ctrl.toNat = allocBase.toNat + 16 * buckets ∧
  allocBase.toNat + req ≤ USER_VA_LIMIT ∧
  allocBase.toNat + req ≤ 2 ^ 64

private theorem refinesAssocMap_nil_of_countP_zero {entries : List BucketEntry}
    (hcnt : entries.countP BucketEntry.isFull = 0) :
    RefinesAssocMap entries [] := by
  refine ⟨List.Pairwise.nil, hcnt, fun k v => ⟨fun h => by simp [assocLookup] at h, ?_⟩⟩
  rintro ⟨idx, hget⟩
  exact absurd rfl (List.countP_eq_zero.mp hcnt _ (List.mem_of_getElem? hget))

private theorem pow2_ge8_of_ne4 {k : Nat} (hk2 : 2 ≤ k) (h4 : 2 ^ k ≠ 4) : 8 ≤ 2 ^ k := by
  have hk3 : 3 ≤ k := by match k with | 0 | 1 => omega | 2 => exact absurd rfl h4 | _ + 3 => omega
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hk3; omega

private theorem mirrorCtrlBytes_length_of_pow2 {k : Nat} {primary : List (BitVec 8)}
    (hk2 : 2 ≤ k) (hlen : primary.length = 2 ^ k) :
    (mirrorCtrlBytes (2 ^ k) primary).length = 2 ^ k + 8 := by
  unfold mirrorCtrlBytes; split
  · next h4 => simp [h4, hlen]
  · next h4 => simp [List.length_append, List.length_take, hlen, Nat.min_eq_left (pow2_ge8_of_ne4 hk2 h4)]

private theorem replicate_append_replicate {α : Type _} :
    ∀ (m n : Nat) (x : α), List.replicate m x ++ List.replicate n x = List.replicate (m + n) x
  | 0, _, _ => by simp
  | m + 1, n, x => by
    rw [List.replicate_succ, List.cons_append, replicate_append_replicate m n x, Nat.succ_add, List.replicate_succ]

private theorem replicate_tagEmpty_eq_mirrorCtrlBytes {k : Nat} (hk2 : 2 ≤ k) :
    List.replicate (2 ^ k + 8) TAG_EMPTY =
      mirrorCtrlBytes (2 ^ k) ((List.replicate (2 ^ k) BucketEntry.empty).map BucketEntry.ctrlByte) := by
  rw [show (List.replicate (2 ^ k) BucketEntry.empty).map BucketEntry.ctrlByte =
    List.replicate (2 ^ k) TAG_EMPTY by simp [List.map_replicate, BucketEntry.ctrlByte]]
  unfold mirrorCtrlBytes; split
  · next h4 => rw [h4]; decide
  · next h4 =>
    rw [List.take_replicate, Nat.min_eq_left (pow2_ge8_of_ne4 hk2 h4), replicate_append_replicate]

private theorem swissTableInv_replicate_empty {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    SwissTableInv (List.replicate (2 ^ k) BucketEntry.empty) (fullCapacity (2 ^ k)) 0 := by
  right
  refine ⟨k, hk2, hk30, List.length_replicate, by simp [List.countP_replicate, BucketEntry.isFull],
    by simp [List.countP_replicate, BucketEntry.isDeleted], ?_, fun idx key val hget => ?_⟩
  · have hfm : ∀ n, (List.replicate n BucketEntry.empty).filterMap BucketEntry.key? = [] := by
      intro n; induction n with | zero => rfl | succ _ ih => exact ih
    rw [hfm]; exact List.Pairwise.nil
  · rw [List.getElem?_replicate] at hget; split at hget <;> simp at hget

private theorem clear_growthLeft_bv_eq {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let mask := BitVec.ofNat 64 (2 ^ k - 1)
    let q := (mask + 1#64) >>> 3
    (if BitVec.ult mask 8#64 then mask else (q <<< 3) - q) =
      BitVec.ofNat 64 (fullCapacity (2 ^ k)) := by
  have hlo : 4 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2; omega
  have hhi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
  dsimp only
  by_cases hk_le3 : k ≤ 3
  · rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> decide
  · have h16 : 16 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ k); omega
    have hmask : (BitVec.ofNat 64 (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hult : BitVec.ult (BitVec.ofNat 64 (2 ^ k - 1)) 8#64 = false := by
      simp [BitVec.ult, hmask]; omega
    have hadd1 : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hmask, BitVec.toNat_ofNat]; change (2 ^ k - 1 + 1) % 2 ^ 64 = 2 ^ k % 2 ^ 64; omega)
    have hdiv8 : (2 ^ k / 8) * 8 = 2 ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]; exact Nat.div_mul_cancel (Nat.dvd_mul_left 8 (2 ^ m))
    have hq : ((BitVec.ofNat 64 (2 ^ k)) >>> 3).toNat = 2 ^ k / 8 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.shiftRight_eq_div_pow (2 ^ k) 3
    have hlsl : ((((BitVec.ofNat 64 (2 ^ k)) >>> 3) <<< 3)).toNat = (2 ^ k / 8) * 8 := by
      rw [BitVec.toNat_shiftLeft, hq, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hcap : fullCapacity (2 ^ k) = (2 ^ k / 8) * 7 := by
      unfold fullCapacity; split
      · omega
      · split
        · omega
        · rfl
    rw [hult]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hadd1, hcap]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub, hlsl, hq, BitVec.toNat_ofNat]; omega)

private theorem tableBucketsPrefixOwn_to_empty (ctrl : BitVec 64)
    (entries : List BucketEntry) (buckets : Nat) :
    ∀ n : Nat, n ≤ buckets →
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> TableBucketsPrefixOwn ctrl (List.replicate buckets BucketEntry.empty) n
  | 0, _ => bupd_intro emp
  | n + 1, hn => by
    dsimp only [TableBucketsPrefixOwn]
    rw [show ((List.replicate buckets BucketEntry.empty)[n]?).getD .empty = .empty by
      rw [List.getElem?_replicate]; simp [show n < buckets by omega]]
    exact Entails.trans (sepConj_mono
      (tableBucketsPrefixOwn_to_empty ctrl entries buckets n (by omega))
      (bucketSlotOwn_to_uninit (bucketSlotAddr ctrl n) (entries[n]?.getD .empty))) (bupd_sepConj _ _)

private theorem tableBucketsOwn_to_empty (ctrl : BitVec 64) (entries : List BucketEntry) :
    TableBucketsOwn ctrl entries ⊢
      |==> TableBucketsOwn ctrl (List.replicate entries.length BucketEntry.empty) := by
  unfold TableBucketsOwn; rw [List.length_replicate]
  exact tableBucketsPrefixOwn_to_empty ctrl entries entries.length entries.length (Nat.le_refl _)

private theorem tableBucketsOwn_eq_empty_of_countP_zero (ctrl : BitVec 64)
    (entries : List BucketEntry) (hcnt : entries.countP BucketEntry.isFull = 0) :
    TableBucketsOwn ctrl (List.replicate entries.length BucketEntry.empty) =
      TableBucketsOwn ctrl entries := by
  have go : ∀ n, n ≤ entries.length →
      TableBucketsPrefixOwn ctrl (List.replicate entries.length BucketEntry.empty) n =
        TableBucketsPrefixOwn ctrl entries n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      dsimp only [TableBucketsPrefixOwn]
      rw [ih (by omega), show ((List.replicate entries.length BucketEntry.empty)[n]?).getD .empty = .empty by
        rw [List.getElem?_replicate]; simp [show n < entries.length by omega]]
      congr 1
      have hlt : n < entries.length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      cases he : entries[n] with
      | empty | deleted => rfl
      | full k v => exact absurd rfl (List.countP_eq_zero.mp hcnt _ (he ▸ List.getElem_mem hlt))
  unfold TableBucketsOwn; rw [List.length_replicate]
  exact go entries.length (Nat.le_refl _)

private theorem splice_rawMapHdr_16_24 (h : RawMapHdr) (newGl newItems : BitVec 64) :
    spliceBytes (spliceBytes (rawMapHdrBytes h) 16 8 (leBytes64 newGl)) 24 8 (leBytes64 newItems) =
      rawMapHdrBytes { h with growthLeft := newGl, items := newItems } := by
  have h1 : spliceBytes (rawMapHdrBytes h) 16 8 (leBytes64 newGl) =
      rawMapHdrBytes { h with growthLeft := newGl } := by
    unfold spliceBytes rawMapHdrBytes; dsimp only
    have h01 : (leBytes64 h.ctrl ++ leBytes64 h.bucketMask).length = 16 := by simp
    have h012 : (leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft).length = 24 := by simp
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega), show (16 + 8 : Nat) = 24 from rfl,
      List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [h1]; unfold spliceBytes rawMapHdrBytes; dsimp only
  have h012 : (leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 newGl).length = 24 := by simp
  have hall : (leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 newGl ++ leBytes64 h.items).length = 32 := by simp
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    show (24 + 8 : Nat) = 32 from rfl, List.drop_eq_nil_of_le (by omega), List.append_nil]

/-! ## 2. Shallow `memset` Callee Environment & Bridge -/

private theorem abiCallOk_frame_rb {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor} (R : MachineRegs → SepProp)
    (hok : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => spec.pre rb ∗ R rb,
        post := fun rb rb' => spec.post rb rb' ∗ R rb } flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap; exact (AbiCallOk.def_iff.mp (hok.frame (R rb))) rb cap hsp hcap

private theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx { spec with pre := fun rb => |==> spec.pre rb } flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine Reaches.bupd_left ?_ (hok rb cap hsp hcap)
  exact Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ |==> spec.pre rb)
    (by sep_perm) (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))

private def hbClearEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    sym = 0 ∧ cc = 1 ∧ ∃ (st : MemState) (s : Slice),
      st.WellSized ∧ spec = V4CallSpec.ofShallowSummaryAt 1 (memsetSummary TAG_EMPTY) st [s]
  callsInd := fun _ _ _ => False

private theorem memset_shallow_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (st : MemState) (s : Slice) (hws : st.WellSized)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") ctx (MuslRust.memsetSpec oldBs)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memset")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv)
        (V4CallSpec.ofShallowSummaryAt 1 (memsetSummary TAG_EMPTY) st [s])) := by
  let cc1 : CallConv Arm64Loc := (hbClear_ccTable.lookup 1).getD hbClear_cc
  let R : MachineRegs → SepProp := fun rb =>
    ⌜rb.x0 = (sliceExtent st.origins s).base ∧ rb.x2.toNat = (sliceExtent st.origins s).len ∧
      rb.x1.truncate 8 = TAG_EMPTY ∧ s.len = (sliceExtent st.origins s).len⌝ ∗
    (∀ₛ newBs : Bytes, ⌜newBs.length = s.len⌝ -∗ ptsTo rb.x0 .full newBs -∗
      interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.writeSlice s newBs))
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc1) (stackNeed := 0) rfl (Nat.le_refl 0) ?_ ?_
    (abiCallOk_frame_rb R (hmemset (st.readSlice s)))
  · intro rb
    have hArgs : readCallConvArgs cc1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
    rw [hArgs]
    dsimp only [V4CallSpec.ofShallowSummaryAt, memsetSummary, sliceExtents, List.map, MuslRust.memsetSpec, R]
    refine pure_sepConj_elim_left fun ⟨hInst, hdst, hn, hbyte⟩ => ?_
    rcases hInst.2.1 0 s rfl rfl with ⟨o, ho, hmut, hnw, hle⟩
    have hext : sliceExtent st.origins s = ⟨o.ext.base + BitVec.ofNat 64 s.off, s.len⟩ := by
      simp [sliceExtent, sliceExtentAux, ho]
    have hres : Resolves st.origins rb.x0 s.len s := ⟨rfl, o, ho, hnw, hle, by rw [hdst, hext]⟩
    have hnw_slice : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 := by
      by_cases hslen0 : s.len = 0
      · have h0 : rb.x2.toNat = 0 := by rw [hn, hext]; exact hslen0
        have := rb.x0.isLt; omega
      · rw [hdst, hn, hext]; dsimp only [Extent.NoWrap] at hnw ⊢
        have hoff : (BitVec.ofNat 64 s.off).toNat = s.off := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega
    refine Entails.trans (interp_focus_write (L := AtomSep.IPM.instIpmLogicAtomSep)
      ⟨o, ho, hmut, hnw, hle⟩ hres hws) ?_
    change (ptsTo rb.x0 .full (st.readSlice s) ∗ _) ⊢ _
    exact sepConj_mono
      (pure_sepConj_intro_left ⟨by rw [hn, hext]; exact readSlice_length_of_resolves hres hws, hnw_slice⟩ Entails.rfl)
      (pure_sepConj_intro_left ⟨hdst, hn, hbyte, by rw [hext]⟩ Entails.rfl)
  · intro rb rb'
    have hArgs : readCallConvArgs cc1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
    have hRets : readCallConvRets cc1 rb' = [.int .w64 rb'.x0] := rfl
    rw [hArgs, hRets]
    dsimp only [V4CallSpec.ofShallowSummaryAt, memsetSummary, sliceExtents, List.map, MuslRust.memsetSpec, R]
    refine Entails.trans
      (Q := ⌜rb'.x0 = rb.x0⌝ ∗
        ⌜rb.x0 = (sliceExtent st.origins s).base ∧ rb.x2.toNat = (sliceExtent st.origins s).len ∧
          rb.x1.truncate 8 = TAG_EMPTY ∧ s.len = (sliceExtent st.origins s).len⌝ ∗
        (ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗
          (∀ₛ newBs : Bytes, ⌜newBs.length = s.len⌝ -∗ ptsTo rb.x0 .full newBs -∗
            interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.writeSlice s newBs)))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hret => pure_sepConj_elim_left fun ⟨_, hn, hbyte, hslen⟩ => ?_
    let outBs := List.replicate (sliceExtent st.origins s).len TAG_EMPTY
    refine Entails.trans ?_ (sepExists_intro _ [outBs])
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left ⟨by rw [hret], rfl, rfl⟩ ?_
    rw [show st.applyCall [true] [s] [outBs] [] [] = st.writeSlice s outBs from rfl, hn, hbyte]
    refine Entails.trans (sepConj_mono_right _ (sepForall_elim _ outBs)) ?_
    refine Entails.trans (sepConj_mono_right _
      (Entails.trans (pure_sepConj_intro_right (by dsimp only [outBs]; rw [List.length_replicate, hslen])
        Entails.rfl) (sepImp_elim Entails.rfl))) ?_
    rw [sepConj_comm]; exact sepImp_elim Entails.rfl

/-! ## 3. V4 Shallow Machine Proofs (`hb_clear_atom_ok` & `hb_clear_ok`) -/

/-- Atom-level contract for `hbClearAtom` (`hashbrown_clear`). -/
theorem hb_clear_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hven : pl.veneerAt hbClearAtom.id 0x2c = none)
    (hcode : ctx ⊢ CodeAtomLoaded hbClearAtom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") ctx (MuslRust.memsetSpec oldBs)) :
    AbiCallOk onExit (pl.atomAddr hbClearAtom.id) ctx (hbClearSpec block mapPtr entries m) := by
  have hRelOff : ∀ r ∈ hbClearAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x2c := by decide
  have hVen : ctx ⊢ AtomVeneersLoaded hbClearAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hk => by rw [hRelOff r hr hk]; exact hven)
  have hLower :=
    hbClear_lowerSoundWith onExit pl ctx hbClearEnvCtx 0 (fun _ => 0) hcode hVen
      (fun _ _ => Nat.le_refl 0)
      (fun desc calleeCc sig spec hmem hcc hsig hcall => by
        simp only [hbClear_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
        rcases hcall with ⟨_, _, st, s, hws, rfl⟩
        have hccEq : calleeCc = (hbClear_ccTable.lookup 1).getD hbClear_cc := by dsimp only at hcc; rw [hcc]; rfl
        have hsigEq : sig = CallSig.c 3 1 0 .sysv := by
          rw [hccEq] at hsig
          rw [show callConvToCallSig? ((hbClear_ccTable.lookup 1).getD hbClear_cc) 0 .sysv =
            some (CallSig.c 3 1 0 .sysv) from rfl] at hsig
          exact Option.some.inj hsig.symm
        subst hsigEq; refine ⟨rfl, ?_⟩
        have hz : BitVec.ofInt 64 0 = 0#64 := rfl
        rw [show pl.resolveTarget (.sym "memset" false) 0 = pl.symAddr "memset" by
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz, BitVec.add_zero]]
        exact memset_shallow_fnSpecAt st s hws hmemset)
  let emptyEntries := List.replicate entries.length BucketEntry.empty
  let clearPre : MachineRegs → SepProp := fun rb =>
    ⌜rb.x0 = mapPtr⌝ ∗ ∃ₛ h : RawMapHdr,
      ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
      rawMapHdrOwn mapPtr .full h ∗
      if entries.isEmpty then TableBackingOwn block h entries
      else ⌜AllocMeta h entries.length⌝ ∗
        block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
        TableBucketsOwn h.ctrl emptyEntries ∗
        ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte))
  let clearSpec' : AbiSpec := { hbClearSpec block mapPtr entries m with pre := clearPre }
  suffices hOk : AbiCallOk onExit (pl.atomAddr hbClearAtom.id) ctx clearSpec' by
    have hBupd := abiCallOk_bupd_pre hOk
    rw [AbiCallOk.def_iff] at hBupd ⊢
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (hBupd rb cap hsp hcap)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    dsimp only [hbClearSpec, U64MapOwn, clearSpec', clearPre]
    refine pure_sepConj_elim_left fun hx0 => sepExists_elim fun h => pure_sepConj_elim_left fun hmeta => ?_
    cases hempty : entries.isEmpty with
    | true =>
      refine Entails.trans ?_ (bupd_intro _)
      refine pure_sepConj_intro_left hx0 (Entails.trans ?_ (sepExists_intro _ h))
      exact pure_sepConj_intro_left hmeta (by simp only [↓reduceIte]; exact Entails.rfl)
    | false =>
      unfold TableBackingOwn; simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      change (rawMapHdrOwn mapPtr .full h ∗ (⌜AllocMeta h entries.length⌝ ∗ _)) ⊢ _
      refine Entails.trans
        (Q := (rawMapHdrOwn mapPtr .full h ∗ ⌜AllocMeta h entries.length⌝ ∗
            block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
            ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte))) ∗
          TableBucketsOwn h.ctrl entries) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (tableBucketsOwn_to_empty h.ctrl entries)) ?_
      refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
      refine pure_sepConj_intro_left hx0 (Entails.trans ?_ (sepExists_intro _ h))
      exact pure_sepConj_intro_left hmeta (by sep_perm)
  let oHdr : Origin := ⟨.mut, ⟨mapPtr, 32⟩⟩
  let pre : MachineRegs → List Val → WorldState SepProp → Prop := fun _ args w =>
    ∃ h : RawMapHdr,
      args = [.int .w64 mapPtr] ∧
      mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m ∧
      (if entries.isEmpty then w = ⟨mkMem1 oHdr (rawMapHdrBytes h), TableBackingOwn block h entries⟩
       else AllocMeta h entries.length ∧
         w = ⟨mkMem2 oHdr (rawMapHdrBytes h) ⟨.mut, ⟨h.ctrl, entries.length + 8⟩⟩
               (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)),
              block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
                TableBucketsOwn h.ctrl emptyEntries⟩)
  refine abiCallOk_of_regionLiftTerm_noTpidrWith_noAllocas
    (abiSpec := clearSpec') (stSpec := sepPropState)
    (rv := { entry := hbClear_l2.entry, bodyBlocks := [], exits := [] })
    (pre := pre) (exitPost := fun _ _ _ => False)
    (hStack := by dsimp only [clearSpec', hbClearSpec, hbClear_hints]; omega)
    (hLower := hLower) (hPre := ?_) (hLift := ?_)
  · intro rb
    have hArgs : readCallConvArgs hbClear_cc rb = [.int .w64 rb.x0] := rfl
    rw [hArgs]; dsimp only [clearSpec', clearPre]
    refine pure_sepConj_elim_left fun hx0 => sepExists_elim fun h =>
      pure_sepConj_elim_left fun ⟨hne, hal, hbnd, hinv, href⟩ => ?_
    cases hempty : entries.isEmpty with
    | true =>
      simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ ⟨mkMem1 oHdr (rawMapHdrBytes h), TableBackingOwn block h entries⟩)
      refine pure_sepConj_intro_left ⟨h, by rw [hx0], hne, hal, hbnd, hinv, href, by simp [hempty]⟩ ?_
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, ← rawMapHdrOwn_eq_ptsTo]; exact Entails.rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (Q := ⌜AllocMeta h entries.length⌝ ∗ _) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hback => ?_
      let w0 : WorldState SepProp :=
        ⟨mkMem2 oHdr (rawMapHdrBytes h) ⟨.mut, ⟨h.ctrl, entries.length + 8⟩⟩
          (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)),
         block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
          TableBucketsOwn h.ctrl emptyEntries⟩
      refine Entails.trans ?_ (sepExists_intro _ w0)
      refine pure_sepConj_intro_left ⟨h, by rw [hx0], hne, hal, hbnd, hinv, href,
        by simp only [hempty, Bool.false_eq_true, ↓reduceIte]; exact ⟨hback, rfl⟩⟩ ?_
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, ← rawMapHdrOwn_eq_ptsTo]
      dsimp only [w0, oHdr, Kind.dq]; sep_perm
  · intro rb _ab _hab args w F ⟨h, hargs, hmap_ne, hmap_al, hmap_bnd, hinv, href, hcase⟩ _hExit
    subst hargs
    have hWs0 : w.mem.WellSized ∧ w.mem.origins[0]? = some (some oHdr) ∧
        w.mem.bytes 0 = rawMapHdrBytes h := by
      cases hempty : entries.isEmpty with
      | true =>
        simp only [hempty, ↓reduceIte] at hcase; subst hcase
        exact ⟨wellSized_mkMem1 (rawMapHdrBytes_length h), rfl, rfl⟩
      | false =>
        simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hcase
        rcases hinv with ⟨hnil, _⟩ | ⟨k, hk2, _, hlen_pow, _⟩
        · simp [hnil] at hempty
        · rw [hcase.2]
          exact ⟨wellSized_mkMem2 (rawMapHdrBytes_length h)
            (by rw [hlen_pow]; exact mirrorCtrlBytes_length_of_pow2 hk2 (by simp [hlen_pow])), rfl, rfl⟩
    -- Block 0: load `h.items` from Origin 0 offset 24, branch on `items == 0`
    wp_erased_steps
    refine wpOps_load_world (s := ⟨0, 24, 8⟩) (o := oHdr)
      rfl hWs0.2.1 ⟨rfl, oHdr, hWs0.2.1, hmap_bnd, Nat.le_refl 32, rfl⟩ hWs0.1 ?_
    rw [show Val.decodeLE .w64 (w.mem.readSlice ⟨0, 24, 8⟩) = .int .w64 h.items by
      rw [MemState.readSlice, hWs0.2.2, rawMapHdrBytes_take_24, val_decodeLE_w64]]
    wp_erased_steps
    refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
    wp_erased_split hzero
    · -- Fast path (`items == 0`) -> Block 5 (`ret`)
      have hcnt0 : entries.countP BucketEntry.isFull = 0 := by
        have hitems0 : h.items = 0#64 := eq_of_beq hzero
        rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, hcnt, _⟩
        · rfl
        · have : h.items.toNat = 0 := by simp [hitems0]
          omega
      wp_erased_steps
      refine Entails.trans (sepConj_elim_left _ _) (retPost_intro fun _rb' _ => ?_)
      dsimp only [clearSpec', hbClearSpec, U64MapOwn]
      refine Entails.trans ?_ (sepExists_intro _ entries)
      refine pure_sepConj_intro_left ⟨rfl, Nat.le_refl _⟩ (Entails.trans ?_ (sepExists_intro _ h))
      refine pure_sepConj_intro_left
        ⟨hmap_ne, hmap_al, hmap_bnd, hinv, refinesAssocMap_nil_of_countP_zero hcnt0⟩ ?_
      cases hempty : entries.isEmpty with
      | true =>
        simp only [hempty, ↓reduceIte] at hcase; subst hcase
        rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem1_eq, ← rawMapHdrOwn_eq_ptsTo]; exact Entails.rfl
      | false =>
        simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hcase
        rcases hcase with ⟨hback, rfl⟩
        rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, ← rawMapHdrOwn_eq_ptsTo]
        unfold TableBackingOwn; simp only [hempty, Bool.false_eq_true, ↓reduceIte]
        rw [tableBucketsOwn_eq_empty_of_countP_zero h.ctrl entries hcnt0]
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hback Entails.rfl))
        sep_perm
    · -- Non-empty path (`items ≠ 0`): Block 1 -> Block 2 (`memset`) -> Block 4 -> Block 5
      have hit_ne : h.items.toNat ≠ 0 := fun h0 => by
        have : h.items = 0#64 := BitVec.eq_of_toNat_eq h0; simp [this] at hzero
      rcases hinv with ⟨_, _, h0⟩ | ⟨k, hk2, hk30, hlen_pow2, _⟩
      · exact absurd h0 hit_ne
      have hpow_lo : 4 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2; omega
      have hpow_hi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
      have hne_empty : entries.isEmpty = false := by cases entries with | nil => simp at hlen_pow2; omega | cons _ _ => rfl
      simp only [hne_empty, Bool.false_eq_true, ↓reduceIte] at hcase
      rcases hcase with ⟨⟨hbmask, _, _, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩, rfl⟩
      let oCtrl : Origin := ⟨.mut, ⟨h.ctrl, entries.length + 8⟩⟩
      let oldCtrlBs := mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)
      let userRes : SepProp :=
        block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
        TableBucketsOwn h.ctrl emptyEntries
      let w0 : WorldState SepProp := ⟨mkMem2 oHdr (rawMapHdrBytes h) oCtrl oldCtrlBs, userRes⟩
      have hcbLen : oldCtrlBs.length = entries.length + 8 := by
        dsimp only [oldCtrlBs]; rw [hlen_pow2]; exact mirrorCtrlBytes_length_of_pow2 hk2 (by simp [hlen_pow2])
      have hWsM0 : w0.mem.WellSized := wellSized_mkMem2 (rawMapHdrBytes_length h) hcbLen
      -- Block 1: load `bucketMask` from Origin 0 offset 8, branch on `bucketMask == 0`
      wp_erased_steps
      refine wpOps_load_world (s := ⟨0, 8, 8⟩) (o := oHdr)
        rfl rfl ⟨rfl, oHdr, rfl, hmap_bnd, by dsimp only [oHdr]; omega, rfl⟩ hWsM0 ?_
      rw [show Val.decodeLE .w64 (w0.mem.readSlice ⟨0, 8, 8⟩) = .int .w64 h.bucketMask from
        show Val.decodeLE .w64 (((rawMapHdrBytes h).drop 8).take 8) = .int .w64 h.bucketMask by
          rw [rawMapHdrBytes_take_8, val_decodeLE_w64]]
      wp_erased_steps
      refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
      wp_erased_split hbmask0
      · have h0 : h.bucketMask = 0#64 := eq_of_beq hbmask0
        rw [hbmask, hlen_pow2] at h0
        have ht := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change 2 ^ k - 1 = 0 at ht; omega
      · -- Block 2: load `ctrl` from Origin 0 offset 0, call `memset` via `wpOps_call_world_summary`
        wp_erased_steps; rw [BitVec.zero_or]
        refine wpOps_load_world (s := ⟨0, 0, 8⟩) (o := oHdr)
          rfl rfl ⟨rfl, oHdr, rfl, hmap_bnd, by dsimp only [oHdr]; omega, (BitVec.add_zero mapPtr).symm⟩ hWsM0 ?_
        rw [show Val.decodeLE .w64 (w0.mem.readSlice ⟨0, 0, 8⟩) = .int .w64 h.ctrl from
          show Val.decodeLE .w64 (((rawMapHdrBytes h).drop 0).take 8) = .int .w64 h.ctrl by
            rw [rawMapHdrBytes_take_0, val_decodeLE_w64]]
        wp_erased_steps
        have hctrl_bnd : h.ctrl.toNat + (entries.length + 8) ≤ 2 ^ 64 := by
          unfold tableAllocBytes at halloc_u64; omega
        have hx2_nat : (h.bucketMask + 9#64).toNat = entries.length + 8 := by
          rw [hbmask, hlen_pow2, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          change ((2 ^ k - 1) % 2 ^ 64 + 9) % 2 ^ 64 = 2 ^ k + 8; omega
        let sCtrl : Slice := Slice.fullOrigin 1 (entries.length + 8)
        refine wpOps_call_world_summary (S := memsetSummary TAG_EMPTY) (σ := [sCtrl])
          ⟨rfl, rfl, w0.mem, sCtrl, hWsM0, rfl⟩
          (InstOk.of_params1_mut rfl rfl ⟨oCtrl, rfl, rfl, hctrl_bnd, by dsimp only [sCtrl, Slice.fullOrigin, oCtrl]; omega⟩)
          (by
            simp only [memsetSummary, envGetList, envGet, List.map, sliceExtents, sliceExtent,
              sliceExtentAux, mkMem2, sCtrl, Slice.fullOrigin, List.getElem?_cons_succ,
              List.getElem?_cons_zero, BitVec.add_zero]
            exact ⟨rfl, hx2_nat, rfl⟩) ?_
        intro rets outs fresh hPost
        simp only [memsetSummary, envGetList, envGet, List.map, sliceExtents, sliceExtent,
          sliceExtentAux, mkMem2, sCtrl, Slice.fullOrigin, List.getElem?_cons_succ,
          List.getElem?_cons_zero, BitVec.add_zero] at hPost
        rcases hPost with ⟨rfl, rfl, rfl⟩
        let newCtrlBs := List.replicate (entries.length + 8) TAG_EMPTY
        let w1 := w0.withMem (w0.mem.applyCall [true] [sCtrl] [newCtrlBs] [] [])
        have hOrig0Framed : w1.mem.readOrigin 0 = rawMapHdrBytes h := rfl
        have hOrig1Updated : w1.mem.readOrigin 1 = newCtrlBs :=
          readOrigin_applyCall_mut_full_1 w0.mem newCtrlBs [] [] (Nat.lt_succ_self 1) hcbLen
        have hWsM1 : w1.mem.WellSized :=
          wellSized_applyCall hWsM0 (fun j sj outj hpj hsj houtj => by
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hsj houtj; subst hsj; subst houtj
              exact ⟨by simp [newCtrlBs, sCtrl], fun o ho => by cases ho; dsimp only [sCtrl, Slice.fullOrigin, oCtrl]; omega⟩
            | succ _ => simp at hpj) (fun _ hp => by cases hp)
        -- Compute `newGl` and jump to Block 4
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append, L2.cmpPredInvert]
        wp_erased_steps
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        -- Block 4: store `(newGl, 0)` into Origin 0 offsets 16 and 24 (Origin 1 framed by `rfl`)
        wp_erased_steps
        refine wpOps_store_world (s := ⟨0, 16, 8⟩) rfl
          ⟨oHdr, rfl, rfl, hmap_bnd, by dsimp only [oHdr]; omega⟩
          ⟨rfl, oHdr, rfl, hmap_bnd, by dsimp only [oHdr]; omega, rfl⟩ hWsM1 ?_
        let newGlBv : BitVec 64 :=
          if BitVec.ult h.bucketMask 8#64 then h.bucketMask
          else (((h.bucketMask + 1#64) >>> 3) <<< 3) - ((h.bucketMask + 1#64) >>> 3)
        change (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) sepPropState
          (w1.withMem (w1.mem.writeSlice ⟨0, 16, 8⟩ (leBytes64 newGlBv))) ∗ F) ⊢ _
        let w2 := w1.withMem (w1.mem.writeSlice ⟨0, 16, 8⟩ (leBytes64 newGlBv))
        have hWsM2 : w2.mem.WellSized :=
          wellSized_writeSlice hWsM1 (by simp) fun o ho => by cases ho; dsimp only [oHdr]; omega
        wp_erased_steps
        rw [show (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 by rw [BitVec.add_assoc]; rfl]
        refine wpOps_store_world (s := ⟨0, 24, 8⟩) rfl
          ⟨oHdr, rfl, rfl, hmap_bnd, Nat.le_refl 32⟩ ⟨rfl, oHdr, rfl, hmap_bnd, Nat.le_refl 32, rfl⟩ hWsM2 ?_
        change (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) sepPropState
          (w2.withMem (w2.mem.writeSlice ⟨0, 24, 8⟩ (leBytes64 0#64))) ∗ F) ⊢ _
        wp_erased_steps
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        wp_erased_steps
        refine Entails.trans (sepConj_elim_left _ _) (retPost_intro fun _rb' _ => ?_)
        let newGl := BitVec.ofNat 64 (fullCapacity (2 ^ k))
        let h' : RawMapHdr := { ctrl := h.ctrl, bucketMask := h.bucketMask, growthLeft := newGl, items := 0#64 }
        have hnewGl_eq : newGlBv = newGl := by
          dsimp only [newGlBv, newGl]; rw [hbmask, hlen_pow2]; exact clear_growthLeft_bv_eq hk2 hk30
        have hent_len : emptyEntries.length = entries.length := List.length_replicate
        have hent_nonempty : emptyEntries.isEmpty = false := by
          cases hrep : emptyEntries with
          | nil => have h0 : emptyEntries.length = 0 := by rw [hrep]; rfl
                   rw [hent_len, hlen_pow2] at h0; omega
          | cons _ _ => rfl
        have hmir_new : newCtrlBs = mirrorCtrlBytes emptyEntries.length (emptyEntries.map BucketEntry.ctrlByte) := by
          dsimp only [newCtrlBs, emptyEntries]; rw [List.length_replicate, hlen_pow2]
          exact replicate_tagEmpty_eq_mirrorCtrlBytes hk2
        have hnewGl_nat : newGl.toNat = fullCapacity (2 ^ k) := by
          dsimp only [newGl]
          have hlt : fullCapacity (2 ^ k) < 2 ^ 64 := by
            unfold fullCapacity; split
            · omega
            · split <;> omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        have hinv_new : SwissTableInv emptyEntries h'.growthLeft.toNat h'.items.toNat := by
          dsimp only [emptyEntries, h']
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [hlen_pow2, hnewGl_nat, h0]; exact swissTableInv_replicate_empty hk2 hk30
        let stFinal := w2.mem.writeSlice ⟨0, 24, 8⟩ (leBytes64 0#64)
        have hFinal0 : stFinal.bytes 0 = rawMapHdrBytes h' := by
          dsimp only [stFinal, w2, WorldState.withMem]; v4_origin_rw
          change spliceBytes (spliceBytes (w1.mem.readOrigin 0) 16 8 (leBytes64 newGlBv)) 24 8 (leBytes64 0#64) = _
          rw [hOrig0Framed, hnewGl_eq]; exact splice_rawMapHdr_16_24 h newGl 0#64
        have hFinal1 : stFinal.bytes 1 = newCtrlBs := by
          dsimp only [stFinal, w2, WorldState.withMem]; v4_origin_rw; exact hOrig1Updated
        have hInterpFinal : interp (L := AtomSep.IPM.instIpmLogicAtomSep) stFinal =
            (rawMapHdrOwn mapPtr .full h' ∗ ptsTo h.ctrl .full newCtrlBs) := by
          have hEq : interp (L := AtomSep.IPM.instIpmLogicAtomSep) stFinal =
              interp (L := AtomSep.IPM.instIpmLogicAtomSep) (mkMem2 oHdr (stFinal.bytes 0) oCtrl (stFinal.bytes 1)) := by
            dsimp only [interp, stFinal, w2, w1, w0, WorldState.withMem, MemState.writeSlice,
              MemState.writeOrigin, MemState.applyCall, MemState.applyFresh, MemState.applyConsumed,
              MemState.applyWrites, mkMem2]; rfl
          rw [hEq, hFinal0, hFinal1, interp_mkMem2_eq, ← rawMapHdrOwn_eq_ptsTo]
        rw [interpWorld_atom_eq, sepPropState_interp]
        change (interp (L := AtomSep.IPM.instIpmLogicAtomSep) stFinal ∗ userRes) ⊢ _
        rw [hInterpFinal, hmir_new]
        dsimp only [clearSpec', hbClearSpec, U64MapOwn, TableBackingOwn, userRes]
        refine Entails.trans ?_ (sepExists_intro _ emptyEntries)
        refine pure_sepConj_intro_left ⟨hent_len, by dsimp only [emptyEntries]; simp [List.countP_replicate, BucketEntry.isDeleted]⟩ ?_
        refine Entails.trans ?_ (sepExists_intro _ h')
        refine pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv_new,
          refinesAssocMap_nil_of_countP_zero (by dsimp only [emptyEntries]; simp [List.countP_replicate, BucketEntry.isFull])⟩ ?_
        simp only [h', hent_nonempty, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (sepConj_mono_right _
          (pure_sepConj_intro_left (by rw [hent_len]; exact ⟨hbmask, by rw [hnewGl_nat], rfl,
            halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩) Entails.rfl))
        rw [hent_len]; sep_perm

/-- Symbol-level contract for `hashbrown_clear` matching `HashbrownMapOps.clear_ok`. -/
@[fn_spec "hashbrown_clear"]
theorem hb_clear_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbClearAtom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") ctx (MuslRust.memsetSpec oldBs)) :
    AbiCallOk onExit (pl.symAddr "hashbrown_clear") ctx (hbClearSpec block mapPtr entries m) := by
  rw [hpl.sym_hb_clear]
  exact hb_clear_atom_ok block mapPtr entries m hpl.ven_hb_clear_memset hcode hmemset

end CaseStudies.Hashbrown.Proofs.V4

end
