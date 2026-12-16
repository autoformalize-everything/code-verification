/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableModel
public import VerifiedLibraries.RustStd.Proofs.Collections.SwissTableAt
import VerifiedLibraries.RustStd.Proofs.Collections.SwissTableSimd

/-!
# Crate-Emitted `hashbrown::raw::RawTableInner::find_insert_index` Template

Placement-generic AtomSep proof of the 29-instruction (`116` B, `0` B stack, relocation-free)
AArch64 `RawTableInner::find_insert_index` template:

- `findInsertIndexTemplateWords`, `findInsertIndexTemplateBytes`, `FindInsertIndexAtomOk`:
  canonical byte sequence and structural matcher.
- `findInsertIndexSpec` / `find_insert_index_atom_ok`: general raw-control-table contract
  supporting both `TAG_EMPTY` (`0xff`) and `TAG_DELETED` (`0x80`) tombstones, including the
  4-bucket padding fallback.
- `findInsertIndexSwissSpec` / `find_insert_index_swiss_atom_ok`: ready-to-use bridge directly
  over `SwissTableAt`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.SwissTable

/-! ## 1. Canonical Template Words, Bytes, & Atom Matcher -/

/-- Canonical 29-instruction (`116` B) AArch64 body of `RawTableInner::find_insert_index`. -/
@[expose] def findInsertIndexTemplateWords : List (BitVec 32) := [
  0xa9402408#32, 0x8a09002a#32, 0xfc6a6900#32, 0x0e20a800#32, 0x9e66000c#32, 0xb400010c#32, 0xdac0018b#32, 0xdac0116b#32,
  0x8b4b0d4a#32, 0x8a090140#32, 0x38e06909#32, 0x36f80169#32, 0xd65f03c0#32, 0x5280010b#32, 0x8b0b014a#32, 0x9100216b#32,
  0x8a09014a#32, 0xfc6a6900#32, 0x0e20a800#32, 0x9e66000c#32, 0xb5fffe4c#32, 0x17fffff9#32, 0xfd400100#32, 0x0e20a800#32,
  0x9e660008#32, 0xdac00108#32, 0xdac01108#32, 0xd343fd00#32, 0xd65f03c0#32
]

/-- Canonical 116-byte machine code of `RawTableInner::find_insert_index`. -/
@[expose] def findInsertIndexTemplateBytes : List (BitVec 8) :=
  wordsToBytes findInsertIndexTemplateWords

/-- Structural check matching any crate-emitted `RawTableInner::find_insert_index` atom. -/
structure FindInsertIndexAtomOk (atom : CodeAtom) : Prop where
  align_eq : atom.align = 4 := by decide
  bytes_eq : atom.bytes = findInsertIndexTemplateBytes := by decide
  relocs_eq : atom.relocs = [] := by decide

/-! ## 2. Public `AbiSpec` Contracts -/

/-- General `AbiSpec` for `RawTableInner::find_insert_index(&self, hash: u64) -> usize` over any
    power-of-two primary control byte array (`2^k` buckets, `2 ≤ k ≤ 30`) containing at least one
    special (`TAG_EMPTY` or `TAG_DELETED`) byte. -/
@[expose] def findInsertIndexSpec (rawTablePtr ctrl hash : BitVec 64)
    (dqHdr dqCtrl : Dfrac) (primary : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = rawTablePtr ∧
      rb.x1 = hash ∧
      (∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ primary.length = 2 ^ k) ∧
      rawTablePtr.toNat + 16 ≤ 2 ^ 64 ∧
      ctrl.toNat + (primary.length + GROUP_WIDTH) ≤ 2 ^ 64 ∧
      (∃ i : Nat, ∃ hi : i < primary.length, isSpecialTag (primary[i]'hi) = true)⌝ ∗
    ptsToU64 rawTablePtr dqHdr ctrl ∗
    ptsToU64 (rawTablePtr + 8#64) dqHdr (BitVec.ofNat 64 (primary.length - 1)) ∗
    ptsTo ctrl dqCtrl (mirrorCtrlBytes primary.length primary)
  post := fun _ rb' =>
    ∃ₛ slot : Nat,
      ⌜rb'.x0 = BitVec.ofNat 64 slot ∧
        (∃ hlt : slot < primary.length,
          isSpecialTag (primary[slot]'hlt) = true ∧
          (primary.length = 4 ∨
            ∃ step lane : Nat,
              step ≤ primary.length / 8 ∧
              step < primary.length ∧
              lane < 8 ∧
              (probeGroupPos hash primary.length step + lane) % primary.length = slot ∧
              (∀ s l : Nat, s < step → l < 8 →
                isSpecialTag (groupLaneByte primary (probeGroupPos hash primary.length s) l) = false)))⌝ ∗
      ptsToU64 rawTablePtr dqHdr ctrl ∗
      ptsToU64 (rawTablePtr + 8#64) dqHdr (BitVec.ofNat 64 (primary.length - 1)) ∗
      ptsTo ctrl dqCtrl (mirrorCtrlBytes primary.length primary)

#derive_abi_frames findInsertIndexSpec

/-- High-level `SwissTableAt` bridge `AbiSpec` for `RawTableInner::find_insert_index`:
    reads the `(ctrl, bucket_mask)` header words at `rawTablePtr`, preserves `SwissTableAt`
    unchanged, and returns a vacant slot (`isFull = false`) on a `TAG_EMPTY`-free triangular
    probe chain from `hash`. -/
@[expose] def findInsertIndexSwissSpec {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (bucketSize bucketAlign : Nat)
    (hashFn : K → BitVec 64) (entryRep : BitVec 64 → K → V → SepProp)
    (rawTablePtr ctrl hash : BitVec 64) (dqHdr : Dfrac) (st : SwissTableState K V) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = rawTablePtr ∧
      rb.x1 = hash ∧
      rawTablePtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 rawTablePtr dqHdr ctrl ∗
    ptsToU64 (rawTablePtr + 8#64) dqHdr (BitVec.ofNat 64 (st.buckets - 1)) ∗
    SwissTableAt block bucketSize bucketAlign hashFn entryRep ctrl st
  post := fun _ rb' =>
    ∃ₛ slot : Nat,
      ⌜rb'.x0 = BitVec.ofNat 64 slot ∧
        (∃ hlt : slot < st.entries.length,
          (st.entries[slot]'hlt).isFull = false ∧
          (st.entries.length = 4 ∨
            ∃ step lane : Nat,
              step ≤ st.entries.length / 8 ∧
              step < st.entries.length ∧
              lane < 8 ∧
              (probeGroupPos hash st.entries.length step + lane) % st.entries.length = slot ∧
              (∀ s l : Nat, s < step → l < 8 →
                st.laneByte hashFn (probeGroupPos hash st.entries.length s) l ≠ TAG_EMPTY)))⌝ ∗
      ptsToU64 rawTablePtr dqHdr ctrl ∗
      ptsToU64 (rawTablePtr + 8#64) dqHdr (BitVec.ofNat 64 (st.buckets - 1)) ∗
      SwissTableAt block bucketSize bucketAlign hashFn entryRep ctrl st

#derive_abi_frames findInsertIndexSwissSpec

/-! ## 3. Canonical Atom & Private Pure/Spatial Helpers -/

private abbrev findInsertIndexCanonAtom : CodeAtom :=
  { id := ⟨"ruststd_find_insert_index", 0⟩
    debugName := "ruststd_find_insert_index"
    align := 4
    bytes := findInsertIndexTemplateBytes
    relocs := [] }

private theorem pow2_ge4_shape {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · left; rw [h2]
  · right; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)

private theorem first_witness_le {P : Nat → Prop} [DecidablePred P] :
    ∀ n : Nat, (∃ s ≤ n, P s) → ∃ s ≤ n, P s ∧ ∀ t < s, ¬ P t
  | 0, ⟨s, hs, hP⟩ => ⟨0, Nat.le_refl 0, by rwa [show s = 0 by omega] at hP, fun _ ht => by omega⟩
  | n + 1, ⟨s, hs, hP⟩ =>
    if hprev : ∃ s' ≤ n, P s' then
      let ⟨s0, hs0, hP0, hmin⟩ := first_witness_le n hprev
      ⟨s0, by omega, hP0, hmin⟩
    else
      ⟨n + 1, Nat.le_refl _, by
        have heq : s = n + 1 := by
          apply Classical.byContradiction; intro hne
          exact hprev ⟨s, by omega, hP⟩
        rwa [heq] at hP,
        fun t ht hPt => hprev ⟨t, by omega, hPt⟩⟩

private theorem first_special_group_primary {primary : List (BitVec 8)} {k : Nat}
    (hk2 : 2 ≤ k) (hp : primary.length = 2 ^ k)
    (hex : ∃ i : Nat, ∃ hi : i < primary.length, isSpecialTag (primary[i]'hi) = true)
    (hash : BitVec 64) :
    ∃ step : Nat,
      step ≤ primary.length / 8 ∧
      step < primary.length ∧
      (∃ lane : Nat, lane < 8 ∧
        isSpecialTag (groupLaneByte primary (probeGroupPos hash primary.length step) lane) = true) ∧
      (∀ s l : Nat, s < step → l < 8 →
        isSpecialTag (groupLaneByte primary (probeGroupPos hash primary.length s) l) = false) := by
  obtain ⟨i, hi, hspec⟩ := hex
  have hi' : i < 2 ^ k := by omega
  obtain ⟨s0, l0, hs0_div, hs0_lt, hl0, _, _, hgl⟩ := probe_visits_all_buckets hk2 hp hi' hash
  have hhas : ∃ s ≤ 2 ^ k / 8,
      ∃ l < 8, isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) s) l) = true :=
    ⟨s0, hs0_div, l0, hl0, by rw [hgl]; exact hspec⟩
  let P : Nat → Prop := fun s =>
    ∃ l < 8, isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) s) l) = true
  haveI : DecidablePred P := fun s => by
    dsimp only [P]
    infer_instance
  obtain ⟨step, hstep_div, hfound, hmin⟩ := first_witness_le (2 ^ k / 8) hhas
  have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  refine ⟨step, by rw [hp]; exact hstep_div, by omega, by rwa [hp], ?_⟩
  intro s l hs hl
  cases hb : isSpecialTag (groupLaneByte primary (probeGroupPos hash primary.length s) l)
  · rfl
  · exfalso; rw [hp] at hb; exact hmin s hs ⟨l, hl, hb⟩

private theorem matchEmptyOrDeleted_leWord64_mirror {primary : List (BitVec 8)} {pos : Nat}
    (hb : primary.length = 4 ∨ 8 ≤ primary.length) (hpos : pos < primary.length) :
    matchEmptyOrDeleted (leWord64 (mirrorCtrlBytes primary.length primary) pos) =
      packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l)) := by
  apply BitVec.eq_of_getLsbD_eq; intro l hl
  rw [matchEmptyOrDeleted_getLsbD _ hl, packMask8_getLsbD _ hl,
      byteLane64_leWord64_mirrorCtrlBytes hb hpos hl]
  rfl

private theorem cmlt_leWord64_mirror_truncate64 {primary : List (BitVec 8)} {pos : Nat}
    (hb : primary.length = 4 ∨ 8 ≤ primary.length) (hpos : pos < primary.length) :
    (evalCmltZero8b ((leWord64 (mirrorCtrlBytes primary.length primary) pos).zeroExtend 128)).truncate 64 =
      expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l))) := by
  rw [evalCmltZero8b_eq_pure, pureCmltZero8b_eq_expandByteMask,
      Pure.SwissTable.truncate64_zeroExtend128, Pure.SwissTable.truncate64_zeroExtend128,
      matchEmptyOrDeleted_leWord64_mirror hb hpos]

private theorem clz_rbit_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits (expandByteMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) :=
  clz64_rbit64_expandByteMask_shr3 m8

private theorem and_pow2_sub1_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 63) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat x hk, BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hmod : x.toNat % 2 ^ k < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (by omega)
  rw [Nat.mod_eq_of_lt hmod]

private theorem probeGroupPos_succ_bv_eq (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    ((BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) step) + BitVec.ofNat 64 (8 * (step + 1))) &&&
      BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [probeGroupPos_succ_bv hash hk hstep, BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlt : probeGroupPos hash (2 ^ k) (step + 1) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (by omega)
  rw [Nat.mod_eq_of_lt hlt]

private theorem mirrorCtrlBytes_getElem_primary {primary : List (BitVec 8)} {idx : Nat}
    (hb : primary.length = 4 ∨ 8 ≤ primary.length) (hidx : idx < primary.length) :
    (mirrorCtrlBytes primary.length primary)[idx]'(by rw [mirrorCtrlBytes_length rfl hb]; omega) =
      primary[idx]'hidx := by
  have hg := mirrorCtrlBytes_getElem_groupLaneByte hb (pos := idx) (lane := 0) hidx (by decide)
  simp only [Nat.add_zero] at hg
  rw [hg]
  rcases hb with h4 | h8
  · rw [groupLaneByte_of_four_bucket h4 (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : idx < 4)]
  · rw [groupLaneByte_of_ge_eight h8]
    simp [Nat.mod_eq_of_lt hidx]

private theorem ptsTo_focus_u64 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {off : Nat} (hle : off + 8 ≤ bs.length) :
    ptsTo base dq bs =
      ptsTo (base + BitVec.ofNat 64 off) dq (leBytes64 (leWord64 bs off)) ∗
        PtsToFocusedRest base dq bs off 8 := by
  refine ptsTo_focus_eq_simplified rfl hle ?_
  rw [leWord64, leBytes64_word64OfBytesLE (by omega)]; rfl

private theorem ptsTo_focus_u8 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {off : Nat} (hlt : off < bs.length) :
    ptsTo base dq bs =
      ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]'hlt] ∗
        PtsToFocusedRest base dq bs off 1 := by
  refine ptsTo_focus_eq_simplified rfl (by omega) ?_
  rw [readSlice, List.drop_eq_getElem_cons hlt]; rfl

private theorem readVReg128_v0 (rb : MachineRegs) : rb.readVReg128 0#5 = rb.simd.v0 := rfl
private theorem writeVReg128_v0 (rb : MachineRegs) (v : BitVec 128) :
    rb.writeVReg128 0#5 v = { rb with simd := { rb.simd with v0 := v } } := rfl

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

/-! ## 4. Machine Proof of Canonical `RawTableInner::find_insert_index` -/

/-- Probe loop (`+0x38` → `+0x18`) stepping triangular groups until `targetStep`. -/
private theorem find_insert_probe_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (ctrl : BitVec 64) (dqCtrl : Dfrac)
    (primary : List (BitVec 8)) (hash : BitVec 64) (k targetStep : Nat)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : primary.length = 2 ^ k)
    (_hctrl_va : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64) (_htarget_lt : targetStep < 2 ^ k)
    (hfound : ∃ lane : Nat, lane < 8 ∧
      isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) targetStep) lane) = true)
    (hprev : ∀ s l : Nat, s < targetStep → l < 8 →
      isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) s) l) = false)
    (hcont : ∀ rb18 : MachineRegs,
      CalleeSavedPreserved rb0 rb18 →
      rb18.sp = rb0.sp →
      rb18.x30 = rb0.x30 →
      rb18.x8 = ctrl →
      rb18.x9 = BitVec.ofNat 64 (2 ^ k - 1) →
      rb18.x10 = BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) targetStep) →
      rb18.x12 = expandByteMask
        (packMask8 (fun l => isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) targetStep) l))) →
      Reaches onExit (pl.atomAddr findInsertIndexCanonAtom.id + 0x18#64)
        (CodeAtomLoaded findInsertIndexCanonAtom pl ∗ regsOwn rb18 ∗
          ptsTo ctrl dqCtrl (mirrorCtrlBytes (2 ^ k) primary) ∗ R)
        post) :
    ∀ (remSteps curStep : Nat) (rb : MachineRegs),
      1 ≤ curStep → curStep + remSteps = targetStep →
      CalleeSavedPreserved rb0 rb →
      rb.sp = rb0.sp → rb.x30 = rb0.x30 →
      rb.x8 = ctrl → rb.x9 = BitVec.ofNat 64 (2 ^ k - 1) →
      rb.x10 = BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (curStep - 1)) →
      rb.x11 = BitVec.ofNat 64 (8 * curStep) →
      Reaches onExit (pl.atomAddr findInsertIndexCanonAtom.id + 0x38#64)
        (CodeAtomLoaded findInsertIndexCanonAtom pl ∗ regsOwn rb ∗
          ptsTo ctrl dqCtrl (mirrorCtrlBytes (2 ^ k) primary) ∗ R)
        post := by
  intro remSteps; induction remSteps using Nat.strongRecOn with
  | ind remSteps ih =>
    intro curStep rb hcur1 hsum hcs hsp hx30 hx8 hx9 hx10 hx11
    have hpow_ge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
    have hpow_max : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
    have hshape : primary.length = 4 ∨ 8 ≤ primary.length := by rw [hlen]; exact pow2_ge4_shape hk2
    let bs := mirrorCtrlBytes (2 ^ k) primary
    have hbs_len : bs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length hlen (pow2_ge4_shape hk2)
    let pos := probeGroupPos hash (2 ^ k) curStep
    have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (by omega)
    have hx10_step :
        ((BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (curStep - 1)) +
          BitVec.ofNat 64 (8 * curStep)) &&& BitVec.ofNat 64 (2 ^ k - 1)) =
          BitVec.ofNat 64 pos := by
      have hbv := probeGroupPos_succ_bv_eq hash hk30 (step := curStep - 1) (by omega)
      rwa [show curStep - 1 + 1 = curStep by omega] at hbv
    have hrb_norm : rb = { rb with
        x8 := ctrl, x9 := BitVec.ofNat 64 (2 ^ k - 1),
        x10 := BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (curStep - 1)),
        x11 := BitVec.ofNat 64 (8 * curStep) } := by
      cases rb; simp only at hx8 hx9 hx10 hx11; subst hx8 hx9 hx10 hx11; rfl
    have hfocus := ptsTo_focus_u64 ctrl dqCtrl bs (off := pos) (by omega)
    conv => arg 3; rw [hrb_norm]
    sym_steps 3
    conv => arg 3; rw [hx10_step, hfocus]
    sym_step
    conv => arg 3; rw [← sepConj_assoc (ptsTo _ dqCtrl _) (PtsToFocusedRest _ _ _ _ _), hfocus.symm]
    refine step_atom_cmlt8b (atom := findInsertIndexCanonAtom) (off := 0x48) (rn := 0#5) (rd := 0#5)
      Entails.rfl 0#5 0#5 (hcont := ?_)
    conv => arg 3; simp only [readVReg128_v0, writeVReg128_v0]
    sym_step
    have hcmlt : (evalCmltZero8b ((leWord64 bs pos).zeroExtend 128)).truncate 64 =
        expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l))) := by
      simpa [bs, hlen] using cmlt_leWord64_mirror_truncate64 hshape (by omega : pos < primary.length)
    conv => arg 3; rw [hcmlt]
    sym_branch hcbnz
    · cases remSteps with
      | zero =>
        obtain rfl : curStep = targetStep := by omega
        exact hcont _ (CalleeSavedPreserved.trans hcs {}) hsp hx30 rfl rfl rfl rfl
      | succ rem' =>
        exfalso
        have hm0 : packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l)) = 0#8 :=
          (packMask8_eq_zero_iff _).mpr fun l hl => hprev curStep l (by omega) hl
        have hexp0 : expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l))) = 0#64 :=
          (expandByteMask_eq_zero_iff _).mpr hm0
        rw [hexp0] at hcbnz; exact Bool.noConfusion hcbnz
    · cases remSteps with
      | zero =>
        exfalso
        obtain rfl : curStep = targetStep := by omega
        obtain ⟨lane, hlane_lt, hlane_spec⟩ := hfound
        have hm_ne : packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l)) ≠ 0#8 :=
          (packMask8_ne_zero_iff _).mpr ⟨lane, hlane_lt, hlane_spec⟩
        have hexp_ne : expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l))) ≠ 0#64 :=
          fun hz => hm_ne ((expandByteMask_eq_zero_iff _).mp hz)
        simp only [bne_eq_false_iff_eq] at hcbnz; exact hexp_ne hcbnz
      | succ rem' =>
        have hx11_step :
            BitVec.ofNat 64 (8 * curStep) + 8#64 = BitVec.ofNat 64 (8 * (curStep + 1)) := by
          bv_omega
        sym_step
        exact ih rem' (by omega) (curStep + 1) _ (by omega) (by omega)
          (CalleeSavedPreserved.trans hcs {})
          hsp hx30 rfl rfl rfl (by first | rfl | exact hx11_step)

/-- Hit path (`+0x18` → `ret`), including the 4-bucket padding fallback at `+0x58`. -/
private theorem find_insert_at_18 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (ctrl : BitVec 64) (dqCtrl : Dfrac)
    (primary : List (BitVec 8)) (hash : BitVec 64) (k targetStep : Nat)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : primary.length = 2 ^ k)
    (hctrl_va : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hex : ∃ i : Nat, ∃ hi : i < primary.length, isSpecialTag (primary[i]'hi) = true)
    (hstep_div : targetStep ≤ 2 ^ k / 8) (hstep_lt : targetStep < 2 ^ k)
    (hfound : ∃ lane : Nat, lane < 8 ∧
      isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) targetStep) lane) = true)
    (hprev : ∀ s l : Nat, s < targetStep → l < 8 →
      isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) s) l) = false)
    (hret : ∀ (rb' : MachineRegs) (slot : Nat),
      CalleeSavedPreserved rb0 rb' →
      rb'.sp = rb0.sp → rb'.x30 = rb0.x30 →
      rb'.x0 = BitVec.ofNat 64 slot →
      (∃ hlt : slot < primary.length,
        isSpecialTag (primary[slot]'hlt) = true ∧
        (primary.length = 4 ∨
          ∃ step lane : Nat,
            step ≤ primary.length / 8 ∧
            step < primary.length ∧
            lane < 8 ∧
            (probeGroupPos hash primary.length step + lane) % primary.length = slot ∧
            (∀ s l : Nat, s < step → l < 8 →
              isSpecialTag (groupLaneByte primary (probeGroupPos hash primary.length s) l) = false))) →
      (CodeAtomLoaded findInsertIndexCanonAtom pl ∗ regsOwn rb' ∗
        ptsTo ctrl dqCtrl (mirrorCtrlBytes (2 ^ k) primary) ∗ R) ⊢
        post rb'.x30) :
    ∀ rb18 : MachineRegs,
      CalleeSavedPreserved rb0 rb18 →
      rb18.sp = rb0.sp → rb18.x30 = rb0.x30 →
      rb18.x8 = ctrl → rb18.x9 = BitVec.ofNat 64 (2 ^ k - 1) →
      rb18.x10 = BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) targetStep) →
      rb18.x12 = expandByteMask
        (packMask8 (fun l => isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) targetStep) l))) →
      Reaches onExit (pl.atomAddr findInsertIndexCanonAtom.id + 0x18#64)
        (CodeAtomLoaded findInsertIndexCanonAtom pl ∗ regsOwn rb18 ∗
          ptsTo ctrl dqCtrl (mirrorCtrlBytes (2 ^ k) primary) ∗ R)
        post := by
  intro rb18 hcs18 hsp18 hx30_18 hx8_18 hx9_18 hx10_18 hx12_18
  have hpow_ge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hpow_max : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  have hshape : primary.length = 4 ∨ 8 ≤ primary.length := by rw [hlen]; exact pow2_ge4_shape hk2
  let bs := mirrorCtrlBytes (2 ^ k) primary
  have hbs_len : bs.length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length hlen (pow2_ge4_shape hk2)
  let pos := probeGroupPos hash (2 ^ k) targetStep
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (by omega)
  let m8 := packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l))
  obtain ⟨wLane, hwLane_lt, hwLane_spec⟩ := hfound
  have hm8_ne : m8 ≠ 0#8 := (packMask8_ne_zero_iff _).mpr ⟨wLane, hwLane_lt, hwLane_spec⟩
  obtain ⟨hlane_lt, hlane_bit, _⟩ := lowestSetBit8_spec hm8_ne
  let lane := lowestSetBit8 m8
  have hlane_spec : isSpecialTag (groupLaneByte primary pos lane) = true := by
    have hb : m8.getLsbD lane = true := hlane_bit
    dsimp only [m8] at hb; rwa [packMask8_getLsbD _ hlane_lt] at hb
  let idx0 := (pos + lane) % 2 ^ k
  have hidx0_lt : idx0 < 2 ^ k := Nat.mod_lt _ (by omega)
  have hrb18 : rb18 = { rb18 with
      x8 := ctrl, x9 := BitVec.ofNat 64 (2 ^ k - 1),
      x10 := BitVec.ofNat 64 pos, x12 := expandByteMask m8 } := by
    cases rb18; simp only at hx8_18 hx9_18 hx10_18 hx12_18
    subst hx8_18 hx9_18 hx10_18 hx12_18; rfl
  change Reaches onExit (pl.atomAddr findInsertIndexCanonAtom.id + 0x18#64)
    (CodeAtomLoaded findInsertIndexCanonAtom pl ∗ regsOwn rb18 ∗ ptsTo ctrl dqCtrl bs ∗ R) post
  conv => arg 3; rw [hrb18]
  sym_steps 4
  have hx0_idx0 :
      ((BitVec.ofNat 64 pos +
          (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits (expandByteMask m8))) >>> 3)) &&&
        BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 idx0 := by
    rw [clz_rbit_expandByteMask_shr3, and_pow2_sub1_eq _ (by omega : k ≤ 63)]
    congr 1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pos + lane < 2 ^ 64)]
  have hget_idx0 : bs[idx0]'(by omega) = primary[idx0]'(by omega) := by
    simpa [bs, hlen] using mirrorCtrlBytes_getElem_primary hshape (by omega : idx0 < primary.length)
  have hfocus_idx0 := ptsTo_focus_u8 ctrl dqCtrl bs (off := idx0) (by omega)
  rw [hget_idx0] at hfocus_idx0
  conv => arg 3; rw [hx0_idx0, hfocus_idx0]
  sym_step
  have hunfocus_idx0 := (ptsTo_focus_u8 ctrl dqCtrl bs (off := idx0) (by omega)).symm
  rw [hget_idx0] at hunfocus_idx0
  conv => arg 3; rw [← sepConj_assoc (ptsTo _ dqCtrl _) (PtsToFocusedRest _ _ _ _ _), hunfocus_idx0]
  sym_branch htbz
  · have hk_eq2 : k = 2 := by
      apply Classical.byContradiction; intro hne2
      have hb8 : 8 ≤ primary.length := by
        rw [hlen]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
      have hgl := groupLaneByte_of_ge_eight (pos := pos) (lane := lane) hb8
      simp only [hlen] at hgl
      rw [hgl] at hlane_spec
      have hbit7 : (primary[idx0]'(by omega)).getLsbD 7 = true := hlane_spec
      rw [hbit7] at htbz
      exact Bool.noConfusion htbz
    have hp4 : primary.length = 4 := by rw [hlen, hk_eq2]
    have hfocus0 := ptsTo_focus_u64 ctrl dqCtrl bs (off := 0) (by omega)
    have hadd0 : ctrl + BitVec.ofNat 64 0 = ctrl := by simp
    rw [hadd0] at hfocus0; conv => arg 3; rw [hfocus0]
    sym_step
    have hunfocus0 := (ptsTo_focus_u64 ctrl dqCtrl bs (off := 0) (by omega)).symm
    rw [hadd0] at hunfocus0
    conv => arg 3; rw [← sepConj_assoc (ptsTo _ dqCtrl _) (PtsToFocusedRest _ _ _ _ _), hunfocus0]
    refine step_atom_cmlt8b (atom := findInsertIndexCanonAtom) (off := 0x5c) (rn := 0#5) (rd := 0#5)
      Entails.rfl 0#5 0#5 (hcont := ?_)
    conv => arg 3; simp only [readVReg128_v0, writeVReg128_v0]
    sym_steps 5
    let m8_0 := packMask8 (fun l => isSpecialTag (groupLaneByte primary 0 l))
    have hcmlt0 : (evalCmltZero8b ((leWord64 bs 0).zeroExtend 128)).truncate 64 =
        expandByteMask m8_0 := by
      simpa [bs, hlen, m8_0] using cmlt_leWord64_mirror_truncate64 hshape (by omega : 0 < primary.length)
    have hx0_fb :
        (BitVec.ofNat 64
          (Arm64.countLeadingZeros
            (Arm64.reverseBits
              ((evalCmltZero8b ((leWord64 bs 0).zeroExtend 128)).truncate 64)))) >>> 3 =
          BitVec.ofNat 64 (lowestSetBit8 m8_0) := by
      rw [hcmlt0, clz_rbit_expandByteMask_shr3]
    obtain ⟨i0, hi0, hspec0⟩ := hex
    have hi0_4 : i0 < 4 := by omega
    have hgl0 (j : Nat) (hj : j < 4) : groupLaneByte primary 0 j = primary[j]'(by omega) := by
      rw [groupLaneByte_of_four_bucket hp4 (by omega)]
      simp [Nat.mod_eq_of_lt hj]
    have hm8_0_i0 : m8_0.getLsbD i0 = true := by
      dsimp only [m8_0]; rw [packMask8_getLsbD _ (by omega : i0 < 8), hgl0 i0 hi0_4]
      exact hspec0
    have hm8_0_ne : m8_0 ≠ 0#8 := (packMask8_ne_zero_iff _).mpr ⟨i0, by omega, by
      rw [hgl0 i0 hi0_4]; exact hspec0⟩
    obtain ⟨hfb_lt8, hfb_bit, hfb_min⟩ := lowestSetBit8_spec hm8_0_ne
    have hfb_lt4 : lowestSetBit8 m8_0 < 4 := by
      apply Classical.byContradiction; intro hge4
      have hfalse := hfb_min i0 (by omega)
      rw [hm8_0_i0] at hfalse; exact Bool.noConfusion hfalse
    have hfb_spec : isSpecialTag (primary[lowestSetBit8 m8_0]'(by omega)) = true := by
      dsimp only [m8_0] at hfb_bit
      rw [packMask8_getLsbD _ hfb_lt8, hgl0 _ hfb_lt4] at hfb_bit
      exact hfb_bit
    refine Reaches.mono_pre
      (hret _ (lowestSetBit8 m8_0) (CalleeSavedPreserved.trans hcs18 {}) hsp18 hx30_18 hx0_fb
        ⟨by omega, hfb_spec, Or.inl hp4⟩)
      (Reaches.refl_post _ _ _)
  · sym_step
    simp only [Bool.not_eq_false'] at htbz
    have hspec0 : isSpecialTag (primary[idx0]'(by omega)) = true := htbz
    refine Reaches.mono_pre
      (hret _ idx0 (CalleeSavedPreserved.trans hcs18 {}) hsp18 hx30_18 rfl
        ⟨by omega, hspec0,
          Or.inr ⟨targetStep, lane, by omega, by omega, hlane_lt,
            by simp [idx0, pos, hlen], by simpa [hlen] using hprev⟩⟩)
      (Reaches.refl_post _ _ _)

private theorem find_insert_index_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rawTablePtr ctrl hash : BitVec 64) (dqHdr dqCtrl : Dfrac) (primary : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr findInsertIndexCanonAtom.id)
      (CodeAtomLoaded findInsertIndexCanonAtom pl)
      (findInsertIndexSpec rawTablePtr ctrl hash dqHdr dqCtrl primary) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [findInsertIndexSpec]
  sym_open_inv as ⟨hx0, hx1, hk_ex, hhdr_bnd, hctrl_va, hex⟩
  rcases hk_ex with ⟨k, hk2, hk30, hlen⟩
  have hpow_ge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hpow_max : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  have hshape : primary.length = 4 ∨ 8 ≤ primary.length := by rw [hlen]; exact pow2_ge4_shape hk2
  obtain ⟨targetStep, hstep_div, hstep_lt, hfound, hprev⟩ :=
    first_special_group_primary hk2 hlen hex hash
  rw [hlen] at hstep_div hstep_lt hfound hprev hctrl_va
  let bs := mirrorCtrlBytes (2 ^ k) primary
  have hbs_len : bs.length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length hlen (pow2_ge4_shape hk2)
  let pos0 := probeGroupPos hash (2 ^ k) 0
  have hpos0_eq : pos0 = hash.toNat % 2 ^ k := probeGroupPos_zero _ _
  have hpos0_lt : pos0 < 2 ^ k := by rw [hpos0_eq]; exact Nat.mod_lt _ (by omega)
  have hand_h1 : (hash &&& BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 pos0 := by
    rw [and_pow2_sub1_eq _ (by omega : k ≤ 63), ← hpos0_eq]
  have hrb0 : rb0 = { rb0 with x0 := rawTablePtr, x1 := hash } := by
    cases rb0; simp only at hx0 hx1; subst hx0 hx1; rfl
  conv => arg 3; rw [hlen, hrb0]
  sym_steps 2
  have hfocus_p0 := ptsTo_focus_u64 ctrl dqCtrl bs (off := pos0) (by omega)
  conv => arg 3; rw [hand_h1, hfocus_p0]
  sym_step
  apply reaches_bind_regs; intro rb_p0 hrb_p0
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded findInsertIndexCanonAtom pl ∗ regsOwn rb_p0 ∗ ptsTo ctrl dqCtrl bs ∗
      (ptsToU64 rawTablePtr dqHdr ctrl ∗
        ptsToU64 (rawTablePtr + 8#64) dqHdr (BitVec.ofNat 64 (2 ^ k - 1)) ∗
        StackBelow rb0.sp 0))
    (by dsimp only; rw [hfocus_p0]; sep_perm) ?_
  conv => arg 3; rw [hrb_p0]
  refine step_atom_cmlt8b (atom := findInsertIndexCanonAtom) (off := 0x0c) (rn := 0#5) (rd := 0#5)
    Entails.rfl 0#5 0#5 (hcont := ?_)
  conv => arg 3; simp only [readVReg128_v0, writeVReg128_v0]
  sym_step
  have hcmlt0 : (evalCmltZero8b ((leWord64 bs pos0).zeroExtend 128)).truncate 64 =
      expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary pos0 l))) := by
    simpa [bs, hlen] using cmlt_leWord64_mirror_truncate64 hshape (by omega : pos0 < primary.length)
  conv => arg 3; rw [hcmlt0]
  sym_branch hcbz0
  · have hstep_pos : 1 ≤ targetStep := by
      apply Classical.byContradiction; intro h0
      obtain rfl : targetStep = 0 := by omega
      obtain ⟨wLane, hwLane_lt, hwLane_spec⟩ := hfound
      have hm_ne : packMask8 (fun l => isSpecialTag (groupLaneByte primary pos0 l)) ≠ 0#8 :=
        (packMask8_ne_zero_iff _).mpr ⟨wLane, hwLane_lt, hwLane_spec⟩
      have hexp_ne64 : expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary pos0 l))) ≠ 0#64 :=
        fun hz => hm_ne ((expandByteMask_eq_zero_iff _).mp hz)
      exact hexp_ne64 (beq_iff_eq.mp hcbz0)
    sym_step
    refine find_insert_probe_loop rb0 ctrl dqCtrl primary hash k targetStep
      hk2 hk30 hlen hctrl_va hstep_lt hfound hprev
      (find_insert_at_18 rb0 ctrl dqCtrl primary hash k targetStep
        hk2 hk30 hlen hctrl_va hex hstep_div hstep_lt hfound hprev ?_)
      (targetStep - 1) 1 _ (by decide) (by omega)
      {} rfl rfl rfl rfl rfl rfl
    intro rb' slot hcs' _hsp' hx30' hx0' hprop
    conv => lhs; rw [← hlen]
    rw [hx30']
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_intro_left hcs' ?_
    refine Entails.trans ?_
      (sepConj_mono_right (regsOwn rb') (sepConj_mono_right (StackBelow rb0.sp 0)
        (sepExists_intro _ slot)))
    refine Entails.trans ?_
      (sepConj_mono_right (regsOwn rb') (sepConj_mono_right (StackBelow rb0.sp 0)
        (pure_sepConj_intro_left (And.intro hx0' hprop) Entails.rfl)))
    sep_cancel
  · have hstep_zero : targetStep = 0 := by
      apply Classical.byContradiction; intro hne0
      have hm_zero : packMask8 (fun l => isSpecialTag (groupLaneByte primary pos0 l)) = 0#8 :=
        (packMask8_eq_zero_iff _).mpr fun l hl => hprev 0 l (by omega) hl
      have hexp_zero : expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary pos0 l))) = 0#64 :=
        (expandByteMask_eq_zero_iff _).mpr hm_zero
      rw [hexp_zero] at hcbz0; simp at hcbz0
    subst hstep_zero
    refine find_insert_at_18 rb0 ctrl dqCtrl primary hash k 0
      hk2 hk30 hlen hctrl_va hex hstep_div hstep_lt hfound hprev ?_
      _ {} rfl rfl rfl rfl rfl rfl
    intro rb' slot hcs' _hsp' hx30' hx0' hprop
    conv => lhs; rw [← hlen]
    rw [hx30']
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_intro_left hcs' ?_
    refine Entails.trans ?_
      (sepConj_mono_right (regsOwn rb') (sepConj_mono_right (StackBelow rb0.sp 0)
        (sepExists_intro _ slot)))
    refine Entails.trans ?_
      (sepConj_mono_right (regsOwn rb') (sepConj_mono_right (StackBelow rb0.sp 0)
        (pure_sepConj_intro_left (And.intro hx0' hprop) Entails.rfl)))
    sep_cancel

/-! ## 5. Exported Template & `SwissTableAt` Bridge Theorems -/

/-- Placement-generic `AbiCallOk` template for any crate-emitted `RawTableInner::find_insert_index`
    atom matching `FindInsertIndexAtomOk`. -/
theorem find_insert_index_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hok : FindInsertIndexAtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (rawTablePtr ctrl hash : BitVec 64) (dqHdr dqCtrl : Dfrac) (primary : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (findInsertIndexSpec rawTablePtr ctrl hash dqHdr dqCtrl primary) := by
  let pl' : LinkPlacement :=
    { pl with
      atomAddr := fun id => if id == findInsertIndexCanonAtom.id then pl.atomAddr atom.id else pl.atomAddr id
      veneerAt := fun _ _ => none }
  have hbase : pl.atomAddr atom.id = pl'.atomAddr findInsertIndexCanonAtom.id := by simp [pl']
  have hloaded : CodeAtomLoaded atom pl = CodeAtomLoaded findInsertIndexCanonAtom pl' :=
    codeAtomLoaded_branch26_map_eq atom findInsertIndexCanonAtom pl pl' id
      hok.align_eq hok.bytes_eq hbase (by rw [hok.relocs_eq]; rfl)
      (by intro r hr; rw [hok.relocs_eq] at hr; cases hr)
      (by intro r hr; rw [hok.relocs_eq] at hr; cases hr)
      hven (fun _ => rfl)
  rw [hbase]
  exact AbiCallOk.mono_ctx (hcode.trans (Entails.of_eq hloaded))
    (find_insert_index_canon_ok onExit pl' rawTablePtr ctrl hash dqHdr dqCtrl primary)

/-- Ready-to-use `SwissTableAt` bridge for `RawTableInner::find_insert_index`, preserving the full
    table ownership `SwissTableAt` and returning a vacant bucket index (`isFull = false`) on a
    `TAG_EMPTY`-free probe chain from `hash`. -/
theorem find_insert_index_swiss_atom_ok {K V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hok : FindInsertIndexAtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (block : BitVec 64 → Nat → SepProp) (bucketSize bucketAlign : Nat)
    (hashFn : K → BitVec 64) (entryRep : BitVec 64 → K → V → SepProp)
    (rawTablePtr ctrl hash : BitVec 64) (dqHdr : Dfrac) (st : SwissTableState K V) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (findInsertIndexSwissSpec block bucketSize bucketAlign hashFn entryRep rawTablePtr ctrl hash dqHdr st) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [findInsertIndexSwissSpec, SwissTableAt]
  sym_open_inv as ⟨hx0, hx1, hhdr_bnd, hinv, hsz, hal, hbuck_pos, hctrl_off, hctrl_va, hctrl_al⟩
  have hne : st.entries ≠ [] := by
    intro hnil; dsimp only [SwissTableState.buckets] at hbuck_pos; rw [hnil] at hbuck_pos; simp at hbuck_pos
  have hinv_shape : ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ st.entries.length = 2 ^ k := by
    rcases hinv with ⟨hnil, _⟩ | ⟨k, hk2, hk30, hlen, _⟩
    · exact absurd hnil hne
    · exact ⟨k, hk2, hk30, hlen⟩
  obtain ⟨i0, hi0_lt, hi0_emp⟩ := SwissTableState.Inv_exists_empty hinv hne
  let primary := st.ctrlBytes hashFn
  have hplen : primary.length = st.entries.length := by
    simp [primary, SwissTableState.ctrlBytes]
  have hex : ∃ i : Nat, ∃ hi : i < primary.length, isSpecialTag (primary[i]'hi) = true := by
    refine ⟨i0, by omega, ?_⟩
    have hget : st.entries[i0]'hi0_lt = BucketEntry.empty := by
      rw [List.getElem?_eq_getElem hi0_lt] at hi0_emp; exact Option.some.inj hi0_emp
    simp only [primary, SwissTableState.ctrlBytes, List.getElem_map, hget, BucketEntry.ctrlByte]
    exact tagEmpty_isSpecialTag
  have hcall := find_insert_index_atom_ok (onExit := onExit) atom hok hven hcode
    rawTablePtr ctrl hash dqHdr .full primary
  let ctrlOff := tableCtrlOffset bucketSize bucketAlign st.buckets
  let totalBytes := tableAllocBytes bucketSize bucketAlign st.buckets
  let F : SepProp :=
    ptsToUninit (ctrl - BitVec.ofNat 64 ctrlOff) (ctrlOff - bucketSize * st.buckets) ∗
    SwissBucketsBelowAt bucketSize entryRep ctrl st.entries ∗
    block (ctrl - BitVec.ofNat 64 ctrlOff) totalBytes
  have hframe := Reaches.frame F (hcall rb0 0 hsp (Nat.le_refl _))
  dsimp only [findInsertIndexSpec] at hframe
  refine Reaches.conseq ?_ (fun pc' => ?_) hframe
  · have hmir : st.mirroredCtrl hashFn = mirrorCtrlBytes primary.length primary := by
      dsimp only [SwissTableState.mirroredCtrl, SwissTableState.buckets, primary]
      rw [hplen]
    have hblen : st.buckets = primary.length := by dsimp [SwissTableState.buckets]; omega
    refine Entails.trans (Q := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (ptsToU64 rawTablePtr dqHdr ctrl ∗
          ptsToU64 (rawTablePtr + 8#64) dqHdr (BitVec.ofNat 64 (primary.length - 1)) ∗
          ptsTo ctrl .full (mirrorCtrlBytes primary.length primary)) ∗ F)
      (by rw [← hmir, ← hblen]; dsimp only [F, ctrlOff, totalBytes]; sep_perm) ?_
    sep_frame
    refine ⟨hx0, hx1, ?_, by omega, ?_, hex⟩
    · rcases hinv_shape with ⟨k, hk2, hk30, hlen⟩; exact ⟨k, hk2, hk30, by omega⟩
    · dsimp only [SwissTableState.buckets] at hctrl_va; omega
  · rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hcs => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_intro_left hcs ?_
    simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun slot => ?_
    refine Entails.trans ?_ (sepExists_intro _ slot)
    refine Entails.trans (Q := ⌜rb'.x0 = BitVec.ofNat 64 slot ∧
        ∃ hlt : slot < primary.length, isSpecialTag (primary[slot]'hlt) = true ∧
          (primary.length = 4 ∨
            ∃ step lane : Nat, step ≤ primary.length / 8 ∧ step < primary.length ∧ lane < 8 ∧
              (probeGroupPos hash primary.length step + lane) % primary.length = slot ∧
              ∀ s l : Nat, s < step → l < 8 →
                isSpecialTag (groupLaneByte primary (probeGroupPos hash primary.length s) l) = false)⌝ ∗
        (regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          ptsToU64 rawTablePtr dqHdr ctrl ∗
          ptsToU64 (rawTablePtr + 8#64) dqHdr (BitVec.ofNat 64 (primary.length - 1)) ∗
          ptsTo ctrl .full (mirrorCtrlBytes primary.length primary) ∗ F))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hx0', hlt_p, hspec_p, hchain_p⟩ => ?_
    have hlt_e : slot < st.entries.length := by omega
    have hvac : (st.entries[slot]'hlt_e).isFull = false := by
      have hcb : (st.entries[slot]'hlt_e).ctrlByte hashFn = primary[slot]'hlt_p := by
        simp [primary, SwissTableState.ctrlBytes]
      rw [← hcb] at hspec_p
      cases he : st.entries[slot]'hlt_e with
      | empty => rfl
      | deleted => rfl
      | full k v =>
        rw [he] at hspec_p; simp [BucketEntry.ctrlByte] at hspec_p
    have hchain_e :
        st.entries.length = 4 ∨
          ∃ step lane : Nat,
            step ≤ st.entries.length / 8 ∧
            step < st.entries.length ∧
            lane < 8 ∧
            (probeGroupPos hash st.entries.length step + lane) % st.entries.length = slot ∧
            (∀ s l : Nat, s < step → l < 8 →
              st.laneByte hashFn (probeGroupPos hash st.entries.length s) l ≠ TAG_EMPTY) := by
      rcases hchain_p with h4 | ⟨step, lane, hsd, hsl, hl8, hmod, hprev⟩
      · left; omega
      · right
        refine ⟨step, lane, by omega, by omega, hl8, by rwa [← hplen], ?_⟩
        intro s l hs hl hemp
        have hns := hprev s l hs hl
        have hlb : st.laneByte hashFn (probeGroupPos hash st.entries.length s) l =
            groupLaneByte primary (probeGroupPos hash primary.length s) l := by
          simp [SwissTableState.laneByte, primary, hplen]
        rw [hlb] at hemp; rw [hemp] at hns
        exact Bool.noConfusion hns
    have hmir : mirrorCtrlBytes primary.length primary = st.mirroredCtrl hashFn := by
      dsimp only [SwissTableState.mirroredCtrl, SwissTableState.buckets, primary]
      rw [hplen]
    have hblen : primary.length = st.buckets := by dsimp [SwissTableState.buckets]; omega
    rw [hmir, hblen]
    dsimp only [F, ctrlOff, totalBytes]
    have hP1 : rb'.x0 = BitVec.ofNat 64 slot ∧
        ∃ hlt : slot < st.entries.length,
          (st.entries[slot]'hlt).isFull = false ∧
          (st.entries.length = 4 ∨
            ∃ step lane : Nat,
              step ≤ st.entries.length / 8 ∧ step < st.entries.length ∧ lane < 8 ∧
              (probeGroupPos hash st.entries.length step + lane) % st.entries.length = slot ∧
              ∀ s l : Nat, s < step → l < 8 →
                st.laneByte hashFn (probeGroupPos hash st.entries.length s) l ≠ TAG_EMPTY) :=
      ⟨hx0', hlt_e, hvac, hchain_e⟩
    have hP2 : st.Inv hashFn ∧ 0 < bucketSize ∧ 0 < bucketAlign ∧ 0 < st.buckets ∧
        tableCtrlOffset bucketSize bucketAlign st.buckets ≤ ctrl.toNat ∧
        ctrl.toNat + st.buckets + GROUP_WIDTH < 2 ^ 63 ∧
        (ctrl - BitVec.ofNat 64 (tableCtrlOffset bucketSize bucketAlign st.buckets)).toNat %
          tableCtrlAlign bucketAlign = 0 :=
      ⟨hinv, hsz, hal, hbuck_pos, hctrl_off, hctrl_va, hctrl_al⟩
    refine Entails.trans (pure_sepConj_intro_left hP1 (pure_sepConj_intro_left hP2 Entails.rfl))
      (by sep_perm)

end VerifiedLibraries.RustStd.Collections
