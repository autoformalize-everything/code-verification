/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Generated.V4.HbRemoveV4
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Proofs.Pure.SwissTable
import CaseStudies.Hashbrown.Proofs.V4.V4Simd
import CaseStudies.Hashbrown.Proofs.V4.V4Steps
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# Machine Verification of `hashbrown_remove` (`CaseStudies.Hashbrown.Proofs.V4.Remove`)

Verifies `hashbrown_remove(&mut map, k)` against `hbRemoveSpec` via ProofLib V4 `Shallow`
(`Generated.HbRemoveV4.hbRemove_l2` and `hbRemove_lowerSound`, `NoTpidr`):
- Materializes `TableBucketsOwn` at `Reaches` entry into a contiguous `FlatSlab` (`FlatFallback`)
  via `reaches_materialize_tableBucketsOwn`, then enters `RegionLiftTerm` via
  `reaches_of_regionLiftTerm_noTpidr_bupd` over `WorldState SepProp` (`mkMem2`: Origin 0 = 32B
  `.mut` `RawMapHdr`, Origin 1 = `ctrl`, `w.user = block ∗ bucketsSlab.interp`).
- Lifts both the outer triangular NEON probe loop (`b1`) and the inner H2-match loop (`b2`) via
  `RegionLiftTerm` + `regionLiftTerm_loop`.
- Reads header/control bytes via `wpOps_load_world`, reads bucket keys/values via
  `wpOps_load_flatSlab` + `flatSlab_readBucket_{key,val}`, writes control bytes and header
  updates via `wpOps_store_world` (framing untouched origins by `rfl` via `v4_frame`/`v4_origin_rw`),
  and repacks the buckets slab at return via `flatSlabMatchesEntries_erase` +
  `flatSlab_to_tableBucketsOwn`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.IPM AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbRemoveV4

/-! ## 1. Pure Probe, BitVec, & Shallow Byte Helpers -/

private abbrev atomIpm : AtomSep.IPM.IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocLookup cliMapLookup; split
    · rfl
    · exact assocLookup_eq_cliMapLookup k rest

private theorem assocErase_eq_cliMapErase (k : BitVec 64) :
    ∀ m : CliMap, assocErase k m = cliMapErase k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocErase cliMapErase; split
    · exact assocErase_eq_cliMapErase k rest
    · rw [assocErase_eq_cliMapErase k rest]

private theorem cliMap_nil_of_entries_nil {m : CliMap}
    (href : RefinesAssocMap [] m) : m = [] := by
  have hlen : m.length = 0 := href.2.1.symm
  cases m with | nil => rfl | cons _ _ => simp at hlen

private theorem cliMapLookup_none_of_probe_empty
    {entries : List BucketEntry} {k growthLeft items step emptyLane : Nat}
    {m : CliMap} (key : BitVec 64)
    (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hempty_lt : emptyLane < 8)
    (hempty : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) step) emptyLane = TAG_EMPTY)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s l : Nat, s ≤ step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ val : BitVec 64,
        entries[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key val)) :
    cliMapLookup key m = none := by
  rw [← assocLookup_eq_cliMapLookup]
  cases hlook : assocLookup key m with
  | none => rfl
  | some val =>
    exfalso
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hlook
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨s, l, _, hl_lt, hnot_pad, hmod, hprev_ne⟩ := hprobe idx key val hget
      rw [hlen] at hnot_pad hmod hprev_ne
      by_cases hgt : step < s
      · exact hprev_ne step emptyLane hgt hempty_lt hempty
      · have hgl_eq : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key := by
          unfold groupLaneByte; rw [hlen]; simp only [hnot_pad, ↓reduceIte, hmod, hget]; rfl
        exact hno_match s l (by omega) hl_lt hgl_eq val (hmod ▸ hget)

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat x (by omega), BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  omega

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have h16 : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [show (0xfffffffffffffff0#64 : BitVec 64) = -16#64 from rfl,
      ← BitVec.sub_eq_add_neg,
      show ∀ a b c : BitVec 64, a - b - c = a - (b + c) from fun a b c => by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
            BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc],
      h16]

private theorem inner_val_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  rw [← inner_slot_addr_eq ctrl hidx, BitVec.add_assoc]; rfl

private theorem full_of_groupLaneByte_eq_h2Tag {entries : List BucketEntry} {k pos lane : Nat}
    {key : BitVec 64} (hlen : entries.length = 2 ^ k)
    (hgl : groupLaneByte entries pos lane = h2Tag key) :
    ∃ k' v' : BitVec 64,
      entries[(pos + lane) % (2 ^ k)]? = some (.full k' v') ∧ h2Tag k' = h2Tag key := by
  have hidx_lt : (pos + lane) % (2 ^ k) < entries.length := by
    rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  have hnot_pad : ¬(entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := fun hpad =>
    h2Tag_ne_tagEmpty key (hgl.symm.trans (by unfold groupLaneByte; simp [hpad]))
  obtain ⟨e, he⟩ : ∃ e, entries[(pos + lane) % (2 ^ k)]? = some e :=
    ⟨entries[(pos + lane) % (2 ^ k)]'hidx_lt, List.getElem?_eq_getElem hidx_lt⟩
  have hcb : e.ctrlByte = h2Tag key := by
    rw [hlen] at hnot_pad; unfold groupLaneByte at hgl
    simp only [hlen, hnot_pad, ↓reduceIte, he] at hgl; exact hgl
  obtain ⟨k', v', rfl, hh2⟩ := isFull_of_ctrlByte_eq_h2Tag hcb
  exact ⟨k', v', he, hh2⟩

private theorem pow2_shape {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · exact Or.inl (by subst h2; rfl)
  · exact Or.inr (by have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 3 ≤ k by omega); omega)

private theorem fullCapacity_lt_pow2 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) < 2 ^ k := by
  have hlo : 4 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2; omega
  unfold fullCapacity; split
  · omega
  · split
    · omega
    · have hk4 : 4 ≤ k := by match k with | 0 | 1 | 2 | 3 => omega | _ + 4 => omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]
      have hm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      change (2 ^ m * 8) / 8 * 7 < 2 ^ m * 8
      rw [Nat.mul_div_cancel _ (by omega)]; omega

private theorem probeGroupPos_step_succ (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    (BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) step) + BitVec.ofNat 64 ((step + 1) * 8)) &&&
      BitVec.ofNat 64 (2 ^ k - 1) =
    BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : probeGroupPos hash (2 ^ k) (step + 1) < 2 ^ k := by
    unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [Nat.mul_comm (step + 1) 8]
  apply BitVec.eq_of_toNat_eq
  rw [probeGroupPos_succ_bv hash hk hstep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem expandByteMask_and_msb_eq_zero_iff (m8 : BitVec 8) :
    (expandByteMask m8 &&& 0x8080808080808080#64 = 0#64) ↔ m8 = 0#8 := by
  have aux : ∀ x : BitVec 8,
      ((expandByteMask x &&& 0x8080808080808080#64 == 0#64) = (x == 0#8)) := by decide +kernel
  have h := aux m8
  constructor
  · intro heq; rw [beq_iff_eq.mpr heq] at h; exact beq_iff_eq.mp h.symm
  · intro heq; subst heq; decide

private theorem packMask8_eq_zero_iff (f : Nat → Bool) :
    packMask8 f = 0#8 ↔ ∀ i < 8, f i = false := by
  constructor
  · intro hz i hi
    have hget := congrArg (fun x : BitVec 8 => x.getLsbD i) hz
    rw [packMask8_getLsbD f hi] at hget; simpa using hget
  · intro hf; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [packMask8_getLsbD f hi, hf i hi]; simp

private theorem packMask8_congr {f g : Nat → Bool} (h : ∀ i < 8, f i = g i) :
    packMask8 f = packMask8 g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [packMask8_getLsbD f hi, packMask8_getLsbD g hi, h i hi]

private theorem spliceBytes_singleton_eq_set :
    ∀ (bs : Bytes) (idx : Nat) (b : BitVec 8),
      idx < bs.length → spliceBytes bs idx 1 [b] = bs.set idx b
  | [], _, _, h => by simp at h
  | _ :: xs, 0, b, _ => by simp [spliceBytes]
  | x :: xs, idx + 1, b, h => by
    have ih := spliceBytes_singleton_eq_set xs idx b (by simpa using h)
    unfold spliceBytes at ih ⊢
    rw [show idx + 1 + 1 = (idx + 1) + 1 from rfl, List.take_succ_cons, List.drop_succ_cons,
      List.cons_append, List.cons_append, ih]; rfl

private theorem spliceBytes_rawMapHdrBytes_16 (h : RawMapHdr) (gl' : BitVec 64) :
    spliceBytes (rawMapHdrBytes h) 16 8 (leBytes64 gl') =
      rawMapHdrBytes { h with growthLeft := gl' } := by
  simp [spliceBytes, rawMapHdrBytes, AsmCore.leBytes64]

private theorem spliceBytes_rawMapHdrBytes_24 (h : RawMapHdr) (it' : BitVec 64) :
    spliceBytes (rawMapHdrBytes h) 24 8 (leBytes64 it') =
      rawMapHdrBytes { h with items := it' } := by
  simp [spliceBytes, rawMapHdrBytes, AsmCore.leBytes64]

private theorem readSlice_w64_leWord64 {st : MemState} {oid off : Nat} {bs : Bytes}
    (hBs : st.bytes oid = bs) (hBound : off + 8 ≤ bs.length) :
    Val.decodeLE .w64 (st.readSlice ⟨oid, off, 8⟩) = .int .w64 (leWord64 bs off) := by
  unfold MemState.readSlice
  rw [hBs]
  rw [← AtomSep.Pure.leBytes64_word64OfBytesLE hBound, val_decodeLE_w64]

/-! ## 2. Shallow Stepping & `WorldState` Helpers -/

private abbrev noKeyInGroup (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) : Prop :=
  ∀ l < 8, groupLaneByte entries pos l = h2Tag key →
    ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)

private abbrev ctrlBytesOf (k : Nat) (entries : List BucketEntry) : Bytes :=
  mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)

local macro "rm_enter" _i:num : tactic => `(tactic| wp_erased_enter)

section FastStep
variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

private theorem wpOps_p_const {w : W} {c : BitVec w.bits} {args : List VarId} (hArgs : args = [])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w c :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.const w c) args :: rest) env k :=
  wpOps_pure_ent (by rw [hArgs]; rfl) hCont

private theorem wpOps_p_const128 {c : BitVec 128} {args : List VarId} (hArgs : args = [])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 c :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.const128 c) args :: rest) env k :=
  wpOps_pure_ent (by rw [hArgs]; rfl) hCont

private theorem wpOps_p_bin {op : BinOp} {w : W} {args : List VarId} {a b : BitVec w.bits}
    (hArgs : envGetList env args = [.int w a, .int w b])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (evalBinOp op w a b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.bin op w) args :: rest) env k :=
  wpOps_pure_ent (by rw [hArgs]; simp [evalCorePureOp, Val.asInt_int, argAt]) hCont

private theorem wpOps_p_un {op : UnOp} {w : W} {args : List VarId} {a : BitVec w.bits}
    (hArgs : envGetList env args = [.int w a])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (evalUnOp op w a) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.un op w) args :: rest) env k :=
  wpOps_pure_ent (by rw [hArgs]; simp [evalCorePureOp, Val.asInt_int, argAt]) hCont

private theorem wpOps_p_cmp {p : CmpPred} {w : W} {args : List VarId} {a b : BitVec w.bits}
    (hArgs : envGetList env args = [.int w a, .int w b])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool (evalCmpPred p w a b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.cmp p w) args :: rest) env k :=
  wpOps_pure_ent (by rw [hArgs]; simp [evalCorePureOp, Val.asInt_int, argAt]) hCont

private theorem wpOps_p_zext {w1 w2 : W} {args : List VarId} {a : BitVec w1.bits}
    (hArgs : envGetList env args = [.int w1 a])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w2 (a.zeroExtend w2.bits) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.zext w1 w2) args :: rest) env k :=
  wpOps_pure_ent (by rw [hArgs]; simp [evalCorePureOp, Val.asInt_int, argAt]) hCont

private theorem wpOps_p_trunc {w1 w2 : W} {args : List VarId} {a : BitVec w1.bits}
    (hArgs : envGetList env args = [.int w1 a])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w2 (a.truncate w2.bits) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.trunc w1 w2) args :: rest) env k :=
  wpOps_pure_ent (by rw [hArgs]; simp [evalCorePureOp, Val.asInt_int, argAt]) hCont

private theorem wpOps_p_insertBits {w : W} {lo len : Nat} {args : List VarId} {a b : BitVec w.bits}
    (hArgs : envGetList env args = [.int w a, .int w b])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w (bvInsertBits lo len a b) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.insertBits w lo len) args :: rest) env k :=
  wpOps_pure_ent (by rw [hArgs]; simp [evalCorePureOp, Val.asInt_int, argAt]) hCont

private theorem wpOps_r_scalarToV128 {args : List VarId} {vVar : VarId} {v : BitVec 64}
    (hArgs : args = [vVar]) (hv : envGet env vVar = .int .w64 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 (v.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x103 args :: rest) env k := by
  rw [hArgs]; exact wpOps_isaRaw_scalarToV128_w64 hv hCont

private theorem wpOps_r_fmovWFromS {args : List VarId} {vVar : VarId} {v : BitVec 128}
    (hArgs : args = [vVar]) (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 ((v.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x110 args :: rest) env k := by
  rw [hArgs]; exact wpOps_isaRaw_fmovWFromS hv hCont

private theorem wpOps_r_fmovXFromD {args : List VarId} {vVar : VarId} {v : BitVec 128}
    (hArgs : args = [vVar]) (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 (v.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x111 args :: rest) env k := by
  rw [hArgs]; exact wpOps_isaRaw_fmovXFromD hv hCont

private theorem wpOps_r_cmeq8B {args : List VarId} {aVar bVar : VarId} {a b : BitVec 128}
    (hArgs : args = [aVar, bVar]) (ha : envGet env aVar = .v128 a) (hb : envGet env bVar = .v128 b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 8 a b (fun x y => if x == y then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x291 args :: rest) env k := by
  rw [hArgs]; exact wpOps_isaRaw_cmeq8B ha hb hCont

private theorem wpOps_r_umaxv8B {args : List VarId} {vVar : VarId} {v : BitVec 128}
    (hArgs : args = [vVar]) (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (Id.run do
        let mut cur : BitVec 128 := 0#128
        for i in [:8] do
          let lane := (v >>> (i * 8)) &&& 0xff#128
          if cur.ult lane then cur := lane
        return cur) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x68a args :: rest) env k := by
  rw [hArgs]; exact wpOps_isaRaw_umaxv8B hv hCont

private theorem wpOps_r_dup8BGpr {args : List VarId} {vVar : VarId} {xn : BitVec 64}
    (hArgs : args = [vVar]) (hv : envGet env vVar = .int .w64 xn)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 0#128 (fun _ => (xn.zeroExtend 128) &&& 0xff#128)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x1011 args :: rest) env k := by
  rw [hArgs]; exact wpOps_isaRaw_dup8BGpr hv hCont

private theorem wpOps_t_br {blkId target : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {brArgs : List VarId} {vals : List Val}
    (hArgs : envGetList env brArgs = vals) (hCont : P ⊢ jump target vals) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br target brArgs) env') :=
  wpOps_br (by rw [hArgs]; exact hCont)

private theorem wpOps_t_ret {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {rArgs : List VarId} {vals : List Val}
    (hArgs : envGetList env rArgs = vals) (hCont : P ⊢ post vals) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret rArgs) env') :=
  wpOps_ret (by rw [hArgs]; exact hCont)

end FastStep

local macro "rm_pstep" : tactic =>
  `(tactic| (
    conv => arg 2; arg 7; whnf; arg 1; whnf; try (arg 1; whnf)
    first
    | ((with_reducible apply wpOps_p_const); (focus rfl))
    | ((with_reducible apply wpOps_p_const128); (focus rfl))
    | ((with_reducible apply wpOps_p_bin); (focus rfl); dsimp only [evalBinOp])
    | ((with_reducible apply wpOps_p_un); (focus rfl); dsimp only [evalUnOp])
    | ((with_reducible apply wpOps_p_cmp); (focus rfl); dsimp only [evalCmpPred])
    | ((with_reducible apply wpOps_p_zext); (focus rfl))
    | ((with_reducible apply wpOps_p_trunc); (focus rfl))
    | ((with_reducible apply wpOps_p_insertBits); (focus rfl))
    | ((with_reducible apply wpOps_r_scalarToV128); (focus rfl); (focus rfl))
    | ((with_reducible apply wpOps_r_fmovWFromS); (focus rfl); (focus rfl))
    | ((with_reducible apply wpOps_r_fmovXFromD); (focus rfl); (focus rfl))
    | ((with_reducible apply wpOps_r_cmeq8B); (focus rfl); (focus rfl); (focus rfl))
    | ((with_reducible apply wpOps_r_umaxv8B); (focus rfl); (focus rfl))
    | ((with_reducible apply wpOps_r_dup8BGpr); (focus rfl); (focus rfl))))

local macro "rm_psteps" : tactic => `(tactic| repeat rm_pstep)

/-- Step a `.load` against the `FlatSlab` embedded in `w.user = blkRes ∗ s.interp`, keeping
    `interpWorld sepPropState w ∗ F` intact. -/
private theorem wpOps_load_user_slab {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {wMem : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {mem : MemState} {blkRes F : SepProp} {s : FlatSlab} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBound : off + wMem.bytes ≤ s.len)
    (hCont : (interpWorld (L := atomIpm) sepPropState ⟨mem, blkRes ∗ s.interp (L := atomIpm)⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE wMem (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes) :: env) k) :
    (interpWorld (L := atomIpm) sepPropState ⟨mem, blkRes ∗ s.interp (L := atomIpm)⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load wMem addrVar :: rest) env k := by
  rw [interpWorld_atom_eq, sepPropState_interp] at hCont ⊢
  dsimp only at hCont ⊢
  refine Entails.trans (Q := s.interp (L := atomIpm) ∗ (interp (L := atomIpm) mem ∗ blkRes ∗ F))
    (by sep_perm) ?_
  refine wpOps_load_flatSlab hAddr hBound ?_
  exact Entails.trans (by sep_perm) hCont

/-- Build the 2-origin `WorldState` for an allocated table (`Origin 0` = 32B `RawMapHdr`,
    `Origin 1` = `ctrl` array, `user` = `blkRes ∗ bucketsSlab.interp`). -/
private abbrev mkAllocWorld (mapPtr : BitVec 64) (h : RawMapHdr) (k : Nat)
    (entries : List BucketEntry) (blkRes : SepProp) (s : FlatSlab) : WorldState SepProp :=
  ⟨mkMem2 ⟨.mut, ⟨mapPtr, 32⟩⟩ (rawMapHdrBytes h)
          ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩ (ctrlBytesOf k entries),
   blkRes ∗ s.interp (L := atomIpm)⟩

private theorem mkAllocWorld_wellSized {mapPtr : BitVec 64} {h : RawMapHdr} {k : Nat}
    {entries : List BucketEntry} {blkRes : SepProp} {s : FlatSlab}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) :
    (mkAllocWorld mapPtr h k entries blkRes s).mem.WellSized :=
  wellSized_mkMem2 (rawMapHdrBytes_length h)
    (mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2))

/-! ## 3. Shallow `RegionLiftTerm` Commit Path (`b6 → (b9 | b7) → b10`) -/

private theorem hb_remove_blk10 {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop} {F : SepProp}
    (mapPtr key v' : BitVec 64) (h : RawMapHdr) (k idx : Nat)
    (entries : List BucketEntry) (blkRes : SepProp) (s : FlatSlab)
    (e' : BucketEntry) (gl' tag64 : BitVec 64) (mem10 : MemState)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k)
    (hget : entries[idx]? = some (.full key v'))
    (hmap_nw : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hctrl_nat : 16 * entries.length ≤ h.ctrl.toNat)
    (hctrl_nw : h.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hsMatch : FlatSlabMatchesEntries h.ctrl entries s)
    (hNotFull : ∀ k0 v0, e' ≠ .full k0 v0)
    (htag8 : tag64.truncate 8 = e'.ctrlByte)
    (hOrig : mem10.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩])
    (hB0 : mem10.bytes 0 = rawMapHdrBytes { h with growthLeft := gl' })
    (hB1 : mem10.bytes 1 = ctrlBytesOf k entries)
    (hWs10 : mem10.WellSized)
    (hret :
      (rawMapHdrOwn mapPtr .full { h with growthLeft := gl', items := h.items - 1#64 } ∗
       ptsTo h.ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗
       blkRes ∗ TableBucketsOwn h.ctrl (entries.set idx e') ∗ F) ⊢
        post [.int .w64 1#64, .int .w64 v'])
    (hPostBupd : ∀ r, (|==> post r) ⊢ post r) :
    (interpWorld (L := atomIpm) sepPropState ⟨mem10, blkRes ∗ s.interp (L := atomIpm)⟩ ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbRemove_l2 ab
        post tailPost onExit 10
        [.int .w64 mapPtr, .int .w64 h.ctrl,
         .int .w64 (h.ctrl + BitVec.ofNat 64 (groupBeforeOffset (2 ^ k) idx)),
         .int .w64 (h.ctrl - (BitVec.ofNat 64 idx <<< 4)),
         .int .w64 tag64, .int .w64 (BitVec.ofNat 64 idx)] := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  let gbOff := groupBeforeOffset (2 ^ k) idx
  have hgb_lt : gbOff < 2 ^ k := groupBeforeOffset_lt hk30
  have hmir_lt : mirrorWriteOffset (2 ^ k) idx < 2 ^ k + 8 := mirrorWriteOffset_lt hk30
  have hmir_addr :
      (h.ctrl + BitVec.ofNat 64 gbOff) + 8#64 =
        h.ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) idx) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]
    change (gbOff % 2 ^ 64 + 8) % 2 ^ 64 = (gbOff + 8) % 2 ^ 64; omega
  have hctrl_after :
      ((ctrlBytesOf k entries).set idx e'.ctrlByte).set (mirrorWriteOffset (2 ^ k) idx) e'.ctrlByte =
        ctrlBytesOf k (entries.set idx e') := by
    dsimp only [ctrlBytesOf]
    rw [setCtrl_mirrorCtrlBytes e'.ctrlByte hk2 hk30 (by simp [hlen]) hidx, List.map_set]
  rm_enter 10
  rm_psteps
  -- 1. Store primary control byte at Origin 1, offset `idx`
  refine wpOps_store_world (s := ⟨1, idx, 1⟩) rfl
    ⟨⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩, by rw [hOrig]; rfl, rfl, hctrl_nw, by dsimp only; omega⟩
    ⟨rfl, ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩, by rw [hOrig]; rfl, hctrl_nw, by dsimp only; omega, rfl⟩
    hWs10 ?_
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, W.bits]
  have hWs11 : (mem10.writeSlice ⟨1, idx, 1⟩ (Val.encodeLE .w8 (Val.int .w8 (tag64.truncate 8)))).WellSized :=
    wellSized_writeSlice hWs10 rfl fun o ho => by rw [hOrig] at ho; cases ho; dsimp only; omega
  rm_psteps
  -- 2. Load `items` from Origin 0, offset 24 (untouched by Origin 1 write by `rfl`!)
  refine wpOps_load_world (s := ⟨0, 24, 8⟩) (o := ⟨.mut, ⟨mapPtr, 32⟩⟩) rfl
    (by dsimp only [WorldState.withMem]; v4_origin_rw; rw [hOrig]; rfl)
    ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, by dsimp only [WorldState.withMem]; v4_origin_rw; rw [hOrig]; rfl, hmap_nw, by dsimp only; omega, rfl⟩
    hWs11 ?_
  have hItemsRead :
      Val.decodeLE .w64 ((mem10.writeSlice ⟨1, idx, 1⟩
        (Val.encodeLE .w8 (Val.int .w8 (tag64.truncate 8)))).readSlice ⟨0, 24, 8⟩) =
      .int .w64 h.items := by
    rw [readSlice_writeSlice_ne mem10 (s₁ := ⟨1, idx, 1⟩) (s₂ := ⟨0, 24, 8⟩) _ (show (0 : OriginId) ≠ 1 by decide)]
    unfold MemState.readSlice; rw [hB0, rawMapHdrBytes_take_24, val_decodeLE_w64]
  dsimp only [WorldState.withMem]
  rw [hItemsRead]
  rm_psteps
  -- 3. Store mirror control byte at Origin 1, offset `mirrorWriteOffset (2^k) idx`
  refine wpOps_store_world (s := ⟨1, mirrorWriteOffset (2 ^ k) idx, 1⟩)
    (by simpa [envGet, Val.as64] using hmir_addr)
    ⟨⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩, by dsimp only [WorldState.withMem]; v4_origin_rw; rw [hOrig]; rfl, rfl, hctrl_nw, by dsimp only; omega⟩
    ⟨rfl, ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩, by dsimp only [WorldState.withMem]; v4_origin_rw; rw [hOrig]; rfl, hctrl_nw, by dsimp only; omega, rfl⟩
    hWs11 ?_
  have hWs12 : ((mem10.writeSlice ⟨1, idx, 1⟩ (Val.encodeLE .w8 (Val.int .w8 (tag64.truncate 8)))).writeSlice
      ⟨1, mirrorWriteOffset (2 ^ k) idx, 1⟩ (Val.encodeLE .w8 (Val.int .w8 (tag64.truncate 8)))).WellSized :=
    wellSized_writeSlice hWs11 rfl fun o ho => by
      dsimp only [MemState.writeSlice, MemState.writeOrigin] at ho
      rw [hOrig] at ho; cases ho; dsimp only; omega
  rm_psteps
  -- 4. Load value `v'` from `bucketsSlab` (`FlatSlab`) via `wpOps_load_flatSlab` + `flatSlab_readBucket_val`
  have hValAddr : (h.ctrl - (BitVec.ofNat 64 idx <<< ((4#64 : BitVec 64).toNat % W.w64.bits))) +
      0xfffffffffffffff8#64 = s.base + BitVec.ofNat 64 (16 * (entries.length - 1 - idx) + 8) := by
    rw [flatSlab_bucketVal_addr hctrl_nat (by rw [hlen]; exact hidx) hsMatch.1]
    exact inner_val_addr_eq h.ctrl (by omega)
  refine wpOps_load_user_slab (off := 16 * (entries.length - 1 - idx) + 8)
    (by simpa [envGet, Val.as64, W.bits] using hValAddr) (by rw [hsMatch.2.1, hlen]; dsimp only [MemW.bytes]; omega) ?_
  rw [flatSlab_bucketVal_addr hctrl_nat (by rw [hlen]; exact hidx) hsMatch.1,
      flatSlab_readBucket_val hsMatch hget]
  rm_psteps
  -- 5. Store `items - 1` into Origin 0, offset 24 (Origin 1 untouched by `rfl`!)
  refine wpOps_store_world (s := ⟨0, 24, 8⟩) rfl
    ⟨⟨.mut, ⟨mapPtr, 32⟩⟩, by dsimp only [WorldState.withMem]; v4_origin_rw; rw [hOrig]; rfl, rfl, hmap_nw, by dsimp only; omega⟩
    ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, by dsimp only [WorldState.withMem]; v4_origin_rw; rw [hOrig]; rfl, hmap_nw, by dsimp only; omega, rfl⟩
    hWs12 ?_
  rm_psteps
  refine wpOps_t_ret (vals := [.int .w64 1#64, .int .w64 v']) rfl ?_
  let mem12 := (mem10.writeSlice ⟨1, idx, 1⟩ (Val.encodeLE .w8 (Val.int .w8 (tag64.truncate 8)))).writeSlice
    ⟨1, mirrorWriteOffset (2 ^ k) idx, 1⟩ (Val.encodeLE .w8 (Val.int .w8 (tag64.truncate 8)))
  let memFin := mem12.writeSlice ⟨0, 24, 8⟩ (Val.encodeLE .w64 (Val.int .w64 (h.items - 1#64)))
  have hFin0 : memFin.bytes 0 = rawMapHdrBytes { h with growthLeft := gl', items := h.items - 1#64 } := by
    have hEnc : Val.encodeLE .w64 (Val.int .w64 (h.items - 1#64)) = leBytes64 (h.items - 1#64) := rfl
    have hPre0 : mem12.bytes 0 = mem10.bytes 0 := by dsimp only [mem12]; v4_frame
    have hW0 : memFin.bytes 0 = spliceBytes (mem12.bytes 0) 24 8 (leBytes64 (h.items - 1#64)) := by
      dsimp only [memFin, MemState.writeSlice, MemState.writeOrigin]; simp [hEnc]
    rw [hW0, hPre0, hB0, spliceBytes_rawMapHdrBytes_24]
  have hFin1 : memFin.bytes 1 = ctrlBytesOf k (entries.set idx e') := by
    have hEnc : Val.encodeLE .w8 (Val.int .w8 (tag64.truncate 8)) = [e'.ctrlByte] := by rw [htag8]; rfl
    have hFr : memFin.bytes 1 = mem12.bytes 1 := by dsimp only [memFin]; v4_frame
    rw [hFr]; dsimp only [mem12, MemState.writeSlice, MemState.writeOrigin]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hB1, hEnc, spliceBytes_singleton_eq_set _ idx _ (by rw [hclen]; omega),
        spliceBytes_singleton_eq_set _ _ _ (by rw [List.length_set, hclen]; exact hmir_lt),
        hctrl_after]
  have hInterpFin : interp (L := atomIpm) memFin =
      (rawMapHdrOwn mapPtr .full { h with growthLeft := gl', items := h.items - 1#64 } ∗
       ptsTo h.ctrl .full (ctrlBytesOf k (entries.set idx e'))) := by
    have hOrigFin : memFin.origins = [some ⟨.mut, ⟨mapPtr, 32⟩⟩, some ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩] := hOrig
    unfold interp; rw [hOrigFin]
    change (ptsTo mapPtr .full (memFin.bytes 0) ∗ (ptsTo h.ctrl .full (memFin.bytes 1) ∗ emp)) = _
    rw [sepConj_emp, hFin0, hFin1, rawMapHdrOwn_eq_ptsTo]
  have hSlabPack : s.interp (L := atomIpm) ⊢ |==> TableBucketsOwn h.ctrl (entries.set idx e') :=
    flatSlab_to_tableBucketsOwn h.ctrl (entries.set idx e') s (by simpa using hctrl_nat)
      (flatSlabMatchesEntries_erase idx e' hNotFull hsMatch)
  refine Entails.trans ?_ (hPostBupd _)
  rw [interpWorld_atom_eq, sepPropState_interp]
  change ((interp (L := atomIpm) memFin ∗ (blkRes ∗ s.interp (L := atomIpm))) ∗ F) ⊢ _
  rw [hInterpFin]
  refine Entails.trans (Q := s.interp (L := atomIpm) ∗
      (rawMapHdrOwn mapPtr .full { h with growthLeft := gl', items := h.items - 1#64 } ∗
       ptsTo h.ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ blkRes ∗ F)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hSlabPack) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans ?_ hret
  sep_perm

private theorem hbRemove_l2_blk6 : hbRemove_l2.blocks[6]? = some
    { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
      ops := [.pure (.const128 0xffffffffffffffffffffffffffffffff#128) [], .pure (.bin .add .w64) [4, 1],
              .load .w64 0, .isaRaw 0x103 [0], .pure (.const .w64 8#64) [], .pure (.bin .sub .w64) [5, 0],
              .pure (.bin .and .w64) [0, 8], .pure (.bin .add .w64) [10, 0], .load .w64 0, .isaRaw 0x103 [0],
              .isaRaw 0x291 [6, 9], .isaRaw 0x291 [1, 10], .isaRaw 0x111 [1], .isaRaw 0x111 [1],
              .pure (.un .rbit .w64) [1], .pure (.un .clz .w64) [1], .pure (.un .clz .w64) [1],
              .pure (.const .w64 3#64) [], .pure (.bin .lshr .w64) [1, 0], .pure (.const .w64 3#64) [],
              .pure (.bin .lshr .w64) [4, 0], .pure (.bin .add .w64) [2, 0], .pure (.const .w64 7#64) [],
              .pure (.cmp .ule .w64) [1, 0]]
      term := .condBr 0 9 [28, 27, 16, 25, 24] 7 [28, 27, 16, 25, 24] } := by decide +kernel

private theorem hb_remove_commit_lift {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr key : BitVec 64) (h : RawMapHdr) (k : Nat)
    (entries : List BucketEntry) (blkRes : SepProp) (s : FlatSlab)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hmap_nw : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hctrl_nat : 16 * entries.length ≤ h.ctrl.toNat)
    (hctrl_nw : h.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hsMatch : FlatSlabMatchesEntries h.ctrl entries s)
    (hcommit : ∀ (idx : Nat) (v' : BitVec 64) (e' : BucketEntry) (gl' : BitVec 64) (F : SepProp),
      idx < 2 ^ k → entries[idx]? = some (.full key v') →
      ((e' = .empty ∧ gl' = h.growthLeft + 1#64 ∧
          lowestSetBit8 (removeEmptyMaskAfter entries idx) +
            clz8 (removeEmptyMaskBefore entries idx) ≤ 7) ∨
        (e' = .deleted ∧ gl' = h.growthLeft)) →
      (rawMapHdrOwn mapPtr .full { h with growthLeft := gl', items := h.items - 1#64 } ∗
       ptsTo h.ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗
       blkRes ∗ TableBucketsOwn h.ctrl (entries.set idx e') ∗ F) ⊢
        post [.int .w64 1#64, .int .w64 v'])
    (hPostBupd : ∀ r, (|==> post r) ⊢ post r) :
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbRemove_l2 ab
      post tailPost onExit sepPropState
      { entry := 6, bodyBlocks := [6, 7, 9, 10], exits := [] }
      (fun args w => ∃ idx v',
        idx < 2 ^ k ∧ entries[idx]? = some (.full key v') ∧
        w = mkAllocWorld mapPtr h k entries blkRes s ∧
        args = [.int .w64 mapPtr, .int .w64 h.ctrl, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
                .int .w64 (h.ctrl - (BitVec.ofNat 64 idx <<< 4)), .int .w64 (BitVec.ofNat 64 idx)])
      (fun _ _ _ => False) := by
  intro args w F hPre _
  rcases hPre with ⟨idx, v', hidx, hget, rfl, rfl⟩
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hb_cases : entries.length = 4 ∨ 8 ≤ entries.length := by rw [hlen]; exact pow2_shape hk2
  have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  have hws0 := mkAllocWorld_wellSized (mapPtr := mapPtr) (h := h) (blkRes := blkRes) (s := s) hk2 hlen
  let gbOff := groupBeforeOffset (2 ^ k) idx
  have hgb_lt : gbOff < 2 ^ k := groupBeforeOffset_lt hk30
  have hgb_bv : (BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 gbOff := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hlane_eq : ∀ p < 2 ^ k, ∀ l < 8,
      byteLane64 (leWord64 (ctrlBytesOf k entries) p) l = groupLaneByte entries p l := by
    intro p hp l hl
    have h1 := byteLane64_leWord64_mirrorCtrlBytes hb_cases (by rw [hlen]; exact hp) hl
    rwa [hlen] at h1
  have hmask : ∀ p < 2 ^ k,
      packMask8 (fun i => byteLane64 (leWord64 (ctrlBytesOf k entries) p) i == TAG_EMPTY) =
        packMask8 (fun i => groupLaneByte entries p i == TAG_EMPTY) := fun p hp =>
    packMask8_congr fun i hi => by rw [hlane_eq p hp i hi]
  let wAfter := leWord64 (ctrlBytesOf k entries) idx
  let wBefore := leWord64 (ctrlBytesOf k entries) gbOff
  let tz := lowestSetBit8 (removeEmptyMaskAfter entries idx)
  let lz := clz8 (removeEmptyMaskBefore entries idx)
  have htz_le : tz ≤ 8 := lowestSetBit8_le_eight _
  have hlz_le : lz ≤ 8 := clz8_le_eight _
  have htzlz_bv : BitVec.ofNat 64 tz + BitVec.ofNat 64 lz = BitVec.ofNat 64 (tz + lz) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- Block 6: load 8B ctrl groups at `idx` and `gbOff` from Origin 1
  wp_erased_enter with hbRemove_l2_blk6
  rm_psteps
  refine wpOps_load_world (s := ⟨1, idx, 8⟩) (o := ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩) rfl rfl
    ⟨rfl, ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩, rfl, hctrl_nw, by dsimp only; omega, rfl⟩ hws0 ?_
  rw [readSlice_w64_leWord64 (oid := 1) (off := idx) (bs := ctrlBytesOf k entries) rfl (by rw [hclen]; omega)]
  rm_psteps
  rw [hgb_bv]
  refine wpOps_load_world (s := ⟨1, gbOff, 8⟩) (o := ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩) rfl rfl
    ⟨rfl, ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩, rfl, hctrl_nw, by dsimp only; omega, rfl⟩ hws0 ?_
  rw [readSlice_w64_leWord64 (oid := 1) (off := gbOff) (bs := ctrlBytesOf k entries) rfl (by rw [hclen]; omega)]
  rm_psteps
  rw [v4_cmeq8B_allFF_eq wAfter _ rfl, v4_cmeq8B_allFF_eq wBefore _ rfl,
      hmask idx hidx, hmask gbOff hgb_lt,
      Pure.truncate64_zeroExtend128, Pure.truncate64_zeroExtend128]
  have htz_rw :
      BitVec.ofNat 64 (bvClz (bvRbit (expandByteMask (removeEmptyMaskAfter entries idx)))) >>>
        ((3#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 tz :=
    bvClz_bvRbit_expandByteMask_shr3 _
  have hlz_rw :
      BitVec.ofNat 64 (bvClz (expandByteMask (packMask8 fun i => groupLaneByte entries gbOff i == TAG_EMPTY))) >>>
        ((3#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 lz := by
    rw [show (packMask8 fun i => groupLaneByte entries gbOff i == TAG_EMPTY) =
        removeEmptyMaskBefore entries idx by dsimp only [removeEmptyMaskBefore, gbOff]; rw [hlen]]
    exact bvClz_expandByteMask_shr3 _
  rw [show (packMask8 fun i => groupLaneByte entries idx i == TAG_EMPTY) =
      removeEmptyMaskAfter entries idx from rfl, htz_rw, hlz_rw, htzlz_bv]
  apply wpOps_condBr_split rfl
  · intro hbr
    have hle7 : tz + lz ≤ 7 := by
      have hle := BitVec.le_def.mp (of_decide_eq_true hbr)
      have c7 : (7#64 : BitVec 64).toNat = 7 := rfl
      rw [BitVec.toNat_ofNat, c7] at hle; change (tz + lz) % 2 ^ 64 ≤ 7 at hle; omega
    dsimp only [envGetList, List.map, envGet]
    rm_enter 9
    rm_psteps
    -- Load `growthLeft` from Origin 0, offset 16, increment, store back to Origin 0, offset 16
    refine wpOps_load_world (s := ⟨0, 16, 8⟩) (o := ⟨.mut, ⟨mapPtr, 32⟩⟩) rfl rfl
      ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, rfl, hmap_nw, by dsimp only; omega, rfl⟩ hws0 ?_
    have hGlRead : Val.decodeLE .w64 ((mkAllocWorld mapPtr h k entries blkRes s).mem.readSlice ⟨0, 16, 8⟩) =
        .int .w64 h.growthLeft := by
      unfold MemState.readSlice; dsimp only [mkAllocWorld, mkMem2]
      change Val.decodeLE .w64 (List.take 8 (List.drop 16 (rawMapHdrBytes h))) = _
      rw [rawMapHdrBytes_take_16, val_decodeLE_w64]
    rw [hGlRead]
    rm_psteps
    refine wpOps_store_world (s := ⟨0, 16, 8⟩) rfl
      ⟨⟨.mut, ⟨mapPtr, 32⟩⟩, rfl, rfl, hmap_nw, by dsimp only; omega⟩
      ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, rfl, hmap_nw, by dsimp only; omega, rfl⟩ hws0 ?_
    rm_psteps
    refine wpOps_t_br (vals := [.int .w64 mapPtr, .int .w64 h.ctrl,
      .int .w64 (h.ctrl + BitVec.ofNat 64 gbOff),
      .int .w64 (h.ctrl - (BitVec.ofNat 64 idx <<< 4)),
      .int .w64 0xff#64, .int .w64 (BitVec.ofNat 64 idx)]) rfl ?_
    exact hb_remove_blk10 mapPtr key v' h k idx entries blkRes s .empty (h.growthLeft + 1#64) 0xff#64 _
      hk2 hk30 hlen hidx hget hmap_nw hctrl_nat hctrl_nw hsMatch (fun _ _ hc => by cases hc) rfl rfl
      (by
        dsimp only [mkAllocWorld, mkMem2, MemState.writeSlice, MemState.writeOrigin]
        simp only [beq_self_eq_true, ↓reduceIte]
        exact spliceBytes_rawMapHdrBytes_16 h (h.growthLeft + 1#64))
      rfl
      (wellSized_writeSlice hws0 rfl fun o ho => by
        dsimp only [mkAllocWorld, mkMem2] at ho; cases ho; dsimp only; omega)
      (hcommit idx v' .empty (h.growthLeft + 1#64) F hidx hget (Or.inl ⟨rfl, rfl, hle7⟩))
      hPostBupd
  · intro _
    dsimp only [envGetList, List.map, envGet]
    rm_enter 7
    rm_psteps
    refine wpOps_t_br (vals := [.int .w64 mapPtr, .int .w64 h.ctrl,
      .int .w64 (h.ctrl + BitVec.ofNat 64 gbOff),
      .int .w64 (h.ctrl - (BitVec.ofNat 64 idx <<< 4)),
      .int .w64 0x80#64, .int .w64 (BitVec.ofNat 64 idx)]) rfl ?_
    exact hb_remove_blk10 mapPtr key v' h k idx entries blkRes s .deleted h.growthLeft 0x80#64 _
      hk2 hk30 hlen hidx hget hmap_nw hctrl_nat hctrl_nw hsMatch (fun _ _ hc => by cases hc) rfl rfl
      rfl rfl hws0
      (hcommit idx v' .deleted h.growthLeft F hidx hget (Or.inr ⟨rfl, rfl⟩))
      hPostBupd

/-! ## 4. Shallow `RegionLiftTerm` + `regionLiftTerm_loop` Inner & Outer Probe Loops -/

private theorem hb_remove_inner_lift {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr key step8 : BitVec 64) (w128 h2v : BitVec 128)
    (h : RawMapHdr) (k pos : Nat) (entries : List BucketEntry)
    (blkRes : SepProp) (s : FlatSlab)
    (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (hctrl_nat : 16 * entries.length ≤ h.ctrl.toNat)
    (hsMatch : FlatSlabMatchesEntries h.ctrl entries s) :
    let w0 := mkAllocWorld mapPtr h k entries blkRes s
    let inv : List Val → WorldState SepProp → Prop := fun args w =>
      w = w0 ∧ ∃ m8 : BitVec 8,
        m8 ≠ 0#8 ∧
        (∀ l < 8, m8.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) ∧
        (∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8.getLsbD l = false →
          ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)) ∧
        args = [.int .w64 mapPtr, .int .w64 key, .int .w64 h.ctrl,
                .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 step8,
                .v128 h2v, .v128 0xffffffffffffffffffffffffffffffff#128,
                .int .w64 (BitVec.ofNat 64 pos), .v128 w128,
                .int .w64 (expandByteMask m8 &&& 0x8080808080808080#64)]
    let exitPost : RegionPost SepProp := fun b args w =>
      w = w0 ∧
      ((b = 6 ∧ ∃ idx v',
          idx < 2 ^ k ∧ entries[idx]? = some (.full key v') ∧
          args = [.int .w64 mapPtr, .int .w64 h.ctrl, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
                  .int .w64 (h.ctrl - (BitVec.ofNat 64 idx <<< 4)), .int .w64 (BitVec.ofNat 64 idx)]) ∨
       (b = 4 ∧ noKeyInGroup entries k pos key ∧
          args = [.int .w64 mapPtr, .int .w64 key, .int .w64 h.ctrl,
                  .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 step8,
                  .v128 h2v, .v128 0xffffffffffffffffffffffffffffffff#128,
                  .int .w64 (BitVec.ofNat 64 pos), .v128 w128]))
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbRemove_l2 ab
      post tailPost onExit sepPropState
      { entry := 2, bodyBlocks := [2, 3], exits := [4, 6] } inv exitPost := by
  intro w0 inv exitPost
  let μ : List Val → WorldState SepProp → Nat := fun args _ =>
    match args with
    | [_, _, _, _, _, _, _, _, _, .int .w64 mask64] => mask64.toNat
    | _ => 0
  refine regionLiftTerm_loop inv μ exitPost fun m args w F ⟨hInv, hMeas⟩ hExit => ?_
  rcases hInv with ⟨rfl, m8, hm8_ne, hsub, hchecked, rfl⟩
  let mask64 := expandByteMask m8 &&& 0x8080808080808080#64
  have hspec := v4_rbit_clz_lsr3_msbMask_spec m8 hm8_ne
  let lane := lowestSetBit8 m8
  let m8' := (m8 - 1#8) &&& m8
  have hlane_lt : lane < 8 := hspec.1
  have hlane_bv : (BitVec.ofNat 64 (bvClz (bvRbit mask64))) >>> ((3#64 : BitVec 64).toNat % 64) =
      BitVec.ofNat 64 lane := hspec.2.1
  have hlane_set : m8.getLsbD lane = true := hspec.2.2.1
  have hclear_eq : (mask64 - 1#64) &&& mask64 = expandByteMask m8' &&& 0x8080808080808080#64 :=
    hspec.2.2.2.2.1
  have hbits' : ∀ i < 8, m8'.getLsbD i = (decide (i ≠ lane) && m8.getLsbD i) :=
    hspec.2.2.2.2.2.2
  obtain ⟨k', v', hget, _⟩ := full_of_groupLaneByte_eq_h2Tag hlen (hsub lane hlane_lt hlane_set)
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  let idx := (pos + lane) % (2 ^ k)
  have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hidx_bv :
      (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 idx := by
    rw [and_two_pow_sub_one_eq _ hk30,
        show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  have hKeyAddr :
      (h.ctrl - (BitVec.ofNat 64 idx <<< ((4#64 : BitVec 64).toNat % W.w64.bits))) +
        0xfffffffffffffff0#64 = s.base + BitVec.ofNat 64 (16 * (entries.length - 1 - idx)) := by
    rw [flatSlab_bucketSlot_addr hctrl_nat (by rw [hlen]; exact hidx_lt) hsMatch.1]
    exact inner_slot_addr_eq h.ctrl (by omega : idx < 2 ^ 30)
  rm_enter 2
  rm_psteps
  rw [hlane_bv, hidx_bv]
  -- Load key `k'` directly from `bucketsSlab` via `wpOps_load_flatSlab` + `flatSlab_readBucket_key`!
  refine wpOps_load_user_slab (off := 16 * (entries.length - 1 - idx))
    (by simpa [envGet, Val.as64, W.bits] using hKeyAddr) (by rw [hsMatch.2.1, hlen]; dsimp only [MemW.bytes]; omega) ?_
  rw [flatSlab_bucketSlot_addr hctrl_nat (by rw [hlen]; exact hidx_lt) hsMatch.1,
      flatSlab_readBucket_key hsMatch hget]
  rm_psteps
  apply wpOps_condBr_split rfl
  · intro hbr
    have heq : key = k' := beq_iff_eq.mp hbr
    subst heq
    dsimp only [envGetList, List.map, envGet]
    exact hExit 6 _ w0 (by simp) (Or.inr ⟨by simp, rfl, Or.inl ⟨rfl, idx, v', hidx_lt, hget, rfl⟩⟩)
  · intro hbr
    have hne : key ≠ k' := beq_eq_false_iff_ne.mp hbr
    dsimp only [envGetList, List.map, envGet]
    rm_enter 3
    rm_psteps
    have hchecked' : ∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8'.getLsbD l = false →
        ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val) := fun l hl hgl' hclr val hfull => by
      rw [hbits' l hl] at hclr
      by_cases hll : l = lane
      · subst hll; rw [hget] at hfull; cases hfull; exact hne rfl
      · simp [hll] at hclr; exact hchecked l hl hgl' hclr val hfull
    apply wpOps_condBr_split rfl
    · intro hbr2
      have hne0 : (mask64 - 1#64) &&& mask64 ≠ 0#64 := bne_iff_ne.mp hbr2
      have hm8'_ne : m8' ≠ 0#8 := fun h0 => hne0 (by rw [hclear_eq, h0]; decide)
      have hlt64 : ((mask64 - 1#64) &&& mask64).toNat < mask64.toNat := by
        have hpos64 : 0 < mask64.toNat := Classical.byContradiction fun h0 => by
          have hm0 : mask64 = 0#64 := BitVec.eq_of_toNat_eq (by change mask64.toNat = 0; omega)
          exact hm8_ne ((expandByteMask_and_msb_eq_zero_iff m8).mp hm0)
        have hsub1 : (mask64 - 1#64).toNat = mask64.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ mask64.toNat; omega)]; rfl
        have hle : ((mask64 - 1#64) &&& mask64).toNat ≤ (mask64 - 1#64).toNat :=
          Nat.and_le_left
        omega
      dsimp only [envGetList, List.map, List.reverse, List.reverseAux, envGet,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [hclear_eq] at hlt64 ⊢
      exact hExit 2 _ w0 (by simp) (Or.inl ⟨rfl,
        ⟨rfl, m8', hm8'_ne,
          fun l hl hset => by rw [hbits' l hl, Bool.and_eq_true] at hset; exact hsub l hl hset.2,
          hchecked', rfl⟩,
        by dsimp only [μ, mask64] at hMeas hlt64 ⊢; omega⟩)
    · intro hbr2
      have heq0 : (mask64 - 1#64) &&& mask64 = 0#64 := bne_eq_false_iff_eq.mp hbr2
      have hm8'_zero : m8' = 0#8 :=
        (expandByteMask_and_msb_eq_zero_iff m8').mp (by rw [← hclear_eq]; exact heq0)
      dsimp only [envGetList, List.map, envGet]
      exact hExit 4 _ w0 (by simp)
        (Or.inr ⟨by simp, rfl, Or.inr ⟨rfl,
          fun l hl hgl' => hchecked' l hl hgl' (by rw [hm8'_zero]; simp), rfl⟩⟩)

private theorem hb_remove_outer_lift {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (mapPtr key : BitVec 64) (h : RawMapHdr) (k : Nat)
    (entries : List BucketEntry) (m : CliMap) (blkRes : SepProp) (s : FlatSlab)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href : RefinesAssocMap entries m)
    (hctrl_nat : 16 * entries.length ≤ h.ctrl.toNat)
    (hctrl_nw : h.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hsMatch : FlatSlabMatchesEntries h.ctrl entries s) :
    let w0 := mkAllocWorld mapPtr h k entries blkRes s
    let h2v := mapSimdLanes false 8 0#128 (fun _ => ((fxState key >>> 57).zeroExtend 128) &&& 0xff#128)
    let inv : List Val → WorldState SepProp → Prop := fun args w =>
      w = w0 ∧ ∃ step : Nat, ∃ posRaw : BitVec 64,
        step ≤ 2 ^ k ∧
        (∀ s0 l : Nat, s0 < step → l < 8 →
          groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s0) l ≠ TAG_EMPTY) ∧
        (∀ s0 < step, noKeyInGroup entries k (probeGroupPos (fxHash key) (2 ^ k) s0) key) ∧
        posRaw &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) ∧
        args = [.int .w64 mapPtr, .int .w64 key, .int .w64 h.ctrl,
                .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 posRaw,
                .int .w64 (BitVec.ofNat 64 (step * 8)),
                .v128 h2v, .v128 0xffffffffffffffffffffffffffffffff#128]
    let exitPost : RegionPost SepProp := fun b args w =>
      w = w0 ∧
      ((b = 6 ∧ ∃ idx v',
          idx < 2 ^ k ∧ entries[idx]? = some (.full key v') ∧
          args = [.int .w64 mapPtr, .int .w64 h.ctrl, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
                  .int .w64 (h.ctrl - (BitVec.ofNat 64 idx <<< 4)), .int .w64 (BitVec.ofNat 64 idx)]) ∨
       (b = 8 ∧ cliMapLookup key m = none ∧ args = [.int .w64 key]))
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbRemove_l2 ab
      post tailPost onExit sepPropState
      { entry := 1, bodyBlocks := [1, 2, 3, 4, 5], exits := [6, 8] } inv exitPost := by
  intro w0 h2v inv exitPost
  let μ : List Val → WorldState SepProp → Nat := fun args _ =>
    match args with
    | [_, _, _, _, _, .int .w64 step8, _, _] => 2 ^ k - step8.toNat / 8
    | _ => 0
  refine regionLiftTerm_loop inv μ exitPost fun rem args w F ⟨hInv, hMeas⟩ hExit => ?_
  rcases hInv with ⟨rfl, step, posRaw, hstep_le, hno_empty, hno_match, hpos_mask, rfl⟩
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hstep_lt : step < 2 ^ k := Classical.byContradiction fun hge => by
    have hne : entries ≠ [] := fun hnil => by
      have := Nat.two_pow_pos k; rw [hnil] at hlen; simp at hlen; omega
    obtain ⟨s0, _, hs_lt, ⟨l, hl, hempty⟩, _⟩ := SwissTableInv_first_empty_group hinv hne (fxHash key)
    rw [hlen] at hs_lt hempty
    exact hno_empty s0 l (by omega) hl hempty
  have hstep8_toNat : (BitVec.ofNat 64 (step * 8)).toNat = step * 8 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrem_eq : rem = 2 ^ k - step := by
    dsimp only [μ] at hMeas; rw [hstep8_toNat, Nat.mul_div_cancel _ (by omega)] at hMeas; exact hMeas.symm
  let pos := probeGroupPos (fxHash key) (2 ^ k) step
  let cw := leWord64 (ctrlBytesOf k entries) pos
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hb_cases : entries.length = 4 ∨ 8 ≤ entries.length := by rw [hlen]; exact pow2_shape hk2
  have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  have hws0 := mkAllocWorld_wellSized (mapPtr := mapPtr) (h := h) (blkRes := blkRes) (s := s) hk2 hlen
  have hlane_eq : ∀ l < 8, byteLane64 cw l = groupLaneByte entries pos l := fun l hl => by
    have h1 := byteLane64_leWord64_mirrorCtrlBytes hb_cases (by rw [hlen]; exact hpos_lt) hl
    rwa [hlen] at h1
  let matchMask8 := packMask8 (fun i => byteLane64 cw i == h2Tag key)
  let emptyMask8 := packMask8 (fun i => byteLane64 cw i == TAG_EMPTY)
  -- Block 4 continuation (shared between `matchMask8 = 0` and inner loop exit 4)
  have hBlk4 : noKeyInGroup entries k pos key →
      (interpWorld (L := atomIpm) sepPropState w0 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbRemove_l2 ab
          post tailPost onExit 4
          [.int .w64 mapPtr, .int .w64 key, .int .w64 h.ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 (BitVec.ofNat 64 (step * 8)),
           .v128 h2v, .v128 0xffffffffffffffffffffffffffffffff#128,
           .int .w64 (BitVec.ofNat 64 pos), .v128 (cw.zeroExtend 128)] := fun hno_match_cur => by
    rm_enter 4
    rm_psteps
    rw [v4_cmeq8B_allFF_eq cw _ rfl, v4_umaxv8B_eq_pure, v4_umaxv8B_expandByteMask_fmovW_and1]
    apply wpOps_condBr_split rfl
    · intro hbr
      have hempty_ne : emptyMask8 ≠ 0#8 := fun h0 => by simp [emptyMask8, h0] at hbr
      dsimp only [envGetList, List.map, envGet]
      have ⟨emptyLane, hempty_lt, hempty_eq⟩ : ∃ l < 8, groupLaneByte entries pos l = TAG_EMPTY :=
        Classical.byContradiction fun hnone_l => hempty_ne <|
          (packMask8_eq_zero_iff _).mpr fun l hl => by
            rw [hlane_eq l hl]; exact beq_eq_false_iff_ne.mpr fun heq => hnone_l ⟨l, hl, heq⟩
      have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href hempty_lt hempty_eq hno_empty
        (fun s0 l hs hl hgl val =>
          if hlt : s0 < step then hno_match s0 hlt l hl hgl val
          else by have hse : s0 = step := (by omega); subst hse; exact hno_match_cur l hl hgl val)
      exact hExit 8 _ w0 (by simp) (Or.inr ⟨by simp, rfl, Or.inr ⟨rfl, hnone, rfl⟩⟩)
    · intro hbr
      have hempty_zero : emptyMask8 = 0#8 :=
        Classical.byContradiction fun hne => by simp [emptyMask8, hne] at hbr
      dsimp only [envGetList, List.map, envGet]
      rm_enter 5
      rm_psteps
      have hno_empty_cur : ∀ l < 8, groupLaneByte entries pos l ≠ TAG_EMPTY := fun l hl heq => by
        have hf0 := (packMask8_eq_zero_iff _).mp hempty_zero l hl
        rw [hlane_eq l hl, heq] at hf0; exact absurd hf0 (by decide)
      have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
        BitVec.eq_of_toNat_eq (by
          have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]; omega)
      have hstep8_next : (BitVec.ofNat 64 ((step + 1) * 8)).toNat = (step + 1) * 8 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine wpOps_t_br (vals := [.int .w64 mapPtr, .int .w64 key, .int .w64 h.ctrl,
        .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
        .int .w64 (BitVec.ofNat 64 pos + (BitVec.ofNat 64 (step * 8) + 8#64)),
        .int .w64 (BitVec.ofNat 64 (step * 8) + 8#64),
        .v128 h2v, .v128 0xffffffffffffffffffffffffffffffff#128]) rfl ?_
      rw [hstep8]
      exact hExit 1 _ w0 (by simp) (Or.inl ⟨rfl,
        ⟨rfl, step + 1, BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8), by omega,
          fun s0 l hs hl =>
            if hlt : s0 < step then hno_empty s0 l hlt hl
            else by have hse : s0 = step := (by omega); subst hse; exact hno_empty_cur l hl,
          fun s0 hs =>
            if hlt : s0 < step then hno_match s0 hlt
            else by have hse : s0 = step := (by omega); subst hse; exact hno_match_cur,
          probeGroupPos_step_succ (fxHash key) hk30 hstep_lt, rfl⟩,
        by dsimp only [μ]; rw [hstep8_next, Nat.mul_div_cancel _ (by omega)]; omega⟩)
  -- Block 1: load 8B ctrl group from Origin 1 at offset `pos` via `wpOps_load_world`
  rm_enter 1
  rm_psteps
  rw [hpos_mask]
  refine wpOps_load_world (s := ⟨1, pos, 8⟩) (o := ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩) rfl rfl
    ⟨rfl, ⟨.mut, ⟨h.ctrl, 2 ^ k + 8⟩⟩, rfl, hctrl_nw, by dsimp only; omega, rfl⟩ hws0 ?_
  rw [readSlice_w64_leWord64 (oid := 1) (off := pos) (bs := ctrlBytesOf k entries) rfl (by rw [hclen]; omega)]
  rm_psteps
  dsimp only [h2v]
  rw [v4_cmeq8B_dup8BGpr_eq cw (fxState key >>> 57), Pure.truncate64_zeroExtend128]
  have hh2_eq : (fxState key >>> 57).truncate 8 = h2Tag key := rfl
  rw [hh2_eq]
  apply wpOps_condBr_split rfl
  · intro hbr
    have hmask_zero := (expandByteMask_and_msb_eq_zero_iff matchMask8).mp (beq_iff_eq.mp hbr)
    dsimp only [envGetList, List.map, envGet]
    exact hBlk4 fun l hl hgl => by
      exfalso; have hf0 := (packMask8_eq_zero_iff _).mp hmask_zero l hl
      rw [hlane_eq l hl, hgl] at hf0; simp at hf0
  · intro hbr
    have hnz : expandByteMask matchMask8 &&& 0x8080808080808080#64 ≠ 0#64 := beq_eq_false_iff_ne.mp hbr
    have hmask_ne : matchMask8 ≠ 0#8 := fun h0 => hnz (by rw [h0]; decide)
    dsimp only [envGetList, List.map, envGet]
    have hInner := hb_remove_inner_lift (envCtx := envCtx) (ab := ab) (post := post)
      (tailPost := tailPost) (onExit := onExit)
      mapPtr key (BitVec.ofNat 64 (step * 8)) (cw.zeroExtend 128) h2v h k pos entries blkRes s
      hk30 hlen hpos_lt hctrl_nat hsMatch
    refine hInner _ w0 F ⟨rfl, matchMask8, hmask_ne,
      fun l hl hset => by rw [packMask8_getLsbD _ hl, hlane_eq l hl, beq_iff_eq] at hset; exact hset,
      fun l hl hgl hclr => by exfalso; rw [packMask8_getLsbD _ hl, hlane_eq l hl, hgl] at hclr; simp at hclr,
      rfl⟩ fun b a' w' _ hInnerPost => ?_
    rcases hInnerPost with ⟨rfl, ⟨rfl, hMatch6⟩ | ⟨rfl, hNoKey, rfl⟩⟩
    · exact hExit 6 a' w0 (by simp) (Or.inr ⟨by simp, rfl, Or.inl ⟨rfl, hMatch6⟩⟩)
    · exact hBlk4 hNoKey

/-! ## 5. Shared Block 0 Entry & `AtomSep.AbiCallOk` Export -/

/-- Pre-reduced Block 0 and Block 1 of `hbRemove_l2` (`decide +kernel`). -/
private theorem hbRemove_l2_blk0 : hbRemove_l2.blocks[0]? = some
    { params := [.int .w64, .int .w64]
      ops := [.pure (.const .w64 0xa95#64) [], .pure (.const128 0xffffffffffffffffffffffffffffffff#128) [],
              .pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [],
              .pure (.const .w64 0x2722#64) [], .pure (.insertBits .w64 16 16) [5, 0],
              .pure (.const .w64 0xc1b7#64) [], .pure (.insertBits .w64 32 16) [1, 0],
              .pure (.const .w64 0x517c#64) [], .pure (.insertBits .w64 48 16) [1, 0],
              .pure (.const .w64 0#64) [], .pure (.bin .mul .w64) [12, 1], .pure (.bin .add .w64) [1, 0],
              .pure (.const .w64 57#64) [], .pure (.bin .lshr .w64) [2, 0], .pure (.const .w64 32#64) [],
              .pure (.bin .lshr .w64) [4, 0], .pure (.bin .xor .w64) [5, 0], .isaRaw 0x1011 [3],
              .load .w64 21, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [23, 0], .load .w64 0]
      term := .br 1 [25, 24, 3, 0, 5, 19, 4, 22] } := by decide +kernel

private theorem hbRemove_l2_blk1 : hbRemove_l2.blocks[1]? = some
    { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .v128, .v128]
      ops := [.pure (.bin .and .w64) [3, 4], .pure (.bin .add .w64) [6, 0], .load .w64 0,
              .isaRaw 0x103 [0], .isaRaw 0x291 [0, 5], .isaRaw 0x111 [0],
              .pure (.const .w64 0x8080808080808080#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
      term := .condBr 0 4 [17, 16, 15, 14, 12, 11, 10, 9, 6] 2 [17, 16, 15, 14, 12, 11, 10, 9, 6, 2] } := by
  decide +kernel

/-- Shared Block 0 stepper: computes `fxHash key` and `h2v`, loads `h.ctrl` and `h.bucketMask`
    from Origin 0 of `w0`, and branches to Block 1. -/
private theorem hb_remove_blk0 {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop} {F : SepProp}
    (mapPtr key : BitVec 64) (h : RawMapHdr) (w0 : WorldState SepProp)
    (ho0 : w0.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩))
    (hB0 : w0.mem.bytes 0 = rawMapHdrBytes h)
    (hp3 : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hws0 : w0.mem.WellSized)
    (hCont :
      (interpWorld (L := atomIpm) sepPropState w0 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbRemove_l2 ab
          post tailPost onExit 1
          [.int .w64 mapPtr, .int .w64 key, .int .w64 h.ctrl, .int .w64 h.bucketMask,
           .int .w64 (fxHash key), .int .w64 0#64,
           .v128 (mapSimdLanes false 8 0#128 (fun _ => ((fxState key >>> 57).zeroExtend 128) &&& 0xff#128)),
           .v128 0xffffffffffffffffffffffffffffffff#128]) :
    (interpWorld (L := atomIpm) sepPropState w0 ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbRemove_l2 ab
        post tailPost onExit 0 [.int .w64 mapPtr, .int .w64 key] := by
  have hseed :
      bvInsertBits 48 16 (bvInsertBits 32 16 (bvInsertBits 16 16 0xa95#64 0x2722#64) 0xc1b7#64)
        0x517c#64 = FX_SEED := by decide
  wp_erased_enter with hbRemove_l2_blk0
  rm_psteps
  rw [hseed, show (57#64 : BitVec 64).toNat % W.w64.bits = 57 from rfl,
      show (0x20#64 : BitVec 64).toNat % W.w64.bits = 32 from rfl]
  have hfx_state : key * FX_SEED = fxState key := rfl
  have hfx_hash : fxState key ^^^ (fxState key >>> 32) = fxHash key := rfl
  rw [hfx_state, hfx_hash]
  refine wpOps_load_world (addr := mapPtr) (s := ⟨0, 0, 8⟩) (o := ⟨.mut, ⟨mapPtr, 32⟩⟩)
    rfl ho0
    ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, ho0, hp3, by dsimp only; omega, by simp⟩ hws0 ?_
  have hCtrlR : Val.decodeLE .w64 (w0.mem.readSlice ⟨0, 0, 8⟩) = .int .w64 h.ctrl := by
    unfold MemState.readSlice; rw [hB0, rawMapHdrBytes_take_0, val_decodeLE_w64]
  rw [hCtrlR]
  rm_psteps
  refine wpOps_load_world (s := ⟨0, 8, 8⟩) (o := ⟨.mut, ⟨mapPtr, 32⟩⟩) rfl ho0
    ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, ho0, hp3, by dsimp only; omega, rfl⟩ hws0 ?_
  have hMaskR : Val.decodeLE .w64 (w0.mem.readSlice ⟨0, 8, 8⟩) = .int .w64 h.bucketMask := by
    unfold MemState.readSlice; rw [hB0, rawMapHdrBytes_take_8, val_decodeLE_w64]
  rw [hMaskR]
  apply wpOps_br
  dsimp only [envGetList, List.map, List.reverse, List.reverseAux, envGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  exact hCont

private def rmEmptyEnvCtx : Arm64EnvCtx :=
  { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }

/-- Atom-level contract for `hbRemoveAtom` (`hashbrown_remove`). -/
public theorem hb_remove_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbRemoveAtom.id) ctx
      (hbRemoveSpec block mapPtr key entries m) := by
  have hVen : ctx ⊢ AtomVeneersLoaded hbRemoveAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs (atom := hbRemoveAtom) (by decide))
  have hLower := hbRemove_lowerSound onExit pl ctx rmEmptyEnvCtx hcode hVen
  have hStackZero : hbRemove_hints.frameSize + hbRemove_hints.maxCalleeStack = 0 := rfl
  have hArgsEq : ∀ rb : MachineRegs, readCallConvArgs hbRemove_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] :=
    fun _ => rfl
  have hRetsEq : ∀ rb' : MachineRegs, readCallConvRets hbRemove_cc rb' = [.int .w64 rb'.x0, .int .w64 rb'.x1] :=
    fun _ => rfl
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  -- Unpack `hbRemoveSpec` precondition (`rb.x0 = mapPtr`, `rb.x1 = key`, `U64MapOwn`)
  dsimp only [hbRemoveSpec, U64MapOwn]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗
      (∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
        rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn block h entries ∗
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by
      ipm enter as [hctx, hregs, hstk, [pure hrb, hmap]]
      ipm goal split left []; · ipm goal pure; exact hrb
      ipm have exists h, [pure hp, hhdr, hback] from hyp hmap
      ipm goal exists h
      ipm goal split left []; · ipm goal pure; exact hp
      ipm frame) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1⟩ => Reaches.exists_left fun h =>
    Reaches.pure_left fun ⟨hp1, hp2, hp3, hinv, href⟩ => ?_
  by_cases hempty : entries = []
  · -- Empty unallocated map: Origin 0 = 32B `.mut` hdr, Origin 1 = 8B `.immut .discarded` static ctrl
    subst hempty
    have hm_nil : m = [] := cliMap_nil_of_entries_nil href
    subst hm_nil
    unfold TableBackingOwn
    simp only [List.isEmpty_nil, ↓reduceIte]
    refine Reaches.mono_pre
      (P' := ⌜True ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
               h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
             (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
              (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY))))
      (by sep_perm) ?_
    refine Reaches.pure_left fun ⟨_, hbmask0, hgl0, hit0, hctrl_ne, hctrl_al, hctrl_bnd⟩ => ?_
    let w0 : WorldState SepProp :=
      ⟨mkMem2 ⟨.mut, ⟨mapPtr, 32⟩⟩ (rawMapHdrBytes h)
              ⟨.immut .discarded, ⟨h.ctrl, 8⟩⟩ (List.replicate 8 TAG_EMPTY), emp⟩
    have hws0 : w0.mem.WellSized :=
      wellSized_mkMem2 (rawMapHdrBytes_length h) (by simp)
    refine reaches_of_regionLiftTerm_noTpidr_bupd (stSpec := sepPropState)
      (rv := { entry := 0, bodyBlocks := [0, 1, 4, 8], exits := [] })
      (pre := fun args w => args = [.int .w64 mapPtr, .int .w64 key] ∧ w = w0)
      (exitPost := fun _ _ _ => False)
      rfl rfl rfl hsp (by omega) hLower
      (by
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨by rw [hArgsEq, hx0, hx1], rfl⟩ ?_
        rw [interpWorld_atom_eq, sepPropState_interp, sepConj_emp, interp_mkMem2_eq, rawMapHdrOwn_eq_ptsTo]
        exact Entails.refl _)
      fun ab args w F ⟨hargs, hw⟩ _ => ?_
    subst hargs; subst hw
    refine hb_remove_blk0 mapPtr key h w0 rfl rfl hp3 hws0 ?_
    rw [hbmask0]
    wp_erased_enter with hbRemove_l2_blk1
    wp_erased_pure
    rw [BitVec.and_zero, BitVec.add_zero]
    refine wpOps_load_world (addr := h.ctrl) (s := ⟨1, 0, 8⟩) (o := ⟨.immut .discarded, ⟨h.ctrl, 8⟩⟩)
      rfl rfl
      ⟨rfl, ⟨.immut .discarded, ⟨h.ctrl, 8⟩⟩, rfl, hctrl_bnd, by dsimp only; omega, by simp⟩ hws0 ?_
    have hGrpR : Val.decodeLE .w64 (w0.mem.readSlice ⟨1, 0, 8⟩) = .int .w64 0xffffffffffffffff#64 := by
      unfold MemState.readSlice
      change Val.decodeLE .w64 (List.take 8 (List.drop 0 (List.replicate 8 TAG_EMPTY))) = _
      decide
    rw [hGrpR]
    apply wpOps_r_scalarToV128 rfl rfl
    apply wpOps_r_cmeq8B rfl rfl rfl
    apply wpOps_r_fmovXFromD rfl rfl
    wp_erased_pure
    rw [v4_cmeq8B_dup8BGpr_eq 0xffffffffffffffff#64 (fxState key >>> 57),
        Pure.truncate64_zeroExtend128]
    have hh2_eq : (fxState key >>> 57).truncate 8 = h2Tag key := rfl
    rw [hh2_eq]
    have hmask0 : packMask8 (fun i => byteLane64 0xffffffffffffffff#64 i == h2Tag key) = 0#8 := by
      rw [packMask8_eq_zero_iff]; intro i hi
      have hbyte : byteLane64 0xffffffffffffffff#64 i = TAG_EMPTY := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
      rw [hbyte]; exact beq_eq_false_iff_ne.mpr (h2Tag_ne_tagEmpty key).symm
    rw [hmask0]
    apply wpOps_condBr_split rfl
    · intro _
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rm_enter 4
      conv => arg 2; arg 7; whnf; arg 1; whnf
      apply wpOps_r_cmeq8B rfl rfl rfl
      conv => arg 2; arg 7; whnf; arg 1; whnf
      apply wpOps_r_umaxv8B rfl rfl
      conv => arg 2; arg 7; whnf; arg 1; whnf
      apply wpOps_r_fmovWFromS rfl rfl
      apply wpOps_p_const rfl
      apply wpOps_p_bin rfl; dsimp only [evalBinOp]
      apply wpOps_p_const rfl
      apply wpOps_p_cmp rfl; dsimp only [evalCmpPred]
      rw [v4_cmeq8B_allFF_eq 0xffffffffffffffff#64 _ rfl, v4_umaxv8B_eq_pure,
          v4_umaxv8B_expandByteMask_fmovW_and1]
      rw [show packMask8 (fun i => byteLane64 0xffffffffffffffff#64 i == TAG_EMPTY) = 0xff#8 by decide]
      apply wpOps_condBr_split rfl
      · intro _
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rm_enter 8
        conv => arg 2; arg 7; whnf; arg 1; whnf
        apply wpOps_p_const rfl
        refine wpOps_t_ret (vals := [.int .w64 0#64, .int .w64 key]) rfl ?_
        refine Entails.trans ?_ (bupd_intro _)
        refine retPost_intro fun rb' hrets => ?_
        rw [hRetsEq] at hrets
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hrets
        rw [interpWorld_atom_eq, sepPropState_interp, sepConj_emp, interp_mkMem2_eq, ← rawMapHdrOwn_eq_ptsTo]
        ipm enter as [[hhdr, hctrl], _]
        ipm goal exists []
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, by simp, hrets.1⟩
        · ipm ctx unfold [U64MapOwn, TableBackingOwn]
          ipm goal exists h
          simp only [List.isEmpty_nil, ↓reduceIte]
          ipm goal split left []; · ipm goal pure; exact ⟨hp1, hp2, hp3, hinv, href⟩
          ipm frame [hhdr]
          ipm goal split left []; · ipm goal pure; exact ⟨trivial, hbmask0, hgl0, hit0, hctrl_ne, hctrl_al, hctrl_bnd⟩
          ipm frame
      · intro hbr; exact absurd hbr (by decide)
    · intro hbr; exact absurd hbr (by decide)
  · -- Allocated map: materialize `TableBucketsOwn` into `FlatSlab`, enter `RegionLiftTerm`
    obtain ⟨k, hk2, hk30, hlen, hitems_cnt, hcap_eq, _, _⟩ :
        ∃ k, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k ∧
          h.items.toNat = entries.countP BucketEntry.isFull ∧
          h.items.toNat + entries.countP BucketEntry.isDeleted + h.growthLeft.toNat =
            fullCapacity (2 ^ k) ∧
          (entries.filterMap BucketEntry.key?).Nodup ∧ True := by
      rcases hinv with ⟨hnil, _, _⟩ | ⟨k, hk2, hk30, hlen, hitems, hcap, hnd, _⟩
      · exact absurd hnil hempty
      · exact ⟨k, hk2, hk30, hlen, hitems, hcap, hnd, trivial⟩
    have hne : entries.isEmpty = false := by cases entries with | nil => exact absurd rfl hempty | cons _ _ => rfl
    unfold TableBackingOwn
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
    refine Reaches.mono_pre
      (P' := ⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
               h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
               h.items = BitVec.ofNat 64 h.items.toNat ∧
               h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
               (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
               h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
               (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
               (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64⌝ ∗
             (TableBucketsOwn h.ctrl entries ∗
              (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
               rawMapHdrOwn mapPtr .full h ∗
               ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗
               block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)))))
      (by sep_perm) ?_
    refine Reaches.pure_left fun
        ⟨hbmask, hgl_bv, hit_bv, halloc_ne, halloc_al, hctrl_nat_eq, halloc_uva, halloc_u64⟩ => ?_
    have hctrl_nat : 16 * entries.length ≤ h.ctrl.toNat := by rw [hlen]; omega
    have hctrl_nw : h.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64 := by
      unfold tableAllocBytes at halloc_u64; omega
    -- Materialize `TableBucketsOwn` into a contiguous `FlatSlab` (`FlatFallback`)!
    refine reaches_materialize_tableBucketsOwn h.ctrl entries hctrl_nat fun s hsMatch => ?_
    let blkRes := block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k))
    let w0 := mkAllocWorld mapPtr h k entries blkRes s
    have hws0 := mkAllocWorld_wellSized (mapPtr := mapPtr) (h := h) (blkRes := blkRes) (s := s) hk2 hlen
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
             (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗
              blkRes ∗ s.interp (L := atomIpm)))
      (by sep_perm) ?_
    refine reaches_of_regionLiftTerm_noTpidr_bupd (stSpec := sepPropState)
      (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], exits := [] })
      (pre := fun args w => args = [.int .w64 mapPtr, .int .w64 key] ∧ w = w0)
      (exitPost := fun _ _ _ => False)
      rfl rfl rfl hsp (by omega) hLower
      (by
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨by rw [hArgsEq, hx0, hx1], rfl⟩ ?_
        rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, rawMapHdrOwn_eq_ptsTo]
        dsimp only [w0, mkAllocWorld, Kind.dq]; sep_perm)
      fun ab args w F ⟨hargs, hw⟩ _ => ?_
    subst hargs; subst hw
    let Post : List Val → SepProp := fun rets =>
      |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets hbRemove_cc rb' = rets⌝ -∗
        ∃ₛ entries' : List BucketEntry,
          ⌜entries'.length = 2 ^ k ∧
            entries'.countP BucketEntry.isDeleted ≤
              entries.countP BucketEntry.isDeleted + (if (cliMapLookup key m).isSome then 1 else 0) ∧
            (match cliMapLookup key m with
             | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v
             | none => rb'.x0 = 0#64)⌝ ∗
          U64MapOwn block mapPtr entries' (cliMapErase key m))
    have hPostBupd : ∀ r, (|==> Post r) ⊢ Post r := fun _ => Entails.of_eq (bupd_trans _)
    -- Block 0 -> Outer probe loop (`b1`) lifted via `RegionLiftTerm` + `regionLiftTerm_loop`
    refine hb_remove_blk0 mapPtr key h w0 rfl rfl hp3 hws0 ?_
    rw [hbmask]
    have hOuter := hb_remove_outer_lift (envCtx := rmEmptyEnvCtx) (ab := ab) (post := Post)
      (tailPost := Post) (onExit := fun out _ => onExit out)
      mapPtr key h k entries m blkRes s hk2 hk30 hlen hinv href hctrl_nat hctrl_nw hsMatch
    refine hOuter _ w0 F ⟨rfl, 0, fxHash key, Nat.zero_le _,
      fun _ _ hs => by omega, fun _ hs => by omega,
      by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; simp, rfl⟩
      fun b a' w' _ hOutPost => ?_
    rcases hOutPost with ⟨rfl, ⟨rfl, idx, v', hidx, hget, rfl⟩ | ⟨rfl, hnone, rfl⟩⟩
    · -- Exit 6: match found at `(idx, v')` -> `hb_remove_commit_lift`
      have hCommit := hb_remove_commit_lift (envCtx := rmEmptyEnvCtx) (ab := ab) (post := Post)
        (tailPost := Post) (onExit := fun out _ => onExit out)
        mapPtr key h k entries blkRes s hk2 hk30 hlen hp3 hctrl_nat hctrl_nw hsMatch
        (fun idx' v'' e' gl' F' hidx' hget' hcase => by
          have hlook : cliMapLookup key m = some v'' := by
            rw [← assocLookup_eq_cliMapLookup]; exact (href.2.2 key v'').mpr ⟨idx', hget'⟩
          have hit_pos : 0 < h.items.toNat := by
            have : 0 < entries.countP BucketEntry.isFull :=
              List.countP_pos_iff.mpr ⟨.full key v'', List.mem_of_getElem? hget', rfl⟩
            omega
          have hitems_sub : (h.items - 1#64).toNat = h.items.toNat - 1 := by
            have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c1]; omega), c1]
          have hgl_lt : h.growthLeft.toNat + 1 < 2 ^ 64 := by
            have := fullCapacity_lt_pow2 hk2
            have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hk30; omega
          let entries' := entries.set idx' e'
          let h' : RawMapHdr := { h with growthLeft := gl', items := h.items - 1#64 }
          have hlen' : entries'.length = 2 ^ k := by rw [List.length_set, hlen]
          have hne' : entries'.isEmpty = false := by
            cases h_e : entries' with
            | nil => have := Nat.two_pow_pos k; rw [h_e] at hlen'; simp at hlen'; omega
            | cons _ _ => rfl
          have ⟨hdel', hinv', href'⟩ :
              entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted + 1 ∧
              SwissTableInv entries' h'.growthLeft.toNat h'.items.toNat ∧
              RefinesAssocMap entries' (cliMapErase key m) := by
            rcases hcase with ⟨rfl, rfl, hle7⟩ | ⟨rfl, rfl⟩
            · have hgl_add : (h.growthLeft + 1#64).toNat = h.growthLeft.toNat + 1 := by
                have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
                rw [BitVec.toNat_add, c1, Nat.mod_eq_of_lt hgl_lt]
              have hpres := SwissTableInv_remove_empty hinv href hget' hle7
              exact ⟨by rw [hpres.2.2.2]; omega,
                by dsimp only [entries', h']; simpa [hgl_add, hitems_sub] using hpres.1,
                by rw [← assocErase_eq_cliMapErase]; exact hpres.2.1⟩
            · have hpres := SwissTableInv_remove_deleted hinv href hget'
              exact ⟨by rw [hpres.2.2.2]; omega,
                by dsimp only [entries', h']; simpa [hitems_sub] using hpres.1,
                by rw [← assocErase_eq_cliMapErase]; exact hpres.2.1⟩
          refine Entails.trans ?_ (bupd_intro _)
          refine retPost_intro fun rb' hrets => ?_
          rw [hRetsEq] at hrets
          simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hrets
          ipm enter as [hhdr, hctrl, hblk, hbkt, _]
          ipm goal exists entries'
          ipm goal split left []
          · ipm goal pure; rw [hlook]; exact ⟨by omega, by simpa using hdel', hrets⟩
          · ipm ctx unfold [U64MapOwn, TableBackingOwn]
            ipm goal exists h'
            simp only [hne', Bool.false_eq_true, ↓reduceIte, hlen']
            ipm goal split left []; · ipm goal pure; exact ⟨hp1, hp2, hp3, hinv', href'⟩
            ipm frame [hhdr]
            ipm goal split left []
            · ipm goal pure
              exact ⟨hbmask, by simp [BitVec.ofNat_toNat], by simp [BitVec.ofNat_toNat],
                halloc_ne, halloc_al, hctrl_nat_eq, halloc_uva, halloc_u64⟩
            · ipm frame)
        hPostBupd
      exact hCommit _ w0 F ⟨idx, v', hidx, hget, rfl, rfl⟩ (fun _ _ _ hb => by cases hb)
    · -- Exit 8: miss (`cliMapLookup key m = none`) -> return `(0, key)` and repack `bucketsSlab`
      rm_enter 8
      rm_psteps
      refine wpOps_t_ret (vals := [.int .w64 0#64, .int .w64 key]) rfl ?_
      have herase : cliMapErase key m = m := by
        rw [← assocErase_eq_cliMapErase]; rw [← assocLookup_eq_cliMapLookup] at hnone
        exact assocErase_of_lookup_none hnone
      have hSlabPack : s.interp (L := atomIpm) ⊢ |==> TableBucketsOwn h.ctrl entries :=
        flatSlab_to_tableBucketsOwn h.ctrl entries s hctrl_nat hsMatch
      refine Entails.trans ?_ (hPostBupd _)
      change ((interp (L := atomIpm) (mkAllocWorld mapPtr h k entries blkRes s).mem ∗
        (blkRes ∗ s.interp (L := atomIpm))) ∗ F) ⊢ _
      dsimp only [mkAllocWorld]
      rw [interp_mkMem2_eq]
      dsimp only [Kind.dq]
      rw [← rawMapHdrOwn_eq_ptsTo]
      refine Entails.trans (Q := s.interp (L := atomIpm) ∗
          (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗ blkRes ∗ F))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hSlabPack) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.trans ?_ (bupd_intro _)))
      refine retPost_intro fun rb' hrets => ?_
      rw [hRetsEq] at hrets
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hrets
      ipm enter as [hbkt, [hhdr, hctrl, hblk, _]]
      ipm goal exists entries
      ipm goal split left []
      · ipm goal pure; rw [hnone]; exact ⟨hlen, by simp, hrets.1⟩
      · rw [herase]
        ipm ctx unfold [U64MapOwn, TableBackingOwn]
        ipm goal exists h
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
        ipm goal split left []; · ipm goal pure; exact ⟨hp1, hp2, hp3, hinv, href⟩
        ipm frame [hhdr]
        ipm goal split left []
        · ipm goal pure
          exact ⟨hbmask, hgl_bv, hit_bv, halloc_ne, halloc_al, hctrl_nat_eq, halloc_uva, halloc_u64⟩
        · ipm frame

/-- Symbol-level contract for `hashbrown_remove` matching `HashbrownMapOps.remove_ok`. -/
@[fn_spec "hashbrown_remove"]
public theorem hb_remove_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_remove") ctx
      (hbRemoveSpec block mapPtr k entries m) := by
  rw [hpl.sym_hb_remove]
  exact hb_remove_atom_ok block mapPtr k entries m hcode

end CaseStudies.Hashbrown.Proofs.V4
