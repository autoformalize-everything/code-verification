/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.ReserveRehash
public import CaseStudies.Hashbrown.Proofs.MapSpecs
public import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
public import CaseStudies.Hashbrown.Generated.V4.HbReserveRehashV4
public import CaseStudies.Hashbrown.Proofs.V4.V4Simd
import CaseStudies.Hashbrown.Proofs.V4.V4Steps
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# Shared ProofLib V4 `Shallow` Base for `RawTable::reserve_rehash` (`ReserveRehashV4Base`)

Internal ProofLib V4 `Shallow` infrastructure shared by `ReserveRehashInPlace`,
`ReserveRehashResize`, and `ReserveRehashTop` (kept private by `ReserveRehashTop`):
1. Eager kernel-evaluated L2 block lemmas (`rr_l2_blk*`, `rr_enter`), 6 thin NEON 8B raw-island
   steppers (wrapping `V4Steps`), and `rr_steps` / `rr_br` / `rr_condBr` / `rr_ret` helpers.
2. Pure/SIMD/slice bridge lemmas and `FlatSlabMatchesOptSlots` (`FlatFallback`) bucket accessors.
3. Shallow `WorldState SepProp` (`sepPropState`) load/store helpers for Origin 0 (`RawMapHdr`),
   Origin 1/2 (`ctrl`), and `FlatSlab` buckets in `w.user`.
4. Callee specs (`rrEnvCtx` matching `Generated.HbReserveRehashV4` `ccId`s `1..4`), `memmoveSummary`
   (`V4CallSpec.ofShallowSummaryAt`), `fnSpecAt_of_abiCallOk_v4_bupd` (for `world_free_absorb` →
   `flatSlab_to_ptsToUninit` → `rust_dealloc`), `rrPost`, and Block 26/49 return helper.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbReserveRehashV4

/-! ## 1. NEON Raw-Island Steppers & V4 Stepping Macros -/

public section

abbrev rrAtomIpm : AtomSep.IPM.IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep

section NeonRaw

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

theorem rr_isaRaw_scalarToV128 {vVar : VarId} {v : BitVec 64}
    (hv : envGet env vVar = .int .w64 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (v.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x103 [vVar] :: rest) env k :=
  wpOps_isaRaw_scalarToV128_w64 hv hCont

theorem rr_isaRaw_v128ToScalar {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (v.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x107 [vVar] :: rest) env k :=
  wpOps_isaRaw_v128ToScalar_w64 hv hCont

theorem rr_isaRaw_fmovXFromD {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (v.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x111 [vVar] :: rest) env k :=
  wpOps_isaRaw_fmovXFromD hv hCont

theorem rr_isaRaw_orr8B {aVar bVar : VarId} {a b : BitVec 128}
    (ha : envGet env aVar = .v128 a) (hb : envGet env bVar = .v128 b)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (((a ||| b).truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x243 [aVar, bVar] :: rest) env k :=
  wpOps_isaRaw_orr8B ha hb hCont

theorem rr_isaRaw_cmltZero8B {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (Arm64.mapSimdLanes false 8 v (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x40a [vVar] :: rest) env k :=
  wpOps_isaRaw_cmltZero8B hv hCont

theorem rr_isaRaw_cmgeZero8B {vVar : VarId} {v : BitVec 128}
    (hv : envGet env vVar = .v128 v)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (Arm64.mapSimdLanes false 8 v (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x488 [vVar] :: rest) env k :=
  wpOps_isaRaw_cmgeZero8B hv hCont

theorem rr_wpOps_env_rw {ops : List Op} {env₁ env₂ : List Val}
    (hEnv : env₁ = env₂)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env₂ k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env₁ k :=
  hEnv ▸ hCont

theorem rr_wpOps_br {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {tArgs : List VarId} {args' : List Val}
    (hArgs : envGetList env tArgs = args') (hCont : P ⊢ jump tgt args') :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt tArgs) env') :=
  wpOps_br (hArgs.symm ▸ hCont)

theorem rr_wpOps_ret {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {rArgs : List VarId} {vals : List Val}
    (hArgs : envGetList env rArgs = vals) (hCont : P ⊢ post vals) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret rArgs) env') :=
  wpOps_ret (hArgs.symm ▸ hCont)

theorem rr_wpOps_condBr {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {c : VarId} {b : Bool}
    {tBlk : BlockId} {tArgs : List VarId} {eBlk : BlockId} {eArgs : List VarId}
    {tArgs' eArgs' : List Val}
    (hc : envGet env c = .bool b)
    (ht : envGetList env tArgs = tArgs') (he : envGetList env eArgs = eArgs')
    (hTrue : b = true → P ⊢ jump tBlk tArgs')
    (hFalse : b = false → P ⊢ jump eBlk eArgs') :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.condBr c tBlk tArgs eBlk eArgs) env') :=
  wpOps_condBr_split hc (fun h => ht.symm ▸ hTrue h) (fun h => he.symm ▸ hFalse h)

end NeonRaw

syntax "rr_enter" ident : tactic
macro_rules
  | `(tactic| rr_enter $h) =>
    `(tactic| (wp_erased_enter with $h; try dsimp only [List.reverse, List.reverseAux]))

syntax "rr_neon_step" : tactic
macro_rules
  | `(tactic| rr_neon_step) =>
    `(tactic| (first
      | refine rr_isaRaw_scalarToV128 rfl ?_
      | refine rr_isaRaw_v128ToScalar rfl ?_
      | refine rr_isaRaw_fmovXFromD rfl ?_
      | refine rr_isaRaw_orr8B rfl rfl ?_
      | refine rr_isaRaw_cmltZero8B rfl ?_
      | refine rr_isaRaw_cmgeZero8B rfl ?_))

syntax "rr_steps" : tactic
macro_rules
  | `(tactic| rr_steps) =>
    `(tactic| (
      try wp_erased_pure
      repeat (rr_neon_step; try wp_erased_pure)))

syntax "rr_br" : tactic
macro_rules
  | `(tactic| rr_br) =>
    `(tactic| (
      apply rr_wpOps_br
      case hArgs =>
        (try dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some])
        try rfl))

syntax "rr_ret" : tactic
macro_rules
  | `(tactic| rr_ret) =>
    `(tactic| (
      apply rr_wpOps_ret
      case hArgs =>
        (try dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some])
        try rfl))

syntax "rr_condBr" : tactic
macro_rules
  | `(tactic| rr_condBr) =>
    `(tactic| (
      apply rr_wpOps_condBr rfl
      case ht =>
        (try dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some])
        try rfl
      case he =>
        (try dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some])
        try rfl))

/-! ## 2. Pure, SIMD, & Byte-Slice Bridge Lemmas -/

abbrev ctrlBytesOf (k : Nat) (entries : List Pure.BucketEntry) : Bytes :=
  Pure.mirrorCtrlBytes (2 ^ k) (entries.map Pure.BucketEntry.ctrlByte)

theorem rr_slot_addr_not_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    ctrl + (~~~BitVec.ofNat 64 idx <<< 4) = bucketSlotAddr ctrl idx := by
  have h := rr_slot_addr_orn_eq ctrl hidx
  rwa [BitVec.zero_or] at h

theorem rr_mul_fxSeed_shr57_trunc8 (key : BitVec 64) :
    ((key * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag key := by
  rw [show key * Pure.FX_SEED = Pure.fxState key from rfl, ← Pure.fxHash_ushiftRight_57_eq,
      Pure.fxHash_ushiftRight_57_truncate8]

theorem rr_fullCapacity_le (n : Nat) : Pure.fullCapacity n ≤ n := by
  unfold Pure.fullCapacity; split <;> (try split) <;> omega

theorem rr_fxSeed_insertBits_eq :
    bvInsertBits 48 16
      (bvInsertBits 32 16
        (bvInsertBits 16 16 0xa95#64 0x2722#64) 0xc1b7#64) 0x517c#64 = Pure.FX_SEED := by
  decide

theorem rr_magic_insertBits_eq :
    bvInsertBits 48 16
      (bvInsertBits 32 16
        (bvInsertBits 16 16 0x2493#64 0x9249#64) 0x4924#64) 0x2492#64 =
      0x2492492492492493#64 := by
  decide

theorem rr_val_encodeLE_w8 (b : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

theorem rr_val_encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl

theorem rr_val_encodeLE_w128_pair (k v : BitVec 64) :
    Val.encodeLE .w128 (.v128 (AsmCore.word128OfBytesLE (leBytes64 k ++ leBytes64 v) 0)) =
      leBytes64 k ++ leBytes64 v := by
  have h16 : (leBytes64 k ++ leBytes64 v).length = 16 := by simp
  have hdec : Val.decodeLE .w128 (leBytes64 k ++ leBytes64 v) =
      .v128 (AsmCore.word128OfBytesLE (leBytes64 k ++ leBytes64 v) 0) := by
    simp [Val.decodeLE, AsmCore.word128OfBytesLE]
  rw [← hdec]
  exact Val.encodeLE_decodeLE .w128 h16

theorem rr_v4_rehashCtrl_word64_bytes (bs : List (BitVec 8)) {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    leBytes64
      ((((Arm64.mapSimdLanes false 8 ((Pure.leWord64 bs off).zeroExtend 128)
            (fun a => if a.getLsbD 7 then 0xff#128 else 0#128) |||
          0x8080808080808080#128).truncate 64).zeroExtend 128).truncate 64) =
      ((bs.drop off).take 8).map Pure.rehashCtrlByte := by
  rw [v4_orr8B_truncate64, v4_cmltZero8B_eq_pure]
  have htr : (0x8080808080808080#128 : BitVec 128).truncate 64 = Pure.BITMASK_MASK := rfl
  rw [htr, Pure.rehashCtrlWord64_leBytes64]
  congr 1
  exact AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) hbnd

theorem rr_v4_cmlt_mirrorCtrlBytes_eq {k pos : Nat} {entries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    (Arm64.mapSimdLanes false 8
      ((Pure.leWord64 (ctrlBytesOf k entries) pos).zeroExtend 128)
      (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)).truncate 64 =
      Pure.expandByteMask (rrGroupSpecialMask entries pos) := by
  rw [v4_cmltZero8B_eq_pure]
  exact rr_cmlt_mirrorCtrlBytes_eq hk2 hlen hpos

theorem rr_v4_cmge_mirrorCtrlBytes_eq {k base : Nat} {entries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hbase : base < 2 ^ k) :
    ((Arm64.mapSimdLanes false 8
      ((Pure.leWord64 (ctrlBytesOf k entries) base).zeroExtend 128)
      (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)).truncate 64) &&& 0x8080808080808080#64 =
      Pure.expandHighBitMask (rrGroupFullMask entries base) := by
  rw [v4_cmgeZero8B_eq_pure, show (0x8080808080808080#64 : BitVec 64) = Pure.BITMASK_MASK from rfl]
  exact rr_cmge_mirrorCtrlBytes_eq hk2 hlen hbase

theorem rr_spliceBytes_singleton_eq_set :
    ∀ (bs : Bytes) (idx : Nat) (b : BitVec 8),
      idx < bs.length → spliceBytes bs idx 1 [b] = bs.set idx b
  | [], _, _, h => by simp at h
  | _ :: xs, 0, b, _ => by simp [spliceBytes]
  | x :: xs, idx + 1, b, h => by
    have ih := rr_spliceBytes_singleton_eq_set xs idx b (by simpa using h)
    unfold spliceBytes at ih ⊢
    rw [show idx + 1 + 1 = (idx + 1) + 1 from rfl, List.take_succ_cons, List.drop_succ_cons,
      List.cons_append, List.cons_append, ih]; rfl

theorem rr_spliceBytes_rawMapHdr_0 (h : RawMapHdr) (c' : BitVec 64) :
    spliceBytes (rawMapHdrBytes h) 0 8 (leBytes64 c') =
      rawMapHdrBytes { h with ctrl := c' } := by
  simp [spliceBytes, rawMapHdrBytes, AsmCore.leBytes64]

theorem rr_spliceBytes_rawMapHdr_8 (h : RawMapHdr) (m' : BitVec 64) :
    spliceBytes (rawMapHdrBytes h) 8 8 (leBytes64 m') =
      rawMapHdrBytes { h with bucketMask := m' } := by
  simp [spliceBytes, rawMapHdrBytes, AsmCore.leBytes64]

theorem rr_spliceBytes_rawMapHdr_16 (h : RawMapHdr) (gl' : BitVec 64) :
    spliceBytes (rawMapHdrBytes h) 16 8 (leBytes64 gl') =
      rawMapHdrBytes { h with growthLeft := gl' } := by
  simp [spliceBytes, rawMapHdrBytes, AsmCore.leBytes64]

theorem rr_val_decodeLE_ctrlWord (bs : Bytes) (off : Nat) (hBnd : off + 8 ≤ bs.length) :
    Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 (Pure.leWord64 bs off) := by
  rw [(AtomSep.Pure.leBytes64_word64OfBytesLE hBnd).symm, val_decodeLE_w64]

theorem rr_val_decodeLE_ctrlByte (bs : Bytes) (idx : Nat) (hLt : idx < bs.length) :
    Val.decodeLE .w8 ((bs.drop idx).take 1) = .int .w8 (bs[idx]'hLt) := by
  have h1 : (bs.drop idx).take 1 = [bs[idx]'hLt] := by
    induction bs generalizing idx with
    | nil => simp at hLt
    | cons hd tl ih =>
      cases idx with
      | zero => rfl
      | succ i' => simpa using ih i' (by simpa using hLt)
  rw [h1]; rfl

/-! ## 3. `FlatSlabMatchesOptSlots` (`FlatFallback`) for In-Place Rehash & Resize -/

/-- Pure specification linking a contiguous `FlatSlab` (`[ctrl - 16 * slots.length, ctrl)`)
    to `slots : List (Option (BitVec 64 × BitVec 64))` during `rehash_in_place`. -/
@[expose] def FlatSlabMatchesOptSlots (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) (s : FlatSlab) : Prop :=
  s.base = ctrl - BitVec.ofNat 64 (16 * slots.length) ∧
  s.len = 16 * slots.length ∧
  ∀ (idx : Nat) (k v : BitVec 64),
    slots[idx]? = some (some (k, v)) →
    s.mem.readBytes (bucketSlotAddr ctrl idx) 16 = leBytes64 k ++ leBytes64 v

theorem flatSlabMatchesOptSlots_of_entries {ctrl : BitVec 64} {entries : List Pure.BucketEntry}
    {s : FlatSlab} (hM : FlatSlabMatchesEntries ctrl entries s) :
    FlatSlabMatchesOptSlots ctrl (entries.map Pure.BucketEntry.kv?) s := by
  refine ⟨by simp [hM.1], by simp [hM.2.1], fun idx k v hj => ?_⟩
  rw [List.getElem?_map] at hj
  cases he : entries[idx]? with
  | none => rw [he] at hj; simp at hj
  | some e =>
    rw [he] at hj
    cases e with
    | empty => simp [Pure.BucketEntry.kv?] at hj
    | deleted => simp [Pure.BucketEntry.kv?] at hj
    | full k' v' =>
      simp [Pure.BucketEntry.kv?] at hj
      rcases hj with ⟨rfl, rfl⟩
      exact hM.2.2 idx k' v' he

theorem flatSlabMatchesEntries_of_optSlots {ctrl : BitVec 64}
    {ctrlEntries : List Pure.BucketEntry} {slots : List (Option (BitVec 64 × BitVec 64))}
    {s : FlatSlab}
    (hSlots : slots = ctrlEntries.map Pure.BucketEntry.kv?)
    (hM : FlatSlabMatchesOptSlots ctrl slots s) :
    FlatSlabMatchesEntries ctrl ctrlEntries s := by
  subst hSlots
  refine ⟨by simpa using hM.1, by simpa using hM.2.1, fun idx k v hj => ?_⟩
  apply hM.2.2 idx k v
  rw [List.getElem?_map, hj]; rfl

theorem flatSlab_optSlot_addr {ctrl : BitVec 64}
    {slots : List (Option (BitVec 64 × BitVec 64))} {s : FlatSlab} {idx : Nat}
    (hctrl : 16 * slots.length ≤ ctrl.toNat) (hidx : idx < slots.length)
    (hBase : s.base = ctrl - BitVec.ofNat 64 (16 * slots.length)) :
    s.base + BitVec.ofNat 64 (16 * (slots.length - 1 - idx)) = bucketSlotAddr ctrl idx := by
  rw [hBase]; unfold bucketSlotAddr
  apply BitVec.eq_of_toNat_eq
  have hlt := ctrl.isLt
  have hm1 : 16 * slots.length < 2 ^ 64 := by omega
  have hm2 : 16 * (slots.length - 1 - idx) < 2 ^ 64 := by omega
  have hm3 : 16 * (idx + 1) < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3]; omega

theorem flatSlab_optSlot_val_addr {ctrl : BitVec 64}
    {slots : List (Option (BitVec 64 × BitVec 64))} {s : FlatSlab} {idx : Nat}
    (hctrl : 16 * slots.length ≤ ctrl.toNat) (hidx : idx < slots.length)
    (hBase : s.base = ctrl - BitVec.ofNat 64 (16 * slots.length)) :
    s.base + BitVec.ofNat 64 (16 * (slots.length - 1 - idx) + 8) =
      bucketSlotAddr ctrl idx + 8#64 := by
  have h0 := flatSlab_optSlot_addr hctrl hidx hBase
  rw [← h0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have hlt := ctrl.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 16 * (slots.length - 1 - idx) + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * (slots.length - 1 - idx) < 2 ^ 64)]; omega

theorem flatSlab_readOptSlot_key {ctrl : BitVec 64}
    {slots : List (Option (BitVec 64 × BitVec 64))} {s : FlatSlab}
    {idx : Nat} {k v : BitVec 64}
    (hM : FlatSlabMatchesOptSlots ctrl slots s) (hSlot : slots[idx]? = some (some (k, v))) :
    Val.decodeLE .w64 (s.mem.readBytes (bucketSlotAddr ctrl idx) 8) = .int .w64 k := by
  have h16 := hM.2.2 idx k v hSlot
  have hSplit := FlatMap.readBytes_append s.mem (bucketSlotAddr ctrl idx) 8 8
  rw [show (8 : Nat) + 8 = 16 by rfl, h16] at hSplit
  have hTake := congrArg (List.take 8) hSplit
  have hL : (leBytes64 k).length = 8 := by simp [AsmCore.leBytes64]
  have hL8 : (s.mem.readBytes (bucketSlotAddr ctrl idx) 8).length = 8 :=
    FlatMap.readBytes_length _ _ 8
  rw [List.take_left' hL, List.take_left' hL8] at hTake
  rw [← hTake, val_decodeLE_w64]

theorem flatSlab_readOptSlot_val {ctrl : BitVec 64}
    {slots : List (Option (BitVec 64 × BitVec 64))} {s : FlatSlab}
    {idx : Nat} {k v : BitVec 64}
    (hM : FlatSlabMatchesOptSlots ctrl slots s) (hSlot : slots[idx]? = some (some (k, v))) :
    Val.decodeLE .w64 (s.mem.readBytes (bucketSlotAddr ctrl idx + 8#64) 8) = .int .w64 v := by
  have h16 := hM.2.2 idx k v hSlot
  have hSplit := FlatMap.readBytes_append s.mem (bucketSlotAddr ctrl idx) 8 8
  rw [show (8 : Nat) + 8 = 16 by rfl, h16] at hSplit
  have hDrop := congrArg (List.drop 8) hSplit
  have hL : (leBytes64 k).length = 8 := by simp [AsmCore.leBytes64]
  have hL8 : (s.mem.readBytes (bucketSlotAddr ctrl idx) 8).length = 8 :=
    FlatMap.readBytes_length _ _ 8
  rw [List.drop_left' hL, List.drop_left' hL8] at hDrop
  change Val.decodeLE .w64 (s.mem.readBytes (bucketSlotAddr ctrl idx + BitVec.ofNat 64 8) 8) = _
  rw [← hDrop, val_decodeLE_w64]

theorem flatSlab_readOptSlot_16 {ctrl : BitVec 64}
    {slots : List (Option (BitVec 64 × BitVec 64))} {s : FlatSlab}
    {idx : Nat} {k v : BitVec 64}
    (hM : FlatSlabMatchesOptSlots ctrl slots s) (hSlot : slots[idx]? = some (some (k, v))) :
    Val.decodeLE .w128 (s.mem.readBytes (bucketSlotAddr ctrl idx) 16) =
      .v128 (AsmCore.word128OfBytesLE (leBytes64 k ++ leBytes64 v) 0) := by
  rw [hM.2.2 idx k v hSlot]
  simp [Val.decodeLE, AsmCore.word128OfBytesLE]

theorem flatSlab_readBucket_16 {ctrl : BitVec 64} {entries : List Pure.BucketEntry} {s : FlatSlab}
    {idx : Nat} {k v : BitVec 64}
    (hM : FlatSlabMatchesEntries ctrl entries s) (hEn : entries[idx]? = some (.full k v)) :
    Val.decodeLE .w128 (s.mem.readBytes (bucketSlotAddr ctrl idx) 16) =
      .v128 (AsmCore.word128OfBytesLE (leBytes64 k ++ leBytes64 v) 0) := by
  rw [hM.2.2 idx k v hEn]
  simp [Val.decodeLE, AsmCore.word128OfBytesLE]

theorem flatSlabMatchesOptSlots_erase {ctrl : BitVec 64}
    {slots : List (Option (BitVec 64 × BitVec 64))} {s : FlatSlab}
    (idx : Nat) (hM : FlatSlabMatchesOptSlots ctrl slots s) :
    FlatSlabMatchesOptSlots ctrl (slots.set idx none) s := by
  refine ⟨by simp [hM.1], by simp [hM.2.1], fun j k v hj => ?_⟩
  by_cases hEq : j = idx
  · subst hEq
    by_cases hLt : j < slots.length
    · rw [List.getElem?_set_self hLt] at hj; cases hj
    · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
  · rw [List.getElem?_set_ne (Ne.symm hEq)] at hj
    exact hM.2.2 j k v hj

theorem flatSlabMatchesOptSlots_writeSlot {ctrl : BitVec 64}
    {slots : List (Option (BitVec 64 × BitVec 64))} {s : FlatSlab}
    {idx : Nat} (k v : BitVec 64)
    (hctrl : 16 * slots.length ≤ ctrl.toNat) (hidx : idx < slots.length)
    (hM : FlatSlabMatchesOptSlots ctrl slots s) :
    FlatSlabMatchesOptSlots ctrl (slots.set idx (some (k, v)))
      (s.writeRange (16 * (slots.length - 1 - idx)) (leBytes64 k ++ leBytes64 v)) := by
  have hBase := hM.1
  have hLen := hM.2.1
  have hAddr := flatSlab_optSlot_addr hctrl hidx hBase
  have hBytesLen : (leBytes64 k ++ leBytes64 v).length = 16 := by simp [AsmCore.leBytes64]
  refine ⟨by simp [FlatSlab.writeRange, hBase], by simp [FlatSlab.writeRange, hLen], fun j k' v' hj => ?_⟩
  dsimp only [FlatSlab.writeRange]; rw [hAddr]
  by_cases hEq : j = idx
  · subst hEq
    rw [List.getElem?_set_self hidx] at hj; cases hj
    rw [← hBytesLen]
    exact FlatMap.readBytes_writeBytes_eq s.mem (bucketSlotAddr ctrl j) _ (by rw [hBytesLen]; decide)
  · rw [List.getElem?_set_ne (Ne.symm hEq)] at hj
    have hjLt : j < slots.length := (List.getElem?_eq_some_iff.mp hj).1
    have hltC := ctrl.isLt
    have hSlotTo : ∀ i, i < slots.length → (bucketSlotAddr ctrl i).toNat = ctrl.toNat - 16 * (i + 1) := by
      intro i hi; unfold bucketSlotAddr
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (i + 1) < 2 ^ 64)]
      omega
    have hjTo := hSlotTo j hjLt
    have hiTo := hSlotTo idx hidx
    rw [FlatMap.readBytes_writeBytes_disjoint s.mem (bucketSlotAddr ctrl j) (bucketSlotAddr ctrl idx)
        16 (leBytes64 k ++ leBytes64 v) (by omega) (by rw [hBytesLen]; omega)
        (by rw [hBytesLen]; exact if hlt : idx < j then Or.inl (by omega) else Or.inr (by omega))]
    exact hM.2.2 j k' v' hj

/-- After 4 64-bit stores swapping `(k1, v1)` at `i` and `(k2, v2)` at `j` (`i ≠ j`), the resulting
    `FlatSlab` satisfies `FlatSlabMatchesOptSlots` for `(slots.set i (some (k2, v2))).set j (some (k1, v1))`. -/
theorem flatSlabMatchesOptSlots_swap4 {ctrl : BitVec 64}
    {slots : List (Option (BitVec 64 × BitVec 64))} {s : FlatSlab}
    {i j : Nat} (k1 v1 k2 v2 : BitVec 64)
    (hctrl : 16 * slots.length ≤ ctrl.toNat) (hi : i < slots.length) (hj : j < slots.length)
    (hne : i ≠ j) (hM : FlatSlabMatchesOptSlots ctrl slots s) :
    let offI := 16 * (slots.length - 1 - i)
    let offJ := 16 * (slots.length - 1 - j)
    let s1 := s.writeRange offI (leBytes64 k2)
    let s2 := s1.writeRange offJ (leBytes64 k1)
    let s3 := s2.writeRange (offI + 8) (leBytes64 v2)
    let s4 := s3.writeRange (offJ + 8) (leBytes64 v1)
    FlatSlabMatchesOptSlots ctrl ((slots.set i (some (k2, v2))).set j (some (k1, v1))) s4 := by
  intro offI offJ s1 s2 s3 s4
  have hBase := hM.1
  have hLen := hM.2.1
  have hltC := ctrl.isLt
  have hSlotTo : ∀ t, t < slots.length → (bucketSlotAddr ctrl t).toNat = ctrl.toNat - 16 * (t + 1) := by
    intro t ht; unfold bucketSlotAddr
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (t + 1) < 2 ^ 64)]
    omega
  have hAddrI : s.base + BitVec.ofNat 64 offI = bucketSlotAddr ctrl i :=
    flatSlab_optSlot_addr hctrl hi hBase
  have hAddrJ : s.base + BitVec.ofNat 64 offJ = bucketSlotAddr ctrl j :=
    flatSlab_optSlot_addr hctrl hj hBase
  have hAddrI8 : s.base + BitVec.ofNat 64 (offI + 8) = bucketSlotAddr ctrl i + 8#64 :=
    flatSlab_optSlot_val_addr hctrl hi hBase
  have hAddrJ8 : s.base + BitVec.ofNat 64 (offJ + 8) = bucketSlotAddr ctrl j + 8#64 :=
    flatSlab_optSlot_val_addr hctrl hj hBase
  have hL8 : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun x => by simp [AsmCore.leBytes64]
  have hTo8 : ∀ t, t < slots.length → (bucketSlotAddr ctrl t + 8#64).toNat = (bucketSlotAddr ctrl t).toNat + 8 := by
    intro t ht; have := hSlotTo t ht
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
  refine ⟨by simp [s4, s3, s2, s1, FlatSlab.writeRange, hBase],
          by simp [s4, s3, s2, s1, FlatSlab.writeRange, hLen], fun idx k' v' hget => ?_⟩
  have hmemEq : s4.mem =
      (((s.mem.writeBytes (bucketSlotAddr ctrl i) (leBytes64 k2)).writeBytes
        (bucketSlotAddr ctrl j) (leBytes64 k1)).writeBytes
        (bucketSlotAddr ctrl i + 8#64) (leBytes64 v2)).writeBytes
        (bucketSlotAddr ctrl j + 8#64) (leBytes64 v1) := by
    dsimp only [s4, s3, s2, s1, FlatSlab.writeRange]; rw [hAddrI, hAddrJ, hAddrI8, hAddrJ8]
  rw [hmemEq]
  have hiTo := hSlotTo i hi
  have hjTo := hSlotTo j hj
  have hi8To := hTo8 i hi
  have hj8To := hTo8 j hj
  by_cases hEj : idx = j
  · subst hEj
    rw [List.getElem?_set_self (by simp; omega)] at hget; cases hget
    rw [← show (8 : Nat) + 8 = 16 from rfl, FlatMap.readBytes_append]
    have hLo : ((((s.mem.writeBytes (bucketSlotAddr ctrl i) (leBytes64 k2)).writeBytes
        (bucketSlotAddr ctrl idx) (leBytes64 k1)).writeBytes
        (bucketSlotAddr ctrl i + 8#64) (leBytes64 v2)).writeBytes
        (bucketSlotAddr ctrl idx + 8#64) (leBytes64 v1)).readBytes (bucketSlotAddr ctrl idx) 8 = leBytes64 k1 := by
      rw [FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
            (Or.inl (by omega)),
          FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
            (by rw [hL8]; exact if hlt : i < idx then Or.inl (by omega) else Or.inr (by omega))]
      simpa [hL8] using FlatMap.readBytes_writeBytes_eq _ (bucketSlotAddr ctrl idx) (leBytes64 k1) (by rw [hL8]; omega)
    have hHi : ((((s.mem.writeBytes (bucketSlotAddr ctrl i) (leBytes64 k2)).writeBytes
        (bucketSlotAddr ctrl idx) (leBytes64 k1)).writeBytes
        (bucketSlotAddr ctrl i + 8#64) (leBytes64 v2)).writeBytes
        (bucketSlotAddr ctrl idx + 8#64) (leBytes64 v1)).readBytes (bucketSlotAddr ctrl idx + 8#64) 8 = leBytes64 v1 := by
      simpa [hL8] using FlatMap.readBytes_writeBytes_eq _ (bucketSlotAddr ctrl idx + 8#64) (leBytes64 v1) (by rw [hL8]; omega)
    rw [hLo, show BitVec.ofNat 64 8 = 8#64 from rfl, hHi]
  · rw [List.getElem?_set_ne (Ne.symm hEj)] at hget
    by_cases hEi : idx = i
    · subst hEi
      rw [List.getElem?_set_self hi] at hget; cases hget
      rw [← show (8 : Nat) + 8 = 16 from rfl, FlatMap.readBytes_append]
      have hLo : ((((s.mem.writeBytes (bucketSlotAddr ctrl idx) (leBytes64 k2)).writeBytes
          (bucketSlotAddr ctrl j) (leBytes64 k1)).writeBytes
          (bucketSlotAddr ctrl idx + 8#64) (leBytes64 v2)).writeBytes
          (bucketSlotAddr ctrl j + 8#64) (leBytes64 v1)).readBytes (bucketSlotAddr ctrl idx) 8 = leBytes64 k2 := by
        rw [FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
              (by rw [hL8]; exact if hlt : j < idx then Or.inl (by omega) else Or.inr (by omega)),
            FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
              (Or.inl (by omega)),
            FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
              (by rw [hL8]; exact if hlt : j < idx then Or.inl (by omega) else Or.inr (by omega))]
        simpa [hL8] using FlatMap.readBytes_writeBytes_eq _ (bucketSlotAddr ctrl idx) (leBytes64 k2) (by rw [hL8]; omega)
      have hHi : ((((s.mem.writeBytes (bucketSlotAddr ctrl idx) (leBytes64 k2)).writeBytes
          (bucketSlotAddr ctrl j) (leBytes64 k1)).writeBytes
          (bucketSlotAddr ctrl idx + 8#64) (leBytes64 v2)).writeBytes
          (bucketSlotAddr ctrl j + 8#64) (leBytes64 v1)).readBytes (bucketSlotAddr ctrl idx + 8#64) 8 = leBytes64 v2 := by
        rw [FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
              (by rw [hL8]; exact if hlt : j < idx then Or.inl (by omega) else Or.inr (by omega))]
        simpa [hL8] using FlatMap.readBytes_writeBytes_eq _ (bucketSlotAddr ctrl idx + 8#64) (leBytes64 v2) (by rw [hL8]; omega)
      rw [hLo, show BitVec.ofNat 64 8 = 8#64 from rfl, hHi]
    · rw [List.getElem?_set_ne (Ne.symm hEi)] at hget
      have hidxLt : idx < slots.length := (List.getElem?_eq_some_iff.mp hget).1
      have hidxTo := hSlotTo idx hidxLt
      rw [FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
            (by rw [hL8]; exact if hlt : j < idx then Or.inl (by omega) else Or.inr (by omega)),
          FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
            (by rw [hL8]; exact if hlt : i < idx then Or.inl (by omega) else Or.inr (by omega)),
          FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
            (by rw [hL8]; exact if hlt : j < idx then Or.inl (by omega) else Or.inr (by omega)),
          FlatMap.readBytes_writeBytes_disjoint _ _ _ _ _ (by omega) (by rw [hL8]; omega)
            (by rw [hL8]; exact if hlt : i < idx then Or.inl (by omega) else Or.inr (by omega))]
      exact hM.2.2 idx k' v' hget

/-! ## 4. Shallow `WorldState` & `FlatSlab` Load/Store Steppers -/

section WorldSteppers

variable {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp}

/-- Load a 64-bit word from `.mut` Origin 0 (`mapPtr`, 32 B) via `wpOps_load_world`. -/
theorem rr_load_hdr64 {w : WorldState SepProp} {F : SepProp}
    {addrVar : VarId} {mapPtr v : BitVec 64} {off : Nat}
    (ho0 : w.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩))
    (hAddr : (envGet env addrVar).as64 = mapPtr + BitVec.ofNat 64 off)
    (hNw : mapPtr.toNat + 32 ≤ 2 ^ 64) (hOff : off + 8 ≤ 32) (hWs : w.mem.WellSized)
    (hRead : Val.decodeLE .w64 (w.mem.readSlice ⟨0, off, 8⟩) = .int .w64 v)
    (hCont : (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest (.int .w64 v :: env) k) :
    (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_world (addr := mapPtr + BitVec.ofNat 64 off) (s := ⟨0, off, 8⟩)
    (o := ⟨.mut, ⟨mapPtr, 32⟩⟩) hAddr ho0
    ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, ho0, hNw, by dsimp only; omega, rfl⟩ hWs ?_
  rw [hRead]; exact hCont

/-- Store a 64-bit word into `.mut` Origin 0 (`mapPtr`, 32 B) via `wpOps_store_world`, preserving
    `origins` and `WellSized`. -/
theorem rr_store_hdr64 {w : WorldState SepProp} {F : SepProp}
    {addrVar valVar : VarId} {mapPtr v : BitVec 64} {off : Nat}
    (ho0 : w.mem.origins[0]? = some (some ⟨.mut, ⟨mapPtr, 32⟩⟩))
    (hAddr : (envGet env addrVar).as64 = mapPtr + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .int .w64 v)
    (hNw : mapPtr.toNat + 32 ≤ 2 ^ 64) (hOff : off + 8 ≤ 32) (hWs : w.mem.WellSized)
    (hCont :
      let st' := w.mem.writeSlice ⟨0, off, 8⟩ (leBytes64 v)
      st'.origins = w.mem.origins → st'.WellSized →
      (interpWorld (L := rrAtomIpm) sepPropState (w.withMem st') ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_world (addr := mapPtr + BitVec.ofNat 64 off) (s := ⟨0, off, 8⟩) hAddr
    ⟨⟨.mut, ⟨mapPtr, 32⟩⟩, ho0, rfl, hNw, by dsimp only; omega⟩
    ⟨rfl, ⟨.mut, ⟨mapPtr, 32⟩⟩, ho0, hNw, by dsimp only; omega, rfl⟩ hWs ?_
  rw [hVal, rr_val_encodeLE_w64]
  exact hCont rfl (wellSized_writeSlice hWs (by simp [AsmCore.leBytes64]) fun o ho => by
    rw [ho0] at ho; cases ho; dsimp only; omega)

/-- Load an 8-bit control byte from origin `oid` (`base`, length `len`) via `wpOps_load_world`. -/
theorem rr_load_ctrl8 {w : WorldState SepProp} {F : SepProp}
    {addrVar : VarId} {oid idx len : Nat} {base : BitVec 64} {o : Origin} {b : BitVec 8}
    (ho : w.mem.origins[oid]? = some (some o)) (hExt : o.ext = ⟨base, len⟩)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hNw : base.toNat + len ≤ 2 ^ 64) (hIdx : idx < len) (hWs : w.mem.WellSized)
    (hByte : (w.mem.bytes oid)[idx]? = some b)
    (hCont : (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (.int .w8 b :: env) k) :
    (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.load .w8 addrVar :: rest) env k := by
  have hLen : (w.mem.bytes oid).length = len := by simpa [hExt] using hWs oid o ho
  have hONw : o.ext.NoWrap := by unfold Extent.NoWrap; rw [hExt]; exact hNw
  have hEq : (w.mem.bytes oid)[idx]'(by omega) = b := by
    rw [List.getElem?_eq_getElem (by omega)] at hByte; exact Option.some.inj hByte
  refine wpOps_load_world (addr := base + BitVec.ofNat 64 idx) (s := ⟨oid, idx, 1⟩) (o := o)
    hAddr ho ⟨rfl, o, ho, hONw, by change idx + 1 ≤ o.ext.len; rw [hExt]; dsimp only; omega, by simp [hExt]⟩ hWs ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ (Val.decodeLE .w8 (((w.mem.bytes oid).drop idx).take 1) :: env) k
  rw [rr_val_decodeLE_ctrlByte (w.mem.bytes oid) idx (by omega), hEq]
  exact hCont

theorem rr_ctrlBytesOf_getElem? {k idx : Nat} {entries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    (ctrlBytesOf k entries)[idx]? = some (entries[idx]'(by omega)).ctrlByte := by
  have hcl : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
  rw [List.getElem?_eq_getElem (by omega), rr_mirrorCtrlBytes_getElem_primary hk2 hlen hidx]

/-- Load a 64-bit control group word from origin `oid` (`base`, length `len`) via `wpOps_load_world`. -/
theorem rr_load_ctrl64 {w : WorldState SepProp} {F : SepProp}
    {addrVar : VarId} {oid off len : Nat} {base : BitVec 64} {o : Origin}
    (ho : w.mem.origins[oid]? = some (some o)) (hExt : o.ext = ⟨base, len⟩)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hNw : base.toNat + len ≤ 2 ^ 64) (hOff : off + 8 ≤ len) (hWs : w.mem.WellSized)
    (hCont : (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (.int .w64 (Pure.leWord64 (w.mem.bytes oid) off) :: env) k) :
    (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.load .w64 addrVar :: rest) env k := by
  have hLen : (w.mem.bytes oid).length = len := by simpa [hExt] using hWs oid o ho
  have hONw : o.ext.NoWrap := by unfold Extent.NoWrap; rw [hExt]; exact hNw
  refine wpOps_load_world (addr := base + BitVec.ofNat 64 off) (s := ⟨oid, off, 8⟩) (o := o)
    hAddr ho ⟨rfl, o, ho, hONw, by change off + 8 ≤ o.ext.len; rw [hExt]; dsimp only; omega, by simp [hExt]⟩ hWs ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ (Val.decodeLE .w64 (((w.mem.bytes oid).drop off).take 8) :: env) k
  rw [rr_val_decodeLE_ctrlWord (w.mem.bytes oid) off (by omega)]
  exact hCont

/-- Store an 8-bit control byte into `.mut` origin `oid` via `wpOps_store_world`, rewriting
    `bytes oid` directly to `(w.mem.bytes oid).set idx b`. -/
theorem rr_store_ctrl8 {w : WorldState SepProp} {F : SepProp}
    {addrVar valVar : VarId} {oid idx len : Nat} {base : BitVec 64} {b : BitVec 8}
    (ho : w.mem.origins[oid]? = some (some ⟨.mut, ⟨base, len⟩⟩))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hVal : envGet env valVar = .int .w8 b)
    (hNw : base.toNat + len ≤ 2 ^ 64) (hIdx : idx < len) (hWs : w.mem.WellSized)
    (hCont :
      let st' := w.mem.writeOrigin oid ((w.mem.bytes oid).set idx b)
      st'.origins = w.mem.origins → st'.WellSized →
      (interpWorld (L := rrAtomIpm) sepPropState (w.withMem st') ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  have hLen : (w.mem.bytes oid).length = len := hWs oid _ ho
  refine wpOps_store_world (addr := base + BitVec.ofNat 64 idx) (s := ⟨oid, idx, 1⟩) hAddr
    ⟨⟨.mut, ⟨base, len⟩⟩, ho, rfl, hNw, by dsimp only; omega⟩
    ⟨rfl, ⟨.mut, ⟨base, len⟩⟩, ho, hNw, by dsimp only; omega, rfl⟩ hWs ?_
  rw [hVal, rr_val_encodeLE_w8]
  have hEq : w.mem.writeSlice ⟨oid, idx, 1⟩ [b] = w.mem.writeOrigin oid ((w.mem.bytes oid).set idx b) := by
    unfold MemState.writeSlice
    dsimp only
    rw [rr_spliceBytes_singleton_eq_set (w.mem.bytes oid) idx b (by omega)]
  rw [hEq]
  exact hCont rfl (by
    rw [← hEq]
    exact wellSized_writeSlice hWs rfl fun o ho' => by rw [ho] at ho'; cases ho'; dsimp only; omega)

/-- Store a 64-bit control word into `.mut` origin `oid` via `wpOps_store_world`. -/
theorem rr_store_ctrl64 {w : WorldState SepProp} {F : SepProp}
    {addrVar valVar : VarId} {oid off len : Nat} {base v : BitVec 64}
    (ho : w.mem.origins[oid]? = some (some ⟨.mut, ⟨base, len⟩⟩))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .int .w64 v)
    (hNw : base.toNat + len ≤ 2 ^ 64) (hOff : off + 8 ≤ len) (hWs : w.mem.WellSized)
    (hCont :
      let st' := w.mem.writeSlice ⟨oid, off, 8⟩ (leBytes64 v)
      st'.origins = w.mem.origins → st'.WellSized →
      (interpWorld (L := rrAtomIpm) sepPropState (w.withMem st') ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (interpWorld (L := rrAtomIpm) sepPropState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_world (addr := base + BitVec.ofNat 64 off) (s := ⟨oid, off, 8⟩) hAddr
    ⟨⟨.mut, ⟨base, len⟩⟩, ho, rfl, hNw, by dsimp only; omega⟩
    ⟨rfl, ⟨.mut, ⟨base, len⟩⟩, ho, hNw, by dsimp only; omega, rfl⟩ hWs ?_
  rw [hVal, rr_val_encodeLE_w64]
  exact hCont rfl (wellSized_writeSlice hWs (by simp [AsmCore.leBytes64]) fun o ho' => by
    rw [ho] at ho'; cases ho'; dsimp only; omega)

/-- Load from a `FlatSlab` embedded in `w.user = Urest ∗ s.interp`, keeping `interpWorld w ∗ F` intact. -/
theorem rr_load_user_slab {mem : MemState} {Urest F : SepProp} {s : FlatSlab}
    {wMem : MemW} {addrVar : VarId} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBound : off + wMem.bytes ≤ s.len)
    (hCont : (interpWorld (L := rrAtomIpm) sepPropState ⟨mem, Urest ∗ s.interp (L := rrAtomIpm)⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (Val.decodeLE wMem (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes) :: env) k) :
    (interpWorld (L := rrAtomIpm) sepPropState ⟨mem, Urest ∗ s.interp (L := rrAtomIpm)⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.load wMem addrVar :: rest) env k := by
  rw [interpWorld_atom_eq, sepPropState_interp] at hCont ⊢
  dsimp only at hCont ⊢
  refine Entails.trans (Q := s.interp (L := rrAtomIpm) ∗ (interp (L := rrAtomIpm) mem ∗ Urest ∗ F))
    (by sep_perm) ?_
  refine wpOps_load_flatSlab hAddr hBound ?_
  exact Entails.trans (by sep_perm) hCont

/-- Store into a `FlatSlab` embedded in `w.user = Urest ∗ s.interp`, updating `s` to
    `s.writeRange off (Val.encodeLE wMem (envGet env valVar))` while framing `mem`, `Urest`, `F`. -/
theorem rr_store_user_slab {mem : MemState} {Urest F : SepProp} {s : FlatSlab}
    {wMem : MemW} {addrVar valVar : VarId} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBound : off + wMem.bytes ≤ s.len)
    (hCont :
      let s' := s.writeRange off (Val.encodeLE wMem (envGet env valVar))
      (interpWorld (L := rrAtomIpm) sepPropState ⟨mem, Urest ∗ s'.interp (L := rrAtomIpm)⟩ ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (interpWorld (L := rrAtomIpm) sepPropState ⟨mem, Urest ∗ s.interp (L := rrAtomIpm)⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.store wMem addrVar valVar :: rest) env k := by
  dsimp only at hCont
  rw [interpWorld_atom_eq, sepPropState_interp] at hCont ⊢
  dsimp only at hCont ⊢
  refine Entails.trans (Q := s.interp (L := rrAtomIpm) ∗ (interp (L := rrAtomIpm) mem ∗ Urest ∗ F))
    (by sep_perm) ?_
  refine wpOps_store_flatSlab hAddr hBound ?_
  exact Entails.trans (by sep_perm) hCont

end WorldSteppers

/-! ## 5. Shallow Callee Specs (`rrEnvCtx`), `memmoveSummary`, `bupd` Bridge, & Block 26/49 Helper -/

/-- Lift an `AbiCallOk` whose precondition is discharged via a basic update (`|==> abi.pre rb`),
    e.g. `flatSlab_to_ptsToUninit` before `rust_dealloc`, via `Reaches.bupd_left`. -/
theorem fnSpecAt_of_abiCallOk_v4_bupd {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hStack : abi.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, spec.pre (readCallConvArgs cc rb) ⊢ |==> abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abi.post rb rb' ⊢ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hok : AbiCallOk onExit entry ctx abi flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hAbiBupd : AbiCallOk onExit entry ctx
      { pre := fun rb => |==> abi.pre rb, post := abi.post, stackNeed := abi.stackNeed } flavor := by
    rw [AbiCallOk.def_iff] at hok ⊢
    intro rb cap hsp hcap
    refine Reaches.bupd_left ?_ (hok rb cap hsp hcap)
    refine Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ |==> abi.pre rb)
      (by dsimp only; sep_perm) ?_
    refine Entails.trans (bupd_frame_l (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) (abi.pre rb)) ?_
    exact bupd_mono (by sep_perm)
  exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4
    (abiSpec := { pre := fun rb => |==> abi.pre rb, post := abi.post, stackNeed := abi.stackNeed })
    hSig hStack hPre hPost hAbiBupd

/-- Shallow `CallSummary` for `memmove(dst, src, n)` (`params := [true, false]`), supporting
    disjoint slices within the same `.mut` origin (e.g. `buckets = 4` control mirror copy). -/
@[expose] def memmoveSummary : CallSummary RegWidth where
  params := [true, false]
  pre := fun args exts _ =>
    match args, exts with
    | [.int .w64 dst, .int .w64 src, .int .w64 n], [ed, es] =>
        dst = ed.base ∧ n.toNat = ed.len ∧ src = es.base ∧ n.toNat = es.len ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64
    | _, _ => False
  post := fun args _ ins rets outs fresh =>
    match args, ins with
    | [.int .w64 dst, _, _], [_, srcBs] =>
        rets = [.int .w64 dst] ∧ outs = [srcBs] ∧ fresh = []
    | _, _ => False

/-- Focus two disjoint slices `sDst` (`[offD, offD + len)`) and `sSrc` (`[offS, offS + len)`)
    with `offS + len ≤ offD` inside the same `.mut` origin `oid` via `interp_origin_to_flat`. -/
theorem fnSpecAt_memmoveSummary_sameOrigin {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {sig : CallSig}
    (hSig : callConvToCallSig? cc 0 .sysv = some sig)
    (hReadArgs : ∀ rb, readCallConvArgs cc rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2])
    (hReadRets : ∀ rb, readCallConvRets cc rb = [.int .w64 rb.x0])
    (ccId : CallConvId) (st : MemState) (oid offD offS n : Nat) (o : Origin)
    (ho : st.origins[oid]? = some (some o)) (hMut : o.kind = .mut) (hNw : o.ext.NoWrap)
    (hOrd : offS + n ≤ offD) (hEnd : offD + n ≤ o.ext.len) (hWs : st.WellSized)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit entry ctx (MuslRust.memmoveSpec .full dstBs srcBs)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec sig
        (V4CallSpec.ofShallowSummaryAt ccId memmoveSummary st [⟨oid, offD, n⟩, ⟨oid, offS, n⟩])) := by
  let sD : Slice := ⟨oid, offD, n⟩
  let sS : Slice := ⟨oid, offS, n⟩
  let addrD := o.ext.base + BitVec.ofNat 64 offD
  let addrS := o.ext.base + BitVec.ofNat 64 offS
  let bs := st.bytes oid
  have hBsLen : bs.length = o.ext.len := hWs oid o ho
  let dstBs := st.readSlice sD
  let srcBs := st.readSlice sS
  have hResD : Resolves st.origins addrD n sD := ⟨rfl, o, ho, hNw, by dsimp only [sD]; omega, rfl⟩
  have hResS : Resolves st.origins addrS n sS := ⟨rfl, o, ho, hNw, by dsimp only [sS]; omega, rfl⟩
  have hLenD : dstBs.length = n := readSlice_length_of_resolves hResD hWs
  have hLenS : srcBs.length = n := readSlice_length_of_resolves hResS hWs
  have hExtD : sliceExtent st.origins sD = ⟨addrD, n⟩ := sliceExtent_of_resolves hResD
  have hExtS : sliceExtent st.origins sS = ⟨addrS, n⟩ := sliceExtent_of_resolves hResS
  have hNwNat : o.ext.base.toNat + o.ext.len ≤ 2 ^ 64 := hNw
  have hNwBs : o.ext.base.toNat + bs.length ≤ 2 ^ 64 := by rw [hBsLen]; exact hNwNat
  let slab := FlatSlab.ofBytes o.ext.base bs hNwBs
  -- Split `slab` into 5 segments: `[0, offS) | [offS, offS+n) | [offS+n, offD) | [offD, offD+n) | [offD+n, len)`
  let p1 := slab.splitAt offS (by dsimp only [slab, FlatSlab.ofBytes]; omega)
  let p2 := p1.2.splitAt n (by dsimp only [p1, slab, FlatSlab.splitAt, FlatSlab.ofBytes]; omega)
  let p3 := p2.2.splitAt (offD - (offS + n)) (by dsimp only [p2, p1, slab, FlatSlab.splitAt, FlatSlab.ofBytes]; omega)
  let p4 := p3.2.splitAt n (by dsimp only [p3, p2, p1, slab, FlatSlab.splitAt, FlatSlab.ofBytes]; omega)
  have hp1_base : p1.2.base = addrS := rfl
  have hp2_interp : p2.1.interp (L := rrAtomIpm) = ptsTo addrS .full srcBs := by
    unfold FlatSlab.interp
    have hEq : p2.1.toBytes = srcBs := by
      dsimp only [p2, p1, slab, srcBs, sS, FlatSlab.toBytes, FlatSlab.splitAt, FlatSlab.ofBytes, MemState.readSlice]
      have hOf := FlatSlab.ofBytes_toBytes o.ext.base bs hNwBs
      dsimp only [FlatSlab.toBytes, FlatSlab.ofBytes] at hOf
      have hRead := FlatMap.readBytes_drop (FlatMap.writeBytes (fun _ => 0#8) o.ext.base bs)
        o.ext.base (n := bs.length) (k := offS) (by omega)
      rw [hOf] at hRead
      have hTake := FlatMap.readBytes_take (FlatMap.writeBytes (fun _ => 0#8) o.ext.base bs)
        (o.ext.base + BitVec.ofNat 64 offS) (n := bs.length - offS) (k := n) (by omega)
      rw [← hRead] at hTake
      exact hTake.symm
    rw [hEq]; rfl
  have hBaseD : p3.2.base = addrD := by
    dsimp only [p3, p2, p1, slab, addrD, FlatSlab.splitAt, FlatSlab.ofBytes]
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show offS + (n + (offD - (offS + n))) = offD by omega]
  have hp4_interp : p4.1.interp (L := rrAtomIpm) = ptsTo addrD .full dstBs := by
    unfold FlatSlab.interp
    have hEq : p4.1.toBytes = dstBs := by
      dsimp only [p4, dstBs, sD, FlatSlab.toBytes, FlatSlab.splitAt, MemState.readSlice]
      rw [hBaseD]
      have hOf := FlatSlab.ofBytes_toBytes o.ext.base bs hNwBs
      dsimp only [FlatSlab.toBytes, FlatSlab.ofBytes] at hOf
      have hRead := FlatMap.readBytes_drop (FlatMap.writeBytes (fun _ => 0#8) o.ext.base bs)
        o.ext.base (n := bs.length) (k := offD) (by omega)
      rw [hOf] at hRead
      have hTake := FlatMap.readBytes_take (FlatMap.writeBytes (fun _ => 0#8) o.ext.base bs)
        addrD (n := bs.length - offD) (k := n) (by omega)
      rw [← hRead] at hTake
      exact hTake.symm
    rw [hEq]; change ptsTo p3.2.base .full dstBs = _; rw [hBaseD]
  have hSlabSplit : slab.interp (L := rrAtomIpm) =
      (ptsTo addrD .full dstBs ∗ ptsTo addrS .full srcBs ∗
        (p1.1.interp (L := rrAtomIpm) ∗ p3.1.interp (L := rrAtomIpm) ∗ p4.2.interp (L := rrAtomIpm))) := by
    have h1 := FlatSlab.interp_splitAt_eq (L := rrAtomIpm) slab offS (by dsimp only [slab, FlatSlab.ofBytes]; omega)
    have h2 := FlatSlab.interp_splitAt_eq (L := rrAtomIpm) p1.2 n (by dsimp only [p1, slab, FlatSlab.splitAt, FlatSlab.ofBytes]; omega)
    have h3 := FlatSlab.interp_splitAt_eq (L := rrAtomIpm) p2.2 (offD - (offS + n)) (by dsimp only [p2, p1, slab, FlatSlab.splitAt, FlatSlab.ofBytes]; omega)
    have h4 := FlatSlab.interp_splitAt_eq (L := rrAtomIpm) p3.2 n (by dsimp only [p3, p2, p1, slab, FlatSlab.splitAt, FlatSlab.ofBytes]; omega)
    rw [h1, h2, h3, h4, hp2_interp, hp4_interp]
    change (p1.1.interp (L := rrAtomIpm) ∗ (ptsTo addrS .full srcBs ∗
        (p3.1.interp (L := rrAtomIpm) ∗ (ptsTo addrD .full dstBs ∗ p4.2.interp (L := rrAtomIpm))))) = _
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  let slab' := slab.writeRange offD srcBs
  have hSlab'Split : slab'.interp (L := rrAtomIpm) =
      (ptsTo addrD .full srcBs ∗ ptsTo addrS .full srcBs ∗
        (p1.1.interp (L := rrAtomIpm) ∗ p3.1.interp (L := rrAtomIpm) ∗ p4.2.interp (L := rrAtomIpm))) := by
    have hCarve := FlatSlab.interp_carve_eq (L := rrAtomIpm) slab offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)
    have hSuf : (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).1.base +
        BitVec.ofNat 64 ((slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).1.len + srcBs.length) =
        (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).2.2.base := by
      simp [FlatSlab.carve, hLenS]
    have hAbsNw : (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).1.base.toNat +
        ((slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).1.len + srcBs.length +
          (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).2.2.len) ≤ 2 ^ 64 := by
      simp only [FlatSlab.carve]; have := slab.noWrap; dsimp only [slab, FlatSlab.ofBytes] at this ⊢; omega
    have hAbs := FlatSlab.interp_absorb_eq (L := rrAtomIpm)
      (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).1 srcBs
      (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).2.2 hSuf hAbsNw
    have hEqS' : slab'.interp (L := rrAtomIpm) =
        ((slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).1.absorb srcBs
          (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).2.2 hSuf hAbsNw).interp
          (L := rrAtomIpm) := by
      unfold FlatSlab.interp
      have hB : slab'.toBytes =
          ((slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).1.absorb srcBs
            (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).2.2 hSuf hAbsNw).toBytes := by
        rw [FlatSlab.toBytes_absorb, FlatSlab.toBytes_writeRange slab offD srcBs
          (by dsimp only [slab, FlatSlab.ofBytes]; omega)]
        unfold spliceBytes FlatSlab.toBytes FlatSlab.carve; dsimp only
        rw [hLenS, FlatMap.readBytes_take slab.mem slab.base (by dsimp only [slab, FlatSlab.ofBytes]; omega),
            FlatMap.readBytes_drop slab.mem slab.base (by dsimp only [slab, FlatSlab.ofBytes]; omega),
            List.append_assoc]
      rw [hB]; rfl
    -- Also split `(slab.carve offD n ...).1` into `p1.1`, `p2.1`, `p3.1`
    let pre := (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).1
    have hPre1 := FlatSlab.interp_splitAt_eq (L := rrAtomIpm) pre offS (by dsimp only [pre, FlatSlab.carve]; omega)
    have hPre2 := FlatSlab.interp_splitAt_eq (L := rrAtomIpm)
      (pre.splitAt offS (by dsimp only [pre, FlatSlab.carve]; omega)).2 n
      (by dsimp only [pre, FlatSlab.carve, FlatSlab.splitAt]; omega)
    have hEq1 : (pre.splitAt offS (by dsimp only [pre, FlatSlab.carve]; omega)).1 = p1.1 := rfl
    have hEq2 : ((pre.splitAt offS (by dsimp only [pre, FlatSlab.carve]; omega)).2.splitAt n
        (by dsimp only [pre, FlatSlab.carve, FlatSlab.splitAt]; omega)).1 = p2.1 := rfl
    have hEq3 : ((pre.splitAt offS (by dsimp only [pre, FlatSlab.carve]; omega)).2.splitAt n
        (by dsimp only [pre, FlatSlab.carve, FlatSlab.splitAt]; omega)).2.interp (L := rrAtomIpm) =
        p3.1.interp (L := rrAtomIpm) := by
      unfold FlatSlab.interp FlatSlab.toBytes
      dsimp only [p3, p2, p1, pre, FlatSlab.carve, FlatSlab.splitAt]
      rw [show offD - offS - n = offD - (offS + n) by omega]
    have hEq4 : (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).2.2.interp (L := rrAtomIpm) =
        p4.2.interp (L := rrAtomIpm) := by
      unfold FlatSlab.interp
      have hBs4 : (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).2.2.base = p4.2.base := by
        dsimp only [p4, p3, p2, p1, slab, FlatSlab.carve, FlatSlab.splitAt, FlatSlab.ofBytes]
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show offS + (n + (offD - (offS + n) + n)) = offD + n by omega]
      have hL4 : (slab.carve offD n (by dsimp only [slab, FlatSlab.ofBytes]; omega)).2.2.len = p4.2.len := by
        dsimp only [p4, p3, p2, p1, slab, FlatSlab.carve, FlatSlab.splitAt, FlatSlab.ofBytes]; omega
      simp only [FlatSlab.toBytes, hBs4, hL4]; rfl
    rw [hEqS', ← hAbs]
    change (pre.interp (L := rrAtomIpm) ∗ (ptsTo (slab.base + BitVec.ofNat 64 offD) .full srcBs ∗
        (slab.carve offD n _).2.2.interp (L := rrAtomIpm))) = _
    rw [hPre1, hPre2, hEq1, hEq2, hEq3, hp2_interp, hEq4]
    change ((p1.1.interp (L := rrAtomIpm) ∗ (ptsTo addrS .full srcBs ∗ p3.1.interp (L := rrAtomIpm))) ∗
        (ptsTo addrD .full srcBs ∗ p4.2.interp (L := rrAtomIpm))) = _
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  let wand : SepProp :=
    (p1.1.interp (L := rrAtomIpm) ∗ p3.1.interp (L := rrAtomIpm) ∗ p4.2.interp (L := rrAtomIpm)) ∗
    (∀ₛ s' : FlatSlab, ⌜s'.base = o.ext.base⌝ -∗ ⌜s'.len = o.ext.len⌝ -∗
      s'.interp (L := rrAtomIpm) -∗ interp (L := rrAtomIpm) (st.writeOrigin oid s'.toBytes))
  have hOpen : interp (L := rrAtomIpm) st ⊢
      (slab.interp (L := rrAtomIpm) ∗
        (∀ₛ s' : FlatSlab, ⌜s'.base = o.ext.base⌝ -∗ ⌜s'.len = o.ext.len⌝ -∗
          s'.interp (L := rrAtomIpm) -∗ interp (L := rrAtomIpm) (st.writeOrigin oid s'.toBytes))) :=
    interp_origin_to_flat (L := rrAtomIpm) ho hMut hNwBs
  have hAbi : AbiCallOk onExit entry ctx
      { pre := fun rb => ⌜rb.x0 = addrD ∧ rb.x1 = addrS⌝ ∗
          (MuslRust.memmoveSpec .full dstBs srcBs).pre rb ∗ wand
        post := fun rb rb' => ⌜rb.x0 = addrD ∧ rb.x1 = addrS⌝ ∗
          (MuslRust.memmoveSpec .full dstBs srcBs).post rb rb' ∗ wand
        stackNeed := (MuslRust.memmoveSpec .full dstBs srcBs).stackNeed } .sysv := by
    rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    refine Reaches.mono_pre (P' := ⌜rb.x0 = addrD ∧ rb.x1 = addrS⌝ ∗
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (MuslRust.memmoveSpec .full dstBs srcBs).pre rb) ∗ wand))
      (by dsimp only; sep_perm) ?_
    refine Reaches.pure_left fun hEq => ?_
    have hBase := (AbiCallOk.def_iff.mp ((hmemmove dstBs srcBs).frame wand)) rb cap hsp hcap
    refine Reaches.conseq (by dsimp only [AbiSpec.frame]; sep_perm) (fun pc' =>
      sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (by dsimp only [AbiSpec.frame]; exact pure_sepConj_intro_left hEq (Entails.refl _)))))) hBase
  refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl 0) ?_ ?_ hAbi
  · intro rb
    rw [hReadArgs rb]
    dsimp only [V4CallSpec.ofShallowSummaryAt, memmoveSummary, MuslRust.memmoveSpec,
      MuslRust.memcpySpec, sliceExtents, List.map]
    rw [hExtD, hExtS]
    refine pure_sepConj_elim_left fun ⟨_, hD, hLD, hS, hLS, hBndD, hBndS⟩ => ?_
    dsimp only at hD hLD hS hLS
    refine pure_sepConj_intro_left ⟨hD, hS⟩ ?_
    refine Entails.trans hOpen ?_
    change (slab.interp (L := rrAtomIpm) ∗ _) ⊢ _
    rw [hSlabSplit]
    refine Entails.trans (Q := (ptsTo addrD .full dstBs ∗ ptsTo addrS .full srcBs) ∗ wand)
      (by dsimp only [wand]; sep_perm) ?_
    refine sepConj_mono_left wand ?_
    refine pure_sepConj_intro_left ⟨by omega, by omega, hBndD, hBndS⟩ ?_
    rw [hD, hS]; exact Entails.refl _
  · intro rb rb'
    rw [hReadArgs rb, hReadRets rb']
    dsimp only [V4CallSpec.ofShallowSummaryAt, memmoveSummary, MuslRust.memmoveSpec,
      MuslRust.memcpySpec, sliceExtents, List.map]
    refine pure_sepConj_elim_left fun ⟨hD, hS⟩ => ?_
    refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗
        (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs ∗ wand))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hRet => ?_
    rw [hD, hS]
    refine Entails.trans ?_ (sepExists_intro _ [srcBs])
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left ⟨by rw [hRet, hD], rfl, rfl⟩ ?_
    have hApply : st.applyCall [true, false] [sD, sS] [srcBs] [] [] =
        st.writeOrigin oid slab'.toBytes := by
      unfold MemState.applyCall MemState.applyFresh MemState.applyConsumed MemState.applyWrites
        MemState.writeSlice
      dsimp only [sD]
      have hB : slab'.toBytes = spliceBytes bs offD n srcBs := by
        rw [FlatSlab.toBytes_writeRange slab offD srcBs (by dsimp only [slab, FlatSlab.ofBytes]; omega)]
        rw [FlatSlab.ofBytes_toBytes o.ext.base bs hNwBs, hLenS]
      rw [hB]; rfl
    rw [hApply]
    dsimp only [wand]
    refine Entails.trans
      (Q := (∀ₛ s' : FlatSlab, ⌜s'.base = o.ext.base⌝ -∗ ⌜s'.len = o.ext.len⌝ -∗
              s'.interp (L := rrAtomIpm) -∗ interp (L := rrAtomIpm) (st.writeOrigin oid s'.toBytes)) ∗
            slab'.interp (L := rrAtomIpm))
      (by rw [hSlab'Split]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ slab')) ?_
    have hS'Base : slab'.base = o.ext.base := rfl
    have hS'Len : slab'.len = o.ext.len := hBsLen
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro hS'Base)) (sepImp_elim (Entails.refl _))))) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro hS'Len)) (sepImp_elim (Entails.refl _))))) ?_
    exact sepImp_elim (Entails.refl _)

/-- `rrNoAllocShimV4Spec` (`sym := 0`, `ccId := 1`). -/
@[expose] def rrNoAllocShimV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args => ⌜args = []⌝
  post := fun _ rets => ⌜rets = []⌝

/-- `rrAllocTableV4Spec` (`sym := 1`, `ccId := 2`). -/
@[expose] def rrAllocTableV4Spec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 size, .int .w64 align] =>
      ⌜IsSwissTableReq size.toNat ∧ align.toNat ≤ 16 ∧ liveTables < 2 ∧
        liveUsed + Pure.tableAllocCost size.toNat ≤ netBudget⌝ ∗
      pool netBudget liveUsed liveTables sc
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 size, .int .w64 _], [.int .w64 ptr] =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + size.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + size.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr size.toNat ∗ block ptr size.toNat ∗
      pool netBudget (liveUsed + Pure.tableAllocCost size.toNat) (liveTables + 1) sc
    | _, _ => ⌜False⌝

/-- `rrMemsetUninitV4Spec` (`sym := 2`, `ccId := 3`). -/
@[expose] def rrMemsetUninitV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
      ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [.int .w64 ret] =>
      ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝
    | _, _ => ⌜False⌝

/-- `rrDeallocTableBupdV4Spec` (`sym := 3`, `ccId := 4`): accepts `|==> ptsToUninit ptr req`
    directly so `world_free_absorb` → `flatSlab_to_ptsToUninit` discharges deallocation cleanly. -/
@[expose] def rrDeallocTableBupdV4Spec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool) :
    V4CallSpec SepProp where
  cc := 4
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 _, .int .w64 _] =>
      ⌜x0 = ptr ∧ ptr ≠ 0#64 ∧ IsSwissTableReq req ∧ 1 ≤ liveTables ∧
        Pure.tableAllocCost req ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
      (|==> ptsToUninit ptr req) ∗
      block ptr req ∗
      pool netBudget liveUsed liveTables sc
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = []⌝ ∗ pool netBudget (liveUsed - Pure.tableAllocCost req) (liveTables - 1) sc

/-- Placement-generic `Arm64EnvCtx` for `Generated.HbReserveRehashV4` (`ccId`s `1..4`,
    with `memmove` lifted as `V4CallSpec.ofShallowSummaryAt 3 memmoveSummary`). -/
@[expose] def rrEnvCtx (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ spec = rrNoAllocShimV4Spec) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ nb lu lt sc, spec = rrAllocTableV4Spec pool block nb lu lt sc) ∨
    (sym = 2 ∧ cc = 3 ∧ spec = rrMemsetUninitV4Spec) ∨
    (sym = 3 ∧ cc = 4 ∧ ∃ ptr req nb lu lt sc,
      spec = rrDeallocTableBupdV4Spec pool block ptr req nb lu lt sc) ∨
    (sym = 4 ∧ cc = 3 ∧ ∃ (st : MemState) (oid offD offS n : Nat) (o : Origin),
      st.origins[oid]? = some (some o) ∧ o.kind = .mut ∧ o.ext.NoWrap ∧
      offS + n ≤ offD ∧ offD + n ≤ o.ext.len ∧ st.WellSized ∧
      spec = V4CallSpec.ofShallowSummaryAt 3 memmoveSummary st [⟨oid, offD, n⟩, ⟨oid, offS, n⟩])
  callsInd := fun _ _ _ => False
  callConvs := hbReserveRehash_ccTable

@[expose] def rrPost (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) : SepProp :=
  ∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
    ⌜entries₁ ≠ [] ∧
      0 < h₁.growthLeft.toNat ∧
      entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
      liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
      mapPtr ≠ 0#64 ∧
      mapPtr.toNat % 8 = 0 ∧
      mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
      Pure.RefinesAssocMap entries₁ mapM⌝ ∗
    rawMapHdrOwn mapPtr .full h₁ ∗
    TableBackingOwn block h₁ entries₁ ∗
    pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
      (liveTableCount entries₁) sc

abbrev rrWpBlock (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    BlockId → List Val → SepProp :=
  wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } hbReserveRehash_l2 ab post tailPost onExit

/-! ## 6. Eager Kernel-Evaluated L2 Block Lookup Lemmas (`decide +kernel`) & Block 26/49 Return -/

theorem rr_l2_blk0 : hbReserveRehash_l2.blocks[0]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000018#64) [], .pure (.bin .add .w64) [4, 0], .load .w64 0, .pure (.bin .add .w64) [0, 5], .pure (.ovf (ProofLib.V4.OvfPred.addU) .w64) [1, 6]], term := .condBr 0 45 [] 1 [8, 5, 1, 2] }) := by decide +kernel
theorem rr_l2_blk1 : hbReserveRehash_l2.blocks[1]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [4, 0], .load .w64 0, .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .add .w64) [1, 0], .pure (.const .w64 0x0000000000000008#64) [], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .lshr .w64) [2, 0], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .shl .w64) [1, 0], .pure (.bin .sub .w64) [0, 2], .pure (.cmp .ult .w64) [8, 5], .pure (.select (.int .w64)) [0, 9, 1], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .lshr .w64) [1, 0], .pure (.cmp .ule .w64) [16, 0]], term := .condBr 0 4 [19, 16, 8, 3, 13, 11] 2 [19, 18, 17, 16, 3, 13, 11] }) := by decide +kernel
theorem rr_l2_blk2 : hbReserveRehash_l2.blocks[2]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .add .w64) [3, 0], .pure (.cmp .ule .w64) [0, 6], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .add .w64) [6, 0], .pure (.select (.int .w64)) [2, 9, 0], .pure (.const .w64 0x000000000000000f#64) [], .pure (.cmp .uge .w64) [1, 0]], term := .condBr 0 27 [14, 13, 11, 2, 9, 8] 3 [14, 13, 11, 2, 9, 8] }) := by decide +kernel
theorem rr_l2_blk3 : hbReserveRehash_l2.blocks[3]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .and .w64) [3, 0], .pure (.const .w64 0x0000000000000004#64) [], .pure (.const .w64 0x0000000000000004#64) [], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [3, 0], .pure (.cmp .ult .w64) [8, 3], .pure (.select (.int .w64)) [0, 3, 1]], term := .br 30 [13, 12, 11, 9, 8, 0] }) := by decide +kernel
theorem rr_l2_blk4 : hbReserveRehash_l2.blocks[4]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [1, 0]], term := .condBr 0 25 [7, 6, 4] 5 [7, 6, 5, 4, 3, 2] }) := by decide +kernel
theorem rr_l2_blk5 : hbReserveRehash_l2.blocks[5]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const128 0x00000000000000008080808080808080#128) [], .load .w64 6, .pure (.const .w64 0x0000000000000007#64) [], .pure (.bin .and .w64) [3, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [1, 0], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .add .w64) [10, 0], .pure (.select (.int .w64)) [2, 11, 0]], term := .br 6 [14, 7, 13, 0, 11, 10, 9, 7, 8] }) := by decide +kernel
theorem rr_l2_blk6 : hbReserveRehash_l2.blocks[6]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .v128], ops := [.load .w64 7, .isaRaw 259 [0], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .sub .w64) [8, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [11, 3], .pure (.cmp .uge .w64) [12, 4], .pure (.ovf .subS .w64) [13, 5], .isaRaw 1034 [7], .isaRaw 579 [0, 10], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [19, 0], .isaRaw 263 [2], .store .w64 21 0], term := .condBr 7 7 [22, 20, 18, 17, 16, 15] 6 [22, 1, 20, 10, 18, 17, 16, 15, 14] }) := by decide +kernel
theorem rr_l2_blk7 : hbReserveRehash_l2.blocks[7]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) [], .pure (.cmp .ult .w64) [2, 0]], term := .condBr 0 50 [7, 6, 5, 4, 2] 8 [7, 6, 5, 4, 3, 2] }) := by decide +kernel
theorem rr_l2_blk8 : hbReserveRehash_l2.blocks[8]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.load .w64 0, .pure (.bin .add .w64) [1, 2], .store .w64 0 1], term := .br 9 [7, 6, 5, 4, 2] }) := by decide +kernel
theorem rr_l2_blk9 : hbReserveRehash_l2.blocks[9]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000a95#64) [], .pure (.const .w64 0x0000000000000000#64) [], .pure (.const .w64 0x00000000000000ff#64) [], .pure (.const .w64 0x0000000000002722#64) [], .pure (.insertBits .w64 16 16) [3, 0], .pure (.const .w64 0x000000000000c1b7#64) [], .pure (.insertBits .w64 32 16) [1, 0], .pure (.const .w64 0x000000000000517c#64) [], .pure (.insertBits .w64 48 16) [1, 0]], term := .br 22 [13, 0, 12, 7, 11, 10, 9, 6] }) := by decide +kernel
theorem rr_l2_blk10 : hbReserveRehash_l2.blocks[10]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0xfffffffffffffff0#64) [], .pure (.bin .add .w64) [1, 0], .load .w64 0, .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .mul .w64) [1, 12], .pure (.bin .add .w64) [1, 0], .pure (.const .w64 0x0000000000000020#64) [], .pure (.bin .lshr .w64) [2, 0], .pure (.bin .xor .w64) [3, 0], .pure (.bin .and .w64) [0, 13], .pure (.bin .add .w64) [13, 0], .load .w64 0, .isaRaw 259 [0], .isaRaw 1034 [0], .isaRaw 273 [0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [1, 0]], term := .condBr 0 16 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 11, 7] 11 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 11, 7, 2] }) := by decide +kernel
theorem rr_l2_blk11 : hbReserveRehash_l2.blocks[11]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 2]], term := .br 12 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }) := by decide +kernel
theorem rr_l2_blk12 : hbReserveRehash_l2.blocks[12]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.un .rbit .w64) [1], .pure (.un .clz .w64) [0], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .lshr .w64) [1, 0], .pure (.bin .add .w64) [4, 0], .pure (.bin .and .w64) [0, 13], .pure (.bin .add .w64) [13, 0], .load .w8 0, .pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0], .pure (.const .w64 0x0000000080000000#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [1, 0]], term := .condBr 0 19 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] 13 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 8] }) := by decide +kernel
theorem rr_l2_blk13 : hbReserveRehash_l2.blocks[13]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.bin .sub .w64) [9, 1], .pure (.bin .sub .w64) [1, 2], .pure (.bin .xor .w64) [0, 1], .pure (.bin .and .w64) [0, 10], .pure (.const .w64 0x0000000000000008#64) [], .pure (.cmp .ult .w64) [1, 0]], term := .condBr 0 20 [18, 17, 16, 15, 14, 13, 12, 11, 8] 14 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 6] }) := by decide +kernel
theorem rr_l2_blk14 : hbReserveRehash_l2.blocks[14]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.bin .add .w64) [5, 0], .load .w8 0, .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .sub .w64) [3, 0], .pure (.const .w64 0x0000000000000004#64) [], .pure (.bin .shl .w64) [5, 0], .pure (.bin .sub .w64) [11, 0], .pure (.const .w64 0x0000000000000039#64) [], .pure (.bin .lshr .w64) [9, 0], .pure (.bin .and .w64) [5, 15], .pure (.bin .add .w64) [15, 10], .pure (.trunc .w64 .w8) [2], .store .w8 1 0, .pure (.bin .add .w64) [17, 2], .pure (.zext .w8 .w32) [11], .pure (.const .w32 0x000000ff#32) [], .pure (.cmp .eq .w32) [1, 0], .pure (.const .w64 0x0000000000000010#64) [], .pure (.bin .sub .w64) [10, 0], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [6, 0], .pure (.trunc .w64 .w8) [11], .store .w8 1 0], term := .condBr 5 24 [32, 31, 30, 29, 28, 27, 26, 25, 24, 3] 15 [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 3] }) := by decide +kernel
theorem rr_l2_blk15 : hbReserveRehash_l2.blocks[15]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.load .w64 0, .load .w64 3, .store .w64 4 1, .store .w64 2 0, .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [3, 0], .load .w64 0, .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [8, 0], .load .w64 0, .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [11, 0], .store .w64 0 5, .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [11, 0], .store .w64 0 4], term := .br 10 [22, 21, 20, 19, 18, 17, 16, 15, 14, 13] }) := by decide +kernel
theorem rr_l2_blk16 : hbReserveRehash_l2.blocks[16]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) [], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 2]], term := .br 17 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 0, 2] }) := by decide +kernel
theorem rr_l2_blk17 : hbReserveRehash_l2.blocks[17]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.bin .add .w64) [1, 0], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [2, 0], .pure (.bin .and .w64) [2, 11], .pure (.bin .add .w64) [11, 0], .load .w64 0, .isaRaw 259 [0], .isaRaw 1034 [0], .isaRaw 273 [0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .ne .w64) [1, 0]], term := .condBr 0 12 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 2, 7] 18 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 7, 8] }) := by decide +kernel
theorem rr_l2_blk18 : hbReserveRehash_l2.blocks[18]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [], term := .br 17 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }) := by decide +kernel
theorem rr_l2_blk19 : hbReserveRehash_l2.blocks[19]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.load .w64 5, .isaRaw 259 [0], .isaRaw 1034 [0], .isaRaw 273 [0], .pure (.un .rbit .w64) [0], .pure (.un .clz .w64) [0], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .lshr .w64) [1, 0]], term := .br 13 [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 0] }) := by decide +kernel
theorem rr_l2_blk20 : hbReserveRehash_l2.blocks[20]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .sub .w64) [6, 0], .pure (.const .w64 0x0000000000000039#64) [], .pure (.bin .lshr .w64) [3, 0], .pure (.bin .and .w64) [2, 7], .pure (.bin .add .w64) [7, 10], .pure (.trunc .w64 .w8) [2], .store .w8 1 0, .pure (.bin .add .w64) [9, 2], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [1, 0], .pure (.trunc .w64 .w8) [6], .store .w8 1 0], term := .br 21 [19, 18, 17, 16, 15, 14, 13, 12] }) := by decide +kernel
theorem rr_l2_blk21 : hbReserveRehash_l2.blocks[21]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.cmp .eq .w64) [4, 2], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .add .w64) [6, 0]], term := .condBr 2 25 [10, 8, 6] 22 [10, 9, 8, 0, 6, 5, 4, 3] }) := by decide +kernel
theorem rr_l2_blk22 : hbReserveRehash_l2.blocks[22]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.bin .add .w64) [1, 4], .load .w8 0, .pure (.zext .w8 .w32) [0], .pure (.const .w32 0x00000080#32) [], .pure (.cmp .ne .w32) [1, 0]], term := .condBr 0 21 [12, 11, 10, 9, 8, 7, 6, 5] 23 [12, 11, 10, 9, 8, 7, 6, 5] }) := by decide +kernel
theorem rr_l2_blk23 : hbReserveRehash_l2.blocks[23]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.un .not .w64) [4], .pure (.const .w64 0x0000000000000004#64) [], .pure (.bin .shl .w64) [6, 0], .pure (.bin .sub .w64) [4, 0], .pure (.const .w64 0x0000000000000004#64) [], .pure (.bin .shl .w64) [4, 0], .pure (.bin .add .w64) [7, 0]], term := .br 10 [14, 13, 12, 11, 10, 9, 8, 7, 0, 3] }) := by decide +kernel
theorem rr_l2_blk24 : hbReserveRehash_l2.blocks[24]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .sub .w64) [7, 0], .pure (.bin .add .w64) [5, 8], .pure (.trunc .w64 .w8) [5], .store .w8 1 0, .pure (.bin .and .w64) [2, 8], .pure (.bin .add .w64) [8, 0], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [1, 0], .pure (.trunc .w64 .w8) [10], .store .w8 1 0, .load .w128 10, .store .w128 10 0], term := .br 21 [19, 18, 17, 16, 15, 14, 13, 12] }) := by decide +kernel
theorem rr_l2_blk25 : hbReserveRehash_l2.blocks[25]? = some ({ params := [.int .w64, .int .w64, .int .w64], ops := [.pure (.bin .sub .w64) [0, 1], .pure (.const .w64 0x0000000000000010#64) [], .pure (.bin .add .w64) [4, 0], .store .w64 0 2], term := .br 26 [] }) := by decide +kernel
theorem rr_l2_blk26 : hbReserveRehash_l2.blocks[26]? = some ({ params := [], ops := [.pure (.const .w64 0xffffffffffffffff#64) []], term := .br 49 [0] }) := by decide +kernel
theorem rr_l2_blk27 : hbReserveRehash_l2.blocks[27]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x000000000000003d#64) [], .pure (.bin .lshr .w64) [3, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .ne .w64) [1, 0]], term := .condBr 0 45 [] 28 [9, 8, 7, 6, 5, 4] }) := by decide +kernel
theorem rr_l2_blk28 : hbReserveRehash_l2.blocks[28]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000002493#64) [], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .shl .w64) [4, 0], .pure (.const .w64 0x0000000000009249#64) [], .pure (.insertBits .w64 16 16) [3, 0], .pure (.const .w64 0x0000000000004924#64) [], .pure (.insertBits .w64 32 16) [1, 0], .pure (.const .w64 0x0000000000002492#64) [], .pure (.insertBits .w64 48 16) [1, 0], .pure (.bin .mulhU .w64) [6, 0], .pure (.bin .sub .w64) [7, 0], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .lshr .w64) [1, 0], .pure (.bin .add .w64) [3, 0], .pure (.const .w64 0xffffffffffffffff#64) [], .pure (.const .w64 0x0000000000000002#64) [], .pure (.bin .lshr .w64) [2, 0], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .sub .w64) [1, 0], .pure (.un .clz .w64) [0], .pure (.bin .lshr .w64) [5, 0], .pure (.const .w64 0x0ffffffffffffffe#64) [], .pure (.cmp .ugt .w64) [1, 0]], term := .condBr 0 45 [] 29 [28, 27, 26, 2, 24, 23] }) := by decide +kernel
theorem rr_l2_blk29 : hbReserveRehash_l2.blocks[29]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .add .w64) [3, 0]], term := .br 30 [7, 6, 5, 3, 2, 0] }) := by decide +kernel
theorem rr_l2_blk30 : hbReserveRehash_l2.blocks[30]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000004#64) [], .pure (.bin .shl .w64) [1, 0], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [3, 0], .pure (.bin .add .w64) [0, 2], .pure (.ovf (ProofLib.V4.OvfPred.addU) .w64) [1, 3]], term := .condBr 0 45 [] 31 [11, 10, 9, 2, 8, 7, 1, 6, 4] }) := by decide +kernel
theorem rr_l2_blk31 : hbReserveRehash_l2.blocks[31]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x7ffffffffffffff8#64) [], .pure (.cmp .ugt .w64) [3, 0]], term := .condBr 0 45 [] 32 [10, 9, 8, 7, 6, 5, 4, 3, 2] }) := by decide +kernel
theorem rr_l2_blk32 : hbReserveRehash_l2.blocks[32]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w32 0x00000000#32) [], .pure (.trunc .w64 .w32) [8], .pure (.bin .or .w32) [1, 0], .pure (.zext .w32 .w64) [1], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 13], .call 0 1 [], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 9], .pure (.const .w32 0x00000008#32) [], .pure (.const .w64 0x0000000000000008#64) [], .call 1 2 [2, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [1, 0]], term := .condBr 0 48 [] 33 [2, 19, 18, 17, 16, 14, 13, 7] }) := by decide +kernel
theorem rr_l2_blk33 : hbReserveRehash_l2.blocks[33]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .lshr .w64) [3, 0], .pure (.bin .add .w64) [9, 3], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .sub .w64) [6, 0], .pure (.const .w64 0x0000000000000009#64) [], .pure (.bin .sub .w64) [8, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [11, 3], .pure (.cmp .uge .w64) [12, 4], .pure (.ovf .subS .w64) [13, 5], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 10], .pure (.const .w32 0x000000ff#32) [], .pure (.const .w64 0x00000000000000ff#64) [], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .shl .w64) [15, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 24], .pure (.bin .sub .w64) [2, 18], .pure (.cmp .ult .w64) [23, 15], .pure (.select (.int .w64)) [0, 17, 1], .call 2 3 [20, 7, 3], .load .w64 24, .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 26], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [34, 0]], term := .condBr 0 46 [2, 35, 4, 33, 32, 26, 6, 24] 34 [2, 35, 4, 33, 32, 26, 6, 24] }) := by decide +kernel
theorem rr_l2_blk34 : hbReserveRehash_l2.blocks[34]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.load .w64 5, .isaRaw 259 [0], .pure (.const .w64 0x0000000000000a95#64) [], .pure (.const .w64 0x0000000000000000#64) [], .pure (.const .w64 0x0000000000000000#64) [], .pure (.const .w64 0x0000000000000000#64) [], .pure (.const .w64 0x0000000000002722#64) [], .pure (.insertBits .w64 16 16) [4, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 14], .isaRaw 1160 [8], .pure (.const .w64 0x000000000000c1b7#64) [], .pure (.insertBits .w64 32 16) [4, 0], .pure (.const .w64 0x000000000000517c#64) [], .pure (.insertBits .w64 48 16) [1, 0], .isaRaw 273 [4], .pure (.const .w64 0x8080808080808080#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 25]], term := .br 35 [27, 26, 25, 24, 23, 22, 21, 14, 20, 5, 0, 10, 2] }) := by decide +kernel
theorem rr_l2_blk35 : hbReserveRehash_l2.blocks[35]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .ne .w64) [1, 0]], term := .condBr 0 37 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] 36 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }) := by decide +kernel
theorem rr_l2_blk36 : hbReserveRehash_l2.blocks[36]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [1, 0], .load .w64 0, .isaRaw 259 [0], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [9, 0], .isaRaw 1160 [2], .isaRaw 273 [0], .pure (.const .w64 0x8080808080808080#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [1, 0]], term := .condBr 0 36 [23, 22, 21, 20, 19, 18, 17, 6, 15, 14, 13, 10] 37 [23, 22, 21, 20, 19, 18, 17, 6, 15, 14, 13, 10, 2] }) := by decide +kernel
theorem rr_l2_blk37 : hbReserveRehash_l2.blocks[37]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.un .rbit .w64) [0], .pure (.un .clz .w64) [0], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .lshr .w64) [1, 0], .pure (.bin .add .w64) [9, 0], .pure (.const .w64 0x0000000000000004#64) [], .pure (.bin .shl .w64) [1, 0], .pure (.bin .sub .w64) [17, 0], .pure (.const .w64 0xfffffffffffffff0#64) [], .pure (.bin .add .w64) [1, 0], .load .w64 0, .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .mul .w64) [1, 15], .pure (.bin .add .w64) [1, 0], .pure (.const .w64 0x0000000000000020#64) [], .pure (.bin .lshr .w64) [2, 0], .pure (.bin .xor .w64) [3, 0], .pure (.bin .and .w64) [0, 21], .pure (.bin .add .w64) [25, 0], .load .w64 0, .isaRaw 259 [0], .isaRaw 1034 [0], .isaRaw 273 [0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [1, 0]], term := .condBr 0 41 [37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 7, 17, 11] 38 [2, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 7, 17, 11] }) := by decide +kernel
theorem rr_l2_blk38 : hbReserveRehash_l2.blocks[38]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.un .rbit .w64) [16], .pure (.un .clz .w64) [0], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .lshr .w64) [1, 0], .pure (.bin .add .w64) [6, 0], .pure (.bin .and .w64) [0, 12], .pure (.bin .add .w64) [16, 0], .load .w8 0, .pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0], .pure (.const .w64 0x0000000080000000#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [1, 0]], term := .condBr 0 44 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 15, 14] 39 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 8, 15, 14] }) := by decide +kernel
theorem rr_l2_blk39 : hbReserveRehash_l2.blocks[39]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .sub .w64) [3, 0], .pure (.const .w64 0x0000000000000039#64) [], .pure (.bin .lshr .w64) [3, 0], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .sub .w64) [10, 0], .pure (.bin .and .w64) [4, 13], .pure (.bin .add .w64) [17, 9], .pure (.trunc .w64 .w8) [4], .store .w8 1 0, .pure (.bin .add .w64) [19, 2], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [1, 0], .pure (.trunc .w64 .w8) [8], .store .w8 1 0, .pure (.const .w64 0x0000000000000004#64) [], .pure (.bin .shl .w64) [16, 0], .pure (.bin .sub .w64) [25, 0], .pure (.const .w64 0xfffffffffffffff0#64) [], .pure (.bin .add .w64) [18, 0], .load .w128 0, .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .sub .w64) [23, 0], .pure (.bin .and .w64) [0, 24], .pure (.const .w64 0xfffffffffffffff0#64) [], .pure (.bin .add .w64) [7, 0], .store .w128 0 5, .pure (.cmp .ne .w64) [29, 19]], term := .condBr 0 35 [40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 19, 29, 3] 40 [40, 39, 38, 37, 36, 35, 34, 32] }) := by decide +kernel
theorem rr_l2_blk40 : hbReserveRehash_l2.blocks[40]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [], term := .br 46 [7, 6, 5, 4, 3, 2, 1, 0] }) := by decide +kernel
theorem rr_l2_blk41 : hbReserveRehash_l2.blocks[41]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000008#64) []], term := .br 42 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }) := by decide +kernel
theorem rr_l2_blk42 : hbReserveRehash_l2.blocks[42]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.bin .add .w64) [3, 0], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [2, 0], .pure (.bin .and .w64) [2, 11], .pure (.bin .add .w64) [15, 0], .load .w64 0, .isaRaw 259 [0], .isaRaw 1034 [0], .isaRaw 273 [0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .ne .w64) [1, 0]], term := .condBr 0 38 [2, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 7, 13, 12] 43 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 7, 13, 12, 8] }) := by decide +kernel
theorem rr_l2_blk43 : hbReserveRehash_l2.blocks[43]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [], term := .br 42 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }) := by decide +kernel
theorem rr_l2_blk44 : hbReserveRehash_l2.blocks[44]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.load .w64 9, .isaRaw 259 [0], .isaRaw 1034 [0], .isaRaw 273 [0], .pure (.un .rbit .w64) [0], .pure (.un .clz .w64) [0], .pure (.const .w64 0x0000000000000003#64) [], .pure (.bin .lshr .w64) [1, 0]], term := .br 39 [22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 0, 9, 8] }) := by decide +kernel
theorem rr_l2_blk46 : hbReserveRehash_l2.blocks[46]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.bin .sub .w64) [1, 6], .store .w64 8 3, .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [9, 0], .store .w64 0 3, .pure (.const .w64 0x0000000000000010#64) [], .pure (.bin .add .w64) [11, 0], .store .w64 0 4, .pure (.const .w64 0x0000000000000000#64) [], .pure (.cmp .eq .w64) [10, 0]], term := .condBr 0 26 [] 47 [12, 11, 10] }) := by decide +kernel
theorem rr_l2_blk47 : hbReserveRehash_l2.blocks[47]? = some ({ params := [.int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000004#64) [], .pure (.bin .shl .w64) [1, 0], .pure (.const .w32 0x00000008#32) [], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [5, 2], .pure (.bin .sub .w64) [7, 3], .pure (.const .w64 0x0000000000000009#64) [], .pure (.bin .add .w64) [2, 0], .call 3 4 [2, 0, 4]], term := .br 26 [] }) := by decide +kernel
theorem rr_l2_blk49 : hbReserveRehash_l2.blocks[49]? = some ({ params := [.int .w64], ops := [], term := .ret [0] }) := by decide +kernel
theorem rr_l2_blk50 : hbReserveRehash_l2.blocks[50]? = some ({ params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64], ops := [.pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 5], .pure (.const .w64 0x0000000000000008#64) [], .pure (.bin .add .w64) [3, 0], .pure (.const .w64 0x0000000000000001#64) [], .pure (.bin .add .w64) [6, 0], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 7], .call 4 3 [4, 0, 2], .pure (.const .w64 0x0000000000000000#64) [], .pure (.bin .or .w64) [0, 8]], term := .br 9 [0, 14, 13, 12, 11] }) := by decide +kernel

/-- Blocks `26 → 49 → Term.ret`: returns `0xffffffffffffffff#64`. -/
theorem rr_blk26_ret_wp {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P : SepProp}
    (hPost : P ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    P ⊢ rrWpBlock envCtx ab post tailPost onExit 26 [] := by
  rr_enter rr_l2_blk26
  rr_steps
  rr_br
  rr_enter rr_l2_blk49
  rr_ret
  exact hPost

end -- public section

end CaseStudies.Hashbrown.Proofs.V4
