/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Generated.V4.HbGetV4
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Proofs.Pure.SwissTable
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import CaseStudies.Hashbrown.Proofs.V4.V4Simd
import CaseStudies.Hashbrown.Proofs.V4.V4Steps
meta import Lean

/-!
# Machine Verification of `hashbrown_get` (`CaseStudies.Hashbrown.Proofs.V4.Get`)

Verifies `hashbrown_get(&map, k)` against `hbGetSpec` using ProofLib V4 `Shallow`:
- `reaches_materialize_tableBucketsOwn` lifts `TableBucketsOwn` into a contiguous `FlatSlab`.
- `reaches_of_regionLiftTerm_noTpidr_bupd` enters `RegionLiftTerm` over `WorldState SepProp`
  (`mkMem2` with Origin 0 = 32B `RawMapHdr`, Origin 1 = `ctrl`, and `w.user` holding the backing
  `block` + `FlatSlab`), reading header & control words via `wpOps_load_world` and backward-indexed
  bucket keys & values via `wpOps_load_flatSlab` (`flatSlab_readBucket_{key,val}`).
- Both the inner match-mask loop and outer triangular NEON probe loop are lifted via
  `regionLiftTerm_loop` and composed with `regionLiftTerm_seq`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Shallow
open CaseStudies.Hashbrown.Generated.V4.HbGetV4

private abbrev atomIpm : AtomSep.IPM.IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep
private abbrev allFF128 : BitVec 128 := 0xffffffffffffffffffffffffffffffff#128
private abbrev ctrlWord (entries : List BucketEntry) (k pos : Nat) : BitVec 128 :=
  (leWord64 (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) pos).zeroExtend 128
private abbrev h2DupVec (key : BitVec 64) : BitVec 128 :=
  Arm64.mapSimdLanes false 8 0#128 (fun _ => ((fxState key >>> 57).zeroExtend 128) &&& 0xff#128)
private abbrev NoMatchAt (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) (l : Nat) : Prop :=
  groupLaneByte entries pos l = h2Tag key → ∀ val : BitVec 64,
    entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)
private abbrev MapMeta (mapPtr : BitVec 64) (entries : List BucketEntry) (m : CliMap)
    (h : RawMapHdr) : Prop :=
  mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
  SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m
private abbrev AllocProps (h : RawMapHdr) (k : Nat) : Prop :=
  h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
  h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
  h.items = BitVec.ofNat 64 h.items.toNat ∧
  h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
  (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
  h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
  (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
  (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64
private abbrev outerArgs (key ctrl rawPos : BitVec 64) (k step : Nat) : List Val :=
  [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
   .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 rawPos, .v128 (h2DupVec key), .v128 allFF128]
private abbrev blk5Args (entries : List BucketEntry) (key ctrl : BitVec 64) (k step pos : Nat) : List Val :=
  [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
   .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 (BitVec.ofNat 64 pos),
   .v128 (h2DupVec key), .v128 allFF128, .v128 (ctrlWord entries k pos)]
private abbrev innerArgs (entries : List BucketEntry) (key ctrl : BitVec 64) (k step pos : Nat)
    (curMask : BitVec 8) : List Val :=
  blk5Args entries key ctrl k step pos ++ [.int .w64 (expandByteMask curMask &&& BITMASK_MASK)]
private abbrev FoundAt (entries : List BucketEntry) (m : CliMap) (ctrl key : BitVec 64) (k : Nat)
    (exitArgs : List Val) : Prop :=
  ∃ (idx : Nat) (v' : BitVec 64),
    idx < 2 ^ k ∧ entries[idx]? = some (.full key v') ∧ cliMapLookup key m = some v' ∧
    exitArgs = [.int .w64 (ctrl - ((BitVec.ofNat 64 idx) <<< 4))]

/-! ## 1. Pure Refinement & Bitvector Helpers -/

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (_, _) :: rest => by unfold assocLookup cliMapLookup; split; rfl; exact assocLookup_eq_cliMapLookup k rest

private theorem cliMapLookup_none_of_probe_empty
    {entries : List BucketEntry} {k growthLeft items step emptyLane : Nat}
    {m : CliMap} (key : BitVec 64)
    (hlen : entries.length = 2 ^ k) (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m) (hempty_lt : emptyLane < 8)
    (hempty : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) step) emptyLane = TAG_EMPTY)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s l : Nat, s ≤ step → l < 8 →
      NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l) :
    cliMapLookup key m = none := by
  cases hlook : cliMapLookup key m with
  | none => rfl
  | some val =>
    exfalso
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp ((assocLookup_eq_cliMapLookup key m).trans hlook)
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨tStep, tLane, _, htLane_lt, hnot_pad, htIdx, htNoEmpty⟩ := hprobe idx key val hget
      rw [hlen] at hnot_pad htIdx htNoEmpty
      by_cases hle : tStep ≤ step
      · have hgl : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) tStep) tLane =
            h2Tag key := by
          unfold groupLaneByte; simp only [hlen, hnot_pad, ↓reduceIte, htIdx, hget]; rfl
        exact hno_match tStep tLane hle htLane_lt hgl val (by rw [htIdx]; exact hget)
      · exact htNoEmpty step emptyLane (by omega) hempty_lt hempty

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  have _ := hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  have hand : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hlt : i < k <;> simp [hlt, hi]
  rw [hmask, hand]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  unfold bucketSlotAddr
  have hsh : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq; have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [← hsh]; bv_omega

private theorem inner_val_addr_eq (ctrl : BitVec 64) {idx : Nat} :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 = bucketSlotAddr ctrl idx + 8#64 := by
  unfold bucketSlotAddr
  have hsh : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq; have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [← hsh]; bv_omega

private theorem probeGroupPos_step_succ (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    let pos := probeGroupPos hash (2 ^ k) step
    (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  intro pos; rw [and_two_pow_sub_one_eq _ hk]; congr 1
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have htoNat : (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)).toNat =
      pos + 8 * (step + 1) := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [htoNat]; unfold pos probeGroupPos; rw [Nat.mod_add_mod, Nat.add_assoc]; congr 1; congr 1
  have htri : 4 * (step + 1) * (step + 2) = 4 * step * (step + 1) + 8 * (step + 1) := by
    simp only [Nat.left_distrib, Nat.right_distrib]; omega
  exact htri.symm

private theorem fxState_h2Tag_trunc8 (key : BitVec 64) : (fxState key >>> 57).truncate 8 = h2Tag key := by
  rw [← fxHash_ushiftRight_57_eq]; exact fxHash_ushiftRight_57_truncate8 key

private theorem fxSeed_insertBits :
    bvInsertBits 48 16 (bvInsertBits 32 16 (bvInsertBits 16 16 0xa95#64 0x2722#64) 0xc1b7#64) 0x517c#64 =
      FX_SEED := by decide

private theorem packMask8_congr {p q : Nat → Bool} (h : ∀ i < 8, p i = q i) :
    packMask8 p = packMask8 q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [packMask8_getLsbD p hi, packMask8_getLsbD q hi, h i hi]

private theorem clearLowest_bv64_lt {x : BitVec 64} (hne : x ≠ 0#64) :
    ((x - 1#64) &&& x).toNat < x.toNat := by
  have hle : ((x - 1#64) &&& x).toNat ≤ (x - 1#64).toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hx : 0 < x.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hsub : (x - 1#64).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by show 1 ≤ x.toNat; omega)]; rfl
  omega

private theorem val_decodeLE_ctrlWord (ctrlBs : Bytes) (pos : Nat) (hBnd : pos + 8 ≤ ctrlBs.length) :
    Val.decodeLE .w64 ((ctrlBs.drop pos).take 8) = .int .w64 (leWord64 ctrlBs pos) := by
  rw [(AtomSep.Pure.leBytes64_word64OfBytesLE hBnd).symm, val_decodeLE_w64]

/-! ## 2. Local `raiseFn`-Safe Block Entry & Shallow `RegionLiftTerm` Loops -/

open Lean Meta Elab Tactic in
private meta partial def reduceV4Expr (e : Expr) : MetaM Expr := do
  let e' ← withTransparency .default <| whnf e
  let a := e'.getAppArgs
  match e'.getAppFn.constName? with
  | some ``List.cons =>
    if a.size == 3 then pure (mkApp3 e'.getAppFn a[0]! (← reduceV4Expr a[1]!) (← reduceV4Expr a[2]!))
    else pure e'
  | some ``ProofLib.V4.Op.pure =>
    if a.size == 2 then
      let pop ← withTransparency .default <| whnf a[0]!
      let pop' ← if pop.isAppOfArity ``ProofLib.V4.CorePureOp.cmp 2 then
        pure (mkApp2 pop.getAppFn (← withTransparency .default <| whnf pop.getAppArgs[0]!) pop.getAppArgs[1]!)
        else pure pop
      pure (mkApp2 e'.getAppFn pop' (← reduceV4Expr a[1]!))
    else pure e'
  | some ``ProofLib.V4.Op.load | some ``ProofLib.V4.Op.isaRaw | some ``ProofLib.V4.Term.br =>
    if a.size == 2 then pure (mkApp2 e'.getAppFn (← reduceV4Expr a[0]!) (← reduceV4Expr a[1]!)) else pure e'
  | some ``ProofLib.V4.Term.ret =>
    if a.size == 1 then pure (mkApp e'.getAppFn (← reduceV4Expr a[0]!)) else pure e'
  | some ``ProofLib.V4.Term.condBr =>
    if a.size == 5 then
      pure (mkApp5 e'.getAppFn (← reduceV4Expr a[0]!) (← reduceV4Expr a[1]!)
        (← reduceV4Expr a[2]!) (← reduceV4Expr a[3]!) (← reduceV4Expr a[4]!))
    else pure e'
  | _ => pure e'

open Lean Meta Elab Tactic in
local elab "wp_l2_enter" : tactic => do
  let g ← getMainGoal
  let mv ← g.withContext do
    let tgt ← whnfR (← g.getType)
    let (lhs, rhs0) ←
      if tgt.isAppOfArity ``AtomSep.Entails 2 then pure (tgt.getAppArgs[0]!, tgt.getAppArgs[1]!)
      else if tgt.isAppOfArity ``AtomSep.IPM.IpmLogic.Entails 4 then pure (tgt.getAppArgs[2]!, tgt.getAppArgs[3]!)
      else throwError "wp_l2_enter: goal is not an entailment"
    let rhs := (← whnfR rhs0.consumeMData).consumeMData
    if !rhs.isAppOfArity ``ProofLib.V4.wpBlockTerm 12 then throwError "wp_l2_enter: RHS is not `wpBlockTerm`"
    let r := rhs.getAppArgs
    let lk ← withTransparency .default <| whnf (← mkAppM ``GetElem?.getElem?
      #[mkApp (mkConst ``ProofLib.V4.V4Fn.blocks) r[5]!, r[10]!])
    if !lk.isAppOfArity ``Option.some 2 then throwError "wp_l2_enter: block lookup failed"
    let blkRaw ← withTransparency .default <| whnf lk.getAppArgs[1]!
    let blkOps ← reduceV4Expr blkRaw.getAppArgs[1]!
    let blkTerm ← reduceV4Expr blkRaw.getAppArgs[2]!
    let blkRed := mkApp3 (mkConst ``ProofLib.V4.V4Block.mk) blkRaw.getAppArgs[0]! blkOps blkTerm
    let hBlk ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.V4Block) blkRed)
    let valTy := mkConst ``ProofLib.V4.Val
    let revArgs ← withTransparency .default <| whnf (mkApp2 (mkConst ``List.reverse [0]) valTy r[11]!)
    let jumpFn := mkAppN (mkConst ``ProofLib.V4.wpBlockTerm)
      #[r[0]!, r[1]!, mkConst ``ProofLib.V4.LeakModel.erased, r[3]!, r[4]!, r[5]!, r[6]!, r[7]!, r[8]!, r[9]!]
    let kExpr := Expr.lam `env' (mkApp (mkConst ``List [0]) valTy)
      (mkAppN (mkConst ``ProofLib.V4.wpTerm)
        #[r[0]!, r[1]!, mkConst ``ProofLib.V4.LeakModel.erased, r[3]!, r[10]!, jumpFn, r[7]!, r[8]!,
          blkTerm, Expr.bvar 0]) .default
    let bodyWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
      #[r[0]!, r[1]!, mkConst ``ProofLib.V4.LeakModel.erased, r[3]!, r[4]!, r[6]!, r[9]!, blkOps, revArgs, kExpr]
    let mv ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) lhs bodyWp)
    g.assign (mkAppN (mkConst ``ProofLib.V4.Tactics.wpBlockTerm_enter_erased)
      #[r[0]!, r[1]!, r[3]!, r[4]!, r[5]!, r[6]!, r[7]!, r[8]!, r[9]!, r[10]!, blkRed, r[11]!, lhs, hBlk, mv])
    pure mv.mvarId!
  replaceMainGoal [mv]

local macro "wp_l2_steps" : tactic => `(tactic| (wp_l2_enter; wp_erased_steps))

private theorem hb_get_inner_region
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (wAlloc : WorldState SepProp) (s : FlatSlab) (Urest : SepProp)
    (ctrl key : BitVec 64) (k pos step : Nat)
    (entries : List BucketEntry) (m : CliMap)
    (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (hctrl : 16 * entries.length ≤ ctrl.toNat)
    (hM : FlatSlabMatchesEntries ctrl entries s)
    (hUser : wAlloc.user = (Urest ∗ s.interp (L := atomIpm)))
    (href : RefinesAssocMap entries m) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg hbGet_l2 ab post tailPost onExit
      sepPropState { entry := 3, bodyBlocks := [3, 4], exits := [5, 8] }
      (fun args w =>
        w = wAlloc ∧
        ∃ curMask : BitVec 8, curMask ≠ 0#8 ∧
          args = innerArgs entries key ctrl k step pos curMask ∧
          (∀ l < 8, curMask.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) ∧
          (∀ l < 8, curMask.getLsbD l = false → NoMatchAt entries k pos key l))
      (fun exitBlk exitArgs w' =>
        w' = wAlloc ∧
        ((exitBlk = 5 ∧ exitArgs = blk5Args entries key ctrl k step pos ∧
          ∀ l < 8, NoMatchAt entries k pos key l) ∨
         (exitBlk = 8 ∧ FoundAt entries m ctrl key k exitArgs))) := by
  refine regionLiftTerm_loop _ (fun args _ => (args.getD 8 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨hW, curMask, hcur_ne, hArgs, hsub, hdels⟩, hMeas⟩ hExit
  subst w; subst hArgs
  dsimp only [innerArgs, blk5Args, List.append_cons, List.nil_append, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.as64] at hMeas
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  let mask64 := expandByteMask curMask &&& BITMASK_MASK
  let lane := lowestSetBit8 curMask
  let nextMask := (curMask - 1#8) &&& curMask
  obtain ⟨hlane_lt, hlane_bv, hlane_set, _, hclr, _, hnext_bits⟩ :=
    v4_rbit_clz_lsr3_msbMask_spec curMask hcur_ne
  change lane < 8 at hlane_lt
  change (BitVec.ofNat 64 (bvClz (bvRbit mask64))) >>> 3 = BitVec.ofNat 64 lane at hlane_bv
  change curMask.getLsbD lane = true at hlane_set
  change (mask64 - 1#64) &&& mask64 = expandByteMask nextMask &&& BITMASK_MASK at hclr
  have hgl := hsub lane hlane_lt hlane_set
  have hnot_pad : ¬ (entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) :=
    fun ⟨hb4, hlo, hhi⟩ => h2Tag_ne_tagEmpty key (hgl.symm.trans (groupLaneByte_of_four_pad hb4 hlo hhi))
  let idx := (pos + lane) % (2 ^ k)
  have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hctrl_idx : (entries[idx]'(by omega)).ctrlByte = h2Tag key := by
    unfold groupLaneByte at hgl; dsimp only at hgl; simp only [hnot_pad, ↓reduceIte] at hgl
    rwa [show entries[(pos + lane) % entries.length]? = some (entries[idx]'(by omega)) by
      simp only [hlen]; exact List.getElem?_eq_getElem (by omega)] at hgl
  obtain ⟨k', v', hent_eq, _⟩ := isFull_of_ctrlByte_eq_h2Tag hctrl_idx
  have hget_kv : entries[idx]? = some (.full k' v') := by
    rw [List.getElem?_eq_getElem (by omega), hent_eq]
  have hidx_bv :
      (BitVec.ofNat 64 pos + (BitVec.ofNat 64 (bvClz (bvRbit mask64)) >>> 3)) &&&
        BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 idx := by
    rw [hlane_bv, and_two_pow_sub_one_eq _ hk30,
      show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  have haddr_eq :
      (ctrl - (((BitVec.ofNat 64 pos + (BitVec.ofNat 64 (bvClz (bvRbit mask64)) >>> 3)) &&&
        BitVec.ofNat 64 (2 ^ k - 1)) <<< 4)) + 0xfffffffffffffff0#64 =
      s.base + BitVec.ofNat 64 (16 * (entries.length - 1 - idx)) := by
    rw [hidx_bv, inner_slot_addr_eq ctrl, flatSlab_bucketSlot_addr hctrl (by omega) hM.1]
  have hmask64_ne : mask64 ≠ 0#64 := fun hz =>
    hcur_ne ((expandHighBitMask_eq_zero_iff curMask).mp (by
      simpa [mask64, expandByteMask_and_bitmask] using hz))
  -- Step Block 3: compute bucket address, load `k'` from `FlatSlab`, compare `key == k'`
  dsimp only [innerArgs, blk5Args, List.append_cons, List.nil_append]
  wp_l2_steps
  refine Entails.trans
    (Q := s.interp (L := atomIpm) ∗ (interp (L := atomIpm) wAlloc.mem ∗ Urest ∗ F))
    (by change (interp (L := atomIpm) wAlloc.mem ∗ wAlloc.user) ∗ F ⊢ _; rw [hUser]; sep_perm) ?_
  refine wpOps_load_flatSlab (s := s) (off := 16 * (entries.length - 1 - idx))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Val.as64]; exact haddr_eq)
    (by rw [hM.2.1]; change _ + 8 ≤ _; omega) ?_
  rw [flatSlab_bucketSlot_addr hctrl (by omega) hM.1, flatSlab_readBucket_key hM hget_kv]
  refine Entails.trans
    (Q := interpWorld (L := atomIpm) sepPropState wAlloc ∗ F)
    (by change _ ⊢ (interp (L := atomIpm) wAlloc.mem ∗ wAlloc.user) ∗ F; rw [hUser]; sep_perm) ?_
  wp_erased_steps
  wp_erased_split hkeq
  · have hk_eq : key = k' := beq_iff_eq.mp hkeq
    subst hk_eq
    have hlook : cliMapLookup key m = some v' :=
      (assocLookup_eq_cliMapLookup key m).symm.trans ((href.2.2 key v').mpr ⟨idx, hget_kv⟩)
    rw [hidx_bv]
    exact hExit 8 _ wAlloc (by simp) (Or.inr ⟨by simp, rfl, Or.inr ⟨rfl, idx, v', hidx_lt, hget_kv, hlook, rfl⟩⟩)
  · have hk_ne : key ≠ k' := beq_eq_false_iff_ne.mp hkeq
    -- Step Block 4: clear lowest set bit and branch back to Block 3 or exit to Block 5
    wp_l2_steps
    wp_erased_split hnext
    · have hnext_ne : nextMask ≠ 0#8 := fun hz => by
        rw [hclr, expandByteMask_and_bitmask, hz] at hnext
        simp [expandHighBitMask_eq_zero_iff] at hnext
      rw [hclr]
      refine hExit 3 _ wAlloc (by simp) (Or.inl ⟨rfl, ⟨rfl, nextMask, hnext_ne, rfl, ?_, ?_⟩, ?_⟩)
      · intro l hl hnb
        exact hsub l hl (by rw [hnext_bits l hl, Bool.and_eq_true] at hnb; exact hnb.2)
      · intro l hl hnb hgl_l val hbad
        rw [hnext_bits l hl] at hnb
        by_cases hll : l = lane
        · subst hll; change entries[idx]? = some (.full key val) at hbad
          rw [hget_kv] at hbad; injection hbad with hf; injection hf with hke _; exact hk_ne hke.symm
        · rw [decide_eq_true hll, Bool.true_and] at hnb; exact hdels l hl hnb hgl_l val hbad
      · dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          Val.as64]
        rw [← hclr, ← hMeas]; exact clearLowest_bv64_lt hmask64_ne
    · have hnext_zero : nextMask = 0#8 := by
        rw [hclr, expandByteMask_and_bitmask] at hnext
        exact (expandHighBitMask_eq_zero_iff nextMask).mp (bne_eq_false_iff_eq.mp hnext)
      refine hExit 5 _ wAlloc (by simp) (Or.inr ⟨by simp, rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩)
      intro l hl hgl_l val hbad
      by_cases hll : l = lane
      · subst hll; change entries[idx]? = some (.full key val) at hbad
        rw [hget_kv] at hbad; injection hbad with hf; injection hf with hke _; exact hk_ne hke.symm
      · have hnb : curMask.getLsbD l = false := by
          have h0 : nextMask.getLsbD l = (decide (l ≠ lane) && curMask.getLsbD l) := hnext_bits l hl
          rw [hnext_zero, decide_eq_true hll, Bool.true_and] at h0; simpa using h0.symm
        exact hdels l hl hnb hgl_l val hbad

private theorem hb_get_outer_region
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (wAlloc : WorldState SepProp) (oCtrl : Origin) (s : FlatSlab) (Urest : SepProp)
    (ctrl key : BitVec 64) (k growthLeft items : Nat)
    (entries : List BucketEntry) (m : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hctrl : 16 * entries.length ≤ ctrl.toNat)
    (hM : FlatSlabMatchesEntries ctrl entries s)
    (hUser : wAlloc.user = (Urest ∗ s.interp (L := atomIpm)))
    (hCtrlOrig : wAlloc.mem.origins[1]? = some (some oCtrl))
    (hCtrlExt : oCtrl.ext = ⟨ctrl, 2 ^ k + 8⟩)
    (hCtrlNoWrap : oCtrl.ext.NoWrap)
    (hCtrlBytes : wAlloc.mem.bytes 1 = mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte))
    (hWs : wAlloc.mem.WellSized)
    (hinv : SwissTableInv entries growthLeft items) (href : RefinesAssocMap entries m) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg hbGet_l2 ab post tailPost onExit
      sepPropState { entry := 2, bodyBlocks := [2, 3, 4, 5, 6], exits := [7, 8] }
      (fun args w =>
        w = wAlloc ∧
        ∃ (step : Nat) (rawPos : BitVec 64), step ≤ 2 ^ k ∧
          args = outerArgs key ctrl rawPos k step ∧
          rawPos &&& BitVec.ofNat 64 (2 ^ k - 1) =
            BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) ∧
          (∀ s l : Nat, s < step → l < 8 →
            groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) ∧
          (∀ s l : Nat, s < step → l < 8 →
            NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l))
      (fun exitBlk exitArgs w' =>
        w' = wAlloc ∧
        ((exitBlk = 7 ∧ exitArgs = [.int .w64 key] ∧ cliMapLookup key m = none) ∨
         (exitBlk = 8 ∧ FoundAt entries m ctrl key k exitArgs))) := by
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hb_shape : entries.length = 4 ∨ 8 ≤ entries.length :=
    if hk2' : k = 2 then Or.inl (by subst hk2'; exact hlen)
    else Or.inr (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ k by omega); omega)
  let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
  have hctrlBs_len : ctrlBs.length = 2 ^ k + 8 := by
    dsimp only [ctrlBs]; rw [← hlen]; exact mirrorCtrlBytes_length (List.length_map _) hb_shape
  refine regionLiftTerm_loop _
    (fun args _ => 2 ^ k - (args.getD 3 (.int .w64 0#64)).as64.toNat / 8) _ fun meas => ?_
  intro args w F ⟨⟨hW, step, rawPos, hstep_le, hArgs, hraw, hno_empty, hno_match_prev⟩, hMeas⟩ hExit
  subst w; subst hArgs
  dsimp only [outerArgs, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Val.as64] at hMeas
  rw [show (BitVec.ofNat 64 (step * 8)).toNat / 8 = step by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega] at hMeas
  by_cases hstep_eq : step = 2 ^ k
  · exfalso
    have hne : entries ≠ [] := fun hnil => by
      rw [hnil] at hlen; have := Nat.two_pow_pos k; simp at hlen; omega
    obtain ⟨s0, _, hs0_lt, ⟨l0, hl0_lt, hem⟩, _⟩ := SwissTableInv_first_empty_group hinv hne (fxHash key)
    rw [hlen] at hs0_lt hem; exact hno_empty s0 l0 (by omega) hl0_lt hem
  have hstep_lt : step < 2 ^ k := by omega
  let pos := probeGroupPos (fxHash key) (2 ^ k) step
  let cw := leWord64 ctrlBs pos
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlane_ctrl : ∀ i < 8, byteLane64 cw i = groupLaneByte entries pos i := fun i hi => by
    dsimp only [cw, ctrlBs]; rw [← hlen]; exact byteLane64_leWord64_mirrorCtrlBytes hb_shape (by omega) hi
  let matchMask := packMask8 (fun i => groupLaneByte entries pos i == h2Tag key)
  let emptyMask := packMask8 (fun i => groupLaneByte entries pos i == TAG_EMPTY)
  have hmatch_eq :
      (Arm64.zipSimdLanes false 8 (cw.zeroExtend 128) (h2DupVec key)
        (fun x y => if x == y then 0xff#128 else 0#128)).truncate 64 &&& 0x8080808080808080#64 =
      expandByteMask matchMask &&& BITMASK_MASK := by
    rw [v4_cmeq8B_dup8BGpr_eq cw (fxState key >>> 57), Pure.truncate64_zeroExtend128, fxState_h2Tag_trunc8]
    exact congrArg (fun x => expandByteMask x &&& BITMASK_MASK)
      (packMask8_congr fun i hi => by rw [hlane_ctrl i hi])
  have hempty_eq :
      Arm64.zipSimdLanes false 8 (cw.zeroExtend 128) allFF128
        (fun x y => if x == y then 0xff#128 else 0#128) = (expandByteMask emptyMask).zeroExtend 128 := by
    rw [v4_cmeq8B_allFF_eq cw allFF128 rfl]
    exact congrArg (fun x => (expandByteMask x).zeroExtend 128)
      (packMask8_congr fun i hi => by rw [hlane_ctrl i hi])
  -- Shared Block 5 continuation (no matching key in current group)
  have hBlock5 : (∀ l < 8, NoMatchAt entries k pos key l) →
      (interpWorld (L := atomIpm) sepPropState wAlloc ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg hbGet_l2 ab post tailPost onExit 5
          (blk5Args entries key ctrl k step pos) := fun hgroup => by
    have hno_match_le : ∀ s l : Nat, s ≤ step → l < 8 →
        NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l := fun s l hs hl =>
      if hlt : s < step then hno_match_prev s l hlt hl else (show s = step by omega) ▸ hgroup l hl
    dsimp only [blk5Args]
    wp_l2_enter
    apply wpOps_isaRaw_cmeq8B rfl rfl
    apply wpOps_isaRaw_umaxv8B rfl
    wp_arm64_isaRaw
    wp_erased_steps
    wp_erased_split hem
    · rw [hempty_eq, v4_umaxv8B_eq_pure, v4_umaxv8B_expandByteMask_fmovW_and1] at hem
      have hem_ne : emptyMask ≠ 0#8 := fun hz => by simp [hz] at hem
      obtain ⟨eLane, heLane_lt, heLane_eq⟩ := (packMask8_ne_zero_iff _).mp hem_ne
      have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href
        heLane_lt (eq_of_beq heLane_eq) hno_empty hno_match_le
      exact hExit 7 _ wAlloc (by simp) (Or.inr ⟨by simp, rfl, Or.inl ⟨rfl, rfl, hnone⟩⟩)
    · rw [hempty_eq, v4_umaxv8B_eq_pure, v4_umaxv8B_expandByteMask_fmovW_and1] at hem
      have hem_zero : emptyMask = 0#8 := Classical.byContradiction fun hne => by simp [hne] at hem
      wp_l2_steps
      have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
        BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      rw [hstep8]
      refine hExit 2 _ wAlloc (by simp)
        (Or.inl ⟨rfl, ⟨rfl, step + 1, BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8),
          by omega, rfl, probeGroupPos_step_succ (fxHash key) hk30 hstep_lt, ?_, ?_⟩, ?_⟩)
      · intro s l hs hl
        by_cases hlt : s < step
        · exact hno_empty s l hlt hl
        · have hs_eq : s = step := by omega
          subst hs_eq; intro hbad
          have h0 := (packMask8_eq_zero_iff _).mp hem_zero l hl
          rw [hbad, beq_self_eq_true] at h0; cases h0
      · exact fun s l hs => hno_match_le s l (by omega)
      · dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          Val.as64]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- Step Block 2: load 8-byte control group via `wpOps_load_world`, run SIMD match, branch
  dsimp only [outerArgs]
  wp_l2_steps
  have hResCtrl : Resolves wAlloc.mem.origins (ctrl + BitVec.ofNat 64 pos) 8 ⟨1, pos, 8⟩ :=
    ⟨rfl, oCtrl, hCtrlOrig, hCtrlNoWrap, by rw [hCtrlExt]; dsimp; omega, by rw [hCtrlExt]⟩
  refine wpOps_load_world (w := wAlloc) (s := ⟨1, pos, 8⟩) (o := oCtrl)
    (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Val.as64]; rw [hraw])
    hCtrlOrig hResCtrl hWs ?_
  have hReadCtrl : Val.decodeLE .w64 (wAlloc.mem.readSlice ⟨1, pos, 8⟩) = .int .w64 cw := by
    unfold MemState.readSlice; dsimp only; rw [hCtrlBytes]
    exact val_decodeLE_ctrlWord ctrlBs pos (by omega)
  rw [hReadCtrl]
  wp_arm64_isaRaw
  apply wpOps_isaRaw_cmeq8B rfl rfl
  wp_arm64_isaRaw
  wp_erased_steps
  wp_erased_split hm
  · rw [hmatch_eq, expandByteMask_and_bitmask] at hm
    have hm_zero : matchMask = 0#8 := (expandHighBitMask_eq_zero_iff matchMask).mp (beq_iff_eq.mp hm)
    rw [hraw]
    exact hBlock5 fun l hl hgl => by
      exfalso; have h0 := (packMask8_eq_zero_iff _).mp hm_zero l hl
      rw [hgl, beq_self_eq_true] at h0; cases h0
  · rw [hmatch_eq, expandByteMask_and_bitmask] at hm
    have hm_ne : matchMask ≠ 0#8 := fun hz => by
      rw [(expandHighBitMask_eq_zero_iff matchMask).mpr hz] at hm; simp at hm
    rw [hraw, hmatch_eq]
    refine hb_get_inner_region wAlloc s Urest ctrl key k pos step entries m
      hk30 hlen hpos_lt hctrl hM hUser href _ wAlloc F
      ⟨rfl, matchMask, hm_ne, rfl,
        fun l hl hbit => eq_of_beq (by rwa [packMask8_getLsbD _ hl] at hbit),
        fun l hl hbit hgl => by
          exfalso; rw [packMask8_getLsbD _ hl, hgl, beq_self_eq_true] at hbit; cases hbit⟩ ?_
    intro exitBlk exitArgs w' _ ⟨hW', hCase⟩
    subst w'
    rcases hCase with ⟨rfl, rfl, hgroup⟩ | ⟨rfl, hfound⟩
    · exact hBlock5 hgroup
    · exact hExit 8 exitArgs wAlloc (by simp) (Or.inr ⟨by simp, rfl, Or.inr ⟨rfl, hfound⟩⟩)

/-! ## 3. Machine-Level Contracts (`hb_get_atom_ok` & `hb_get_ok`) -/

public section

/-- Atom-level contract for `hbGetAtom` (`hashbrown_get`). -/
theorem hb_get_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbGetAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbGetAtom.id) ctx
      (hbGetSpec block mapPtr key entries m) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False, callConvs := hbGet_ccTable }
  have hVen : ctx ⊢ AtomVeneersLoaded hbGetAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := hbGet_lowerSound onExit pl ctx envCtx hcode hVen
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [hbGetSpec] at hcap ⊢
  unfold U64MapOwn
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗
      ∃ₛ h : RawMapHdr, ⌜MapMeta mapPtr entries m h⌝ ∗
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn block h entries)
    (by
      refine Entails.trans (Q := ⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗
        ((∃ₛ h : RawMapHdr, ⌜MapMeta mapPtr entries m h⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn block h entries) ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))) (by sep_perm) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]; exact sepExists_mono fun h => by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1⟩ => Reaches.exists_left fun h =>
    Reaches.pure_left fun hmeta => ?_
  have ⟨hmapNe, hmapAlign, hmapNoWrap, hinv, href⟩ := hmeta
  let oHdr : Origin := { kind := .mut, ext := ⟨mapPtr, 32⟩ }
  cases hEmp : entries.isEmpty
  · -- Allocated table: materialize `TableBucketsOwn` into `s : FlatSlab`
    have hne : entries ≠ [] := fun hnil => by rw [hnil] at hEmp; simp at hEmp
    obtain ⟨k, hk2, hk30, hlen⟩ : ∃ k, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k := by
      rcases hinv with ⟨hnil, _, _⟩ | ⟨k, hk2, hk30, hlen, _⟩
      · exact absurd hnil hne
      · exact ⟨k, hk2, hk30, hlen⟩
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
    let blkRes : SepProp := block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k))
    have hBackEq : TableBackingOwn block h entries =
        (⌜AllocProps h k⌝ ∗ blkRes ∗ TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full ctrlBs) := by
      unfold TableBackingOwn; simp only [hEmp, Bool.false_eq_true, ↓reduceIte, hlen]; rfl
    rw [hBackEq]
    refine Reaches.mono_pre
      (P' := ⌜AllocProps h k⌝ ∗ (TableBucketsOwn h.ctrl entries ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rawMapHdrOwn mapPtr .full h ∗ blkRes ∗
          ptsTo h.ctrl .full ctrlBs))) (by sep_perm) ?_
    refine Reaches.pure_left fun hbp => ?_
    have hctrlLe : 16 * entries.length ≤ h.ctrl.toNat := by rw [hlen]; omega
    refine reaches_materialize_tableBucketsOwn h.ctrl entries hctrlLe fun s hM => ?_
    let oCtrl : Origin := { kind := .mut, ext := ⟨h.ctrl, 2 ^ k + 8⟩ }
    let wAlloc : WorldState SepProp :=
      { mem := mkMem2 oHdr (rawMapHdrBytes h) oCtrl ctrlBs, user := blkRes ∗ s.interp (L := atomIpm) }
    have hb_shape : entries.length = 4 ∨ 8 ≤ entries.length :=
      if hk2' : k = 2 then Or.inl (by subst hk2'; exact hlen)
      else Or.inr (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ k by omega); omega)
    have hctrlBs_len : ctrlBs.length = 2 ^ k + 8 := by
      dsimp only [ctrlBs]; rw [← hlen]; exact mirrorCtrlBytes_length (List.length_map _) hb_shape
    have hCtrlNoWrap : oCtrl.ext.NoWrap := by
      dsimp only [oCtrl, Extent.NoWrap]; have : tableAllocBytes (2 ^ k) = 17 * 2 ^ k + 8 := rfl; omega
    have hWs : wAlloc.mem.WellSized := wellSized_mkMem2 (rawMapHdrBytes_length h) hctrlBs_len
    let Post : List Val → SepProp := fun rets =>
      |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets hbGet_cc rb' = rets⌝ -∗
        ⌜match cliMapLookup key m with
         | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v
         | none => rb'.x0 = 0#64⌝ ∗
          ∃ₛ h' : RawMapHdr, ⌜MapMeta mapPtr entries m h'⌝ ∗
            rawMapHdrOwn mapPtr .full h' ∗ TableBackingOwn block h' entries)
    have hPackRet : ∀ (r0 r1 : BitVec 64) (F : SepProp),
        (match cliMapLookup key m with
         | some v => r0 = 1#64 ∧ r1 = v
         | none => r0 = 0#64) →
        (interpWorld (L := atomIpm) sepPropState wAlloc ∗ F) ⊢ Post [.int .w64 r0, .int .w64 r1] := by
      intro r0 r1 F hPost
      refine Entails.trans (sepConj_elim_left _ _) ?_
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq]
      dsimp only [wAlloc, oHdr, oCtrl, Kind.dq]; rw [← rawMapHdrOwn_eq_ptsTo]
      refine Entails.trans
        (Q := s.interp (L := atomIpm) ∗ (rawMapHdrOwn mapPtr .full h ∗ blkRes ∗ ptsTo h.ctrl .full ctrlBs))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (flatSlab_to_tableBucketsOwn h.ctrl entries s hctrlLe hM)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine retPost_intro fun rb' hrb' => ?_
      have ⟨hr0, hr1⟩ : rb'.x0 = r0 ∧ rb'.x1 = r1 := by
        injection hrb' with h0 htl; injection h0 with _ h0'; injection htl with h1 _; injection h1 with _ h1'
        exact ⟨h0', h1'⟩
      refine pure_sepConj_intro_left (by rw [hr0, hr1]; exact hPost) (Entails.trans ?_ (sepExists_intro _ h))
      refine pure_sepConj_intro_left hmeta ?_
      rw [hBackEq]
      refine Entails.trans
        (Q := rawMapHdrOwn mapPtr .full h ∗ (blkRes ∗ TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full ctrlBs))
        (by sep_perm) ?_
      exact sepConj_mono_right _ (pure_sepConj_intro_left hbp (Entails.refl _))
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .full ctrlBs ∗ blkRes ∗ s.interp (L := atomIpm)))
      (by sep_perm) ?_
    refine reaches_of_regionLiftTerm_noTpidr_bupd (stSpec := sepPropState)
      (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8], exits := [] })
      (pre := fun args w => args = [.int .w64 mapPtr, .int .w64 key] ∧ w = wAlloc)
      (exitPost := fun _ _ _ => False) rfl rfl rfl hsp hcap hLower ?_ ?_
    · refine Entails.trans ?_ (sepExists_intro _ wAlloc)
      refine pure_sepConj_intro_left ⟨by change [Val.int W.w64 rb.x0, Val.int W.w64 rb.x1] = _; rw [hx0, hx1], rfl⟩ ?_
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq]
      dsimp only [wAlloc, oHdr, oCtrl, Kind.dq]; rw [← rawMapHdrOwn_eq_ptsTo]; sep_perm
    · intro ab
      let Lift := RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        hbGet_l2 ab Post Post (fun out _ => onExit out) sepPropState
      -- Exit sink 7: return `(0, key)`
      have hExit7 : Lift { entry := 7, bodyBlocks := [7], exits := [] }
          (fun args w => w = wAlloc ∧ args = [.int .w64 key] ∧ cliMapLookup key m = none)
          (fun _ _ _ => False) := by
        intro args w F ⟨hW, hArgs, hnone⟩ _; subst w; subst hArgs
        wp_l2_steps
        exact hPackRet 0#64 key F (by rw [hnone])
      -- Exit sink 8: load `v'` from `FlatSlab` at `bucketSlotAddr h.ctrl idx + 8` and return `(1, v')`
      have hExit8 : Lift { entry := 8, bodyBlocks := [8], exits := [] }
          (fun args w => w = wAlloc ∧ FoundAt entries m h.ctrl key k args)
          (fun _ _ _ => False) := by
        intro args w F ⟨hW, idx, v', hidx_lt, hget_kv, hlook, hArgs⟩ _; subst w; subst hArgs
        wp_l2_steps
        refine Entails.trans
          (Q := s.interp (L := atomIpm) ∗ (interp (L := atomIpm) wAlloc.mem ∗ blkRes ∗ F))
          (by change (interp (L := atomIpm) wAlloc.mem ∗ (blkRes ∗ s.interp (L := atomIpm))) ∗ F ⊢ _; sep_perm) ?_
        have hval_addr :
            (h.ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 =
            s.base + BitVec.ofNat 64 (16 * (entries.length - 1 - idx) + 8) := by
          rw [inner_val_addr_eq h.ctrl, flatSlab_bucketVal_addr hctrlLe (by omega) hM.1]
        refine wpOps_load_flatSlab (s := s) (off := 16 * (entries.length - 1 - idx) + 8)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Val.as64]; exact hval_addr)
          (by rw [hM.2.1]; change _ + 8 ≤ _; omega) ?_
        rw [flatSlab_bucketVal_addr hctrlLe (by omega) hM.1, flatSlab_readBucket_val hM hget_kv]
        refine Entails.trans
          (Q := interpWorld (L := atomIpm) sepPropState wAlloc ∗ F)
          (by change _ ⊢ (interp (L := atomIpm) wAlloc.mem ∗ (blkRes ∗ s.interp (L := atomIpm))) ∗ F; sep_perm) ?_
        wp_erased_steps
        exact hPackRet 1#64 v' F (by rw [hlook]; exact ⟨rfl, rfl⟩)
      -- Outer probe loop composed with exit sinks 7 & 8 via `regionLiftTerm_seq`
      have hFrom2 : Lift { entry := 2, bodyBlocks := [2, 3, 4, 5, 6, 7, 8], exits := [] }
          (fun args w => w = wAlloc ∧ ∃ (step : Nat) (rawPos : BitVec 64), step ≤ 2 ^ k ∧
            args = outerArgs key h.ctrl rawPos k step ∧
            rawPos &&& BitVec.ofNat 64 (2 ^ k - 1) =
              BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) ∧
            (∀ s l : Nat, s < step → l < 8 →
              groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) ∧
            (∀ s l : Nat, s < step → l < 8 →
              NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l))
          (fun _ _ _ => False) := by
        refine regionLiftTerm_seq (rv₁ := { entry := 2, bodyBlocks := [2, 3, 4, 5, 6], exits := [7, 8] }) rfl
          (hb_get_outer_region (envCtx := envCtx) (cfg := { tlsBase := 0#64 })
            (ab := ab) (post := Post) (tailPost := Post) (onExit := fun out _ => onExit out)
            wAlloc oCtrl s blkRes h.ctrl key k h.growthLeft.toNat h.items.toNat entries m
            hk2 hk30 hlen hctrlLe hM rfl rfl rfl hCtrlNoWrap rfl hWs hinv href) ?_
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact regionLiftTerm_weaken hExit7
            (fun _ _ ⟨hw, hc⟩ => ⟨hw, by rcases hc with ⟨_, ha, h0⟩ | ⟨h8, _⟩; exact ⟨ha, h0⟩; cases h8⟩)
            (fun _ _ _ h => by cases h)
        · exact regionLiftTerm_weaken hExit8
            (fun _ _ ⟨hw, hc⟩ => ⟨hw, by rcases hc with ⟨h7, _⟩ | ⟨_, hf⟩; cases h7; exact hf⟩)
            (fun _ _ _ h => by cases h)
      refine regionLiftTerm_seq (rv₁ := { entry := 0, bodyBlocks := [0, 1], exits := [7, 2] })
        (midPost := fun b a w =>
          (b = 7 ∧ w = wAlloc ∧ a = [.int .w64 key] ∧ cliMapLookup key m = none) ∨
          (b = 2 ∧ w = wAlloc ∧ a = outerArgs key h.ctrl (fxHash key) k 0)) rfl ?_ ?_
      · intro args w F ⟨hArgs, hW⟩ hExit; subst w; subst hArgs
        wp_l2_steps
        have hRes24 : Resolves wAlloc.mem.origins (mapPtr + 24#64) 8 ⟨0, 24, 8⟩ :=
          ⟨rfl, oHdr, rfl, hmapNoWrap, by dsimp only [oHdr]; omega, rfl⟩
        refine wpOps_load_world (w := wAlloc) (s := ⟨0, 24, 8⟩) (o := oHdr) rfl rfl hRes24 hWs ?_
        have hRead24 : Val.decodeLE .w64 (wAlloc.mem.readSlice ⟨0, 24, 8⟩) = .int .w64 h.items := by
          change Val.decodeLE .w64 (((rawMapHdrBytes h).drop 24).take 8) = .int .w64 h.items
          rw [rawMapHdrBytes_take_24, val_decodeLE_w64]
        rw [hRead24]; wp_erased_steps; wp_erased_split hz
        · have hitems0 : h.items = 0#64 := beq_iff_eq.mp hz
          have hnone : cliMapLookup key m = none := by
            rw [← assocLookup_eq_cliMapLookup]
            exact assocLookup_eq_none_of_items_zero
              ((show h.items.toNat = 0 by rw [hitems0]; rfl) ▸ hinv) href key
          exact hExit 7 _ wAlloc (by simp) (Or.inl ⟨rfl, rfl, rfl, hnone⟩)
        · wp_l2_steps
          apply wpOps_isaRaw_dup8BGpr rfl
          have hRes0 : Resolves wAlloc.mem.origins mapPtr 8 ⟨0, 0, 8⟩ :=
            ⟨rfl, oHdr, rfl, hmapNoWrap, by dsimp only [oHdr]; omega, by simp [oHdr]⟩
          refine wpOps_load_world (w := wAlloc) (s := ⟨0, 0, 8⟩) (o := oHdr) rfl rfl hRes0 hWs ?_
          have hRead0 : Val.decodeLE .w64 (wAlloc.mem.readSlice ⟨0, 0, 8⟩) = .int .w64 h.ctrl := by
            change Val.decodeLE .w64 (((rawMapHdrBytes h).drop 0).take 8) = .int .w64 h.ctrl
            rw [rawMapHdrBytes_take_0, val_decodeLE_w64]
          rw [hRead0]; wp_erased_steps
          have hRes8 : Resolves wAlloc.mem.origins (mapPtr + 8#64) 8 ⟨0, 8, 8⟩ :=
            ⟨rfl, oHdr, rfl, hmapNoWrap, by dsimp only [oHdr]; omega, rfl⟩
          refine wpOps_load_world (w := wAlloc) (s := ⟨0, 8, 8⟩) (o := oHdr) rfl rfl hRes8 hWs ?_
          have hRead8 : Val.decodeLE .w64 (wAlloc.mem.readSlice ⟨0, 8, 8⟩) = .int .w64 h.bucketMask := by
            change Val.decodeLE .w64 (((rawMapHdrBytes h).drop 8).take 8) = .int .w64 h.bucketMask
            rw [rawMapHdrBytes_take_8, val_decodeLE_w64]
          rw [hRead8]; wp_erased_steps
          rw [fxSeed_insertBits, hbp.1, show (0#64 : BitVec 64) ||| 0#64 = 0#64 from rfl]
          have hstate : key * FX_SEED = fxState key := rfl
          have hhash : fxState key ^^^ (fxState key >>> 32) = fxHash key := rfl
          rw [hstate, hhash]
          exact hExit 2 _ wAlloc (by simp) (Or.inr ⟨rfl, rfl, rfl⟩)
      · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact regionLiftTerm_weaken hExit7
            (fun _ _ hc => by rcases hc with ⟨_, hw, ha, h0⟩ | ⟨h2, _⟩; exact ⟨hw, ha, h0⟩; cases h2)
            (fun _ _ _ h => by cases h)
        · refine regionLiftTerm_weaken hFrom2 ?_ (fun _ _ _ h => by cases h)
          intro a w hc; rcases hc with ⟨h7, _⟩ | ⟨_, rfl, rfl⟩
          · cases h7
          · exact ⟨rfl, 0, fxHash key, by omega, rfl,
              by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; simp,
              fun _ _ hs => by omega, fun _ _ hs => by omega⟩
  · -- Empty table (`entries = []`): `items = 0`, fast exit Block 0 → Block 7
    have hBackEq : TableBackingOwn block h entries =
        (⌜entries = [] ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
          h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
         ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY)) := by
      unfold TableBackingOwn; simp only [hEmp, ↓reduceIte]
    rw [hBackEq]
    refine Reaches.mono_pre
      (P' := ⌜entries = [] ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
          h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (rawMapHdrOwn mapPtr .full h ∗ ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY))))
      (by sep_perm) ?_
    refine Reaches.pure_left fun hbp => ?_
    let oCtrlEmpty : Origin := { kind := .immut .discarded, ext := ⟨h.ctrl, 8⟩ }
    let wEmpty : WorldState SepProp :=
      { mem := mkMem2 oHdr (rawMapHdrBytes h) oCtrlEmpty (List.replicate 8 TAG_EMPTY), user := emp }
    have hWs : wEmpty.mem.WellSized := wellSized_mkMem2 (rawMapHdrBytes_length h) rfl
    have hnone : cliMapLookup key m = none := by
      rw [← assocLookup_eq_cliMapLookup]
      exact assocLookup_eq_none_of_items_zero
        ((show h.items.toNat = 0 by rw [hbp.2.2.2.1]; rfl) ▸ hinv) href key
    refine reaches_of_regionLiftTerm_noTpidr_bupd (stSpec := sepPropState)
      (rv := { entry := 0, bodyBlocks := [0, 7], exits := [] })
      (pre := fun args w => args = [.int .w64 mapPtr, .int .w64 key] ∧ w = wEmpty)
      (exitPost := fun _ _ _ => False) rfl rfl rfl hsp hcap hLower ?_ ?_
    · refine Entails.trans ?_ (sepExists_intro _ wEmpty)
      refine pure_sepConj_intro_left ⟨by change [Val.int W.w64 rb.x0, Val.int W.w64 rb.x1] = _; rw [hx0, hx1], rfl⟩ ?_
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
      dsimp only [wEmpty, oHdr, oCtrlEmpty, Kind.dq]; rw [← rawMapHdrOwn_eq_ptsTo]; exact Entails.refl _
    · intro ab args w F ⟨hArgs, hW⟩ _; subst w; subst hArgs
      wp_l2_steps
      have hRes24 : Resolves wEmpty.mem.origins (mapPtr + 24#64) 8 ⟨0, 24, 8⟩ :=
        ⟨rfl, oHdr, rfl, hmapNoWrap, by dsimp only [oHdr]; omega, rfl⟩
      refine wpOps_load_world (w := wEmpty) (s := ⟨0, 24, 8⟩) (o := oHdr) rfl rfl hRes24 hWs ?_
      have hRead24 : Val.decodeLE .w64 (wEmpty.mem.readSlice ⟨0, 24, 8⟩) = .int .w64 0#64 := by
        change Val.decodeLE .w64 (((rawMapHdrBytes h).drop 24).take 8) = .int .w64 0#64
        rw [rawMapHdrBytes_take_24, hbp.2.2.2.1, val_decodeLE_w64]
      rw [hRead24]; wp_erased_steps; simp only [beq_self_eq_true, ↓reduceIte]
      wp_l2_steps
      refine Entails.trans (sepConj_elim_left _ _) (Entails.trans ?_ (bupd_intro _))
      refine retPost_intro fun rb' hrb' => ?_
      have hrx0 : rb'.x0 = 0#64 := by injection hrb' with hhd _; injection hhd
      rw [interpWorld_atom_eq, sepPropState_interp, interp_mkMem2_eq, sepConj_emp]
      dsimp only [wEmpty, oHdr, oCtrlEmpty, Kind.dq]; rw [← rawMapHdrOwn_eq_ptsTo]
      refine pure_sepConj_intro_left (by rw [hnone]; exact hrx0) (Entails.trans ?_ (sepExists_intro _ h))
      refine pure_sepConj_intro_left hmeta ?_
      rw [hBackEq]; exact sepConj_mono_right _ (pure_sepConj_intro_left hbp (Entails.refl _))

/-- Symbol-level contract for `hashbrown_get` matching `HashbrownMapOps.get_ok`. -/
@[fn_spec "hashbrown_get"]
theorem hb_get_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbGetAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_get") ctx
      (hbGetSpec block mapPtr k entries m) := by
  rw [hpl.sym_hb_get]
  exact hb_get_atom_ok block mapPtr k entries m hcode

end

end CaseStudies.Hashbrown.Proofs.V4
