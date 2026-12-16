/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotFast
public import VerifiedLibraries.Mallocng.Proofs.V4.AllocSlotV4
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Fast Pop, Epilogue, & `bounces` Decrement in `alloc_slot` (`AllocSlotDequeue`)

Exports `groupSepRestAt` / `mallocCtx*Sep_congr` / `group_sc_of_mem_activeRing`, plus the
ProofLib V4 WP proofs for `allocSlotFn` return cut-points:
1. `blk 31` (`0x240`): common epilogue (`allocSlot_epilogue_v4`),
2. `blk 29 -> 30 -> 31` (`0x208 .. 0x250`): fast `avail_mask` pop + `debruijn32` ctz (`allocSlot_fast_pop_v4`),
3. `blk 28` (`0x200`): callee-saved restore bridge (`allocSlot_restore_pop_v4`),
4. `blk 32 -> 28 | 33 -> 29` (`0x254 .. 0x274`): `bounces[bIdx]` saturating decrement (`allocSlot_bounces_dec_v4`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-! ## 1. `groupSep` Decomposition & Pure/Context Helpers -/

/-- Non-`availMask` portion of `groupSepAt vg g`, invariant under modifying `g.availMask`. -/
def groupSepRestAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.metaAddr .full g.prevMeta ∗
  ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (g.metaAddr + 32#64) .full
    (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (slotSep g) g.slots.zipIdx ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗
     vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

abbrev groupSepRest (g : Pure.GroupDesc) : SepProp := groupSepRestAt .gib64 g

theorem groupSepAt_eq_avail {vg : VaGranularity} (g : Pure.GroupDesc) :
    groupSepAt vg g = (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ groupSepRestAt vg g) := by
  unfold groupSepAt groupSepRestAt
  dsimp only
  sep_perm

theorem groupSep_eq_avail (g : Pure.GroupDesc) :
    groupSep g = (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ groupSepRest g) := by
  simpa [groupSepAt_gib64] using groupSepAt_eq_avail (vg := .gib64) g

theorem groupSepRestAt_with_availMask {vg : VaGranularity} (g : Pure.GroupDesc) (m : BitVec 32) :
    groupSepRestAt vg { g with availMask := m } = groupSepRestAt vg g := by
  unfold groupSepRestAt
  have hstr : ({ g with availMask := m } : Pure.GroupDesc).stride = g.stride := rfl
  dsimp only
  rw [hstr, slotSep_with_availMask g m]

theorem groupSepRest_with_availMask (g : Pure.GroupDesc) (m : BitVec 32) :
    groupSepRest { g with availMask := m } = groupSepRest g :=
  groupSepRestAt_with_availMask (vg := .gib64) g m

attribute [irreducible] groupSepRestAt

theorem inv_aux_lengths {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    st.mmapCounter < 2 ^ 32 ∧ st.usageByClass.length = 48 ∧
    st.unmapSeq.length = 32 ∧ st.bounces.length = 32 := by
  unfold Pure.MallocngStateInv at hinv
  rcases hinv with ⟨_, hmc, _, _, husg, hunm, hbnc, _⟩
  exact ⟨hmc, husg, hunm, hbnc⟩

theorem mallocCtxActiveSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (hrings : st'.activeRings = st.activeRings) (hgrps : st'.groups = st.groups) :
    mallocCtxActiveSep ctxAddr st' = mallocCtxActiveSep ctxAddr st := by
  unfold mallocCtxActiveSep activeHeadMetaAddr
  rw [hrings, hgrps]

theorem mallocCtxUsageSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (h : st'.usageByClass = st.usageByClass) :
    mallocCtxUsageSep ctxAddr st' = mallocCtxUsageSep ctxAddr st := by
  unfold mallocCtxUsageSep; rw [h]

theorem mallocCtxUnmapSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (h : st'.unmapSeq = st.unmapSeq) :
    mallocCtxUnmapSep ctxAddr st' = mallocCtxUnmapSep ctxAddr st := by
  unfold mallocCtxUnmapSep; rw [h]

theorem mallocCtxBouncesSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (h : st'.bounces = st.bounces) :
    mallocCtxBouncesSep ctxAddr st' = mallocCtxBouncesSep ctxAddr st := by
  unfold mallocCtxBouncesSep; rw [h]

/-- Any group whose `groupId` is in `st.activeRings[sc]` under `MallocngStateInv` has `g.sc = sc`. -/
theorem group_sc_of_mem_activeRing {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {sc gPos : Nat} {ring : List Nat}
    (hgPos : gPos < st.groups.length)
    (hring : st.activeRings[sc]? = some ring)
    (hmem_ring : (st.groups[gPos]'hgPos).groupId ∈ ring) :
    (st.groups[gPos]'hgPos).sc = sc := by
  obtain ⟨hlen, hrings⟩ := inv_activeRings_wf hinv
  obtain ⟨hgid_nd, _⟩ := inv_groups_nodup hinv
  have hsc_lt : sc < st.activeRings.length :=
    Classical.byContradiction fun hge => by
      rw [List.getElem?_eq_none (by omega)] at hring
      cases hring
  have hring_eq : st.activeRings[sc]'hsc_lt = ring := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hsc_lt, hring]
  obtain ⟨_, hmem, _, _⟩ := hrings sc hsc_lt
  rw [hring_eq] at hmem
  obtain ⟨gx, hgx, hx_id, hx_sc⟩ := hmem _ hmem_ring
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx
  have hkg : k = gPos := Pure.nodup_map_getElem_eq hgid_nd hk hgPos hx_id
  subst hkg
  exact hx_sc

/-! ## 2. V4 Postcondition & Common Epilogue (`blk 31`, `0x240`) -/

/-- V4 return postcondition matching `(allocSlotSpecAt vg ...).post _ rb'`. -/
@[expose] def allocSlotV4PostAt (vg : VaGranularity) (pl : LinkPlacement) (sc req : Nat)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastSmall : Bool)
    (rets : List Val) : SepProp :=
  ∃ₛ (rv : BitVec 64), ⌜rets = [.int .w64 rv]⌝ ∗
    (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall).post
      {} { ({} : MachineRegs) with x0 := rv }

/-- Full V4 WP postcondition with `|==>` and `allocaRes allocSlotFn.allocas ab` (`= emp`). -/
@[expose] def allocSlotWpPostAt (vg : VaGranularity) (pl : LinkPlacement) (sc req : Nat)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastSmall : Bool)
    (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (allocaRes allocSlotFn.allocas ab ∗
    allocSlotV4PostAt vg pl sc req st physBudget slotsBudget fastSmall rets)

/-- Steps `blk 31` (`0x240`: epilogue `ret [0]`) to `allocSlotWpPostAt`. -/
theorem allocSlot_epilogue_v4 {vg : VaGranularity}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {pl : LinkPlacement} {sc req : Nat} {st st' : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastSmall : Bool} {rv : BitVec 64} {F : SepProp}
    (hgPos : gPos < st'.groups.length)
    (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hmono : Pure.AllocSlotMetaMono st st')
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (htbl : st'.allocTable = st.allocTable)
    (hmask_ne : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hrv : rv = BitVec.ofNat 64 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask))
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg) :
    let post := allocSlotWpPostAt vg pl sc req st physBudget slotsBudget fastSmall ab
    (allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      allocSlotGroupsPostSepAt vg st' gPos ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab post post onExit 31 [.int .w64 rv] := by
  intro post
  wp_erased_enter
  wp_erased_term
  dsimp only [post, allocSlotWpPostAt, allocSlotV4PostAt, allocSlotSpecAt, allocSlotFn, allocaRes]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_right emp
    (sepExists_intro (fun r => ⌜[Val.int .w64 rv] = [Val.int .w64 r]⌝ ∗ _) rv))
  rcases hextra with ⟨hpool, hsl, hmm, hsla, hng, hgrps, hmode⟩
  have hpure :
      ∃ (hgPos0 : gPos < st'.groups.length),
        let g := st'.groups[gPos]'hgPos0
        Pure.AllocSlotPostOk sc req st' gPos ∧
        Pure.AllocSlotMetaMono st st' ∧
        st'.activeRings[sc]? = some (g.groupId :: rest) ∧
        (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) ∧
        st'.allocTable = st.allocTable ∧
        g.availMask ≠ 0#32 ∧
        rv = BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) ∧
        (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k) ∧
        Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
        Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
        (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
        st.nextGroupId ≤ st'.nextGroupId ∧
        AllocSlotGroupsRel st st' ∧
        (if fastSmall then
          AllocSlotFastSmallPost sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget'
        else
          AllocSlotStdPost sc req st st' physBudget slotsBudget physBudget' slotsBudget') ∧
        physBudget' ≤ physBudget ∧
        slotsBudget' ≤ slotsBudget ∧
        4096 * st'.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ maxHeapPhysInit vg :=
    ⟨hgPos, hok, hmono, hring, hring_lt, htbl, hmask_ne, hrv,
      hpool, hsl, hmm, hsla, hng, hgrps, hmode, hphys_hi, hslots_hi, hphys_cap⟩
  let body (s : Pure.MallocngState) (gp : Nat) (r : List Nat) (pb sb : Nat) : SepProp :=
    ⌜∃ (hgp : gp < s.groups.length),
      let g := s.groups[gp]'hgp
      Pure.AllocSlotPostOk sc req s gp ∧
      Pure.AllocSlotMetaMono st s ∧
      s.activeRings[sc]? = some (g.groupId :: r) ∧
      (∀ k, k < sc → s.activeRings[k]? = st.activeRings[k]?) ∧
      s.allocTable = st.allocTable ∧
      g.availMask ≠ 0#32 ∧
      rv = BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) ∧
      (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt s gp k) ∧
      Pure.slottedUserAllocCount s = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount s = Pure.mmap63UserAllocCount st ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter s gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
      st.nextGroupId ≤ s.nextGroupId ∧
      AllocSlotGroupsRel st s ∧
      (if fastSmall then
        AllocSlotFastSmallPost sc req st s gp physBudget slotsBudget pb sb
      else
        AllocSlotStdPost sc req st s physBudget slotsBudget pb sb) ∧
      pb ≤ physBudget ∧
      sb ≤ slotsBudget ∧
      4096 * s.metaAreas.length +
        (s.groups.map Pure.GroupDesc.physBytes).sum +
        pb ≤ maxHeapPhysInit vg⌝ ∗
    allocMetaStateSepAt vg pl s pb sb ∗
    allocSlotGroupsPostSepAt vg s gp
  have hex_intro : body st' gPos rest physBudget' slotsBudget' ⊢
      ∃ₛ (s : Pure.MallocngState) (gp : Nat) (r : List Nat) (pb sb : Nat), body s gp r pb sb :=
    Entails.trans (sepExists_intro (fun sb => body st' gPos rest physBudget' sb) slotsBudget')
      (Entails.trans (sepExists_intro (fun pb => ∃ₛ sb, body st' gPos rest pb sb) physBudget')
        (Entails.trans (sepExists_intro (fun r => ∃ₛ pb sb, body st' gPos r pb sb) rest)
          (Entails.trans (sepExists_intro (fun gp => ∃ₛ r pb sb, body st' gp r pb sb) gPos)
            (sepExists_intro (fun s => ∃ₛ gp r pb sb, body s gp r pb sb) st'))))
  refine Entails.trans ?_ (sepConj_mono_right emp (sepConj_mono_right _ hex_intro))
  dsimp only [body]
  have _ := hpure
  sep_frame

/-! ## 3. Fast Pop (`blk 29 -> 30 -> 31`, `0x208 .. 0x250`) & Restore (`blk 28`, `0x200`) -/

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  bv_omega

private theorem bv32_pop_lowest (m : BitVec 32) :
    m &&& ~~~(0#32 - m) = Pure.popLowestBit32 m := by
  unfold Pure.popLowestBit32
  rfl

private theorem bv32_lowest_eq_zero_false {m : BitVec 32} (hne : m ≠ 0#32) :
    ((0#32 - m) &&& m == 0#32) = false := by
  obtain ⟨hne_lo, _, _⟩ := Pure.lsb_idempotent32 hne
  simp only [beq_eq_false_iff_ne]
  exact hne_lo

private theorem bv32_debruijn_const :
    bvInsertBits 16 16 (0x0000e629#32) (0x0000076b#32) = 0x076be629#32 := by
  decide

private theorem bv32_debruijn_idx {m : BitVec 32} (hne : m ≠ 0#32) :
    let lo := (0#32 - m) &&& m
    let idx := ((((1#32 : BitVec 32) <<< Pure.ctz32Pure m) * 0x076be629#32) >>> 27).toNat
    idx < 32 ∧
    ((((0#32 - lo) &&& lo) * 0x076be629#32) >>> 27).zeroExtend 64 =
      BitVec.ofNat 64 idx ∧
    Pure.debruijn32Bytes.getD idx 0#8 = BitVec.ofNat 8 (Pure.ctz32Pure m) := by
  intro lo idx
  obtain ⟨_, hidem, _⟩ := Pure.lsb_idempotent32 hne
  obtain ⟨hlsb, _⟩ := Pure.lsb_eq_shiftLeft_ctz32 hne
  have hk : Pure.ctz32Pure m < 32 := Pure.ctz32Pure_lt_32 m
  have hidx_lt : idx < 32 := by
    dsimp only [idx]
    have hsh : ((((1#32 : BitVec 32) <<< Pure.ctz32Pure m) * 0x076be629#32) >>> 27).toNat =
        (((1#32 : BitVec 32) <<< Pure.ctz32Pure m) * 0x076be629#32).toNat / 2 ^ 27 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hbound := (((1#32 : BitVec 32) <<< Pure.ctz32Pure m) * 0x076be629#32).isLt
    omega
  have hmul : ((((0#32 - lo) &&& lo) * 0x076be629#32) >>> 27).zeroExtend 64 =
      BitVec.ofNat 64 idx := by
    rw [hidem]
    dsimp only [lo, idx]
    rw [hlsb]
    apply BitVec.eq_of_toNat_eq
    have hlt64 : idx < 2 ^ 64 := Nat.lt_trans hidx_lt (by decide)
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hget : Pure.debruijn32Bytes.getD idx 0#8 = BitVec.ofNat 8 (Pure.ctz32Pure m) := by
    have hctz := Pure.debruijn32_ctz hk
    have hlen : idx < Pure.debruijn32Bytes.length := by rw [Pure.debruijn32Bytes_length]; exact hidx_lt
    change Pure.debruijn32Bytes.getD idx 0xff#8 = BitVec.ofNat 8 (Pure.ctz32Pure m) at hctz
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at hctz ⊢
    exact hctz
  exact ⟨hidx_lt, hmul, hget⟩

/-- Steps `blk 29 -> 30 -> 31` (`0x208 .. 0x250`: pop lowest bit of `avail_mask` and compute ctz32
    via `debruijn32_4681`) into `allocSlotWpPostAt`. -/
theorem allocSlot_fast_pop_v4 {vg : VaGranularity}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc req : Nat} {st st' : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastSmall : Bool} {x21 x22 x23 x25 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hgPos : gPos < st'.groups.length)
    (hinv' : Pure.MallocngStateInv st')
    (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hmono : Pure.AllocSlotMetaMono st st')
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (htbl : st'.allocTable = st.allocTable)
    (hmask_ne : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg) :
    let post := allocSlotWpPostAt vg pl sc req st physBudget slotsBudget fastSmall ab
    let g := st'.groups[gPos]'hgPos
    (ctx ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      sepList (groupSepAt vg) st'.groups ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab post post onExit 29
      [.int .w64 (g.availMask.zeroExtend 64), .int .w64 g.metaAddr,
       .int .w64 x21, .int .w64 x22, .int .w64 x23, .int .w64 x25] := by
  intro post g
  have hg_nt : isTrimmedSingleMmapGroup g = false :=
    isTrimmedSingleMmapGroup_false_of_inv hinv' hgPos hmask_ne
  wp_erased_enter
  wp_erased_pure
  simp only [trunc32_zext64, bv32_pop_lowest]
  have hgrp_split : sepList (groupSepAt vg) st'.groups =
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        groupSepRestAt vg g ∗
        sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) := by
    rw [sepList_extract (groupSepAt vg) st'.groups gPos hgPos, groupSepAt_eq_avail g]
    sep_perm
  rw [hgrp_split]
  refine Entails.trans (by sep_frame :
    (ctx ∗ allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        groupSepRestAt vg g ∗
        sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) ∗ F) ⊢
    ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      (ctx ∗ allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
        groupSepRestAt vg g ∗
        sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1)) ∗ F)) ?_
  refine ShallowHelpers.wpOps_store_u32_erased (newV := Pure.popLowestBit32 g.availMask) rfl rfl ?_
  wp_erased_pure
  wp_erased_term
  simp only [trunc32_zext64]
  rw [bv32_lowest_eq_zero_false (m := g.availMask) hmask_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Now at blk 30 (0x21c): debruijn32 ctz
  wp_erased_enter
  wp_erased_pure
  have hsymDeb : arm64V4Arch.symAddr envCtx 12 = pl.atomAddr debruijn32_4681AtomId := hSym.symDeb
  simp only [trunc32_zext64, bv32_debruijn_const, hsymDeb]
  obtain ⟨hidx_lt, hidx_eq, hget_eq⟩ := bv32_debruijn_idx (m := g.availMask) hmask_ne
  rw [hidx_eq]
  refine Entails.trans (by sep_frame :
    (ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗
      (ctx ∗ allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
        groupSepRestAt vg g ∗
        sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1)) ∗ F)) ⊢
    ctx ∗ (ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      groupSepRestAt vg g ∗
      sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1)) ∗ F)) ?_
  have hdeb_u8 : ctx ⊢ ptsToU8
      (pl.atomAddr debruijn32_4681Atom.id + BitVec.ofNat 64
        ((((1#32 : BitVec 32) <<< Pure.ctz32Pure g.availMask) * 0x076be629#32) >>> 27).toNat)
      .discarded (Pure.debruijn32Bytes.getD
        ((((1#32 : BitVec 32) <<< Pure.ctz32Pure g.availMask) * 0x076be629#32) >>> 27).toNat 0#8) :=
    Entails.trans hdeb (roData_debruijn4681_u8 hidx_lt)
  refine ShallowHelpers.wpOps_load_u8_ro_erased hdeb_u8 rfl ?_
  wp_erased_pure
  wp_erased_term
  have hrv : BitVec.zeroExtend 64
      (Pure.debruijn32Bytes.getD
        ((((1#32 : BitVec 32) <<< Pure.ctz32Pure g.availMask) * 0x076be629#32) >>> 27).toNat 0#8) =
      BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) := by
    rw [hget_eq]
    have hk : Pure.ctz32Pure g.availMask < 32 := Pure.ctz32Pure_lt_32 g.availMask
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : Pure.ctz32Pure g.availMask < 2 ^ 8)]
  have hgrp_post :
      (ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗
        groupSepRestAt vg g ∗
        sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) =
      allocSlotGroupsPostSepAt vg st' gPos := by
    rw [allocSlotGroupsPostSepAt_eq_extract_popped vg st' hgPos]
    unfold groupSepPoppedForSlotAt groupSepPoppedAt
    have hg_nt' : isTrimmedSingleMmapGroup (st'.groups[gPos]'hgPos) = false := hg_nt
    rw [hg_nt']
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hgp : groupSepAt vg { g with availMask := Pure.popLowestBit32 g.availMask } =
        (ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗ groupSepRestAt vg g) := by
      rw [groupSepAt_eq_avail, groupSepRestAt_with_availMask]
    change _ = groupSepAt vg { g with availMask := Pure.popLowestBit32 g.availMask } ∗ _
    rw [hgp]
    sep_perm
  refine Entails.trans ?_
    (allocSlot_epilogue_v4 (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (F := ctx ∗ F) hgPos hok hmono hring hring_lt htbl hmask_ne hrv
      hextra hphys_hi hslots_hi hphys_cap)
  rw [← hgrp_post]
  sep_frame

/-- Steps `blk 28` (`0x200`: callee-saved restore) directly into `allocSlot_fast_pop_v4`. -/
theorem allocSlot_restore_pop_v4 {vg : VaGranularity}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc req : Nat} {st st' : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastSmall : Bool} {x21 x22 x23 x25 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hgPos : gPos < st'.groups.length)
    (hinv' : Pure.MallocngStateInv st')
    (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hmono : Pure.AllocSlotMetaMono st st')
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (htbl : st'.allocTable = st.allocTable)
    (hmask_ne : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg) :
    let post := allocSlotWpPostAt vg pl sc req st physBudget slotsBudget fastSmall ab
    let g := st'.groups[gPos]'hgPos
    (ctx ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      sepList (groupSepAt vg) st'.groups ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab post post onExit 28
      [.int .w64 (g.availMask.zeroExtend 64), .int .w64 g.metaAddr,
       .int .w64 x21, .int .w64 x22, .int .w64 x23, .int .w64 x25] := by
  intro post g
  wp_erased_enter
  wp_erased_term
  exact allocSlot_fast_pop_v4 hSym hdeb hgPos hinv' hok hmono hring hring_lt htbl hmask_ne
    hextra hphys_hi hslots_hi hphys_cap

/-! ## 4. `bounces[bIdx]` Saturating Decrement (`blk 32 -> 28 | 33 -> 29`, `0x254 .. 0x274`) -/

private theorem sxtw32_ofNat_lt32 {n : Nat} (hn : n < 32) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  have hfin : ∀ k : Fin 32,
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) = BitVec.ofNat 64 k.val := by
    decide
  exact hfin ⟨n, hn⟩

private theorem add_bounces_off (base : BitVec 64) {n : Nat} (hn : n < 32) :
    base + BitVec.ofNat 64 n + 0x370#64 = base + BitVec.ofNat 64 (0x370 + n) := by
  rw [BitVec.add_assoc]
  have hfin : ∀ k : Fin 32,
      BitVec.ofNat 64 k.val + 0x370#64 = BitVec.ofNat 64 (0x370 + k.val) := by
    decide
  rw [hfin ⟨n, hn⟩]

private def mallocCtxNonBouncesSepAt (vg : VaGranularity) (ctxAddr : BitVec 64)
    (st : Pure.MallocngState) (bIdx physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxHeadSep ctxAddr st ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  mallocCtxMidSep ctxAddr st ∗
  mallocCtxActiveSep ctxAddr st ∗
  mallocCtxUsageSep ctxAddr st ∗
  mallocCtxUnmapSep ctxAddr st ∗
  mallocCtxBouncesRestSep ctxAddr st bIdx ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget

private theorem allocMetaStateSep_eq_bounces_split {vg : VaGranularity}
    (pl : LinkPlacement) (st : Pure.MallocngState)
    {bIdx : Nat} (hbIdx : bIdx < 32) (physBudget slotsBudget : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full (st.bounces.getD bIdx 0#8) ∗
        mallocCtxNonBouncesSepAt vg ctxAddr st bIdx physBudget slotsBudget) := by
  intro ctxAddr
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  rw [allocMetaStateSep_eq_slotFields]
  dsimp only [ctxAddr, mallocCtxNonBouncesSepAt]
  rw [hmca, mallocCtxBouncesSep_extract ctxAddr st hbIdx]
  unfold ptsToU8
  sep_perm

private theorem mallocCtxNonBouncesSep_set_bounces {vg : VaGranularity}
    (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (bIdx : Nat) (v : BitVec 8) (physBudget slotsBudget : Nat) :
    mallocCtxNonBouncesSepAt vg ctxAddr { st with bounces := st.bounces.set bIdx v }
      bIdx physBudget slotsBudget =
    mallocCtxNonBouncesSepAt vg ctxAddr st bIdx physBudget slotsBudget := by
  let st1 : Pure.MallocngState := { st with bounces := st.bounces.set bIdx v }
  change mallocCtxNonBouncesSepAt vg ctxAddr st1 bIdx physBudget slotsBudget =
    mallocCtxNonBouncesSepAt vg ctxAddr st bIdx physBudget slotsBudget
  unfold mallocCtxNonBouncesSepAt
  have hrest :
      mallocCtxBouncesRestSep ctxAddr st1 bIdx =
      mallocCtxBouncesRestSep ctxAddr st bIdx :=
    mallocCtxBouncesRestSep_congr ctxAddr fun i hi => by
      dsimp only [st1]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hi)]
  rw [hrest,
    mallocCtxHeadSep_congr ctxAddr (st := st) (st' := st1) rfl rfl,
    mallocCtxMidSep_congr ctxAddr (st := st) (st' := st1) rfl rfl rfl rfl rfl rfl rfl rfl,
    mallocCtxActiveSep_congr ctxAddr (st := st) (st' := st1) rfl rfl,
    mallocCtxUsageSep_congr ctxAddr (st := st) (st' := st1) rfl,
    mallocCtxUnmapSep_congr ctxAddr (st := st) (st' := st1) rfl,
    mallocCtxTailSep_congr ctxAddr (st := st) (st' := st1) rfl rfl rfl rfl rfl rfl rfl rfl]

attribute [irreducible] mallocCtxNonBouncesSepAt

/-- Steps `blk 32 -> 28 | 33 -> 29` (`0x254 .. 0x274`: saturating decrement of `bounces[bIdx]`)
    into `allocSlot_restore_pop_v4` (`bounces[bIdx] = 0`) or `allocSlot_fast_pop_v4` (`bounces[bIdx] > 0`). -/
theorem allocSlot_bounces_dec_v4 {vg : VaGranularity}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc req bIdx : Nat} {st st' : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastSmall : Bool} {x21 x23 x25 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hbIdx : bIdx < 32)
    (hgPos : gPos < st'.groups.length)
    (hinv' : Pure.MallocngStateInv st')
    (hreq_fit : req + 4 ≤ (st'.groups[gPos]'hgPos).stride)
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (htbl : st'.allocTable = st.allocTable)
    (hmono : Pure.AllocSlotMetaMono st st')
    (hmask_ne : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg) :
    let post := allocSlotWpPostAt vg pl sc req st physBudget slotsBudget fastSmall ab
    let g := st'.groups[gPos]'hgPos
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    (ctx ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      sepList (groupSepAt vg) st'.groups ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab post post onExit 32
      [.int .w64 (g.availMask.zeroExtend 64), .int .w64 (BitVec.ofNat 64 bIdx),
       .int .w64 g.metaAddr, .int .w64 x21, .int .w64 (Arm64.Obj.pageOf ctxAddr),
       .int .w64 x23, .int .w64 x25] := by
  intro post g ctxAddr
  generalize hbVal : st'.bounces.getD bIdx 0#8 = bVal
  have hctx_eq :
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' =
      (ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full bVal ∗
        mallocCtxNonBouncesSepAt vg ctxAddr st' bIdx physBudget' slotsBudget') := by
    rw [allocMetaStateSep_eq_bounces_split pl st' hbIdx physBudget' slotsBudget', hbVal]
  rw [hctx_eq]
  wp_erased_enter
  wp_erased_pure
  have hsymCtx : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
  rw [hsymCtx, bv64_pageOf_add_lo12' ctxAddr, sxtw32_ofNat_lt32 hbIdx, add_bounces_off ctxAddr hbIdx]
  refine Entails.trans (by sep_frame :
    (ctx ∗ (ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full bVal ∗
      mallocCtxNonBouncesSepAt vg ctxAddr st' bIdx physBudget' slotsBudget') ∗
      sepList (groupSepAt vg) st'.groups ∗ F) ⊢
    ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full bVal ∗
      (ctx ∗ mallocCtxNonBouncesSepAt vg ctxAddr st' bIdx physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) st'.groups ∗ F)) ?_
  refine ShallowHelpers.wpOps_load_u8_erased rfl ?_
  wp_erased_pure
  wp_erased_term
  wp_erased_split hb0
  · -- `bVal = 0`: branch to blk 28 without modifying `st'`
    have hg_sc : g.sc = sc := group_sc_of_mem_activeRing hinv' hgPos hring List.mem_cons_self
    have hok : Pure.AllocSlotPostOk sc req st' gPos :=
      Pure.AllocSlotPostOk.of_inv hinv' hgPos hg_sc hmask_ne hreq_fit
    refine Entails.trans ?_
      (allocSlot_restore_pop_v4 (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (F := F) hSym hdeb hgPos hinv' hok hmono hring hring_lt htbl hmask_ne
        hextra hphys_hi hslots_hi hphys_cap)
    rw [hctx_eq]
    sep_frame
  · -- `bVal ≠ 0`: blk 33 decrements `bounces[bIdx]` and jumps to blk 29
    wp_erased_enter
    wp_erased_pure
    rw [add_bounces_off ctxAddr hbIdx]
    have hsub8 :
        BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 bVal) - 1#32)) =
        bVal - 1#8 := by
      apply BitVec.eq_of_toNat_eq
      have hb : bVal.toNat < 256 := bVal.isLt
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [hsub8]
    refine ShallowHelpers.wpOps_store_u8_erased (newV := bVal - 1#8) rfl rfl ?_
    wp_erased_term
    obtain ⟨hmc, husg, hunm, hbnc⟩ := inv_aux_lengths hinv'
    let st'' : Pure.MallocngState :=
      { st' with bounces := st'.bounces.set bIdx (bVal - 1#8) }
    have hbnc_set : (st'.bounces.set bIdx (bVal - 1#8)).length = 32 := by simp [hbnc]
    have ⟨hinv'', htbl''⟩ : Pure.MallocngStateInv st'' ∧ st''.allocTable = st'.allocTable :=
      Pure.updateAuxCounters_inv hinv'
        (mmapCnt' := st'.mmapCounter) (usage' := st'.usageByClass)
        (unmap' := st'.unmapSeq) (bounces' := st'.bounces.set bIdx (bVal - 1#8))
        (seq' := st'.seq) hmc husg hunm hbnc_set
    have hget_set : st''.bounces.getD bIdx 0#8 = bVal - 1#8 := by
      dsimp only [st'']
      have hlt_len : bIdx < st'.bounces.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt_len]
      rfl
    have hctx''_eq :
        allocMetaStateSepAt vg pl st'' physBudget' slotsBudget' =
        (ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full (bVal - 1#8) ∗
          mallocCtxNonBouncesSepAt vg ctxAddr st' bIdx physBudget' slotsBudget') := by
      rw [allocMetaStateSep_eq_bounces_split pl st'' hbIdx physBudget' slotsBudget',
        hget_set, mallocCtxNonBouncesSep_set_bounces]
    have hgPos'' : gPos < st''.groups.length := hgPos
    have hg_sc'' : (st''.groups[gPos]'hgPos'').sc = sc :=
      group_sc_of_mem_activeRing hinv' hgPos hring List.mem_cons_self
    have hok'' : Pure.AllocSlotPostOk sc req st'' gPos :=
      Pure.AllocSlotPostOk.of_inv hinv'' hgPos'' hg_sc'' hmask_ne hreq_fit
    refine Entails.trans ?_
      (allocSlot_fast_pop_v4 (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (st' := st'') (F := F) hSym hdeb hgPos'' hinv'' hok''
        (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
        hring hring_lt (htbl''.trans htbl) hmask_ne
        (AllocSlotExtraPost_set_bounces _ hextra) hphys_hi hslots_hi hphys_cap)
    rw [hctx''_eq]
    dsimp only [st'']
    sep_frame

end VerifiedLibraries.Mallocng
