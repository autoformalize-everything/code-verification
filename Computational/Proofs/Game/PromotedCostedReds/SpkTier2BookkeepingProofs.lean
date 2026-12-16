/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure -- proof-setup: allow-public-import

/-!
# `Tier2GsRel` Transition Proofs and `Hop2TblRel` Helpers

Proves `Tier2GsRel` preservation for initialization, `record`, `delete`, and `accept`, and defines
the `Hop2TblRel` association-list table invariant.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.SM (Pos Record GameState)
open CryptoGames.LibsignalSession (PublicKey GhostState)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys (spkMaxWireLen spkWireChunks
  wireKeyVal_eq_some_of_le spkWireKeyVal ptKeyVal ptKeyVal_injective)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure (headOf ChainLinks
  dllPushPrev dllPushNext chainLinks_push dllUnlinkHead dllUnlinkPrev dllUnlinkNext
  chainLinks_unlink Tier2Gs updParty updParty_self updParty_ne updParty_eq_update updTbl1
  updPosTbl updPosTbl_self updPosTbl_ne posBound posBound_ne_next posBound_mono_epoch bucketIds
  Tier2GsRel)

/-! ## Initialization and transition preservation -/

section Tier2Rel

variable {ℓ : ℕ}

local notation "GS" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "TG" => Tier2Gs ℓ
local notation "Rel" => Tier2GsRel ℓ

theorem tier2GsRel_init_pair (stA stB : GhostState Bytes) (b : Bool) :
    Rel ({ st := fun | .A => stA | .B => stB, b := b } : GS) (Tier2Gs.init stA stB b) :=
  { h_st := rfl, h_b := rfl, h_win := rfl, h_epoch := rfl, h_idx := rfl, h_tL := rfl
    h_maxAcc := rfl, h_pos_trans := by simp, h_pos_chall := by simp, h_pos_comp := by simp
    h_trans_nodup := by simp, h_chall_nodup := by simp, h_nextId_pos := Nat.le_refl 1
    h_node0 := rfl, h_posNode_zero_iff := by simp [Tier2Gs.init], h_trans_nodes := by simp
    h_head := by simp [Tier2Gs.init, bucketIds, headOf]
    h_chain := by simp [bucketIds, ChainLinks]
    h_challTbl := by simp [Tier2Gs.init], h_challCount := by simp [Tier2Gs.init]
    h_compTbl := by simp [Tier2Gs.init], h_uncompCount := by simp [Tier2Gs.init] }

private theorem bucketIds_disj {gs : GS} {d : TG} (hrel : Rel gs d) {Q P : Party} {k k0 x : ℕ}
    (hqk : ¬ (Q = P ∧ k = k0)) (hx : x ∈ bucketIds gs d Q k) (hy : x ∈ bucketIds gs d P k0) : False := by
  obtain ⟨r₁, _, hrec₁, hs₁, hk₁⟩ := hrel.bucketIds_party_key hx
  obtain ⟨r₂, _, hrec₂, hs₂, hk₂⟩ := hrel.bucketIds_party_key hy
  cases Option.some.inj (hrec₁.symm.trans hrec₂)
  exact hqk ⟨hs₁.symm.trans hs₂, hk₁.symm.trans hk₂⟩

theorem tier2GsRel_record_preserves {gs : GS} {d : TG} (hrel : Rel gs d) (Δ : ℕ) (P : Party)
    (st' : GhostState Bytes) (r : Record (Plain ℓ) Bytes) (isChall : Bool)
    (hpos : r.pos = ⟨P, gs.epoch P, gs.idx P + 1⟩) (hlen : r.ct.length ≤ spkMaxWireLen ℓ) :
    Rel (gs.record Δ P st' r isChall) (d.record Δ P st' r isChall) := by
  obtain ⟨k0, hwk⟩ : ∃ k0, spkWireKeyVal ℓ r.ct = some k0 :=
    ⟨_, wireKeyVal_eq_some_of_le (n := spkWireChunks ℓ) hlen⟩
  have hr_sender : r.pos.sender = P := by rw [hpos]
  have hr_not_trans : ∀ r' ∈ gs.trans, r'.pos ≠ r.pos :=
    fun r' hr' => hpos ▸ posBound_ne_next gs.epoch gs.idx P (hrel.h_pos_trans r' hr')
  have hr_not_chall : r.pos ∉ gs.chall :=
    fun hm => posBound_ne_next gs.epoch gs.idx P (hrel.h_pos_chall r.pos hm) hpos
  have hr_not_comp : r.pos ∉ gs.comp :=
    fun hm => posBound_ne_next gs.epoch gs.idx P (hrel.h_pos_comp r.pos hm) hpos
  have hpos_upd : ∀ q : Pos, posBound gs.epoch gs.idx q →
      posBound gs.epoch (Function.update gs.idx P r.pos.idx) q := fun q hq => by
    by_cases hqs : q.sender = P
    · exact hq.imp id fun ⟨he, hi⟩ => ⟨he, by
        rw [hqs, Function.update_self, hpos]; dsimp only; have := hqs ▸ hi; omega⟩
    · exact hq.imp id fun ⟨he, hi⟩ => ⟨he, by rwa [Function.update_of_ne hqs]⟩
  have hr_pb : posBound gs.epoch (Function.update gs.idx P r.pos.idx) r.pos :=
    Or.inr ⟨by rw [hpos], by rw [hr_sender, Function.update_self]⟩
  set d' : TG :=
    { d with
      st := updParty d.st P st', idx := updParty d.idx P r.pos.idx, nextId := d.nextId + 1
      headTbl := updTbl1 d.headTbl P k0 d.nextId
      nodeRec := fun j => if j = d.nextId then some r else d.nodeRec j
      nodeKey := fun j => if j = d.nextId then k0 else d.nodeKey j
      nodePrev := dllPushPrev (d.headTbl P k0) d.nextId d.nodePrev
      nodeNext := dllPushNext (d.headTbl P k0) d.nextId d.nodeNext
      posNode := updPosTbl d.posNode r.pos d.nextId
      challTbl := if isChall then updPosTbl d.challTbl r.pos true else d.challTbl
      challCount := if isChall then updParty d.challCount P (d.challCount P + 1) else d.challCount
      compTbl := if gs.safeCh Δ P then d.compTbl else updPosTbl d.compTbl r.pos true
      uncompCount := if gs.safeCh Δ P then updParty d.uncompCount P (d.uncompCount P + 1) else d.uncompCount }
  rw [show d.record Δ P st' r isChall = d' by simp [Tier2Gs.record, d', hwk, hrel.safeCh_eq Δ P]]
  have hbt : ∀ Q k, (gs.trans.filter (fun r' => (r'.pos.sender == Q) &&
      decide (spkWireKeyVal ℓ r'.ct = some k))).map
        (fun r' => updPosTbl d.posNode r.pos d.nextId r'.pos.sender r'.pos.epoch r'.pos.idx) =
      bucketIds gs d Q k := fun Q k =>
    List.map_congr_left fun r' hr' =>
      updPosTbl_ne d.posNode r.pos r'.pos d.nextId (hr_not_trans r' (List.mem_filter.mp hr').1)
  have hbucket_eq : ∀ Q k, bucketIds (gs.record Δ P st' r isChall) d' Q k =
      if Q = P ∧ k = k0 then d.nextId :: bucketIds gs d P k0 else bucketIds gs d Q k := fun Q k => by
    change ((r :: gs.trans).filter (fun r' => (r'.pos.sender == Q) &&
      decide (spkWireKeyVal ℓ r'.ct = some k))).map
        (fun r' => updPosTbl d.posNode r.pos d.nextId r'.pos.sender r'.pos.epoch r'.pos.idx) = _
    by_cases hqk : Q = P ∧ k = k0
    · rcases hqk with ⟨rfl, rfl⟩
      simp only [List.filter_cons, hr_sender, beq_self_eq_true, Bool.true_and,
        decide_eq_true hwk, ↓reduceIte, List.map_cons, hbt Q k, and_self]
      rw [← hr_sender, updPosTbl_self]
    · have hcond : ((r.pos.sender == Q) && decide (spkWireKeyVal ℓ r.ct = some k)) = false :=
        Bool.eq_false_iff.mpr fun ht => by
          rcases Bool.and_eq_true_iff.mp ht with ⟨hq_b, hk_b⟩
          exact hqk ⟨(beq_iff_eq.mp hq_b).symm.trans hr_sender,
            Option.some.inj ((of_decide_eq_true hk_b).symm.trans hwk)⟩
      simp only [List.filter_cons, hcond, Bool.false_eq_true, ↓reduceIte, hbt Q k, hqk]
  have htbl_cons : ∀ (tbl : Party → ℕ → ℕ → Bool) (L : List Pos),
      (∀ p, tbl p.sender p.epoch p.idx = L.contains p) →
      ∀ p, updPosTbl tbl r.pos true p.sender p.epoch p.idx = (r.pos :: L).contains p := fun tbl L h p => by
    rw [List.contains_cons]
    by_cases hp : p = r.pos
    · subst hp; simp
    · rw [updPosTbl_ne _ _ _ _ hp, h p, beq_eq_false_iff_ne.mpr hp]; simp
  have hcnt_succ : ∀ (cnt : Party → ℕ) (f : Party → ℕ), (∀ Q, cnt Q = f Q) →
      ∀ Q, updParty cnt P (cnt P + 1) Q = f Q + (if (P == Q) = true then 1 else 0) := fun cnt f h Q => by
    by_cases hq : Q = P
    · subst hq; simp [h]
    · rw [updParty_ne _ _ hq, h Q, beq_eq_false_iff_ne.mpr (Ne.symm hq)]; simp
  refine { hrel with
    h_st := by dsimp only [d', GameState.record]; rw [hrel.h_st, updParty_eq_update]
    h_idx := by dsimp only [d', GameState.record]; rw [hrel.h_idx, updParty_eq_update]
    h_pos_trans := fun r' hr' =>
      (List.mem_cons.mp hr').elim (· ▸ hr_pb) (fun hm => hpos_upd r'.pos (hrel.h_pos_trans r' hm))
    h_pos_chall := fun p hp => by
      dsimp only [GameState.record] at hp; split_ifs at hp
      · exact (List.mem_cons.mp hp).elim (· ▸ hr_pb) (fun hm => hpos_upd p (hrel.h_pos_chall p hm))
      · exact hpos_upd p (hrel.h_pos_chall p hp)
    h_pos_comp := fun p hp => by
      dsimp only [GameState.record] at hp; split_ifs at hp
      · exact hpos_upd p (hrel.h_pos_comp p hp)
      · exact (List.mem_cons.mp hp).elim (· ▸ hr_pb) (fun hm => hpos_upd p (hrel.h_pos_comp p hm))
    h_trans_nodup := List.nodup_cons.mpr ⟨fun hm => by
      rcases List.mem_map.mp hm with ⟨r', hr', heq⟩; exact hr_not_trans r' hr' heq,
      hrel.h_trans_nodup⟩
    h_chall_nodup := by
      dsimp only [GameState.record]; split_ifs
      · exact List.nodup_cons.mpr ⟨hr_not_chall, hrel.h_chall_nodup⟩
      · exact hrel.h_chall_nodup
    h_nextId_pos := Nat.le_succ_of_le hrel.h_nextId_pos
    h_node0 := by dsimp only [d']; simp [Nat.ne_of_lt hrel.h_nextId_pos, hrel.h_node0]
    h_posNode_zero_iff := fun p => by
      dsimp only [d']
      by_cases hp : p = r.pos
      · subst hp; rw [updPosTbl_self]
        exact ⟨fun h0 => absurd h0 (Nat.ne_of_gt hrel.h_nextId_pos),
          fun hall => absurd rfl (hall r List.mem_cons_self)⟩
      · rw [updPosTbl_ne d.posNode r.pos p d.nextId hp, hrel.h_posNode_zero_iff p]
        exact ⟨fun hall r' hr' => (List.mem_cons.mp hr').elim (· ▸ Ne.symm hp) (hall r'),
          fun hall r' hm => hall r' (List.mem_cons_of_mem r hm)⟩
    h_trans_nodes := fun r' hr' => by
      dsimp only [d']
      rcases List.mem_cons.mp hr' with rfl | hm
      · rw [updPosTbl_self]; exact ⟨hrel.h_nextId_pos, Nat.lt_succ_self _, by simp, by simp [hwk]⟩
      · rw [updPosTbl_ne d.posNode r.pos r'.pos d.nextId (hr_not_trans r' hm)]
        obtain ⟨h1, hlt, hrec, hkey⟩ := hrel.h_trans_nodes r' hm
        exact ⟨h1, Nat.lt_succ_of_lt hlt, by simp [Nat.ne_of_lt hlt, hrec], by simp [Nat.ne_of_lt hlt, hkey]⟩
    h_head := fun Q k => by
      rw [hbucket_eq Q k]; dsimp only [d', updTbl1]
      by_cases hq : Q = P
      · subst hq; rw [updParty_self]; by_cases hk : k = k0 <;> simp [hk, headOf, hrel.h_head]
      · rw [updParty_ne _ _ hq]; simp [hq, hrel.h_head]
    h_chain := fun Q k => by
      rw [hbucket_eq Q k]; dsimp only [d']
      by_cases hqk : Q = P ∧ k = k0
      · rcases hqk with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; rw [hrel.h_head Q k]
        exact chainLinks_push (hrel.h_chain Q k) (hrel.bucketIds_nodup Q k)
          (hrel.bucketIds_pos Q k) (fun hm => Nat.lt_irrefl _ (hrel.bucketIds_lt_nextId Q k _ hm))
      · simp only [hqk, ↓reduceIte]
        refine (hrel.h_chain Q k).congr fun x hx => ?_
        have hne_new : x ≠ d.nextId := Nat.ne_of_lt (hrel.bucketIds_lt_nextId Q k x hx)
        by_cases hhd0 : d.headTbl P k0 = 0
        · simp [dllPushPrev, dllPushNext, hhd0, hne_new]
        · have hhd_mem : d.headTbl P k0 ∈ bucketIds gs d P k0 := by
            rw [hrel.h_head P k0] at hhd0 ⊢
            cases hnil : bucketIds gs d P k0 with
            | nil => rw [hnil] at hhd0; exact absurd rfl hhd0
            | cons _ _ => exact List.mem_cons_self
          have hne_hd : x ≠ d.headTbl P k0 := fun heq => bucketIds_disj hrel hqk hx (heq ▸ hhd_mem)
          simp [dllPushPrev, dllPushNext, hhd0, hne_new, hne_hd]
    h_challTbl := fun p => by
      dsimp only [d', GameState.record]
      cases isChall; exact hrel.h_challTbl p; exact htbl_cons _ _ hrel.h_challTbl p
    h_challCount := fun Q => by
      dsimp only [d', GameState.record]; cases isChall
      · exact hrel.h_challCount Q
      · simp only [↓reduceIte, List.countP_cons, hr_sender]; exact hcnt_succ _ _ hrel.h_challCount Q
    h_compTbl := fun p => by
      dsimp only [d', GameState.record]
      cases gs.safeCh Δ P; exact htbl_cons _ _ hrel.h_compTbl p; exact hrel.h_compTbl p
    h_uncompCount := fun Q => by
      dsimp only [d', GameState.record]; cases gs.safeCh Δ P
      · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.contains_cons,
          beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.and_false, Nat.add_zero]
        rw [hrel.h_uncompCount Q]
        exact (List.countP_congr fun r' hr' => by
          rw [beq_eq_false_iff_ne.mpr (hr_not_trans r' hr'), Bool.false_or]).symm
      · simp only [↓reduceIte, List.countP_cons, hr_sender]
        rw [Bool.eq_false_iff.mpr fun hc => hr_not_comp (List.contains_iff_mem.mp hc)]
        simpa using hcnt_succ _ _ hrel.h_uncompCount Q }

private theorem countP_filter_key_ne {α β : Type} [DecidableEq β] (key : α → β) :
    ∀ {L : List α}, (L.map key).Nodup → ∀ (x0 : β) (f : α → Bool),
      (L.filter (fun a => key a != x0)).countP f =
        match L.find? (fun a => key a == x0) with
        | none => L.countP f
        | some a0 => if f a0 = true then L.countP f - 1 else L.countP f
  | [], _, _, _ => rfl
  | a :: as, hnd, x0, f => by
    obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    by_cases hak : key a = x0
    · subst hak
      have hflt : (a :: as).filter (fun a' => key a' != key a) = as := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.mpr fun a' ha' =>
          bne_iff_ne.mpr fun heq => ha_not (List.mem_map.mpr ⟨a', ha', heq⟩)
      simp only [hflt, List.find?_cons, beq_self_eq_true, List.countP_cons]; cases f a <;> simp
    · simp only [List.filter_cons, bne_iff_ne.mpr hak, ↓reduceIte, List.find?_cons,
        beq_eq_false_iff_ne.mpr hak, List.countP_cons, countP_filter_key_ne key hnd_as x0 f]
      cases hfind : as.find? (fun a' => key a' == x0) with
      | none => rfl
      | some a0 =>
        by_cases hfa0 : f a0 = true
        · have := List.countP_pos_iff.mpr ⟨a0, List.mem_of_find?_eq_some hfind, hfa0⟩
          simp only [hfa0, ↓reduceIte]; cases f a <;> omega
        · simp [hfa0]

private theorem tier2GsRel_delete_preserves {gs : GS} {d : TG} (hrel : Rel gs d) (p0 : Pos) :
    Rel (gs.delete p0) (d.delete p0) := by
  have htbl_del : ∀ (tbl : Party → ℕ → ℕ → Bool) (L : List Pos),
      (∀ p, tbl p.sender p.epoch p.idx = L.contains p) →
      ∀ p, updPosTbl tbl p0 false p.sender p.epoch p.idx =
        (L.filter (fun q => q != p0)).contains p := fun tbl L h p => by
    by_cases hp : p = p0
    · subst hp; simp [List.mem_filter]
    · rw [updPosTbl_ne _ _ _ _ hp, h p]; simp [List.mem_filter, bne_iff_ne, hp]
  have hchall_tbl := htbl_del d.challTbl gs.chall hrel.h_challTbl
  have hcomp_tbl := htbl_del d.compTbl gs.comp hrel.h_compTbl
  set challCnt' := if d.challTbl p0.sender p0.epoch p0.idx then
      updParty d.challCount p0.sender (d.challCount p0.sender - 1) else d.challCount
  have hchall_cnt : ∀ Q : Party,
      challCnt' Q = (gs.chall.filter (fun q => q != p0)).countP (fun q => q.sender == Q) := fun Q => by
    dsimp only [challCnt']
    rw [hrel.h_challTbl p0, countP_filter_key_ne (fun x => x) (by simpa using hrel.h_chall_nodup) p0]
    cases hfd : gs.chall.find? (fun q => q == p0) with
    | none =>
      have hnot : gs.chall.contains p0 = false := Bool.eq_false_iff.mpr fun hc => by
        have := List.find?_eq_none.mp hfd p0 (List.contains_iff_mem.mp hc); simp at this
      dsimp only; rw [hnot]; exact hrel.h_challCount Q
    | some q0 =>
      have hq0 : q0 = p0 := beq_iff_eq.mp (List.find?_some (p := fun q => q == p0) hfd)
      subst hq0; rw [List.contains_iff_mem.mpr (List.mem_of_find?_eq_some hfd)]
      dsimp only; by_cases hq : Q = q0.sender
      · subst hq; simp [hrel.h_challCount]
      · simp only [↓reduceIte, updParty_ne _ _ hq, hrel.h_challCount Q,
          beq_eq_false_iff_ne.mpr (Ne.symm hq), Bool.false_eq_true]
  by_cases hid0 : d.posNode p0.sender p0.epoch p0.idx = 0
  · have hall_ne : ∀ r ∈ gs.trans, r.pos ≠ p0 := (hrel.h_posNode_zero_iff p0).mp hid0
    have htrans_eq : gs.trans.filter (fun r => r.pos != p0) = gs.trans :=
      List.filter_eq_self.mpr fun r hr => bne_iff_ne.mpr (hall_ne r hr)
    rw [show d.delete p0 =
        { d with
          challTbl := updPosTbl d.challTbl p0 false, challCount := challCnt'
          compTbl := updPosTbl d.compTbl p0 false } by
      simp [Tier2Gs.delete, challCnt', hid0]]
    refine { hrel with
      h_pos_trans := fun r hr => hrel.h_pos_trans r (List.mem_of_mem_filter hr)
      h_pos_chall := fun p hp => hrel.h_pos_chall p (List.mem_of_mem_filter hp)
      h_pos_comp := fun p hp => hrel.h_pos_comp p (List.mem_of_mem_filter hp)
      h_trans_nodup := by dsimp only [GameState.delete]; rw [htrans_eq]; exact hrel.h_trans_nodup
      h_chall_nodup := hrel.h_chall_nodup.filter _
      h_posNode_zero_iff := fun p => by
        dsimp only [GameState.delete]; rw [htrans_eq]; exact hrel.h_posNode_zero_iff p
      h_trans_nodes := fun r hr => by
        dsimp only [GameState.delete] at hr; rw [htrans_eq] at hr; exact hrel.h_trans_nodes r hr
      h_head := fun Q k => by
        dsimp only; unfold bucketIds; dsimp only [GameState.delete]; rw [htrans_eq]; exact hrel.h_head Q k
      h_chain := fun Q k => by
        dsimp only; unfold bucketIds; dsimp only [GameState.delete]; rw [htrans_eq]; exact hrel.h_chain Q k
      h_challTbl := hchall_tbl, h_challCount := hchall_cnt, h_compTbl := hcomp_tbl
      h_uncompCount := fun Q => by
        dsimp only [GameState.delete]; rw [htrans_eq, hrel.h_uncompCount Q]
        exact List.countP_congr fun r hr => by simp [List.mem_filter, bne_iff_ne, hall_ne r hr] }
  · set idDel := d.posNode p0.sender p0.epoch p0.idx
    obtain ⟨r0, hr0_mem, hr0_pos⟩ : ∃ r0 ∈ gs.trans, r0.pos = p0 := by
      by_contra hno
      exact hid0 ((hrel.h_posNode_zero_iff p0).mpr fun r hr heq => hno ⟨r, hr, heq⟩)
    obtain ⟨hid_pos, _, hr0_rec, hr0_wk⟩ := hrel.h_trans_nodes r0 hr0_mem
    have hidDel_eq : d.posNode r0.pos.sender r0.pos.epoch r0.pos.idx = idDel := by rw [hr0_pos]
    rw [hidDel_eq] at hid_pos hr0_rec hr0_wk
    set k0 := d.nodeKey idDel
    set d' : TG :=
      { d with
        headTbl := updTbl1 d.headTbl p0.sender k0
          (dllUnlinkHead (d.headTbl p0.sender k0) (d.nodePrev idDel) (d.nodeNext idDel))
        nodePrev := dllUnlinkPrev (d.nodePrev idDel) (d.nodeNext idDel) d.nodePrev
        nodeNext := dllUnlinkNext (d.nodePrev idDel) (d.nodeNext idDel) d.nodeNext
        posNode := updPosTbl d.posNode p0 0, challTbl := updPosTbl d.challTbl p0 false
        challCount := challCnt', compTbl := updPosTbl d.compTbl p0 false
        uncompCount := if d.compTbl p0.sender p0.epoch p0.idx then d.uncompCount
            else updParty d.uncompCount p0.sender (d.uncompCount p0.sender - 1) }
    rw [show d.delete p0 = d' by simp [Tier2Gs.delete, d', challCnt', idDel, hid0, k0]]
    have hid_iff_pos : ∀ r ∈ gs.trans, d.posNode r.pos.sender r.pos.epoch r.pos.idx = idDel ↔ r.pos = p0 :=
      fun r hr => ⟨fun hid => by
        have hrec := (hrel.h_trans_nodes r hr).2.2.1; rw [hid] at hrec
        exact Option.some.inj (hrec.symm.trans hr0_rec) ▸ hr0_pos, fun hp => by rw [hp]⟩
    have hid_mem_b0 : idDel ∈ bucketIds gs d p0.sender k0 :=
      List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0_mem, by
        rw [hr0_pos, beq_self_eq_true, Bool.true_and, decide_eq_true hr0_wk]⟩, hidDel_eq⟩
    have hbucket_del : ∀ Q k, bucketIds (gs.delete p0) d' Q k =
        (bucketIds gs d Q k).filter (fun x => decide (x ≠ idDel)) := fun Q k => by
      unfold bucketIds; dsimp only [GameState.delete, d']; rw [List.filter_comm, List.filter_map]
      set L := gs.trans.filter (fun r => (r.pos.sender == Q) &&
        decide (spkWireKeyVal ℓ r.ct = some k))
      rw [show L.filter (fun r => r.pos != p0) =
          L.filter (fun r => decide (d.posNode r.pos.sender r.pos.epoch r.pos.idx ≠ idDel)) from
        List.filter_congr fun r hr => by
          have hiff := hid_iff_pos r (List.mem_filter.mp hr).1
          by_cases hp : r.pos = p0
          · simp [hp, idDel]
          · simp [hp, show d.posNode r.pos.sender r.pos.epoch r.pos.idx ≠ idDel from fun h => hp (hiff.mp h)]]
      exact List.map_congr_left fun r hr => updPosTbl_ne d.posNode p0 r.pos 0 fun hp => by
        have h2 := (List.mem_filter.mp hr).2
        rw [(hid_iff_pos r (List.mem_filter.mp (List.mem_filter.mp hr).1).1).mpr hp] at h2; simp at h2
    have hflt_other : ∀ {Q k}, ¬ (Q = p0.sender ∧ k = k0) →
        (bucketIds gs d Q k).filter (fun x => decide (x ≠ idDel)) = bucketIds gs d Q k := fun hqk =>
      List.filter_eq_self.mpr fun x hx => decide_eq_true fun h => by
        obtain ⟨r₁, _, hrec₁, hs₁, hk₁⟩ := hrel.bucketIds_party_key (h ▸ hx)
        cases Option.some.inj (hrec₁.symm.trans hr0_rec)
        exact hqk ⟨hs₁.symm.trans (congrArg Pos.sender hr0_pos), hk₁.symm⟩
    obtain ⟨hunl_hd, hunl_cl⟩ := chainLinks_unlink (hrel.h_chain p0.sender k0)
      (hrel.bucketIds_nodup p0.sender k0) (hrel.bucketIds_pos p0.sender k0) hid_mem_b0
    refine { hrel with
      h_pos_trans := fun r hr => hrel.h_pos_trans r (List.mem_of_mem_filter hr)
      h_pos_chall := fun p hp => hrel.h_pos_chall p (List.mem_of_mem_filter hp)
      h_pos_comp := fun p hp => hrel.h_pos_comp p (List.mem_of_mem_filter hp)
      h_trans_nodup := by
        change ((gs.trans.filter ((fun x => x != p0) ∘ Record.pos)).map Record.pos).Nodup
        rw [← List.filter_map]; exact hrel.h_trans_nodup.filter _
      h_chall_nodup := hrel.h_chall_nodup.filter _
      h_posNode_zero_iff := fun p => by
        dsimp only [d', GameState.delete]
        by_cases hp : p = p0
        · subst hp; rw [updPosTbl_self]
          exact ⟨fun _ r hr => bne_iff_ne.mp (List.mem_filter.mp hr).2, fun _ => rfl⟩
        · rw [updPosTbl_ne _ _ _ _ hp, hrel.h_posNode_zero_iff p]
          exact ⟨fun hall r hr => hall r (List.mem_filter.mp hr).1,
            fun hall r hr => if hrp : r.pos = p0 then hrp ▸ Ne.symm hp
              else hall r (List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr hrp⟩)⟩
      h_trans_nodes := fun r hr => by
        dsimp only [d', GameState.delete] at hr ⊢
        rcases List.mem_filter.mp hr with ⟨hm, hne_b⟩
        rw [updPosTbl_ne _ _ _ _ (bne_iff_ne.mp hne_b)]; exact hrel.h_trans_nodes r hm
      h_head := fun Q k => by
        rw [hbucket_del Q k]; dsimp only [d', updTbl1]
        by_cases hqk : Q = p0.sender ∧ k = k0
        · rcases hqk with ⟨rfl, rfl⟩; rw [updParty_self]; simp only [↓reduceIte]
          rw [hrel.h_head p0.sender k0]; exact hunl_hd
        · rw [hflt_other hqk]
          by_cases hq : Q = p0.sender
          · subst hq; rw [updParty_self]; simp [show k ≠ k0 from fun h => hqk ⟨rfl, h⟩, hrel.h_head]
          · rw [updParty_ne _ _ hq, hrel.h_head]
      h_chain := fun Q k => by
        rw [hbucket_del Q k]; dsimp only [d']
        by_cases hqk : Q = p0.sender ∧ k = k0
        · rcases hqk with ⟨rfl, rfl⟩; exact hunl_cl
        · rw [hflt_other hqk]
          obtain ⟨hp_mem, hn_mem⟩ := (hrel.h_chain p0.sender k0).mem_prev_next hid_mem_b0
          refine (hrel.h_chain Q k).congr fun x hx => ?_
          have hx0 : x ≠ 0 := Nat.ne_of_gt (hrel.bucketIds_pos Q k x hx)
          have hx_ne_p : x ≠ d.nodePrev idDel :=
            hp_mem.elim (· ▸ hx0) fun hm heq => bucketIds_disj hrel hqk hx (heq ▸ hm)
          have hx_ne_n : x ≠ d.nodeNext idDel :=
            hn_mem.elim (· ▸ hx0) fun hm heq => bucketIds_disj hrel hqk hx (heq ▸ hm)
          exact ⟨by by_cases hn0 : d.nodeNext idDel = 0 <;> simp [dllUnlinkPrev, hn0, hx_ne_n],
            by by_cases hp0 : d.nodePrev idDel = 0 <;> simp [dllUnlinkNext, hp0, hx_ne_p]⟩
      h_challTbl := hchall_tbl, h_challCount := hchall_cnt, h_compTbl := hcomp_tbl
      h_uncompCount := fun Q => by
        dsimp only [d', GameState.delete]
        have hcc : (gs.trans.filter (fun r => r.pos != p0)).countP
              (fun r => (r.pos.sender == Q) && !(gs.comp.filter (fun q => q != p0)).contains r.pos) =
            (gs.trans.filter (fun r => r.pos != p0)).countP
              (fun r => (r.pos.sender == Q) && !gs.comp.contains r.pos) :=
          List.countP_congr fun r hr => by
            simp [List.mem_filter, bne_iff_ne, bne_iff_ne.mp (List.mem_filter.mp hr).2]
        rw [hcc, countP_filter_key_ne Record.pos hrel.h_trans_nodup p0]
        have hfind : gs.trans.find? (fun r => r.pos == p0) = some r0 := by
          cases hfd : gs.trans.find? (fun r => r.pos == p0) with
          | none =>
            have := List.find?_eq_none.mp hfd r0 hr0_mem
            rw [hr0_pos, beq_self_eq_true] at this; exact absurd rfl this
          | some r1 =>
            have hr1_mem := List.mem_of_find?_eq_some hfd
            have hr1_pos : r1.pos = p0 :=
              beq_iff_eq.mp (List.find?_some (p := fun (r : Record (Plain ℓ) Bytes) => r.pos == p0) hfd)
            have hrec1 := (hrel.h_trans_nodes r1 hr1_mem).2.2.1
            rw [(hid_iff_pos r1 hr1_mem).mpr hr1_pos] at hrec1
            exact congrArg some (Option.some.inj (hrec1.symm.trans hr0_rec))
        rw [hfind]; dsimp only; rw [hr0_pos, hrel.h_compTbl p0]
        cases gs.comp.contains p0
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
          by_cases hq : Q = p0.sender
          · subst hq; simp [hrel.h_uncompCount]
          · rw [updParty_ne _ _ hq, hrel.h_uncompCount Q, beq_eq_false_iff_ne.mpr (Ne.symm hq)]; simp
        · simp [hrel.h_uncompCount] }

theorem tier2GsRel_accept_preserves {gs : GS} {d : TG} (hrel : Rel gs d) (P : Party)
    (st' : GhostState Bytes) (p0 : Pos) : Rel (gs.accept P st' p0) (d.accept P st' p0) := by
  have hdel := tier2GsRel_delete_preserves hrel p0
  have hep_le : ∀ Q : Party, (gs.delete p0).epoch Q ≤
      Function.update (gs.delete p0).epoch P (max ((gs.delete p0).epoch P) p0.epoch) Q := fun Q => by
    by_cases hq : Q = P
    · subst hq; rw [Function.update_self]; exact Nat.le_max_left _ _
    · rw [Function.update_of_ne hq]
  refine { hdel with
    h_st := by dsimp only [Tier2Gs.accept, GameState.accept]; rw [hdel.h_st, updParty_eq_update]
    h_epoch := by dsimp only [Tier2Gs.accept, GameState.accept]; rw [hdel.h_epoch, updParty_eq_update]
    h_maxAcc := by
      dsimp only [Tier2Gs.accept, GameState.accept]; funext Q t
      by_cases hq : Q = P
      · subst hq; simp only [updTbl1, updParty_self]
        by_cases ht : t = p0.epoch <;> simp [ht, hdel.h_maxAcc]
      · simp [updTbl1, hq, hdel.h_maxAcc]
    h_pos_trans := fun r hr => posBound_mono_epoch hep_le (fun _ _ => rfl) (hdel.h_pos_trans r hr)
    h_pos_chall := fun p hp => posBound_mono_epoch hep_le (fun _ _ => rfl) (hdel.h_pos_chall p hp)
    h_pos_comp := fun p hp => posBound_mono_epoch hep_le (fun _ _ => rfl) (hdel.h_pos_comp p hp) }

end Tier2Rel

/-! ## `Hop2TblRel` invariant -/

section Hop2Tbl

variable {Pt : Type}
local notation "HTbl" => ℕ → ℕ → Option (BitVec 256)

@[expose] def hop2TblGet (encT : Pt → PublicKey) (tbl : HTbl) (t : ℕ) (Q : Pt) : Option (BitVec 256) :=
  tbl t (ptKeyVal encT Q)

@[expose] def hop2TblSet (encT : Pt → PublicKey) (tbl : HTbl) (t0 : ℕ) (Q0 : Pt) (v : BitVec 256) :
    HTbl :=
  fun t k => if t = t0 then (if k = ptKeyVal encT Q0 then some v else tbl t k) else tbl t k

/-- Simulation relation between an association list `L` and its 2D table counterpart `tbl`. -/
@[expose] def Hop2TblRel [DecidableEq Pt] (encT : Pt → PublicKey)
    (L : List ((ℕ × Pt) × BitVec 256)) (tbl : HTbl) : Prop :=
  ∀ (t : ℕ) (Q : Pt), hop2TblGet encT tbl t Q = L.lookup (t, Q)

theorem hop2TblRel_nil [DecidableEq Pt] (encT : Pt → PublicKey) :
    Hop2TblRel encT [] (fun _ _ => none) := fun _ _ => rfl

theorem hop2TblRel_cons [DecidableEq Pt] {encT : Pt → PublicKey} (hinj : Function.Injective encT)
    {L : List ((ℕ × Pt) × BitVec 256)} {tbl : HTbl} (hrel : Hop2TblRel encT L tbl)
    (t0 : ℕ) (Q0 : Pt) (v : BitVec 256) :
    Hop2TblRel encT (((t0, Q0), v) :: L) (hop2TblSet encT tbl t0 Q0 v) := fun t Q => by
  unfold hop2TblGet hop2TblSet; rw [List.lookup_cons]
  by_cases ht : t = t0
  · subst ht; by_cases hq : Q = Q0
    · subst hq; simp
    · simp only [↓reduceIte, show ptKeyVal encT Q ≠ ptKeyVal encT Q0 from
        fun hk => hq (ptKeyVal_injective hinj hk),
        beq_eq_false_iff_ne.mpr fun h => hq (Prod.mk.inj h).2]
      exact hrel t Q
  · simp only [ht, ↓reduceIte, beq_eq_false_iff_ne.mpr fun h => ht (Prod.mk.inj h).1]
    exact hrel t Q

end Hop2Tbl

end Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs
