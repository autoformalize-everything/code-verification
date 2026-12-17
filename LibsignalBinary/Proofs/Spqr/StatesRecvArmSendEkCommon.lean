/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` `SendEk` Word-Chain & `MessageOwn` Infrastructure

Word-chain decompositions and `MessageOwn` tag splitters used by
`StatesRecvArmSendEkAux`, `StatesRecvArmEkSentCt1Aux`, and
`Cli.LinkSpqrPanicsEkCt2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails ptsTo ptsToU8 ptsToU64 Reaches
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open CryptoVerification.LibsignalSpqrV1 (Chunk Message spqrPolyApi)
open LibsignalBinary.Proofs.Spqr.Defs (ChunkOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  bs_split words64_split_8 bs_words1 bs_words4 ptsTo_merge_off
  reaches_pure_focus
)

/-! ## 1. Word Bundles -/

structure Words8 where
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  w5 : BitVec 64
  w6 : BitVec 64
  w7 : BitVec 64

@[expose] def Words8.toBytes (c : Words8) : List (BitVec 8) :=
  leBytes64 c.w0 ++ (leBytes64 c.w1 ++ (leBytes64 c.w2 ++ (leBytes64 c.w3 ++
    (leBytes64 c.w4 ++ (leBytes64 c.w5 ++ (leBytes64 c.w6 ++ leBytes64 c.w7))))))

@[simp] theorem Words8.toBytes_length (c : Words8) : c.toBytes.length = 64 := by
  dsimp only [Words8.toBytes]; simp

theorem bs_words8 {bs : List (BitVec 8)} (h : bs.length = 64) :
    ∃ c : Words8, bs = c.toBytes := by
  rcases words64_split_8 (n := 56) h with ⟨w0, r1, hr1, rfl⟩
  rcases words64_split_8 (n := 48) hr1 with ⟨w1, r2, hr2, rfl⟩
  rcases words64_split_8 (n := 40) hr2 with ⟨w2, r3, hr3, rfl⟩
  rcases words64_split_8 (n := 32) hr3 with ⟨w3, r4, hr4, rfl⟩
  rcases bs_words4 hr4 with ⟨w4, w5, w6, w7, rfl⟩
  exact ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, rfl⟩

theorem bs_words2 {bs : List (BitVec 8)} (h : bs.length = 16) :
    ∃ w0 w1 : BitVec 64, bs = leBytes64 w0 ++ leBytes64 w1 := by
  rcases words64_split_8 (n := 8) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words1 hr1 with ⟨w1, rfl⟩
  exact ⟨w0, w1, rfl⟩

theorem bs_words3 {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ w0 w1 w2 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) := by
  rcases words64_split_8 (n := 16) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words2 hr1 with ⟨w1, w2, rfl⟩
  exact ⟨w0, w1, w2, rfl⟩

theorem bs_words6 {bs : List (BitVec 8)} (h : bs.length = 48) :
    ∃ w0 w1 w2 w3 w4 w5 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ leBytes64 w5)))) := by
  rcases bs_split (n1 := 24) (n2 := 24) h with ⟨b1, b2, h1, h2, rfl⟩
  rcases bs_words3 h1 with ⟨w0, w1, w2, rfl⟩
  rcases bs_words3 h2 with ⟨w3, w4, w5, rfl⟩
  exact ⟨w0, w1, w2, w3, w4, w5, by simp [List.append_assoc]⟩

theorem bs_words7 {bs : List (BitVec 8)} (h : bs.length = 56) :
    ∃ w0 w1 w2 w3 w4 w5 w6 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6))))) := by
  rcases words64_split_8 (n := 48) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words6 hr1 with ⟨w1, w2, w3, w4, w5, w6, rfl⟩
  exact ⟨w0, w1, w2, w3, w4, w5, w6, rfl⟩

structure Words50 where
  b0 : Words8
  b1 : Words8
  b2 : Words8
  b3 : Words8
  b4 : Words8
  b5 : Words8
  w0 : BitVec 64
  w1 : BitVec 64

@[expose] def Words50.toBytes (c : Words50) : List (BitVec 8) :=
  c.b0.toBytes ++ (c.b1.toBytes ++ (c.b2.toBytes ++ (c.b3.toBytes ++
    (c.b4.toBytes ++ (c.b5.toBytes ++ (leBytes64 c.w0 ++ leBytes64 c.w1))))))

@[simp] theorem Words50.toBytes_length (c : Words50) : c.toBytes.length = 400 := by
  dsimp only [Words50.toBytes]; simp

theorem bs_words50 {bs : List (BitVec 8)} (h : bs.length = 400) :
    ∃ c : Words50, bs = c.toBytes := by
  rcases bs_split (n1 := 64) (n2 := 336) h with ⟨x0, r0, hx0, hr0, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 272) hr0 with ⟨x1, r1, hx1, hr1, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 208) hr1 with ⟨x2, r2, hx2, hr2, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 144) hr2 with ⟨x3, r3, hx3, hr3, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 80) hr3 with ⟨x4, r4, hx4, hr4, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 16) hr4 with ⟨x5, r5, hx5, hr5, rfl⟩
  rcases bs_words8 hx0 with ⟨b0, rfl⟩
  rcases bs_words8 hx1 with ⟨b1, rfl⟩
  rcases bs_words8 hx2 with ⟨b2, rfl⟩
  rcases bs_words8 hx3 with ⟨b3, rfl⟩
  rcases bs_words8 hx4 with ⟨b4, rfl⟩
  rcases bs_words8 hx5 with ⟨b5, rfl⟩
  rcases bs_words2 hr5 with ⟨w0, w1, rfl⟩
  exact ⟨⟨b0, b1, b2, b3, b4, b5, w0, w1⟩, rfl⟩

structure Words53 where
  b0 : Words8
  b1 : Words8
  b2 : Words8
  b3 : Words8
  b4 : Words8
  b5 : Words8
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64

@[expose] def Words53.toBytes (c : Words53) : List (BitVec 8) :=
  c.b0.toBytes ++ (c.b1.toBytes ++ (c.b2.toBytes ++ (c.b3.toBytes ++ (c.b4.toBytes ++
    (c.b5.toBytes ++ (leBytes64 c.w0 ++ (leBytes64 c.w1 ++
      (leBytes64 c.w2 ++ (leBytes64 c.w3 ++ leBytes64 c.w4)))))))))

@[simp] theorem Words53.toBytes_length (c : Words53) : c.toBytes.length = 424 := by
  dsimp only [Words53.toBytes]; simp

theorem bs_words53 {bs : List (BitVec 8)} (h : bs.length = 424) :
    ∃ c : Words53, bs = c.toBytes := by
  rcases bs_split (n1 := 400) (n2 := 24) h with ⟨x0, r0, hx0, hr0, rfl⟩
  rcases bs_words50 hx0 with ⟨p, rfl⟩
  rcases bs_words3 hr0 with ⟨w2, w3, w4, rfl⟩
  exact ⟨⟨p.b0, p.b1, p.b2, p.b3, p.b4, p.b5, p.w0, p.w1, w2, w3, w4⟩,
    by simp [Words50.toBytes, Words53.toBytes, List.append_assoc]⟩

structure Words63 where
  b0 : Words8
  b1 : Words8
  b2 : Words8
  b3 : Words8
  b4 : Words8
  b5 : Words8
  b6 : Words8
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  w5 : BitVec 64
  w6 : BitVec 64

@[expose] def Words63.toBytes (c : Words63) : List (BitVec 8) :=
  c.b0.toBytes ++ (c.b1.toBytes ++ (c.b2.toBytes ++ (c.b3.toBytes ++ (c.b4.toBytes ++
    (c.b5.toBytes ++ (c.b6.toBytes ++ (leBytes64 c.w0 ++ (leBytes64 c.w1 ++
      (leBytes64 c.w2 ++ (leBytes64 c.w3 ++ (leBytes64 c.w4 ++
        (leBytes64 c.w5 ++ leBytes64 c.w6))))))))))))

@[simp] theorem Words63.toBytes_length (c : Words63) : c.toBytes.length = 504 := by
  dsimp only [Words63.toBytes]; simp

/-! ## 2. Spatial Combinators & `MessageOwn` Splitters -/

theorem reaches_pure_in (φ : Prop) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc rest post)
    (hperm : Pall ⊢ ⌜φ⌝ ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post :=
  reaches_pure_focus hk hperm

theorem reaches_merge_ptsTo_off {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o1 o2 : Nat) (b1 b2 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (ho : o1 + b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc
      (ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) ∗ rest) post)
    (hperm : Pall ⊢ ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full b2 ∗ rest := by
        sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  rw [← sepConj_assoc, ptsTo_merge_off base o1 o2 b1 b2 ho h64]
  exact hk

theorem reaches_msg_epoch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    {post : BitVec 64 → SepProp}
    (hk : ∀ Hmsg : SepProp,
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ Hmsg ⊢ MessageOwn msgPtr dqMsg msg) →
      Reaches onExit pc (ptsToU64 msgPtr dqMsg msg.epoch ∗ Hmsg ∗ rest) post)
    (hperm : Pall ⊢ MessageOwn msgPtr dqMsg msg ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  unfold MessageOwn
  refine reaches_pure_in (msgPtr.toNat + 0x30 ≤ 2 ^ 64) fun hbnd => ?_
  exact Reaches.mono_pre (by sep_perm) (hk _ (pure_sepConj_intro_left hbnd Entails.rfl))

private theorem msg_open_ct2 (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) :
    MessageOwn msgPtr dqMsg msg ⊢
      ∃ₛ (tag : BitVec 8) (Hrest : SepProp),
        ⌜(ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ⊢
            MessageOwn msgPtr dqMsg msg) ∧
          ((∃ c, msg.payload = .ct2 c ∧ tag = 6#8 ∧
              ∃ Hc, Hrest = (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc)) ∨
           ((∀ c, msg.payload ≠ .ct2 c) ∧
              ((BitVec.zeroExtend 64 tag).truncate 32 == 6#32) = false))⌝ ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest := by
  let Goal := ∃ₛ (tag : BitVec 8) (Hrest : SepProp),
    ⌜(ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ⊢
        MessageOwn msgPtr dqMsg msg) ∧
      ((∃ c, msg.payload = .ct2 c ∧ tag = 6#8 ∧
          ∃ Hc, Hrest = (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc)) ∨
       ((∀ c, msg.payload ≠ .ct2 c) ∧
          ((BitVec.zeroExtend 64 tag).truncate 32 == 6#32) = false))⌝ ∗
    ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest
  change MessageOwn msgPtr dqMsg msg ⊢ Goal
  unfold MessageOwn
  apply pure_sepConj_elim_left; intro hbnd
  have hTail : ∀ (t : BitVec 8), ((BitVec.zeroExtend 64 t).truncate 32 == 6#32) = false →
      (∀ c, msg.payload ≠ .ct2 c) →
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ tl : List (BitVec 8), ⌜tl.length = 39⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg tl) ⊢
        MessageOwn msgPtr dqMsg msg) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ tl : List (BitVec 8), ⌜tl.length = 39⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg tl) ⊢ Goal := by
    intro t ht hne hrec
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro tl
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro htl; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ t)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg tl))
    refine pure_sepConj_intro_left ⟨?_, Or.inr ⟨hne, ht⟩⟩ (by sep_perm)
    refine Entails.trans (sepConj_mono_right _ ?_) hrec
    refine Entails.trans ?_ (sepExists_intro _ tl)
    exact pure_sepConj_intro_left htl Entails.rfl
  have hChunk : ∀ (t : BitVec 8) (c : Chunk),
      ((BitVec.zeroExtend 64 t).truncate 32 == 6#32) = false →
      (∀ c', msg.payload ≠ .ct2 c') →
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢
        MessageOwn msgPtr dqMsg msg) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ Goal := by
    intro t c ht hne hrec
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ t)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨?_, Or.inr ⟨hne, ht⟩⟩ (by sep_perm)
    refine Entails.trans (sepConj_mono_right _ ?_) hrec
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 Entails.rfl
  cases hp : msg.payload with
  | none =>
    exact hTail 0#8 rfl (by simp [hp])
      (by unfold MessageOwn; simp only [hp]; exact pure_sepConj_intro_left hbnd Entails.rfl)
  | ct1Ack _ =>
    exact hTail 4#8 rfl (by simp [hp])
      (by unfold MessageOwn; simp only [hp]; exact pure_sepConj_intro_left hbnd Entails.rfl)
  | hdr c =>
    exact hChunk 1#8 c rfl (by simp [hp])
      (by unfold MessageOwn; simp only [hp]; exact pure_sepConj_intro_left hbnd Entails.rfl)
  | ek c =>
    exact hChunk 2#8 c rfl (by simp [hp])
      (by unfold MessageOwn; simp only [hp]; exact pure_sepConj_intro_left hbnd Entails.rfl)
  | ekCt1Ack c =>
    exact hChunk 3#8 c rfl (by simp [hp])
      (by unfold MessageOwn; simp only [hp]; exact pure_sepConj_intro_left hbnd Entails.rfl)
  | ct1 c =>
    exact hChunk 5#8 c rfl (by simp [hp])
      (by unfold MessageOwn; simp only [hp]; exact pure_sepConj_intro_left hbnd Entails.rfl)
  | ct2 c =>
    dsimp only; rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01; dsimp only [Goal]
    let Hc := ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
    refine Entails.trans ?_ (sepExists_intro _ 6#8)
    refine Entails.trans ?_ (sepExists_intro _ (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc))
    refine pure_sepConj_intro_left ⟨?_, Or.inl ⟨c, hp, rfl, Hc, rfl⟩⟩
      (by dsimp only [Hc]; sep_perm)
    unfold MessageOwn; simp only [hp]
    refine pure_sepConj_intro_left hbnd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 (by dsimp only [Hc]; sep_perm)

theorem reaches_msg_ct2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    {post : BitVec 64 → SepProp}
    (hct2 : ∀ (chunk : Chunk) (Hrest : SepProp),
      msg.payload = .ct2 chunk →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
        ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ Hrest ⊢ MessageOwn msgPtr dqMsg msg) →
      Reaches onExit pc
        (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ Hrest ∗ rest) post)
    (hother : ∀ (tag : BitVec 8) (Hrest : SepProp),
      ((BitVec.zeroExtend 64 tag).truncate 32 == 6#32) = false →
      (∀ c, msg.payload ≠ .ct2 c) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ⊢
        MessageOwn msgPtr dqMsg msg) →
      Reaches onExit pc
        (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗
          Hrest ∗ rest) post)
    (hperm : Pall ⊢ MessageOwn msgPtr dqMsg msg ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre
    (Entails.trans hperm (sepConj_mono (msg_open_ct2 msgPtr dqMsg msg) Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro tag
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro Hrest
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hrec, hcases⟩ => ?_
  rcases hcases with ⟨c, hp, rfl, Hc, rfl⟩ | ⟨hne2, hb6⟩
  · exact Reaches.mono_pre (by sep_perm) (hct2 c Hc hp (by simpa [sepConj_assoc] using hrec))
  · exact Reaches.mono_pre (by sep_perm) (hother tag Hrest hb6 hne2 hrec)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon
