/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import Symbolic.Specifications.Concrete.SessionRecordDecidable
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# Session-Record Encoding Injectivity

Proves `recordBytes_injective` (equal `recordBytes` encodings imply equal `normPending` records),
derives `keyInRecord_of_recordBytes_eq`, and proves `decodeRecordBytes?_eq_none_iff`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

cref_open

section RecordBytes

open DY.Libsignal.Refinement (PbValue encodeField)

/-- Normalizes each pending pre-key pair `p` of `s` to `(p.1 ++ p.2, [])`. -/
@[expose] def normPendingS (s : SessionRec) : SessionRec :=
  { s with
    pendingPreKey := s.pendingPreKey.map fun p => (p.1 ++ p.2, [])
    pendingKyberPreKey := s.pendingKyberPreKey.map fun p => (p.1 ++ p.2, []) }

/-- `normPendingS` on the current session of a record. -/
@[expose] def normPending (rec : RecordRec) : RecordRec :=
  { rec with current := normPendingS rec.current }

private def pbFields (l : List (Nat × PbValue)) : HwBytes :=
  l.flatMap fun p => encodeField p.1 0 0 p.2

private def PbOk (p : Nat × PbValue) : Prop :=
  match p.2 with | .varint _ | .bytes _ => True | .unknown _ _ => False

private def bytesFL (tag : Nat) (b : HwBytes) : List (Nat × PbValue) :=
  if b = [] then [] else [(tag, .bytes b)]

private def u32FL (tag : Nat) (v : BitVec 32) : List (Nat × PbValue) :=
  if v = 0 then [] else [(tag, .varint v.toNat)]

private def optFL {α : Type} (tag : Nat) (f : α → HwBytes) (o : Option α) :
    List (Nat × PbValue) :=
  (o.map fun x => [(tag, .bytes (f x))]).getD []

private def mapFL {α : Type} (tag : Nat) (f : α → HwBytes) (l : List α) :
    List (Nat × PbValue) :=
  l.map fun x => (tag, .bytes (f x))

private theorem pbFields_append (l₁ l₂ : List (Nat × PbValue)) :
    pbFields (l₁ ++ l₂) = pbFields l₁ ++ pbFields l₂ := List.flatMap_append

private theorem pbFields_bytesFL (tag : Nat) (b : HwBytes) :
    pbFields (bytesFL tag b) = bytesField tag b := by
  unfold bytesFL bytesField; split <;> simp [pbFields]

private theorem pbFields_u32FL (tag : Nat) (v : BitVec 32) :
    pbFields (u32FL tag v) = u32Field tag v := by
  unfold u32FL u32Field; split <;> simp [pbFields]

private theorem pbFields_optFL {α : Type} (tag : Nat) (f : α → HwBytes) (o : Option α) :
    pbFields (optFL tag f o) = (o.map fun x => msgField tag (f x)).getD [] := by
  cases o <;> simp [optFL, pbFields, msgField]

private theorem pbFields_mapFL {α : Type} (tag : Nat) (f : α → HwBytes) (l : List α) :
    pbFields (mapFL tag f l) = l.flatMap fun x => msgField tag (f x) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [mapFL, List.map_cons, pbFields, List.flatMap_cons, msgField]; congr 1

private theorem bytesFL_inj {tag : Nat} {b₁ b₂ : HwBytes}
    (h : bytesFL tag b₁ = bytesFL tag b₂) : b₁ = b₂ := by
  unfold bytesFL at h; by_cases h₁ : b₁ = [] <;> by_cases h₂ : b₂ = [] <;> simp_all

private theorem u32FL_inj {tag : Nat} {v₁ v₂ : BitVec 32}
    (h : u32FL tag v₁ = u32FL tag v₂) : v₁ = v₂ := by
  unfold u32FL at h
  by_cases h₁ : v₁ = 0 <;> by_cases h₂ : v₂ = 0 <;> simp_all
  exact BitVec.eq_of_toNat_eq h

private theorem optFL_map_eq {α : Type} {tag : Nat} {f : α → HwBytes} {o₁ o₂ : Option α}
    (h : optFL tag f o₁ = optFL tag f o₂) : o₁.map f = o₂.map f := by
  cases o₁ <;> cases o₂ <;> simp_all [optFL]

private theorem optFL_inj {α : Type} {tag : Nat} {f : α → HwBytes}
    (hf : Function.Injective f) {o₁ o₂ : Option α}
    (h : optFL tag f o₁ = optFL tag f o₂) : o₁ = o₂ := by
  have hm := optFL_map_eq h; cases o₁ <;> cases o₂ <;> simp_all [hf.eq_iff]

private theorem mapFL_inj {α : Type} {tag : Nat} {f : α → HwBytes}
    (hf : Function.Injective f) : ∀ {l₁ l₂ : List α}, mapFL tag f l₁ = mapFL tag f l₂ → l₁ = l₂
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [mapFL, List.map_cons, List.cons.injEq, Prod.mk.injEq, PbValue.bytes.injEq,
      true_and] at h
    exact congrArg₂ List.cons (hf h.1) (mapFL_inj hf h.2)

private theorem pbOk_append {l₁ l₂ : List (Nat × PbValue)}
    (h₁ : ∀ x ∈ l₁, PbOk x) (h₂ : ∀ x ∈ l₂, PbOk x) : ∀ x ∈ l₁ ++ l₂, PbOk x :=
  fun x hx => (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

private theorem pbOk_bytesFL (tag : Nat) (b : HwBytes) : ∀ x ∈ bytesFL tag b, PbOk x := by
  unfold bytesFL; split <;> simp [PbOk]

private theorem pbOk_u32FL (tag : Nat) (v : BitVec 32) : ∀ x ∈ u32FL tag v, PbOk x := by
  unfold u32FL; split <;> simp [PbOk]

private theorem pbOk_optFL {α : Type} (tag : Nat) (f : α → HwBytes) (o : Option α) :
    ∀ x ∈ optFL tag f o, PbOk x := by
  cases o <;> simp [optFL, PbOk]

private theorem pbOk_mapFL {α : Type} (tag : Nat) (f : α → HwBytes) (l : List α) :
    ∀ x ∈ mapFL tag f l, PbOk x := fun x hx => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; trivial

private theorem filter_bytesFL {tag t : Nat} (b : HwBytes) :
    (bytesFL tag b).filter (·.1 == t) = if tag == t then bytesFL tag b else [] := by
  unfold bytesFL; split <;> by_cases h : (tag == t) = true <;> simp [h]

private theorem filter_u32FL {tag t : Nat} (v : BitVec 32) :
    (u32FL tag v).filter (·.1 == t) = if tag == t then u32FL tag v else [] := by
  unfold u32FL; split <;> by_cases h : (tag == t) = true <;> simp [h]

private theorem filter_optFL {α : Type} {tag t : Nat} (f : α → HwBytes) (o : Option α) :
    (optFL tag f o).filter (·.1 == t) = if tag == t then optFL tag f o else [] := by
  cases o <;> by_cases h : (tag == t) = true <;> simp [optFL, h]

private theorem filter_mapFL {α : Type} {tag t : Nat} (f : α → HwBytes) (l : List α) :
    (mapFL tag f l).filter (·.1 == t) = if tag == t then mapFL tag f l else [] := by
  by_cases h : (tag == t) = true
  · simp only [h, ↓reduceIte]
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [mapFL, List.map_cons, List.filter_cons, h, ↓reduceIte] at ih ⊢; rw [ih]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [mapFL, List.map_cons, List.filter_cons, h] at ih ⊢; exact ih

private theorem pairKey_injective {t₂ : Nat} (hne : (1 == t₂) = false) (hne' : (t₂ == 1) = false)
    {k₁ k₂ : BitVec 32 × List (BitVec 8)}
    (h : u32Field 1 k₁.1 ++ bytesField t₂ k₁.2 = u32Field 1 k₂.1 ++ bytesField t₂ k₂.2) :
    k₁ = k₂ := by
  let F (k : BitVec 32 × List (BitVec 8)) := u32FL 1 k.1 ++ bytesFL t₂ k.2
  have h2 := _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.pbFields_inj
    (pbOk_append (pbOk_u32FL 1 k₁.1) (pbOk_bytesFL t₂ k₁.2))
    (pbOk_append (pbOk_u32FL 1 k₂.1) (pbOk_bytesFL t₂ k₂.2))
    (by change pbFields (F k₁) = pbFields (F k₂)
        rw [pbFields_append, pbFields_append, pbFields_u32FL, pbFields_bytesFL,
          pbFields_u32FL, pbFields_bytesFL, h])
  have hf1 := congrArg (List.filter (·.1 == 1)) h2
  have hf2 := congrArg (List.filter (·.1 == t₂)) h2
  simp [List.filter_append, filter_u32FL, filter_bytesFL, hne, hne'] at hf1 hf2
  exact Prod.ext (u32FL_inj hf1) (bytesFL_inj hf2)

private def chainFields (c : ChainRec) : List (Nat × PbValue) :=
  bytesFL 1 c.senderRatchetKey ++ bytesFL 2 c.senderRatchetKeyPrivate ++
  optFL 3 (fun k => u32Field 1 k.1 ++ bytesField 2 k.2) c.chainKey ++
  mapFL 4 (fun k => u32Field 1 k.1 ++ bytesField 5 k.2) c.messageKeys

private theorem chainBytes_injective : Function.Injective chainBytes := by
  intro c₁ c₂ h
  have hpb : ∀ c, pbFields (chainFields c) = chainBytes c := fun c => by
    simp only [chainFields, chainBytes, pbFields_append, pbFields_bytesFL,
      pbFields_optFL, pbFields_mapFL]
  have hok : ∀ c, ∀ x ∈ chainFields c, PbOk x := fun c =>
    pbOk_append (pbOk_append (pbOk_append (pbOk_bytesFL _ _) (pbOk_bytesFL _ _))
      (pbOk_optFL _ _ _)) (pbOk_mapFL _ _ _)
  have h2 := _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.pbFields_inj
    (hok c₁) (hok c₂) ((hpb c₁).trans (h.trans (hpb c₂).symm))
  have hf (t : Nat) := congrArg (List.filter (·.1 == t)) h2
  have hf1 := hf 1; have hf2 := hf 2; have hf3 := hf 3; have hf4 := hf 4
  simp [chainFields, List.filter_append, filter_bytesFL, filter_optFL, filter_mapFL]
    at hf1 hf2 hf3 hf4
  cases c₁; cases c₂; simp only [ChainRec.mk.injEq]
  exact ⟨bytesFL_inj hf1, bytesFL_inj hf2,
    optFL_inj (fun _ _ => pairKey_injective rfl rfl) hf3,
    mapFL_inj (fun _ _ => pairKey_injective rfl rfl) hf4⟩

private def sessionBytes (s : SessionRec) : HwBytes :=
  u32Field 1 s.sessionVersion ++ bytesField 2 s.localIdentityPublic ++
  bytesField 3 s.remoteIdentityPublic ++ bytesField 4 s.rootKey ++
  u32Field 5 s.previousCounter ++ ((s.senderChain.map (msgField 6 ∘ chainBytes)).getD []) ++
  s.receiverChains.flatMap (msgField 7 ∘ chainBytes) ++
  ((s.pendingPreKey.map fun p => msgField 9 (p.1 ++ p.2)).getD []) ++
  u32Field 10 s.remoteRegistrationId ++ u32Field 11 s.localRegistrationId ++
  bytesField 13 s.aliceBaseKey ++
  ((s.pendingKyberPreKey.map fun p => msgField 14 (p.1 ++ p.2)).getD []) ++
  bytesField 15 s.pqRatchetState

private def sessionFields (s : SessionRec) : List (Nat × PbValue) :=
  u32FL 1 s.sessionVersion ++ bytesFL 2 s.localIdentityPublic ++
  bytesFL 3 s.remoteIdentityPublic ++ bytesFL 4 s.rootKey ++
  u32FL 5 s.previousCounter ++ optFL 6 chainBytes s.senderChain ++
  mapFL 7 chainBytes s.receiverChains ++
  optFL 9 (fun p => p.1 ++ p.2) s.pendingPreKey ++
  u32FL 10 s.remoteRegistrationId ++ u32FL 11 s.localRegistrationId ++
  bytesFL 13 s.aliceBaseKey ++
  optFL 14 (fun p => p.1 ++ p.2) s.pendingKyberPreKey ++
  bytesFL 15 s.pqRatchetState

private theorem sessionBytes_injective {s₁ s₂ : SessionRec}
    (h : sessionBytes s₁ = sessionBytes s₂) : normPendingS s₁ = normPendingS s₂ := by
  have hpb : ∀ s, pbFields (sessionFields s) = sessionBytes s := fun s => by
    simp only [sessionFields, sessionBytes, pbFields_append, pbFields_u32FL,
      pbFields_bytesFL, pbFields_optFL, pbFields_mapFL, Function.comp_def]
  have hok : ∀ s, ∀ x ∈ sessionFields s, PbOk x := fun s => by
    unfold sessionFields; repeat apply pbOk_append
    all_goals first
      | exact pbOk_u32FL _ _ | exact pbOk_bytesFL _ _
      | exact pbOk_optFL _ _ _ | exact pbOk_mapFL _ _ _
  have h2 := _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.pbFields_inj
    (hok s₁) (hok s₂) ((hpb s₁).trans (h.trans (hpb s₂).symm))
  have hf (t : Nat) := congrArg (List.filter (·.1 == t)) h2
  have hf1 := hf 1; have hf2 := hf 2; have hf3 := hf 3; have hf4 := hf 4; have hf5 := hf 5
  have hf6 := hf 6; have hf7 := hf 7; have hf9 := hf 9; have hf10 := hf 10
  have hf11 := hf 11; have hf13 := hf 13; have hf14 := hf 14; have hf15 := hf 15
  simp [sessionFields, List.filter_append, filter_u32FL, filter_bytesFL, filter_optFL,
    filter_mapFL] at hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf9 hf10 hf11 hf13 hf14 hf15
  have hnorm : ∀ {o₁ o₂ : Option (HwBytes × HwBytes)},
      o₁.map (fun p => p.1 ++ p.2) = o₂.map (fun p => p.1 ++ p.2) →
      o₁.map (fun p => (p.1 ++ p.2, ([] : HwBytes))) =
      o₂.map (fun p => (p.1 ++ p.2, ([] : HwBytes))) := fun h => by
    simpa [Option.map_map, Function.comp_def] using
      congrArg (Option.map fun b => (b, ([] : HwBytes))) h
  cases s₁; cases s₂; simp only [normPendingS, SessionRec.mk.injEq]
  exact ⟨u32FL_inj hf1, bytesFL_inj hf2, bytesFL_inj hf3, bytesFL_inj hf4,
    u32FL_inj hf5, optFL_inj chainBytes_injective hf6, mapFL_inj chainBytes_injective hf7,
    hnorm (optFL_map_eq hf9), hnorm (optFL_map_eq hf14),
    u32FL_inj hf10, u32FL_inj hf11, bytesFL_inj hf13, bytesFL_inj hf15⟩

/-- `recordBytes` is injective up to `normPending`. -/
theorem recordBytes_injective {r₁ r₂ : RecordRec} (h : recordBytes r₁ = recordBytes r₂) :
    normPending r₁ = normPending r₂ := by
  let RF (rec : RecordRec) : List (Nat × PbValue) :=
    (1, .bytes (sessionBytes rec.current)) :: mapFL 2 id rec.previous
  have hpb : ∀ rec, pbFields (RF rec) = recordBytes rec := fun rec => by
    simp only [RF, pbFields, List.flatMap_cons, recordBytes, sessionBytes, msgField]
    exact congrArg _ (pbFields_mapFL 2 id rec.previous)
  have hok : ∀ rec, ∀ x ∈ RF rec, PbOk x := fun rec x hx =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ trivial) (pbOk_mapFL 2 id rec.previous x)
  have h2 := _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.pbFields_inj
    (hok r₁) (hok r₂) ((hpb r₁).trans (h.trans (hpb r₂).symm))
  simp only [RF, List.cons.injEq, Prod.mk.injEq, PbValue.bytes.injEq] at h2
  cases r₁; cases r₂; simp only [normPending, RecordRec.mk.injEq]
  exact ⟨sessionBytes_injective h2.1.2, mapFL_inj Function.injective_id h2.2⟩

/-- `KeyInRecord` transfers along equal `recordBytes`. -/
theorem keyInRecord_of_recordBytes_eq {r₁ r₂ : RecordRec} {k : HwBytes}
    (h : recordBytes r₁ = recordBytes r₂) (hk : KeyInRecord r₁ k) : KeyInRecord r₂ k := by
  change KeyInRecord (normPending r₁) k at hk
  change KeyInRecord (normPending r₂) k
  rwa [← recordBytes_injective h]

/-- `recordBytes` is invariant under `normPending`. -/
theorem recordBytes_normPending (rec : RecordRec) :
    recordBytes (normPending rec) = recordBytes rec := by
  obtain ⟨⟨_, _, _, _, _, _, _, pp, pk, _, _, _, _⟩, _⟩ := rec
  cases pp <;> cases pk <;> simp [recordBytes, normPending, normPendingS]

/-- `DY.Libsignal.Rust.decodeRecordBytes?` returns `none` iff `b` is outside the image of
`recordBytes`. -/
theorem decodeRecordBytes?_eq_none_iff (b : HwBytes) :
    DY.Libsignal.Rust.decodeRecordBytes? b = none ↔ ¬ ∃ r : RecordRec, b = recordBytes r := by
  constructor
  · rintro hd ⟨r, rfl⟩; rw [DY.Libsignal.Rust.decodeRecordBytes?_recordBytes] at hd; cases hd
  · intro h
    cases hd : DY.Libsignal.Rust.decodeRecordBytes? b with
    | none => rfl
    | some rr => exact absurd ⟨rr, DY.Libsignal.Rust.decodeRecordBytes?_sound hd⟩ h

end RecordBytes

end Symbolic.Swarm.CREF.TR
