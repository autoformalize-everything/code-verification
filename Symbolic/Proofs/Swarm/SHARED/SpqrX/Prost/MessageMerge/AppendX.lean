/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto

/-!
# Prefix-Stability and Delimited-Loop Lemmas for SPQR V1 Protobuf Decoding

Proves prefix-stability and error-overshoot properties (`ProtoPrefixStep`) for `LibsignalSpqrV1.Proto`
field and message decoders, relating an untruncated field-merge loop to slice-first
`Proto.mergeMessage` decoding.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3

open CryptoVerification.LibsignalSpqrV1 hiding WireType DecodeErr
open CryptoVerification.LibsignalSpqrV1.Proto

/-! ## `ProtoPrefixStep`: Prefix-Stability and Overshoot -/

/-- A parser `f : Bytes → Except DecodeErr (α × Bytes)` satisfies `ProtoPrefixStep` when:
1. (`ok_append`) If `f s = .ok (v, r')`, then `r'.length ≤ s.length` and
   `f (s ++ a) = .ok (v, r' ++ a)` for any trailing bytes `a`.
2. (`err_overshoot`) If `f s = .error e` fails on `s` alone, then it can only succeed on
   `s ++ a` (`f (s ++ a) = .ok (v, r)`) by reading past the end of `s` into `a`, leaving
   strictly fewer than `a.length` bytes (`r.length < a.length`). -/
structure ProtoPrefixStep {α : Type} (f : Bytes → Except DecodeErr (α × Bytes)) : Prop where
  ok_append : ∀ (s a : Bytes) (v : α) (r' : Bytes),
    f s = .ok (v, r') → r'.length ≤ s.length ∧ f (s ++ a) = .ok (v, r' ++ a)
  err_overshoot : ∀ (s a : Bytes) (e : DecodeErr) (v : α) (r : Bytes),
    f s = .error e → f (s ++ a) = .ok (v, r) → r.length < a.length

namespace ProtoPrefixStep

variable {α β : Type} {f : Bytes → Except DecodeErr (α × Bytes)}

theorem length_le (hf : ProtoPrefixStep f) {s : Bytes} {v : α} {r' : Bytes}
    (h : f s = .ok (v, r')) : r'.length ≤ s.length :=
  (hf.ok_append s [] v r' h).1

theorem append_eq_of_ok (hf : ProtoPrefixStep f) {s : Bytes} (a : Bytes) {v : α} {r' : Bytes}
    (h : f s = .ok (v, r')) : f (s ++ a) = .ok (v, r' ++ a) :=
  (hf.ok_append s a v r' h).2

/-- `ProtoPrefixStep` is closed under monadic bind. -/
theorem bind {g : α → Bytes → Except DecodeErr (β × Bytes)}
    (hf : ProtoPrefixStep f) (hg : ∀ x, ProtoPrefixStep (g x)) :
    ProtoPrefixStep (fun bs => do let (x, bs') ← f bs; g x bs') where
  ok_append s a y r'' h := by
    rcases hfs : f s with e | ⟨x, r'⟩
    · simp [hfs, Bind.bind, Except.bind] at h
    · simp only [hfs, Bind.bind, Except.bind] at h
      obtain ⟨hlen1, happ1⟩ := hf.ok_append s a x r' hfs
      obtain ⟨hlen2, happ2⟩ := (hg x).ok_append r' a y r'' h
      exact ⟨Nat.le_trans hlen2 hlen1, by simp [happ1, happ2, Bind.bind, Except.bind]⟩
  err_overshoot s a e y r'' h_err h_ok := by
    rcases hfa : f (s ++ a) with ea | ⟨x, r'⟩
    · simp [hfa, Bind.bind, Except.bind] at h_ok
    · simp only [hfa, Bind.bind, Except.bind] at h_ok
      rcases hfs : f s with es | ⟨x0, r0'⟩
      · have hlt1 := hf.err_overshoot s a es x r' hfs hfa
        have hle2 := (hg x).length_le h_ok; omega
      · obtain ⟨_, happ1⟩ := hf.ok_append s a x0 r0' hfs
        rw [happ1] at hfa
        rcases Prod.mk.inj (Except.ok.inj hfa) with ⟨rfl, rfl⟩
        simp only [hfs, Bind.bind, Except.bind] at h_err
        exact (hg x0).err_overshoot r0' a e y r'' h_err h_ok

theorem congr {f1 f2 : Bytes → Except DecodeErr (α × Bytes)}
    (hf : ProtoPrefixStep f1) (heq : ∀ bs, f1 bs = f2 bs) : ProtoPrefixStep f2 where
  ok_append s a v r' h := by rw [← heq s] at h; rw [← heq (s ++ a)]; exact hf.ok_append s a v r' h
  err_overshoot s a e v r h_err h_ok := by
    rw [← heq s] at h_err; rw [← heq (s ++ a)] at h_ok; exact hf.err_overshoot s a e v r h_err h_ok

theorem ite (c : Prop) [Decidable c] {f g : Bytes → Except DecodeErr (α × Bytes)}
    (hf : ProtoPrefixStep f) (hg : ProtoPrefixStep g) :
    ProtoPrefixStep (fun bs => if c then f bs else g bs) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

theorem bind_ok (hf : ProtoPrefixStep f) {k : α × Bytes → Except DecodeErr (β × Bytes)}
    (hk : ∀ v r1 r2 m' r', k (v, r1) = .ok (m', r') → r' = r1 ∧ k (v, r2) = .ok (m', r2))
    (herr : ∀ v r1 r2 e, k (v, r1) = .error e → k (v, r2) = .error e) :
    ProtoPrefixStep (fun bs => Bind.bind (f bs) k) where
  ok_append s a v r' h := by
    rcases hfs : f s with e | ⟨v0, r0⟩
    · simp [hfs, Bind.bind, Except.bind] at h
    · simp only [hfs, Bind.bind, Except.bind] at h
      obtain ⟨rfl, hk_app⟩ := hk v0 r0 (r0 ++ a) v r' h
      obtain ⟨hlen, hf_app⟩ := hf.ok_append s a v0 r' hfs
      exact ⟨hlen, by simp only [hf_app, Bind.bind, Except.bind, hk_app]⟩
  err_overshoot s a e v r h_err h_ok := by
    rcases hfa : f (s ++ a) with ea | ⟨va, ra⟩
    · simp [hfa, Bind.bind, Except.bind] at h_ok
    · simp only [hfa, Bind.bind, Except.bind] at h_ok
      obtain ⟨rfl, _⟩ := hk va ra ra v r h_ok
      rcases hfs : f s with es | ⟨vs, rs⟩
      · exact hf.err_overshoot s a es va r hfs hfa
      · simp only [hfs, Bind.bind, Except.bind] at h_err
        obtain ⟨_, hf_app⟩ := hf.ok_append s a vs rs hfs
        rw [hf_app] at hfa
        rcases Prod.mk.inj (Except.ok.inj hfa) with ⟨rfl, rfl⟩
        rw [herr vs rs (rs ++ a) e h_err] at h_ok; nomatch h_ok

/-- `ProtoPrefixStep` is closed under post-composition with a state-free check. -/
theorem bind_pure (hf : ProtoPrefixStep f) (k : α → Except DecodeErr β) :
    ProtoPrefixStep (fun bs => do let (x, bs') ← f bs; let y ← k x; .ok (y, bs')) :=
  hf.bind_ok
    (fun v _ _ _ _ h => by
      cases hkx : k v <;> simp only [hkx, Bind.bind, Except.bind] at h ⊢
      · nomatch h
      · rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
    (fun v _ _ _ h => by cases hkx : k v <;> simp [hkx, Bind.bind, Except.bind] at h ⊢; exact h)

theorem map_fst (hf : ProtoPrefixStep f) (k : α → β) :
    ProtoPrefixStep (fun bs => do let (x, bs') ← f bs; .ok (k x, bs')) :=
  hf.bind_pure (fun x => .ok (k x))

theorem const_error (e : DecodeErr) :
    ProtoPrefixStep (fun _ : Bytes => (Except.error e : Except DecodeErr (α × Bytes))) where
  ok_append _ _ _ _ h := nomatch h
  err_overshoot _ _ _ _ _ _ h := nomatch h

theorem checkWireType_bind (expected actual : WireType) (hf : ProtoPrefixStep f) :
    ProtoPrefixStep (fun bs => do checkWireType expected actual; f bs) := by
  unfold checkWireType; split; · exact const_error _
  · exact hf

end ProtoPrefixStep

/-! ## Primitive `ProtoPrefixStep` Lemmas -/

theorem decodeVarintAux_length_lt (fuel idx : Nat) (acc : BitVec 64) (bs : Bytes)
    {v : BitVec 64} {rest : Bytes} (h : decodeVarintAux fuel idx acc bs = .ok (v, rest)) :
    rest.length < bs.length := by
  induction fuel generalizing idx acc bs with
  | zero => nomatch h
  | succ fuel ih =>
    cases bs with
    | nil => nomatch h
    | cons b tl =>
      simp only [decodeVarintAux] at h
      split at h <;> split at h
      · nomatch h
      · rcases Prod.mk.inj (Except.ok.inj h) with ⟨_, rfl⟩; simp
      · rcases Prod.mk.inj (Except.ok.inj h) with ⟨_, rfl⟩; simp
      · have hlt := ih (idx + 1) _ tl h; simp only [List.length_cons]; omega

theorem decodeVarint_length_lt {bs : Bytes} {v : BitVec 64} {rest : Bytes}
    (h : decodeVarint bs = .ok (v, rest)) : rest.length < bs.length :=
  decodeVarintAux_length_lt 10 0 0#64 bs h

theorem protoPrefixStep_decodeVarintAux (fuel idx : Nat) (acc : BitVec 64) :
    ProtoPrefixStep (decodeVarintAux fuel idx acc) := by
  induction fuel generalizing idx acc with
  | zero => exact ProtoPrefixStep.const_error .invalidVarint
  | succ fuel ih =>
    refine ⟨fun s a v r' h => ?_, fun s a e v r h_err h_ok => ?_⟩
    · cases s with
      | nil => nomatch h
      | cons b tl =>
        simp only [decodeVarintAux, List.cons_append] at h ⊢
        split at h <;> (rename_i h9; simp only [h9, ↓reduceIte]; split at h)
        · nomatch h
        · rename_i hlt; simp only [hlt, ↓reduceIte]
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨by simp, rfl⟩
        · rename_i hlt; simp only [hlt, ↓reduceIte]
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨by simp, rfl⟩
        · rename_i hlt; simp only [hlt, ↓reduceIte]
          obtain ⟨hlen, happ⟩ := (ih (idx + 1) _).ok_append tl a v r' h
          exact ⟨by simp only [List.length_cons]; omega, happ⟩
    · cases s with
      | nil => rw [List.nil_append] at h_ok; exact decodeVarintAux_length_lt (fuel + 1) idx acc a h_ok
      | cons b tl =>
        simp only [decodeVarintAux, List.cons_append] at h_err h_ok
        split at h_err <;> (rename_i h9; simp only [h9, ↓reduceIte] at h_ok; split at h_err)
        · rename_i hge; simp [hge] at h_ok
        · nomatch h_err
        · nomatch h_err
        · rename_i hlt; simp only [hlt, ↓reduceIte] at h_ok
          exact (ih (idx + 1) _).err_overshoot tl a e v r h_err h_ok

theorem protoPrefixStep_decodeVarint : ProtoPrefixStep decodeVarint :=
  protoPrefixStep_decodeVarintAux 10 0 0#64

theorem decodeKey_length_lt {bs : Bytes} {tag : BitVec 32} {wt : WireType} {rest : Bytes}
    (h : decodeKey bs = .ok ((tag, wt), rest)) : rest.length < bs.length := by
  unfold decodeKey at h
  rcases hdv : decodeVarint bs with e | ⟨key, r0⟩
  · simp [hdv, Bind.bind, Except.bind] at h
  · simp only [hdv, Bind.bind, Except.bind] at h
    split at h; · nomatch h
    split at h
    · split at h; · nomatch h
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨_, rfl⟩; exact decodeVarint_length_lt hdv
    · nomatch h

theorem protoPrefixStep_decodeKey : ProtoPrefixStep decodeKey := by
  unfold decodeKey
  refine protoPrefixStep_decodeVarint.bind_ok (fun key _ _ _ _ h => ?_) (fun key _ _ _ h => ?_)
  · dsimp only at h ⊢; split at h; · nomatch h
    rename_i hgt; simp only [hgt, ↓reduceIte]
    cases hwt : WireType.ofU64? (key &&& 7#64) <;> simp only [hwt, Bind.bind, Except.bind] at h ⊢
    · nomatch h
    · split at h; · nomatch h
      rename_i htag; simp only [htag, ↓reduceIte]
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · dsimp only at h ⊢; split at h
    · rename_i hgt; simp only [hgt, ↓reduceIte]; exact h
    · rename_i hgt; simp only [hgt, ↓reduceIte]
      cases hwt : WireType.ofU64? (key &&& 7#64) <;> simp only [hwt, Bind.bind, Except.bind] at h ⊢
      · exact h
      · split at h
        · rename_i htag; simp only [htag, ↓reduceIte]; exact h
        · nomatch h

theorem decodeKey_append_of_ok {s : Bytes} (a : Bytes) {tag : BitVec 32} {wt : WireType} {r' : Bytes}
    (h : decodeKey s = .ok ((tag, wt), r')) : decodeKey (s ++ a) = .ok ((tag, wt), r' ++ a) :=
  protoPrefixStep_decodeKey.append_eq_of_ok a h

theorem takeExact_eq_take_drop (n : Nat) (bs : Bytes) :
    takeExact n bs = if n ≤ bs.length then .ok (bs.take n, bs.drop n) else .error .bufferUnderflow := by
  induction n generalizing bs with
  | zero => simp [takeExact]
  | succ n ih =>
    cases bs with
    | nil => simp [takeExact]
    | cons b tl =>
      simp only [takeExact, ih tl, List.length_cons, Nat.add_le_add_iff_right,
        List.take_succ_cons, List.drop_succ_cons]
      split <;> rfl

theorem dropExact_eq_drop (n : Nat) (bs : Bytes) :
    dropExact n bs = if n ≤ bs.length then .ok (bs.drop n) else .error .bufferUnderflow := by
  induction n generalizing bs with
  | zero => simp [dropExact]
  | succ n ih =>
    cases bs with
    | nil => simp [dropExact]
    | cons b tl =>
      simp only [dropExact, ih tl, List.length_cons, Nat.add_le_add_iff_right, List.drop_succ_cons]

theorem protoPrefixStep_takeExact (n : Nat) : ProtoPrefixStep (takeExact n) where
  ok_append s a v r' h := by
    rw [takeExact_eq_take_drop] at h ⊢; split at h
    · rename_i hle
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
      have hle' : n ≤ (s ++ a).length := by simp; omega
      simp only [hle', ↓reduceIte, List.take_append_of_le_length hle,
        List.drop_append_of_le_length hle, List.length_drop]
      exact ⟨by omega, trivial⟩
    · nomatch h
  err_overshoot s a e v r h_err h_ok := by
    rw [takeExact_eq_take_drop] at h_err h_ok; split at h_err
    · nomatch h_err
    · split at h_ok
      · rcases Prod.mk.inj (Except.ok.inj h_ok) with ⟨_, rfl⟩
        simp only [List.length_drop, List.length_append] at *; omega
      · nomatch h_ok

theorem protoPrefixStep_dropExact {α : Type} (n : Nat) (m : α) :
    ProtoPrefixStep (fun bs => do let r ← dropExact n bs; .ok (m, r)) :=
  ((protoPrefixStep_takeExact n).map_fst (fun _ => m)).congr fun bs => by
    rw [takeExact_eq_take_drop, dropExact_eq_drop]; split <;> rfl

/-! ## `skipField` and Scalar, Bytes, and Message Field Decoders -/

theorem protoPrefixStep_skipFieldNonGroup {α : Type} (wt : WireType) (m : α) :
    ProtoPrefixStep (fun bs => do let r ← skipFieldNonGroup wt bs; .ok (m, r)) := by
  cases wt <;> simp only [skipFieldNonGroup]
  case varint =>
    exact (protoPrefixStep_decodeVarint.map_fst (fun _ => m)).congr fun bs => by
      cases decodeVarint bs <;> rfl
  case ThirtyTwoBit => exact protoPrefixStep_dropExact 4 m
  case SixtyFourBit => exact protoPrefixStep_dropExact 8 m
  case lengthDelimited =>
    refine (protoPrefixStep_decodeVarint.bind (fun len => protoPrefixStep_dropExact len.toNat m)).congr
      fun bs => ?_
    rcases decodeVarint bs with _ | ⟨len, rest⟩
    · rfl
    · cases dropExact len.toNat rest <;> rfl
  case startGroup | endGroup => exact ProtoPrefixStep.const_error .unexpectedEndGroupTag

private theorem unit_ok_append {g : Bytes → Except DecodeErr Bytes}
    (hg : ProtoPrefixStep (fun bs => do let r ← g bs; .ok ((), r)))
    {s : Bytes} (a : Bytes) {r' : Bytes} (h : g s = .ok r') :
    r'.length ≤ s.length ∧ g (s ++ a) = .ok (r' ++ a) := by
  obtain ⟨hle, happ⟩ := hg.ok_append s a () r' (by simp [h, Bind.bind, Except.bind])
  refine ⟨hle, ?_⟩
  rcases h2 : g (s ++ a) with err | r2
  · simp [h2, Bind.bind, Except.bind] at happ
  · simp only [h2, Bind.bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at happ; rw [happ.2]

private theorem unit_err_overshoot {g : Bytes → Except DecodeErr Bytes}
    (hg : ProtoPrefixStep (fun bs => do let r ← g bs; .ok ((), r)))
    {s a : Bytes} {e : DecodeErr} {r : Bytes} (h_err : g s = .error e) (h_ok : g (s ++ a) = .ok r) :
    r.length < a.length :=
  hg.err_overshoot s a e () r (by simp [h_err, Bind.bind, Except.bind])
    (by simp [h_ok, Bind.bind, Except.bind])

theorem skipGroupLoop_length_lt
    {skipInner : WireType → BitVec 32 → Bytes → Except DecodeErr Bytes}
    (hInner : ∀ wt tag, ProtoPrefixStep (fun bs => do let r ← skipInner wt tag bs; .ok ((), r))) :
    ∀ (fuel : Nat) (groupTag : BitVec 32) (bs r : Bytes),
      skipGroupLoop skipInner fuel groupTag bs = .ok r → r.length < bs.length := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; nomatch h
  | succ fuel ih =>
    intro groupTag bs r h; unfold skipGroupLoop at h
    rcases hdk : decodeKey bs with e | ⟨⟨innerTag, innerWt⟩, rest⟩
    · simp [hdk, Bind.bind, Except.bind] at h
    · have hlt1 := decodeKey_length_lt hdk
      simp only [hdk, Bind.bind, Except.bind] at h; split at h
      · split at h; · nomatch h
        cases h; exact hlt1
      · rcases hsi : skipInner innerWt innerTag rest with e | rest'
        · simp [hsi] at h
        · simp only [hsi] at h
          have hle2 := (unit_ok_append (hInner innerWt innerTag) [] hsi).1
          have hlt3 := ih groupTag rest' r h; omega

theorem skipGroupLoop_prefix_aux
    {skipInner : WireType → BitVec 32 → Bytes → Except DecodeErr Bytes}
    (hInner : ∀ wt tag, ProtoPrefixStep (fun bs => do let r ← skipInner wt tag bs; .ok ((), r))) :
    ∀ (n : Nat) (s a : Bytes) (fuel1 fuel2 : Nat) (groupTag : BitVec 32),
      s.length ≤ n → s.length ≤ fuel1 → s.length ≤ fuel2 →
      ((∀ r', skipGroupLoop skipInner fuel1 groupTag s = .ok r' →
          r'.length < s.length ∧ skipGroupLoop skipInner fuel2 groupTag (s ++ a) = .ok (r' ++ a)) ∧
       (∀ e r, skipGroupLoop skipInner fuel1 groupTag s = .error e →
          skipGroupLoop skipInner fuel2 groupTag (s ++ a) = .ok r → r.length < a.length)) := by
  intro n; induction n with
  | zero =>
    intro s a fuel1 fuel2 groupTag hlen _ _
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega); subst hs
    refine ⟨fun _ h => (by cases fuel1 <;> nomatch h), fun _ r _ h_ok => ?_⟩
    rw [List.nil_append] at h_ok; exact skipGroupLoop_length_lt hInner fuel2 groupTag a r h_ok
  | succ n ih =>
    intro s a fuel1 fuel2 groupTag hlen hfuel1 hfuel2
    cases s with
    | nil => exact ih [] a fuel1 fuel2 groupTag (by simp) (by simp) (by simp)
    | cons b tl =>
      have hpos : 0 < (b :: tl).length := by simp
      cases fuel1 with
      | zero => omega
      | succ f1 =>
        cases fuel2 with
        | zero => omega
        | succ f2 =>
          refine ⟨fun r' h => ?_, fun e r h_err h_ok => ?_⟩
          · unfold skipGroupLoop at h ⊢
            rcases hdk : decodeKey (b :: tl) with e | ⟨⟨innerTag, innerWt⟩, rest⟩
            · simp [hdk, Bind.bind, Except.bind] at h
            · have hlt1 := decodeKey_length_lt hdk
              simp only [hdk, decodeKey_append_of_ok a hdk, Bind.bind, Except.bind] at h ⊢
              split at h
              · rename_i heg; simp only [heg, ↓reduceIte]
                split at h; · nomatch h
                rename_i htag; simp only [htag]; cases h; exact ⟨hlt1, rfl⟩
              · rename_i heg; simp only [heg]
                rcases hsi : skipInner innerWt innerTag rest with e | rest'
                · simp [hsi] at h
                · obtain ⟨hle2, hsi_app⟩ := unit_ok_append (hInner innerWt innerTag) a hsi
                  simp only [hsi, hsi_app] at h ⊢
                  have hih := (ih rest' a f1 f2 groupTag
                    (by simp only [List.length_cons] at hlt1 hlen; omega)
                    (by simp only [List.length_cons] at hlt1 hfuel1; omega)
                    (by simp only [List.length_cons] at hlt1 hfuel2; omega)).1 r' h
                  exact ⟨by omega, hih.2⟩
          · unfold skipGroupLoop at h_err h_ok
            rcases hdk_a : decodeKey ((b :: tl) ++ a) with ea | ⟨⟨innerTag, innerWt⟩, rest_a⟩
            · rw [hdk_a] at h_ok; nomatch h_ok
            · rw [hdk_a] at h_ok; dsimp only [Bind.bind, Except.bind] at h_ok
              rcases hdk_s : decodeKey (b :: tl) with es | ⟨⟨innerTag0, innerWt0⟩, rest⟩
              · have hlt_dk := protoPrefixStep_decodeKey.err_overshoot (b :: tl) a es _ rest_a hdk_s hdk_a
                split at h_ok
                · split at h_ok; · nomatch h_ok
                  cases h_ok; exact hlt_dk
                · rcases hsi_a : skipInner innerWt innerTag rest_a with esi | rest_a'
                  · rw [hsi_a] at h_ok; nomatch h_ok
                  · rw [hsi_a] at h_ok
                    have hle_si := (unit_ok_append (hInner innerWt innerTag) [] hsi_a).1
                    have hlt_loop := skipGroupLoop_length_lt hInner f2 groupTag rest_a' r h_ok; omega
              · have hlt1 := decodeKey_length_lt hdk_s
                rw [decodeKey_append_of_ok a hdk_s] at hdk_a
                rcases Prod.mk.inj (Except.ok.inj hdk_a) with ⟨hkv, rfl⟩
                rcases Prod.mk.inj hkv with ⟨rfl, rfl⟩
                simp only [hdk_s, Bind.bind, Except.bind] at h_err
                split at h_err
                · rename_i heg; simp only [heg, ↓reduceIte] at h_ok
                  split at h_err; · rename_i hne; simp [hne] at h_ok
                  · nomatch h_err
                · rename_i heg; simp only [heg] at h_ok
                  rcases hsi_a : skipInner innerWt0 innerTag0 (rest ++ a) with esi | rest_a'
                  · simp [hsi_a] at h_ok
                  · simp only [hsi_a] at h_ok
                    rcases hsi_s : skipInner innerWt0 innerTag0 rest with es | rest'
                    · have hlt_si := unit_err_overshoot (hInner innerWt0 innerTag0) hsi_s hsi_a
                      have hlt_loop := skipGroupLoop_length_lt hInner f2 groupTag rest_a' r h_ok; omega
                    · simp only [hsi_s] at h_err
                      obtain ⟨hle2, hsi_app⟩ := unit_ok_append (hInner innerWt0 innerTag0) a hsi_s
                      rw [hsi_app] at hsi_a; cases hsi_a
                      exact (ih rest' a f1 f2 groupTag
                        (by simp only [List.length_cons] at hlt1 hlen; omega)
                        (by simp only [List.length_cons] at hlt1 hfuel1; omega)
                        (by simp only [List.length_cons] at hlt1 hfuel2; omega)).2 e r h_err h_ok

theorem protoPrefixStep_skipFieldAux_unit (depth : Nat) (wt : WireType) (tag : BitVec 32) :
    ProtoPrefixStep (fun bs => do let r ← skipFieldAux depth wt tag bs; .ok ((), r)) := by
  induction depth generalizing wt tag with
  | zero => exact ProtoPrefixStep.const_error .recursionLimitExceeded
  | succ depth' ih =>
    unfold skipFieldAux; split
    · refine ⟨fun s a _ r' h => ?_, fun s a e _ r h_err h_ok => ?_⟩
      · rcases hsg : skipGroupLoop (skipFieldAux depth') s.length tag s with e | r0
        · simp [hsg, Bind.bind, Except.bind] at h
        · simp only [hsg, Bind.bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          obtain ⟨hlt, happ⟩ := (skipGroupLoop_prefix_aux ih s.length s a s.length (s ++ a).length tag
            (Nat.le_refl _) (Nat.le_refl _) (by simp)).1 r0 hsg
          exact ⟨Nat.le_of_lt hlt, by rw [happ]; rfl⟩
      · rcases hsg_s : skipGroupLoop (skipFieldAux depth') s.length tag s with es | r0
        · rcases hsg_a : skipGroupLoop (skipFieldAux depth') (s ++ a).length tag (s ++ a) with ea | ra
          · rw [hsg_a] at h_ok; nomatch h_ok
          · rw [hsg_a] at h_ok
            simp only [Bind.bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h_ok
            rcases h_ok with ⟨_, rfl⟩
            exact (skipGroupLoop_prefix_aux ih s.length s a s.length (s ++ a).length tag
              (Nat.le_refl _) (Nat.le_refl _) (by simp)).2 es ra hsg_s hsg_a
        · simp [hsg_s, Bind.bind, Except.bind] at h_err
    · exact protoPrefixStep_skipFieldNonGroup wt ()

theorem protoPrefixStep_skipField {α : Type} (wt : WireType) (tag : BitVec 32) (depth : Nat) (m : α) :
    ProtoPrefixStep (fun bs => do let r ← skipField wt tag bs depth; .ok (m, r)) :=
  ((protoPrefixStep_skipFieldAux_unit depth wt tag).map_fst (fun _ => m)).congr fun bs => by
    change _ = (do let r ← skipFieldAux depth wt tag bs; .ok (m, r))
    cases skipFieldAux depth wt tag bs <;> rfl

theorem protoPrefixStep_mergeUint32 (wt : WireType) : ProtoPrefixStep (mergeUint32 wt) :=
  ProtoPrefixStep.checkWireType_bind .varint wt (protoPrefixStep_decodeVarint.map_fst (·.truncate 32))

theorem protoPrefixStep_mergeUint64 (wt : WireType) : ProtoPrefixStep (mergeUint64 wt) :=
  ProtoPrefixStep.checkWireType_bind .varint wt protoPrefixStep_decodeVarint

theorem protoPrefixStep_mergeInt32 (wt : WireType) : ProtoPrefixStep (mergeInt32 wt) :=
  ProtoPrefixStep.checkWireType_bind .varint wt (protoPrefixStep_decodeVarint.map_fst (·.truncate 32))

theorem protoPrefixStep_mergeBool (wt : WireType) : ProtoPrefixStep (mergeBool wt) :=
  ProtoPrefixStep.checkWireType_bind .varint wt (protoPrefixStep_decodeVarint.map_fst (· != 0#64))

theorem protoPrefixStep_mergeBytes (wt : WireType) : ProtoPrefixStep (mergeBytes wt) :=
  ProtoPrefixStep.checkWireType_bind .lengthDelimited wt
    (protoPrefixStep_decodeVarint.bind (fun len => protoPrefixStep_takeExact len.toNat))

theorem protoPrefixStep_mergeRepeatedBytes (wt : WireType) (vals : List Bytes) :
    ProtoPrefixStep (mergeRepeatedBytes wt vals) :=
  (protoPrefixStep_mergeBytes wt).map_fst (fun b => vals ++ [b])

theorem protoPrefixStep_mergeMessage {M : Type}
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (m : M) (depth : Nat) :
    ProtoPrefixStep (fun bs => mergeMessage mergeField wt m bs depth) := by
  unfold mergeMessage; apply ProtoPrefixStep.checkWireType_bind .lengthDelimited wt
  cases depth with
  | zero => exact ProtoPrefixStep.const_error .recursionLimitExceeded
  | succ depth' =>
    exact protoPrefixStep_decodeVarint.bind (fun len =>
      (protoPrefixStep_takeExact len.toNat).bind_pure (fun sub =>
        mergeFieldsLoop mergeField sub.length m sub depth'))

theorem protoPrefixStep_mergeOptMessage {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (opt : Option M) (depth : Nat) :
    ProtoPrefixStep (fun bs => mergeOptMessage mergeField wt opt bs depth) :=
  (protoPrefixStep_mergeMessage mergeField wt (opt.getD default) depth).map_fst some

theorem protoPrefixStep_mergeRepeatedMessage {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (ms : List M) (depth : Nat) :
    ProtoPrefixStep (fun bs => mergeRepeatedMessage mergeField wt ms bs depth) :=
  (protoPrefixStep_mergeMessage mergeField wt default depth).map_fst (fun m' => ms ++ [m'])

/-! ## `mergeFieldsLoop` Fuel Invariance and Step Lemmas -/

theorem mergeFieldsLoop_fuel {M : Type}
    {mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth')) :
    ∀ (n : Nat) (bs : Bytes) (fuel1 fuel2 : Nat) (m : M) (depth' : Nat),
      bs.length ≤ n → bs.length ≤ fuel1 → bs.length ≤ fuel2 →
      mergeFieldsLoop mergeField fuel1 m bs depth' = mergeFieldsLoop mergeField fuel2 m bs depth' := by
  intro n; induction n with
  | zero =>
    intro bs fuel1 fuel2 _ _ hlen _ _
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    cases fuel1 <;> cases fuel2 <;> rfl
  | succ n ih =>
    intro bs fuel1 fuel2 m depth' hlen hf1 hf2
    cases bs with
    | nil => cases fuel1 <;> cases fuel2 <;> rfl
    | cons b tl =>
      have hpos : 0 < (b :: tl).length := by simp
      cases fuel1 with
      | zero => omega
      | succ f1 =>
        cases fuel2 with
        | zero => omega
        | succ f2 =>
          simp only [mergeFieldsLoop]
          rcases hdk : decodeKey (b :: tl) with e | ⟨⟨tag, wt⟩, rest⟩
          · rfl
          · have hlt1 := decodeKey_length_lt hdk; dsimp only [Bind.bind, Except.bind]
            rcases hstep : mergeField m tag wt rest depth' with e | ⟨m', rest'⟩
            · rfl
            · have hle2 := (hmf m tag wt depth').length_le hstep
              exact ih rest' f1 f2 m' depth' (by omega) (by omega) (by omega)

theorem mergeFieldsLoop_step_of_ok {M : Type}
    {mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    {s rest_s rest'_s : Bytes} (m m' : M) (depth' : Nat) {tag : BitVec 32} {wt : WireType}
    (hdk_s : decodeKey s = .ok ((tag, wt), rest_s))
    (hmf_s : mergeField m tag wt rest_s depth' = .ok (m', rest'_s)) :
    rest'_s.length < s.length ∧ mergeFieldsLoop mergeField s.length m s depth' =
        mergeFieldsLoop mergeField rest'_s.length m' rest'_s depth' := by
  cases s with
  | nil => nomatch hdk_s
  | cons b tl =>
    have hlt1 := decodeKey_length_lt hdk_s
    have hle2 := (hmf m tag wt depth').length_le hmf_s
    refine ⟨by omega, ?_⟩
    simp only [mergeFieldsLoop, List.length_cons, hdk_s, hmf_s, Bind.bind, Except.bind]
    exact mergeFieldsLoop_fuel hmf rest'_s.length rest'_s tl.length rest'_s.length m' depth'
      (Nat.le_refl _) (by simp only [List.length_cons] at hlt1; omega) (Nat.le_refl _)

/-! ## Concrete `ProtoPrefixStep` Instances for SPQR Protobuf Messages -/

macro "close_proto_prefix_step" h:term : tactic =>
  `(tactic| exact ProtoPrefixStep.bind_ok $h
    (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩))

macro "close_proto_prefix_field" : tactic =>
  `(tactic|
    repeat' first
      | refine ProtoPrefixStep.ite _ ?_ ?_
      | close_proto_prefix_step (protoPrefixStep_mergeUint32 _)
      | close_proto_prefix_step (protoPrefixStep_mergeUint64 _)
      | close_proto_prefix_step (protoPrefixStep_mergeInt32 _)
      | close_proto_prefix_step (protoPrefixStep_mergeBool _)
      | close_proto_prefix_step (protoPrefixStep_mergeBytes _)
      | close_proto_prefix_step (protoPrefixStep_mergeRepeatedBytes _ _)
      | close_proto_prefix_step (protoPrefixStep_mergeMessage _ _ _ _)
      | close_proto_prefix_step (protoPrefixStep_mergeOptMessage _ _ _ _)
      | close_proto_prefix_step (protoPrefixStep_mergeRepeatedMessage _ _ _ _)
      | exact protoPrefixStep_skipField _ _ _ _)

theorem protoPrefixStep_chainParamsPB_mergeField (m : ChainParamsPB) (tag : BitVec 32)
    (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => ChainParamsPB.mergeField m tag wt bs depth) := by
  unfold ChainParamsPB.mergeField; close_proto_prefix_field

theorem protoPrefixStep_chainPB_mergeField (m : ChainPB) (tag : BitVec 32)
    (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => ChainPB.mergeField m tag wt bs depth) := by
  unfold ChainPB.mergeField; close_proto_prefix_field

theorem protoPrefixStep_versionNegotiationPB_mergeField (m : VersionNegotiationPB)
    (tag : BitVec 32) (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => VersionNegotiationPB.mergeField m tag wt bs depth) := by
  unfold VersionNegotiationPB.mergeField; close_proto_prefix_field

theorem protoPrefixStep_protoAuthenticator_mergeField (m : ProtoAuthenticator)
    (tag : BitVec 32) (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => ProtoAuthenticator.mergeField m tag wt bs depth) := by
  unfold ProtoAuthenticator.mergeField; close_proto_prefix_field

theorem protoPrefixStep_unchunked_noHeaderReceived_mergeField (m : V1State.Unchunked.NoHeaderReceived)
    (tag : BitVec 32) (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => V1State.Unchunked.NoHeaderReceived.mergeField m tag wt bs depth) := by
  unfold V1State.Unchunked.NoHeaderReceived.mergeField; close_proto_prefix_field

theorem protoPrefixStep_chunked_noHeaderReceived_mergeField (m : V1State.Chunked.NoHeaderReceived)
    (tag : BitVec 32) (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => V1State.Chunked.NoHeaderReceived.mergeField m tag wt bs depth) := by
  unfold V1State.Chunked.NoHeaderReceived.mergeField; close_proto_prefix_field

theorem protoPrefixStep_v1State_innerState_merge (cur : Option V1State.InnerState)
    (tag : BitVec 32) (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => V1State.InnerState.merge cur tag wt bs depth) := by
  unfold V1State.InnerState.merge; close_proto_prefix_field

theorem protoPrefixStep_v1State_mergeField (m : V1State) (tag : BitVec 32)
    (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => V1State.mergeField m tag wt bs depth) := by
  unfold V1State.mergeField
  refine ProtoPrefixStep.ite _ ?_ (protoPrefixStep_skipField wt tag depth m)
  close_proto_prefix_step (protoPrefixStep_v1State_innerState_merge m.innerState tag wt depth)

theorem protoPrefixStep_pqRatchetState_inner_merge (cur : Option PqRatchetState.Inner)
    (tag : BitVec 32) (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => PqRatchetState.Inner.merge cur tag wt bs depth) := by
  unfold PqRatchetState.Inner.merge; close_proto_prefix_field

theorem protoPrefixStep_pqRatchetState_mergeField (m : PqRatchetState) (tag : BitVec 32)
    (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => PqRatchetState.mergeField m tag wt bs depth) := by
  unfold PqRatchetState.mergeField
  repeat' first
    | refine ProtoPrefixStep.ite _ ?_ ?_
    | close_proto_prefix_step (protoPrefixStep_mergeOptMessage _ wt _ depth)
    | close_proto_prefix_step (protoPrefixStep_pqRatchetState_inner_merge m.inner tag wt depth)
    | exact protoPrefixStep_skipField wt tag depth m

end CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3
