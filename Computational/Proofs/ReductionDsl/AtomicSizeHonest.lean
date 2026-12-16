/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets
import Mathlib.Algebra.Order.Ring.Star

/-!
# Size Honesty for `atomicBaseSamplers` and `atomicPureOps`

Proves `SampSizeHonest` for `atomicBaseSamplers` and `atomicSamplers` and `OpsSizeHonest`
for `atomicPureOps`, specializing to `(0, Empty)` for `pqAtomicOps` and `pqAtomicSamplers`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.AtomicSizeHonest

open List Option Bool Prod Sum Fin OracleSpec OracleComp
open _root_.ReductionDsl
open CryptoVerification CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoGames
open Ratchet LibsignalInst LibsignalSession LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM CKA

/-! ## Block-size characterizations and list helpers -/

private theorem lt_two_pow_bits (n : ℕ) : n < 2 ^ bits n :=
  Nat.lt_pow_succ_log_self (by norm_num) n

private theorem one_le_bits (n : ℕ) : 1 ≤ bits n := by unfold bits; omega

private theorem bits_le_of_lt {n k : ℕ} (h : n < 2 ^ k) (hk : 1 ≤ k) : bits n ≤ k := by
  unfold bits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) hn.ne' h; omega

private theorem bits_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b := by
  unfold bits; have := Nat.log_mono_right (b := 2) h; omega

private theorem bits_mul (k a : ℕ) : bits (k * a) ≤ bits k + bits a :=
  bits_le_of_lt (by rw [pow_add]; exact Nat.mul_lt_mul'' (lt_two_pow_bits k) (lt_two_pow_bits a))
    (by have := one_le_bits k; omega)

private theorem bits_len_le {n M : ℕ} (w : ℕ+) (h : n ≤ M * w) :
    bits n ≤ M + (bits w + 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 : n = 0 := by omega
    have hb0 : bits 0 = 1 := rfl
    have := one_le_bits w
    rw [h0, hb0]; omega
  · have := bits_mono (show n ≤ (w : ℕ) * M by rw [Nat.mul_comm]; exact h)
    have := bits_mul w M
    have := bits_le_of_lt (Nat.lt_two_pow_self (n := M)) hM
    omega

theorem opsSizeHonest_sum {S : Sig} {O₁ O₂ : Ops S}
    (h₁ : OpsSizeHonest O₁) (h₂ : OpsSizeHonest O₂) : OpsSizeHonest (O₁.sum O₂)
  | .inl o, x, B, hx => h₁ o x B hx
  | .inr o, x, B, hx => h₂ o x B hx

private theorem sampSizeHonest_unifSamplers {S : Sig} {B : Type} (f : B → S.Base)
    (w : B → ℕ) [∀ b, SampleableType (S.den (f b))]
    (hw : ∀ b y, S.sz (f b) y ≤ w b := by intros; exact le_rfl) :
    SampSizeHonest (unifSamplers (S := S) f w)
  | .bool, _, _, _, _, _ => trivial
  | .index N, _, B₀, _, y, hy => by
    simp only [sampleIndex] at hy
    split_ifs at hy
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨x, -, rfl⟩ := hy
      have := bits_mono (Nat.le_of_lt x.isLt)
      simp only [Ty.Fits]; omega
    · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
      have : bits 0 = 1 := rfl
      simp only [Ty.Fits]; omega
  | .base b, _, B₀, _, y, _ => by
    change S.sz (f b) y ≤ B₀ + w b
    have := hw b y; omega

private theorem div_ceil_le_iff (n M : ℕ) (w : ℕ+) : (n + (w : ℕ) - 1) / w ≤ M ↔ n ≤ M * w := by
  have hw : 0 < (w : ℕ) := w.pos
  have hmul : (M + 1) * (w : ℕ) = M * w + w := by ring
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw, hmul]; omega

theorem blocks_pbytes_le_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (x : SignalPqxdh.Bytes) (M : ℕ) :
    AtomicSort.blocks ℓ Pt (.pbytes w) x ≤ M ↔ x.length ≤ M * w := div_ceil_le_iff x.length M w

theorem fits_pbytes_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (M : ℕ) (x : SignalPqxdh.Bytes) :
    (PB (ℓ := ℓ) (Pt := Pt) w).Fits M x ↔ x.length ≤ M * w := blocks_pbytes_le_iff ℓ Pt w x M

theorem blocks_bytes_le_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (x : Bytes) (M : ℕ) :
    AtomicSort.blocks ℓ Pt (.bytes w) x ≤ M ↔ x.length ≤ M * w := div_ceil_le_iff x.length M w

theorem fits_bytes_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (M : ℕ) (x : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) w).Fits M x ↔ x.length ≤ M * w := blocks_bytes_le_iff ℓ Pt w x M

private theorem take_mul_le {α : Type} (w : ℕ+) {K M : ℕ} (hKM : K ≤ M) (x : List α) :
    (x.take ((w : ℕ) * K)).length ≤ M * w :=
  ((List.length_take_le ((w : ℕ) * K) x).trans_eq (Nat.mul_comm _ _)).trans
    (Nat.mul_le_mul_right (w : ℕ) hKM)

theorem fits_pbytes_take (ℓ : ℕ) (Pt : Type) (w : ℕ+) {K M : ℕ} (hKM : K ≤ M)
    (x : SignalPqxdh.Bytes) : (PB (ℓ := ℓ) (Pt := Pt) w).Fits M (x.take ((w : ℕ) * K)) :=
  (fits_pbytes_iff ℓ Pt w M _).2 (take_mul_le w hKM x)

theorem fits_bytes_take (ℓ : ℕ) (Pt : Type) (w : ℕ+) {K M : ℕ} (hKM : K ≤ M)
    (x : Bytes) : (B (ℓ := ℓ) (Pt := Pt) w).Fits M (x.take ((w : ℕ) * K)) :=
  (fits_bytes_iff ℓ Pt w M _).2 (take_mul_le w hKM x)

private theorem fits_pbytes_of_len (ℓ : ℕ) (Pt : Type) (w : ℕ+) {M : ℕ} (hM : 1 ≤ M)
    {x : SignalPqxdh.Bytes} (hx : x.length ≤ (w : ℕ)) : (PB (ℓ := ℓ) (Pt := Pt) w).Fits M x :=
  (fits_pbytes_iff ℓ Pt w M x).2 (le_trans (by omega) (Nat.mul_le_mul_right (w : ℕ) hM))

theorem fits_bytes_of_len (ℓ : ℕ) (Pt : Type) (w : ℕ+) {M : ℕ} (hM : 1 ≤ M)
    {x : Bytes} (hx : x.length ≤ (w : ℕ)) : (B (ℓ := ℓ) (Pt := Pt) w).Fits M x :=
  (fits_bytes_iff ℓ Pt w M x).2 (le_trans (by omega) (Nat.mul_le_mul_right (w : ℕ) hM))

private theorem pbVarint_go_length_le :
    ∀ (k f n : ℕ), n < 2 ^ k → (SignalPqxdh.pbVarint.go f n).length ≤ k + 1
  | 0, 0, _, _ => by simp [SignalPqxdh.pbVarint.go]
  | 0, _ + 1, n, hn => by simp [SignalPqxdh.pbVarint.go, show n < 128 by simp at hn; omega]
  | _ + 1, 0, _, _ => by simp [SignalPqxdh.pbVarint.go]
  | k + 1, f + 1, n, hn => by
    unfold SignalPqxdh.pbVarint.go; split
    · simp
    · have ih := pbVarint_go_length_le k f (n / 128) (by rw [pow_succ'] at hn; omega)
      simp only [List.length_cons]; omega

theorem pbVarint_length_le_bits (n : ℕ) : (SignalPqxdh.pbVarint n).length ≤ bits n + 1 :=
  pbVarint_go_length_le (bits n) n n (lt_two_pow_bits n)

private theorem foldr_max_ge_init {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (z : ℕ), z ≤ l.foldr (fun x acc => max acc (f x)) z
  | [], _ => le_rfl
  | _ :: xs, z => le_trans (foldr_max_ge_init f xs z) (le_max_left _ _)

private theorem foldr_max_mem_le {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (z : ℕ) {x : α}, x ∈ l → f x ≤ l.foldr (fun y acc => max acc (f y)) z
  | [], _, _, hx => nomatch hx
  | _ :: ys, z, _, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hmem
    · exact le_max_right _ _
    · exact le_trans (foldr_max_mem_le f ys z hmem) (le_max_left _ _)

private theorem foldr_max_le {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (z M : ℕ), z ≤ M → (∀ x ∈ l, f x ≤ M) →
      l.foldr (fun x acc => max acc (f x)) z ≤ M
  | [], _, _, hz, _ => hz
  | x :: xs, z, M, hz, hxs => by
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨foldr_max_le f xs z M hz (fun y hy => hxs y (List.mem_cons_of_mem x hy)),
      hxs x List.mem_cons_self⟩

theorem splitSpqrPrev_fst_length_le :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).1.length ≤ fuel
  | 0, _ => by simp [splitSpqrPrev]
  | fuel + 1, bs => by
    unfold splitSpqrPrev; split
    · simp
    · have := splitSpqrPrev_fst_length_le fuel (bs.drop 36); simp only [List.length_cons]; omega

theorem splitSpqrPrev_snd_length_le :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).2.length ≤ 35
  | 0, _ => by simp [splitSpqrPrev]
  | fuel + 1, bs => by
    unfold splitSpqrPrev; split
    · dsimp only; omega
    · exact splitSpqrPrev_snd_length_le fuel (bs.drop 36)

theorem splitSpqrPrev_fst_length_le_div36 :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).1.length ≤ bs.length / 36
  | 0, _ => Nat.zero_le _
  | fuel + 1, bs => by
    unfold splitSpqrPrev; split
    · simp
    · next hlt =>
      have ih := splitSpqrPrev_fst_length_le_div36 fuel (bs.drop 36)
      rw [List.length_drop] at ih
      have := Nat.div_eq_sub_div (by decide) (Nat.le_of_not_lt hlt)
      simp only [List.length_cons]; omega

private theorem flatMap_prev_length :
    ∀ (entries : List (BitVec 32 × BitVec 256)),
      (entries.flatMap fun (idx, key) =>
        HMAC.toBEBytes 4 idx ++ HMAC.keyToBytes32 key).length = 36 * entries.length
  | [] => rfl
  | (_, _) :: rest => by
    rw [List.flatMap_cons, List.length_append, flatMap_prev_length rest]
    simp [HMAC.toBEBytes, HMAC.keyToBytes32]; omega

theorem joinSpqrPrev_length_le (entries : List (BitVec 32 × BitVec 256)) (tail : Bytes) :
    (joinSpqrPrev entries tail).length ≤ 36 * entries.length + 35 := by
  simp only [joinSpqrPrev, List.length_append, flatMap_prev_length]
  have := List.length_take_le 35 tail; omega

/-! ## Sampler size honesty -/

@[simp] theorem atomicBaseSamplers_sDom_eq_unit (ℓ : ℕ) (Pt : Type)
    (s : (atomicBaseSamplers ℓ Pt).Samp) : (atomicBaseSamplers ℓ Pt).sDom s = .unit := rfl

/-- Size honesty of the `[SampleableType Pt]`-free sampler table `atomicBaseSamplers ℓ Pt`. -/
theorem atomicBaseSamplers_sizeHonest (ℓ : ℕ) (Pt : Type) :
    SampSizeHonest (atomicBaseSamplers ℓ Pt) :=
  sampSizeHonest_unifSamplers (S := atomicSig ℓ Pt) AtomicBaseUnif.sort AtomicBaseUnif.cost
    (fun b _ => by cases b <;> rfl)

@[simp] theorem atomicSamplers_sDom_eq_unit (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    (s : (atomicSamplers ℓ Pt).Samp) : (atomicSamplers ℓ Pt).sDom s = .unit := rfl

/-- Size honesty of the coin-only sampler table `atomicSamplers ℓ Pt`. -/
theorem atomicSamplers_sizeHonest (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    SampSizeHonest (atomicSamplers ℓ Pt) :=
  sampSizeHonest_unifSamplers (S := atomicSig ℓ Pt) AtomicUnifBase.sort AtomicUnifBase.cost
    (fun b _ => by
      cases b <;> dsimp [atomicSig, AtomicSort.blocks, AtomicUnifBase.sort, AtomicUnifBase.cost] <;>
        omega)

/-! ## Wire, SPQR, and session-state helper bounds -/

private theorem fits_hdrV (ℓ : ℕ) (Pt : Type) {M : ℕ} (hM : 1 ≤ M) (m : PreKeyMessageFields) :
    (hdrT (ℓ := ℓ) (Pt := Pt)).Fits M (hdrV (e2eHdrOfPreKeyMsg m)) := by
  dsimp only [hdrV, e2eHdrOfPreKeyMsg]
  refine ⟨fits_pbytes_of_len ℓ Pt 32 hM (by simp [vecU8, toU8]),
    fits_pbytes_of_len ℓ Pt 32 hM (by simp [vecU8, toU8]), hM, ?_, hM,
    fits_pbytes_of_len ℓ Pt 1568 hM (by simp [vecU8, toU8])⟩
  rcases m.opkId with _ | _ <;> [trivial; exact hM]

theorem fits_bytes_take48000 (ℓ : ℕ) (Pt : Type) {M : ℕ} (hM : 1500 ≤ M) (x : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) 32).Fits M (x.take 48000) := by
  rw [fits_bytes_iff]; have := List.length_take_le 48000 x; simp only [PNat.val_ofNat]; omega

theorem fits_bytes_take64000 (ℓ : ℕ) (Pt : Type) {M : ℕ} (hM : 2000 ≤ M) (x : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) 32).Fits M (x.take 64000) := by
  rw [fits_bytes_iff]; have := List.length_take_le 64000 x; simp only [PNat.val_ofNat]; omega

private theorem e2eWireInnerBytes_length_le (c : Bytes) {inner : Bytes}
    (h : e2eWireInnerBytes c = some inner) : inner.length ≤ c.length := by
  unfold e2eWireInnerBytes at h
  cases hm : e2eDecodePreKeyMsg c with
  | some m => rw [hm] at h; cases h; exact List.length_take_le c.length m.inner
  | none =>
    rw [hm] at h
    cases c with
    | nil => simp at h
    | cons _ _ =>
      dsimp only at h
      split at h
      · cases h; simp
      · simp at h

private theorem e2ePartneredInnerBytes_length_le (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes) {inner : Bytes}
    (h : e2ePartneredInnerBytes bobAcc regIdA hdr c = some inner) : inner.length ≤ c.length := by
  unfold e2ePartneredInnerBytes at h
  split at h
  · cases hm : e2eDecodePreKeyMsg c with
    | none => rw [hm] at h; simp at h
    | some m =>
      rw [hm] at h; dsimp only at h
      split at h
      · cases h; exact List.length_take_le c.length m.inner
      · simp at h
  · cases hm : e2eDecodePreKeyMsg c with
    | some m =>
      rw [hm] at h; dsimp only at h
      split at h
      · cases h; exact List.length_take_le c.length m.inner
      · simp at h
    | none =>
      rw [hm] at h
      cases c with
      | nil => simp at h
      | cons _ _ =>
        dsimp only at h
        split at h
        · cases h; simp
        · simp at h

theorem fits_spqrParamsToV (ℓ : ℕ) (Pt : Type) {M : ℕ} (hM : 1 ≤ M)
    (p : LibsignalSpqrV1.ChainParamsPB) :
    (spqrParamsT (ℓ := ℓ) (Pt := Pt)).Fits M (spqrParamsToV p) := ⟨hM, hM⟩

theorem fits_spqrDirToV_of_bound (ℓ : ℕ) (Pt : Type) {M : ℕ} (hM : 2 ≤ M)
    {d : LibsignalSpqrV1.EpochDirectionPB} (hd : (splitSpqrPrev 2201 d.prev).1.length ≤ M) :
    (spqrDirT (ℓ := ℓ) (Pt := Pt)).Fits M (spqrDirToV d) := by
  have h1 : 1 ≤ M := by omega
  exact ⟨h1, fits_bytes_take ℓ Pt 32 (K := 2) hM d.next, ⟨hd, fun _ _ => ⟨h1, h1⟩⟩,
    fits_bytes_of_len ℓ Pt 35 h1 (splitSpqrPrev_snd_length_le 2201 d.prev)⟩

private theorem fits_spqrChainToV_2201 (ℓ : ℕ) (Pt : Type) {M : ℕ} (hM : 2201 ≤ M)
    (c : LibsignalSpqrV1.ChainPB) : (spqrChainT (ℓ := ℓ) (Pt := Pt)).Fits M (spqrChainToV c) := by
  have h1 : 1 ≤ M := by omega
  have h2 : 2 ≤ M := by omega
  dsimp only [spqrChainToV]
  refine ⟨h1, h1, ⟨by simp only [List.length_map]; have := List.length_take_le 4 c.links; omega, ?_⟩,
    fits_bytes_take ℓ Pt 32 (K := 2) h2 c.nextRoot, h1, ?_⟩
  · intro _ hlk; obtain ⟨orig, -, rfl⟩ := List.mem_map.1 hlk
    exact ⟨by cases orig.send with
      | none => trivial
      | some s => exact fits_spqrDirToV_of_bound ℓ Pt h2 ((splitSpqrPrev_fst_length_le 2201 s.prev).trans hM),
      by cases orig.recv with
      | none => trivial
      | some r => exact fits_spqrDirToV_of_bound ℓ Pt h2 ((splitSpqrPrev_fst_length_le 2201 r.prev).trans hM)⟩
  · cases c.params with | none => trivial | some p => exact fits_spqrParamsToV ℓ Pt h1 p

private theorem fits_ghostSplitEval (ℓ : ℕ) (Pt : Type) (M : ℕ) (g : GhostState Bytes)
    (hg : ghostStBlocks g ≤ M) :
    (ghostPartsT (ℓ := ℓ) (Pt := Pt)).Fits (M + 16) (ghostSplitEval g) := by
  simp only [ghostStBlocks, Nat.max_le] at hg; obtain ⟨-, hpq, hrc, hce, hep⟩ := hg
  have h1 : 1 ≤ M + 16 := by omega
  have h2 : 2 ≤ M + 16 := by omega
  dsimp only [ghostSplitEval]
  refine ⟨trivial, h1, h2, by cases g.session.remoteIdentity <;> [trivial; exact h2],
    h1, h1, trivial, by simp [Ty.Fits]; omega,
    ⟨(foldr_max_ge_init bits g.chainEpochs g.chainEpochs.length).trans (by omega), fun e he => by
      have := (foldr_max_mem_le bits g.chainEpochs g.chainEpochs.length he).trans hce
      simp only [Ty.Fits]; omega⟩,
    by cases g.session.senderChain <;> [trivial; exact ⟨⟨h2, h1⟩, ⟨h1, h1⟩⟩],
    ⟨by simp only [List.length_map]; have := List.length_take_le 5 g.session.receiverChains; omega,
      fun rcV hrcV => ?_⟩,
    by change (g.session.pqRatchetState.length + 32 - 1) / 32 ≤ M + 16; omega⟩
  obtain ⟨rc, hrcTake, rfl⟩ := List.mem_map.1 hrcV
  have hrcLe := (foldr_max_mem_le
    (fun rc : ReceiverChain => rc.messageKeys.foldr
      (fun mk m => max m ((mk.seed.length + 31) / 32)) rc.messageKeys.length)
    g.session.receiverChains g.session.receiverChains.length (List.mem_of_mem_take hrcTake)).trans hrc
  have hmkInit := foldr_max_ge_init
    (fun mk : MessageKeyGenerator => (mk.seed.length + 31) / 32) rc.messageKeys rc.messageKeys.length
  exact ⟨h2, by cases rc.chainKey <;> [trivial; exact ⟨h1, h1⟩],
    ⟨by simp only [List.length_map]; omega,
      fun _ hmkV => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hmkV; exact ⟨h1, h1⟩⟩⟩

private theorem fits_ghostJoinEval (ℓ : ℕ) (Pt : Type) (M : ℕ)
    (p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).Fits M p) :
    (GhostStT (ℓ := ℓ) (Pt := Pt)).Fits (M + 16) (ghostJoinEval p) := by
  rcases p with ⟨_, _, _, _, _, _, _, _, cEps, _, rcs, pqSt⟩
  rcases hp with ⟨-, _, _, _, _, _, -, hep, hcEps, _, hrcs, hpqSt⟩
  change ghostStBlocks (ghostJoinEval (ℓ := ℓ) (Pt := Pt) _) ≤ M + 16
  dsimp only [ghostStBlocks, ghostJoinEval]
  dsimp only at hep hcEps hrcs hpqSt
  change (pqSt.length + 32 - 1) / 32 ≤ M at hpqSt
  simp only [Ty.Fits] at hep
  simp only [Nat.max_le]
  refine ⟨by omega, by omega, ?_,
    foldr_max_le bits cEps cEps.length (M + 16) (by have := hcEps.1; omega) fun e he => by
      have := hcEps.2 e he; simp only [Ty.Fits] at this; omega, by omega⟩
  refine foldr_max_le _ _ _ (M + 16)
    (by simp only [List.length_map]; have := List.length_take_le 5 rcs; omega) fun rc hr => ?_
  obtain ⟨⟨srk, ck?, mks⟩, hTake, rfl⟩ := List.mem_map.1 hr
  have hlenMks : mks.length ≤ M := (hrcs.2 (srk, (ck?, mks)) (List.mem_of_mem_take hTake)).2.2.1
  refine foldr_max_le _ _ _ (M + 16) (by simp only [List.length_map]; omega) fun _ hm => ?_
  obtain ⟨⟨sd, _⟩, -, rfl⟩ := List.mem_map.1 hm
  have hlen : (HMAC.keyToBytes32 sd).length = 32 := by simp [HMAC.keyToBytes32]
  rw [hlen]; omega

private theorem mem_snd_of_mem_zip {α β : Type} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.2 ∈ ys
  | [], _, _, hp | _, [], _, hp => by simp at hp
  | _ :: _, y :: _, _, hp => by
    rcases List.mem_cons.1 (by simpa [List.zip_cons_cons] using hp) with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_snd_of_mem_zip hm)

private theorem fits_e2eEncodeSessionRecord (ℓ : ℕ) (Pt : Type) (M : ℕ)
    (inp : ((U32 (ℓ := ℓ) (Pt := Pt)).denote × (U32 (ℓ := ℓ) (Pt := Pt)).denote ×
      (U32 (ℓ := ℓ) (Pt := Pt)).denote × (hdrT (ℓ := ℓ) (Pt := Pt)).denote) × GhostState Bytes)
    (hinp : (Ty.prod (.prod U32 (.prod U32 (.prod U32 hdrT)))
      (GhostStT (ℓ := ℓ) (Pt := Pt))).Fits M inp) :
    (BinStT (ℓ := ℓ) (Pt := Pt)).Fits (M + 24576) (e2eEncodeSessionRecord inp) := by
  rcases inp with ⟨meta0, g⟩
  have hg : ghostStBlocks g ≤ M := hinp.2
  simp only [ghostStBlocks, Nat.max_le] at hg; obtain ⟨-, -, -, hce, hep⟩ := hg
  change binStBlocks (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := Pt) (meta0, g)) ≤ M + 24576
  dsimp only [binStBlocks, e2eEncodeSessionRecord, binStateOfUnderExtras, EpochGhost.ofGhost]
  simp only [Nat.max_le]
  refine ⟨by omega, ?_,
    foldr_max_le (fun p : PublicKey × ℕ => bits p.2) _ _ (M + 24576)
      (by rw [List.length_zip]; have := foldr_max_ge_init bits g.chainEpochs g.chainEpochs.length; omega)
      fun p hp => by have := (foldr_max_mem_le bits g.chainEpochs g.chainEpochs.length
        (mem_snd_of_mem_zip hp)).trans hce; omega, by omega⟩
  exact (Nat.div_le_div_right (Nat.add_le_add_right (List.length_take_le _ _) 31)).trans (by omega)

/-! ## Pure operation table size honesty -/

private theorem len_lit_le {α : Type} (w : ℕ+) (v : List α) (M : ℕ) :
    v.length ≤ (M + ((w : ℕ) + v.length)) * w :=
  le_trans (by omega : v.length ≤ (M + ((w : ℕ) + v.length)) * 1) (Nat.mul_le_mul_left _ w.pos)

private theorem len_cat_le {m n M l₁ l₂ : ℕ} (h₁ : l₁ ≤ M * m) (h₂ : l₂ ≤ M * n) :
    l₁ + l₂ ≤ (M + (m + n)) * (m + n) := by nlinarith

private theorem len_takeK_le {α : Type} (w k : ℕ+) (x : List α) (M : ℕ) :
    (x.take k).length ≤ (M + ((w : ℕ) + k)) * k :=
  le_trans (by have := List.length_take_le (k : ℕ) x; omega : (x.take k).length ≤ 1 * (k : ℕ))
    (Nat.mul_le_mul_right (k : ℕ) (by have := w.pos; omega))

private theorem len_mono_mul {M d w l : ℕ} (hl : l ≤ M * w) : l ≤ (M + d) * w :=
  le_trans hl (Nat.mul_le_mul_right w (Nat.le_add_right M d))

private theorem aps_signalMsgParse (ℓ : ℕ) (Pt : Type) (x : Bytes) (M : ℕ)
    (hx : (B (ℓ := ℓ) (Pt := Pt) 32).Fits M x) :
    ((atomicPureOps ℓ Pt).cod .signalMsgParse).Fits
      (M + (atomicPureOps ℓ Pt).cost .signalMsgParse)
      ((atomicPureOps ℓ Pt).eval .signalMsgParse x) := by
  have hxb : x.length ≤ M * 32 := (fits_bytes_iff ℓ Pt 32 M x).1 hx
  dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
  rcases SignalMessage.tryFrom protoSignalCodec x with _ | m
  · trivial
  · have h1 : 1 ≤ M + (ℓ / 32 + 18) := by omega
    have h2 : 2 ≤ M + (ℓ / 32 + 18) := by omega
    have hslice : ∀ s : Bytes, (B (ℓ := ℓ) (Pt := Pt) 32).Fits (M + (ℓ / 32 + 18)) (s.take x.length) :=
      fun s => (fits_bytes_iff ℓ Pt 32 _ _).2 (by
        have := List.length_take_le x.length s; simp only [PNat.val_ofNat] at hxb ⊢; omega)
    exact ⟨⟨h1, h2, h1, h1⟩, hslice m.ciphertext, hslice m.pqRatchet,
      by rcases m.addresses with _ | addr <;> [trivial; exact hslice addr]⟩

private theorem aps_spqrStateSplit (ℓ : ℕ) (Pt : Type) (x : Bytes) (M : ℕ) :
    ((atomicPureOps ℓ Pt).cod .spqrStateSplit).Fits
      (M + (atomicPureOps ℓ Pt).cost .spqrStateSplit)
      ((atomicPureOps ℓ Pt).eval .spqrStateSplit x) := by
  dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost, spqrSplitEval]
  rcases LibsignalSpqrV1.Proto.spqrDecodeState x with _ | st
  · trivial
  · refine ⟨?_, ?_, ?_⟩
    · rcases st.inner with _ | ⟨⟨v⟩⟩
      · trivial
      · dsimp only [Option.map]; exact fits_bytes_take64000 ℓ Pt (by omega) _
    · rcases st.versionNegotiation with _ | vn
      · trivial
      · dsimp only [Option.map, spqrVnToV]
        have h1 : 1 ≤ M + 11200 := by omega
        refine ⟨fits_bytes_take ℓ Pt 32 (K := 2) (by omega) vn.authKey, h1, h1, ?_⟩
        cases vn.chainParams with | none => trivial | some p => exact fits_spqrParamsToV ℓ Pt h1 p
    · rcases st.chain with _ | c
      · trivial
      · dsimp only [Option.map]; exact fits_spqrChainToV_2201 ℓ Pt (by omega) c

/-- Unconditional size honesty of `atomicPureOps ℓ Pt`. -/
theorem atomicPureOps_sizeHonest (ℓ : ℕ) (Pt : Type) : OpsSizeHonest (atomicPureOps ℓ Pt) := by
  intro o x M hx
  cases o with
  | pbytesLit w v =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_pbytes_iff ℓ Pt w _ _).2 (len_lit_le w v M)
  | bytesLit w v =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt w _ _).2 (len_lit_le w v M)
  | pbytesCat m n =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_pbytes_iff ℓ Pt (m + n) _ _).2 (by
      rw [List.length_append, PNat.add_coe]
      exact len_cat_le ((fits_pbytes_iff ℓ Pt m M x.1).1 hx.1) ((fits_pbytes_iff ℓ Pt n M x.2).1 hx.2))
  | bytesCat m n =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt (m + n) _ _).2 (by
      rw [List.length_append, PNat.add_coe]
      exact len_cat_le ((fits_bytes_iff ℓ Pt m M x.1).1 hx.1) ((fits_bytes_iff ℓ Pt n M x.2).1 hx.2))
  | pbytesCons b w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_pbytes_iff ℓ Pt (w + 1) _ _).2 (by
      have := (fits_pbytes_iff ℓ Pt w M x).1 hx; simp only [List.length_cons, PNat.add_coe, PNat.val_ofNat]; nlinarith)
  | bytesCons b w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt (w + 1) _ _).2 (by
      have := (fits_bytes_iff ℓ Pt w M x).1 hx; simp only [List.length_cons, PNat.add_coe, PNat.val_ofNat]; nlinarith)
  | pbytesWiden w d =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_pbytes_iff ℓ Pt (w + d) _ _).2 (by
      have := (fits_pbytes_iff ℓ Pt w M x).1 hx; simp only [PNat.add_coe]; nlinarith)
  | bytesWiden w d =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt (w + d) _ _).2 (by
      have := (fits_bytes_iff ℓ Pt w M x).1 hx; simp only [PNat.add_coe]; nlinarith)
  | pbytesTakeK w k =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_pbytes_iff ℓ Pt k _ _).2 (len_takeK_le w k x M)
  | bytesTakeK w k =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt k _ _).2 (len_takeK_le w k x M)
  | pbytesTake w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_pbytes_iff ℓ Pt w _ _).2
      (len_mono_mul ((List.length_take_le' x.1 x.2).trans ((fits_pbytes_iff ℓ Pt w M x.2).1 hx.2)))
  | bytesTake w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt w _ _).2
      (len_mono_mul ((List.length_take_le' x.1 x.2).trans ((fits_bytes_iff ℓ Pt w M x.2).1 hx.2)))
  | pbytesDrop w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_pbytes_iff ℓ Pt w _ _).2
      (len_mono_mul (by rw [List.length_drop]; have := (fits_pbytes_iff ℓ Pt w M x.2).1 hx.2; omega))
  | bytesDrop w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt w _ _).2
      (len_mono_mul (by rw [List.length_drop]; have := (fits_bytes_iff ℓ Pt w M x.2).1 hx.2; omega))
  | pbytesLen w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost, Ty.Fits]
    exact (bits_len_le w ((fits_pbytes_iff ℓ Pt w M x).1 hx)).trans (by omega)
  | bytesLen w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost, Ty.Fits]
    exact (bits_len_le w ((fits_bytes_iff ℓ Pt w M x).1 hx)).trans (by omega)
  | pbytesToBytes w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt w _ _).2
      (len_mono_mul (by have := (fits_pbytes_iff ℓ Pt w M x).1 hx; simp [ofU8]; exact this))
  | bytesToPbytes w =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_pbytes_iff ℓ Pt w _ _).2
      (len_mono_mul (by have := (fits_bytes_iff ℓ Pt w M x).1 hx; simp [toU8]; exact this))
  | pbVarint =>
    dsimp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
      AtomicPureOp.cost, Ty.Fits] at hx ⊢
    exact (fits_pbytes_iff ℓ Pt 10 _ _).2 (by
      have := pbVarint_length_le_bits x; simp only [PNat.val_ofNat]; omega)
  | bytesAppend8 =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt 32 _ _).2 (by
      have h1 := (fits_bytes_iff ℓ Pt 32 M x.1).1 hx.1; have h2 := List.length_take_le 8 x.2
      rw [List.length_append]; simp only [PNat.val_ofNat] at h1 ⊢; omega)
  | bytesAppend16 =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt 32 _ _).2 (by
      have h1 := (fits_bytes_iff ℓ Pt 32 M x.1).1 hx.1; have h2 := List.length_take_le 16 x.2
      rw [List.length_append]; simp only [PNat.val_ofNat] at h1 ⊢; omega)
  | pu32ToNat =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost, Ty.Fits]
    have := bits_le_of_lt (n := x.toNat) x.toBitVec.isLt (by omega : 1 ≤ 32); omega
  | u8ToNat =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost, Ty.Fits]
    have := bits_le_of_lt x.isLt (by omega : 1 ≤ 8); omega
  | u32ToNat =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost, Ty.Fits]
    have := bits_le_of_lt x.isLt (by omega : 1 ≤ 32); omega
  | u64ToNat =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost, Ty.Fits]
    have := bits_le_of_lt x.isLt (by omega : 1 ≤ 64); omega
  | finVal _ =>
    dsimp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
      AtomicPureOp.cost, Ty.Fits, AtomicSort.blocks] at hx ⊢; omega
  | u32BeBytes =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_of_len ℓ Pt 4 (by omega) (by simp [HMAC.toBEBytes])
  | u64LeBytes =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_of_len ℓ Pt 8 (by omega) (by simp [toLEBytes])
  | bv128ToBytes16 =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_of_len ℓ Pt 16 (by omega) (by simp [toLEBytes])
  | bv256ToPbytes32 =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_pbytes_of_len ℓ Pt 32 (by omega) (by simp [SignalPqxdh.word256ToBytes])
  | bv256ToBytes32 =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_of_len ℓ Pt 32 (by omega) (by simp [HMAC.keyToBytes32])
  | bv512ToBytes64 =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_of_len ℓ Pt 64 (by omega) (by simp [LibsignalSpqrV1.coinBytes_length])
  | bv512ToPbytes64 =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_pbytes_of_len ℓ Pt 64 (by omega) (by simp [toU8, LibsignalSpqrV1.coinBytes_length])
  | idKeySerialize =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_of_len ℓ Pt 33 (by omega) (by simp [IdentityKey.serialize, PublicKey.serialize])
  | pkSerialize =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_of_len ℓ Pt 33 (by omega) (by simp [PublicKey.serialize])
  | pkDeserialize =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    rcases (PublicKey.deserialize x).toOption with _ | _ <;> [trivial; (dsimp only [Ty.Fits, AtomicSort.blocks]; omega)]
  | plainToBytes =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact (fits_bytes_iff ℓ Pt 32 _ _).2 (by simp only [List.Vector.toList_length, PNat.val_ofNat]; omega)
  | bytesToPlain =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    split <;> [(dsimp only [Ty.Fits, AtomicSort.blocks]; omega); trivial]
  | parsePreKeyWire =>
    have hxc := (fits_bytes_iff ℓ Pt 32 M x).1 hx
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    rcases e2eDecodePreKeyMsg x with _ | m
    · trivial
    · have h1 : 1 ≤ M + 96 := by omega
      exact ⟨h1, fits_hdrV ℓ Pt h1 m, (fits_bytes_iff ℓ Pt 32 _ _).2
        (by have := List.length_take_le x.length m.inner; simp only [PNat.val_ofNat] at hxc ⊢; omega)⟩
  | partneredInnerBytes =>
    rcases x with ⟨bobAcc, regIdA, hdr, c⟩
    have hcc := (fits_bytes_iff ℓ Pt 32 M c).1 hx.2.2.2
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    rcases h : e2ePartneredInnerBytes bobAcc regIdA (hdrOfV hdr) c with _ | inner
    · trivial
    · exact (fits_bytes_iff ℓ Pt 32 _ _).2 (by
        have := e2ePartneredInnerBytes_length_le bobAcc regIdA (hdrOfV hdr) c h
        simp only [PNat.val_ofNat] at hcc ⊢; omega)
  | wireInnerBytes =>
    have hxc := (fits_bytes_iff ℓ Pt 32 M x).1 hx
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    rcases h : e2eWireInnerBytes x with _ | inner
    · trivial
    · exact (fits_bytes_iff ℓ Pt 32 _ _).2 (by
        have := e2eWireInnerBytes_length_le x h; simp only [PNat.val_ofNat] at hxc ⊢; omega)
  | splitWhisperWire =>
    have hxc := (fits_bytes_iff ℓ Pt 32 M x).1 hx
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    rcases x with _ | ⟨_, body⟩
    · trivial
    · dsimp only; split
      · exact (fits_bytes_iff ℓ Pt 32 _ _).2 (by simp only [List.length_cons, PNat.val_ofNat] at hxc ⊢; omega)
      · trivial
  | signalMsgParse => exact aps_signalMsgParse ℓ Pt x M hx
  | wrapWhisperWire =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    split <;> [(rw [fits_bytes_iff]; simp); exact fits_bytes_take ℓ Pt 32 (K := 2 * (ℓ / 32) + 26) (by omega) _]
  | wrapPreKeyWire =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    split <;> [(rw [fits_bytes_iff]; simp); exact fits_bytes_take ℓ Pt 32 (K := 2 * (ℓ / 32) + 84) (by omega) _]
  | spqrParsePreamble =>
    have hxm := (fits_bytes_iff ℓ Pt 32 M x).1 hx
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    rcases LibsignalSpqrV1.msgPreamble x with _ | p
    · trivial
    · have h1 : 1 ≤ M + 4 := by omega
      exact ⟨h1, h1, h1, (fits_bytes_iff ℓ Pt 32 _ _).2
        (by have := List.length_take_le x.length p.remaining; simp only [PNat.val_ofNat] at hxm ⊢; omega)⟩
  | spqrAssembleMsg =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_take ℓ Pt 32 (K := 3) (by omega) _
  | spqrStateSplit => exact aps_spqrStateSplit ℓ Pt x M
  | spqrStateJoin =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost]
    exact fits_bytes_take ℓ Pt 32 (K := 11000) (by omega) _
  | ghostStateSplit => exact fits_ghostSplitEval ℓ Pt M x hx
  | ghostStateJoin => exact fits_ghostJoinEval ℓ Pt M x hx
  | encodeSessionRecord => exact fits_e2eEncodeSessionRecord ℓ Pt M x hx
  | pu32Lit _ | pu32OfNat | pu32ToU32 | u32ToPu32 | u8Lit _ | u8OfNat | u64Trunc8
  | u32Lit _ | u32OfNat | u32Add | u32Sub | u64Lit _ | u64OfNat | u64Add | u64Sub
  | bytesToU64Le | bv128Lit _ | bv128Xor | bytesToBv128 | bv256Lit _ | pbytesToBv256
  | bytesToBv256 | bv512Lit _ | idKeyOfPbytes | pkOfPbytes | plainDefault | fitPlain =>
    dsimp only [atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, AtomicPureOp.cost,
      Ty.Fits, AtomicSort.blocks]; omega
  | pbytesEq _ _ | bytesEq _ _ | bytesLtOp _ _ | pu32Eq | u8Eq | u8Lt | u32Eq | u32Lt
  | u64Eq | u64Lt | finEq _ | bv128Eq | bv256Eq | idKeyEq | pkEq | plainEq
  | checkShortCiphertext | isValidSignalWire => trivial

/-- Size honesty of the standalone PQXDH pure operation table `pqAtomicOps`. -/
theorem pqAtomicOps_sizeHonest :
    SignalPqxdh.Security.PqOpsSizeHonest _root_.ReductionDsl.pqAtomicOps :=
  atomicPureOps_sizeHonest 0 Empty

/-- Size honesty of the standalone PQXDH coin-only sampler table `pqAtomicSamplers`. -/
theorem pqAtomicSamplers_sizeHonest :
    SignalPqxdh.Security.PqSampSizeHonest _root_.ReductionDsl.pqAtomicSamplers :=
  atomicBaseSamplers_sizeHonest 0 Empty

end Computational.Proofs.ReductionDsl.AtomicSizeHonest
