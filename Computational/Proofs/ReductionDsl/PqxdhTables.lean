/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.CostedTablesCompat -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Size -- proof-setup: allow-public-import
import Mathlib.Algebra.Order.Ring.Star

/-!
# Legacy PQXDH `ReductionDsl` Tables

**Checked by Lean.** Proves `OpsSizeHonest pqxdhOps`, `SampSizeHonest pqSamplers`, codec roundtrips,
and generic `GRedBlockBounded` output bounds for the proof-only legacy tables in
`CostedTablesCompat.lean`.
-/

public section

namespace SignalPqxdh.LegacyCosted

open _root_.ReductionDsl OracleSpec OracleComp

/-! ## Block-size and bit-length helpers -/

theorem blocks_bytes_le_iff (w : ℕ+) (x : Bytes) (M : ℕ) :
    PSort.blocks (.bytes w) x ≤ M ↔ x.length ≤ M * w := by
  have hw : 0 < (w : ℕ) := w.pos
  have hmul : (M + 1) * (w : ℕ) = M * w + w := by ring
  rw [PSort.blocks, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw, hmul]; omega

theorem fits_bytes_iff (w : ℕ+) (M : ℕ) (x : Bytes) :
    (B w).Fits M x ↔ x.length ≤ M * w :=
  blocks_bytes_le_iff w x M

theorem bits_le_self {M : ℕ} (hM : 1 ≤ M) : bits M ≤ M :=
  bits_le_of_lt Nat.lt_two_pow_self hM

private theorem pbVarint_go_length_le :
    ∀ (k f n : ℕ), n < 2 ^ k → (pbVarint.go f n).length ≤ k + 1
  | 0, 0, _, _ | _ + 1, 0, _, _ => by simp [pbVarint.go]
  | 0, f + 1, n, hn => by
    have : n < 128 := by simp at hn; omega
    simp [pbVarint.go, this]
  | k + 1, f + 1, n, hn => by
    unfold pbVarint.go; split
    · simp
    · have ih := pbVarint_go_length_le k f (n / 128) (by rw [pow_succ'] at hn; omega)
      simp only [List.length_cons]; omega

theorem pbVarint_length_le_bits (n : ℕ) : (pbVarint n).length ≤ bits n + 1 :=
  pbVarint_go_length_le (bits n) n n (lt_two_pow_bits n)

/-! ## Operation size honesty -/

theorem pqBytesOps_sizeHonest : OpsSizeHonest pqBytesOps := by
  intro o x M hx
  cases o with
  | lit w v =>
    change (B w).Fits (M + (w + v.length)) v
    rw [fits_bytes_iff]; have := w.pos; nlinarith
  | cat m n =>
    rcases x with ⟨x₁, x₂⟩
    have hx₁ := (fits_bytes_iff m M x₁).1 hx.1
    have hx₂ := (fits_bytes_iff n M x₂).1 hx.2
    have hlen : (x₁ ++ x₂).length = x₁.length + x₂.length := List.length_append
    change (B (m + n)).Fits (M + (m + n)) (x₁ ++ x₂)
    rw [fits_bytes_iff]; simp only [PNat.add_coe]; nlinarith
  | cons b w =>
    have := (fits_bytes_iff w M x).1 hx
    change (B (w + 1)).Fits (M + (w + 1)) (b :: x)
    rw [fits_bytes_iff]; simp only [List.length_cons, PNat.add_coe, PNat.val_ofNat]; nlinarith
  | widen w d =>
    have := (fits_bytes_iff w M x).1 hx
    change (B (w + d)).Fits (M + (w + d)) x
    rw [fits_bytes_iff]; simp only [PNat.add_coe]; nlinarith
  | takeK w k =>
    change (B k).Fits (M + (w + k)) (x.take k)
    rw [fits_bytes_iff]
    have := List.length_take_le k x; have := w.pos; nlinarith
  | take w =>
    rcases x with ⟨n, s⟩
    have := (fits_bytes_iff w M s).1 hx.2
    have := List.length_take_le' n s
    change (B w).Fits (M + (w + 1)) (s.take n)
    rw [fits_bytes_iff]; nlinarith
  | drop w =>
    rcases x with ⟨n, s⟩
    have := (fits_bytes_iff w M s).1 hx.2
    change (B w).Fits (M + (w + 1)) (s.drop n)
    rw [fits_bytes_iff, List.length_drop]
    have := Nat.mul_le_mul_right (w : ℕ) (Nat.le_add_right M ((w : ℕ) + 1)); omega
  | len w =>
    have hxw := (fits_bytes_iff w M x).1 hx
    simp only [Ty.Fits]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · have hx0 : x.length = 0 := by omega
      have := one_le_bits w; rw [hx0]; change 1 ≤ _; omega
    · have h1 : bits x.length ≤ bits ((w : ℕ) * M) := bits_mono (by rw [Nat.mul_comm]; exact hxw)
      have h2 := bits_mul w M; have h3 := bits_le_self hM; omega
  | eq _ _ => trivial
  | varint =>
    simp only [Ty.Fits] at hx
    change (B 10).Fits (M + 10) (pbVarint x)
    rw [fits_bytes_iff]; have := pbVarint_length_le_bits x
    simp only [PNat.val_ofNat]; omega

theorem pqU32Ops_sizeHonest : OpsSizeHonest pqU32Ops := by
  intro o x M _
  cases o with
  | lit _ | ofNat => simp only [Ty.Fits, PSort.blocks]; omega
  | toNat =>
    simp only [Ty.Fits]
    have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    have := bits_le_of_lt hlt (by omega); omega
  | eq => trivial

theorem pqO_sizeHonest : OpsSizeHonest pqxdhOps :=
  OpsSizeHonest.sum pqBytesOps_sizeHonest pqU32Ops_sizeHonest

/-! ## Sampler size honesty -/

theorem word256ToBytes_length (w : BitVec 256) : (word256ToBytes w).length = 32 := by
  simp [word256ToBytes]

theorem word128ToBytes_length (w : BitVec 128) : (word128ToBytes w).length = 16 := by
  simp [word128ToBytes]

theorem mem_support_sampleBytes32 {x : Bytes} (hx : x ∈ support sampleBytes32) :
    x.length = 32 := by
  simp only [sampleBytes32, support_map, Set.mem_image] at hx
  obtain ⟨w, -, rfl⟩ := hx; exact word256ToBytes_length w

theorem mem_support_sampleRandom64 {x : Bytes} (hx : x ∈ support sampleRandom64) :
    x.length = 64 := by
  simp only [sampleRandom64, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hx
  simp [mem_support_sampleBytes32 hb₁, mem_support_sampleBytes32 hb₂]

theorem mem_support_sampleDRKey96 {k : DRKey} (hk : k ∈ support sampleDRKey96) :
    k.rootKey.length = 32 ∧ k.chainKey.length = 32 ∧ k.pqrKey.length = 32 := by
  simp only [sampleDRKey96, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hk
  obtain ⟨rk, hrk, ck, hck, pk, hpk, rfl⟩ := hk
  exact ⟨mem_support_sampleBytes32 hrk, mem_support_sampleBytes32 hck,
    mem_support_sampleBytes32 hpk⟩

theorem mem_support_sampleMessageKeys80 {k : MessageKeys}
    (hk : k ∈ support sampleMessageKeys80) :
    k.cipherKey.length = 32 ∧ k.macKey.length = 32 ∧ k.iv.length = 16 := by
  simp only [sampleMessageKeys80, mem_support_bind_iff, support_map, Set.mem_image,
    support_pure, Set.mem_singleton_iff] at hk
  obtain ⟨ck, hck, mk, hmk, iv, ⟨w, -, rfl⟩, rfl⟩ := hk
  exact ⟨mem_support_sampleBytes32 hck, mem_support_sampleBytes32 hmk, word128ToBytes_length w⟩

theorem mem_support_sampleIndex {N y : ℕ} (hy : y ∈ support (sampleIndex N)) :
    bits y ≤ bits N := by
  unfold sampleIndex at hy; split at hy
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨x, -, rfl⟩ := hy; exact bits_mono (Nat.le_of_lt x.isLt)
  · simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact one_le_bits N

private theorem fits_bytes_of_length_eq (w : ℕ+) {M : ℕ} (hM : 1 ≤ M) {x : Bytes}
    (hx : x.length = w) : (B w).Fits M x := by
  rw [fits_bytes_iff, hx]; simpa using Nat.mul_le_mul_right (w : ℕ) hM

theorem pqSamplers_sizeHonest : SampSizeHonest pqSamplers := by
  intro s _ M _ y hy
  cases s with
  | bool => trivial
  | bytes32 =>
    exact fits_bytes_of_length_eq 32 (by simp [pqSamplers, PSamp.cost, Ty.wd])
      (mem_support_sampleBytes32 hy)
  | random64 =>
    exact fits_bytes_of_length_eq 64 (by simp [pqSamplers, PSamp.cost, Ty.wd])
      (mem_support_sampleRandom64 hy)
  | drKey96 =>
    simp only [pqSamplers, PSamp.run, support_map] at hy
    obtain ⟨k, hk, rfl⟩ := hy; obtain ⟨h1, h2, h3⟩ := mem_support_sampleDRKey96 hk
    have hM : 1 ≤ M + pqSamplers.sCost .drKey96 := by simp [pqSamplers, PSamp.cost, Ty.wd]
    exact ⟨fits_bytes_of_length_eq 32 hM h1, fits_bytes_of_length_eq 32 hM h2,
      fits_bytes_of_length_eq 32 hM h3⟩
  | msgKeys80 =>
    simp only [pqSamplers, PSamp.run, support_map] at hy
    obtain ⟨k, hk, rfl⟩ := hy; obtain ⟨h1, h2, h3⟩ := mem_support_sampleMessageKeys80 hk
    have hM : 1 ≤ M + pqSamplers.sCost .msgKeys80 := by simp [pqSamplers, PSamp.cost, Ty.wd]
    exact ⟨fits_bytes_of_length_eq 32 hM h1, fits_bytes_of_length_eq 32 hM h2,
      fits_bytes_of_length_eq 16 hM h3⟩
  | index N =>
    have := mem_support_sampleIndex hy
    simp only [pqSamplers, PSamp.ty, PSamp.cost, Ty.Fits]; omega

/-! ## Codec roundtrips -/

@[simp] theorem bundleOfV_bundleV (b : PreKeyBundleInput) : bundleOfV (bundleV b) = b := rfl

/-- Inverse of `keyIndRdec`. -/
@[expose] def keyIndRenc : KeyIndResponse → keyIndRT.denote
  | .noneResp => .inl ()
  | .initPrinResp ik s => .inr (.inl (ik, s))
  | .pkResp pk => .inr (.inr (.inl pk))
  | .corrResp ik s => .inr (.inr (.inr (.inl (ik, s))))
  | .bundleResp b => .inr (.inr (.inr (.inr (.inl (bundleV b)))))
  | .hdrResp h => .inr (.inr (.inr (.inr (.inr (.inl (hdrV h))))))
  | .initUnfreshResp dk h =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (drKeyV dk, hdrV h)))))))
  | .acceptFreshResp =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
  | .drKeyResp dk =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (drKeyV dk)))))))))
  | .dhSecretsResp l1 l2 l3 l4 =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l1, (l2, (l3, l4))))))))))))
  | .spkSkResp sk =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk)))))))))

@[simp] theorem keyIndRdec_keyIndRenc (r : KeyIndResponse) : keyIndRdec (keyIndRenc r) = r := by
  cases r <;> rfl

/-- Inverse of `authRdec`. -/
@[expose] def authRenc : AuthResponse → authRT.denote
  | .noneResp => .inl ()
  | .initPrinResp ik s => .inr (.inl (ik, s))
  | .pkResp pk => .inr (.inr (.inl pk))
  | .corrResp ik s => .inr (.inr (.inr (.inl (ik, s))))
  | .bundleResp b => .inr (.inr (.inr (.inr (.inl (bundleV b)))))
  | .sendFreshResp m => .inr (.inr (.inr (.inr (.inr (.inl (preKeyMsgV m))))))
  | .sendUnfreshResp dk rk ck m =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (drKeyV dk, (rk, (ck, preKeyMsgV m)))))))))
  | .recvHonestResp =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
  | .recvUnfreshResp dk rk ck pt =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (drKeyV dk, (rk, (ck, pt)))))))))))
  | .drKeyResp dk =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (drKeyV dk))))))))))
  | .rootKdfResp rk ck =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (rk, ck)))))))))))
  | .dhSecretsResp l1 l2 l3 l4 =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (l1, (l2, (l3, l4)))))))))))))

@[simp] theorem authRdec_authRenc (r : AuthResponse) : authRdec (authRenc r) = r := by
  cases r <;> rfl

/-! ## Legacy output block-size bounds -/

theorem valFits_iff_fits {S : Sig} (B : ℕ) :
    ∀ (t : Ty S) (x : t.denote), ValFits B t x ↔ t.Fits B x
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ | .opt _, none => Iff.rfl
  | .opt t, some a | .sum t _, .inl a => valFits_iff_fits B t a
  | .sum _ u, .inr b => valFits_iff_fits B u b
  | .prod t u, x => and_congr (valFits_iff_fits B t x.1) (valFits_iff_fits B u x.2)
  | .list t, _ => and_congr Iff.rfl
      (forall_congr' fun x => imp_congr_right fun _ => valFits_iff_fits B t x)
  | .tbl t, m => forall_congr' fun i => valFits_iff_fits B t (m i)

theorem one_le_pqSamplers_sCost (s : PSamp) : 1 ≤ pqSamplers.sCost s := by
  cases s <;> simp [pqSamplers, PSamp.cost]

theorem one_le_pqPrimIface_qCost (g : pqPrimIface.Tag) : 1 ≤ pqPrimIface.qCost g := by
  simp only [pqPrimIface]; omega

theorem one_le_pqChalIface_qCost {C : ChallengerOracle} (g : (pqChalIface C).Tag) :
    1 ≤ (pqChalIface C).qCost g := by
  cases g <;> simp only [pqChalIface, ChallengerOracle.qCost] <;> omega

theorem comp_nq_le_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (hq : ∀ g, 1 ≤ I.qCost g) (hs : ∀ s, 1 ≤ I.smp.sCost s)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) : c.nq ≤ c.cost := by
  induction c with
  | ret _ => simp [Comp.nq, Comp.queries, Comp.cost]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at *; omega
  | sample s _ => have := hs s; dsimp only [Comp.nq, Comp.queries, Comp.cost]; omega
  | query g _ => have := hq g; dsimp only [Comp.nq, Comp.queries, Comp.cost]; omega
  | iter K _ p ih | findM K _ p ih | anyM K _ p ih | mapM K _ p ih | foldM K _ _ p ih =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at ih ⊢
    have := Nat.mul_le_mul_left K (le_trans ih (Nat.le_add_right p.cost 1)); omega
  | consumeFirstM K _ p mk ih =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at ih ⊢
    have := Nat.mul_le_mul_left K (le_trans ih (by omega : p.cost ≤ p.cost + mk.cost + 1)); omega

theorem gred_nq_le_totalCost {ι κ : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {G : OracleSpec κ} {C : GameCodec pqSig G} {rIn aIn aOut out : Ty pqSig}
    (hq : ∀ g, 1 ≤ I.qCost g) (hs : ∀ s, 1 ≤ I.smp.sCost s)
    (R : CostedReduction pqxdhOps I G C rIn aIn aOut out) (q : ℕ) :
    R.nq q ≤ R.totalCost q := by
  have hI := comp_nq_le_cost hq hs R.init
  have hH := comp_nq_le_cost hq hs R.handle
  have hF := comp_nq_le_cost hq hs R.finish
  have := Nat.mul_le_mul_left q
    (le_trans hH (le_trans (Nat.le_add_right R.handle.cost C.codecCost) (le_max_right I.uCost _)))
  dsimp only [CostedReduction.nq, CostedReduction.totalQueries,
    CostedReduction.totalCost, Comp.nq] at *; omega

/-- Derives `GRedBlockBounded` from `R.totalCost b.q_total ≤ stepCostBudget S b`. -/
theorem gredBlockBounded_of_totalCost_le {ι κ : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {G : OracleSpec κ} {C : GameCodec pqSig G} {rIn out : Ty pqSig}
    (hS : SampSizeHonest I.smp) (hqCost : ∀ g, 1 ≤ I.qCost g) (hsCost : ∀ s, 1 ≤ I.smp.sCost s)
    (S : Setup) (b : QueryBudget) (ℓ : Nat)
    (R : CostedReduction pqxdhOps I G C rIn .unit .bool out)
    (hCost : R.totalCost b.q_total ≤ stepCostBudget S b) :
    GRedBlockBounded S b ℓ R := by
  intro hq henc A hA x hx y hy
  rw [valFits_iff_fits]
  have hA' : ∀ u, (A u).IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := G)) b.q_total := by
    intro u; convert hA u using 1
    funext q; cases q <;> simp [_root_.ReductionDsl.isGameQuery, _root_.SignalPqxdh.isGameQuery]
  have hEval := R.fits_eval pqO_sizeHonest hS ℓ (fun g x u => (valFits_iff_fits ℓ _ _).1 (hq g x u))
    ℓ (fun t => (valFits_iff_fits ℓ _ _).1 (henc t)) 0 (fun _ => trivial)
    A b.q_total ℓ hA' x ((valFits_iff_fits ℓ _ _).1 hx) y hy
  have hNq := le_trans (gred_nq_le_totalCost hqCost hsCost R b.q_total) hCost
  refine Ty.fits_mono ?_ out y hEval; unfold outputSizeBudget; nlinarith

end SignalPqxdh.LegacyCosted
