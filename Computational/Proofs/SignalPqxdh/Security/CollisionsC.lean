/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.CollisionsB -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic

public section

/-!
# Supermartingale Public-Key Collision Bounds

Bounds honest KEM and X25519 public-key collision probabilities in PQXDH games via pairwise slot
supermartingale potentials preserved across every oracle step.
-/

set_option autoImplicit false

open OracleComp OracleSpec ENNReal MeasureTheory BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

private theorem mul_sub_one_even : ∀ n : Nat, ∃ m : Nat, n * (n - 1) = m * 2
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨0, rfl⟩
  | n + 2 => by
    obtain ⟨m, hm⟩ := mul_sub_one_even (n + 1)
    rw [Nat.add_sub_cancel] at hm
    exact ⟨m + n + 1, by calc (n + 2) * (n + 1) = (n + 1) * n + (n + 1) * 2 := by nat_ring
      _ = m * 2 + (n + 1) * 2 := by rw [hm]
      _ = (m + n + 1) * 2 := by nat_ring⟩

theorem sum_lt_range_const (N : Nat) (c : ℝ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if j < i then c else 0) =
      ((N * (N - 1) : ℕ) : ℝ) * c / 2 := by
  have hinner : ∀ i ∈ Finset.range N,
      (∑ j ∈ Finset.range N, if j < i then c else 0) = (i : ℝ) * c := fun i hi => by
    have hi_lt : i < N := Finset.mem_range.mp hi
    rw [← Finset.sum_filter,
      show (Finset.range N).filter (· < i) = Finset.range i by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; bound_solve,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
    show (∑ i ∈ Finset.range N, (i : ℝ)) = ((N * (N - 1) / 2 : ℕ) : ℝ) by
      rw [← Nat.cast_sum, Finset.sum_range_id]]
  obtain ⟨m, hm⟩ := mul_sub_one_even N
  have hdiv : N * (N - 1) / 2 = m := by bound_solve
  rw [hdiv, hm]; push_cast; ring

private theorem collProb_double_range_le {ι : Type} {QSpec : OracleSpec ι} {St α : Type}
    (N : Nat) (pFixed : ℝ) (hpNonneg : 0 ≤ pFixed)
    (ValidSt : St → Prop) (hasColl : St → Bool) (pairColl : St → Nat → Nat → Bool)
    (pot : St → Nat → Nat → ℝ≥0∞)
    (impl : QueryImpl QSpec (StateT St ProbComp)) (initSt : Bool → St)
    (hInitV : ∀ secb, ValidSt (initSt secb))
    (hValid : ∀ (q : ι) (st : St), ValidSt st → ∀ x ∈ support ((impl q).run st), ValidSt x.2)
    (hStep : ∀ (s1 s2 : Nat) (q : ι) (st : St), ValidSt st →
      probExpect ((impl q).run st) (fun x => pot x.2 s1 s2) ≤ pot st s1 s2)
    (hImp : ∀ st, ValidSt st → hasColl st = true →
      ((List.range N).any (fun s1 => (List.range N).any (fun s2 => pairColl st s1 s2))) = true)
    (hPairZero : ∀ st s1 s2, ¬ s2 < s1 → pairColl st s1 s2 = false)
    (hPairLe : ∀ st s1 s2, 𝒟[(pure (pairColl st s1 s2) : ProbComp Bool)] {true} ≤ pot st s1 s2)
    (hInitPot : ∀ secb s1 s2, pot (initSt secb) s1 s2 ≤ ENNReal.ofReal pFixed)
    (oa : OracleComp (unifSpec + QSpec) α) :
    let fullImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    let runSim : ProbComp (Bool × α × St) := do
      let secb ← $ᵗ Bool
      let (b', finalSt) ← (simulateQ fullImpl oa).run (initSt secb)
      return (secb, b', finalSt)
    (𝒟[runSim >>= fun (_, _, finalSt) => pure (hasColl finalSt)] {true}).toReal ≤
      ((N * (N - 1) : ℕ) : ℝ) * pFixed / 2 := by
  intro fullImpl runSim
  have hSim := fun s1 s2 secb =>
    simulateQ_valid_and_potential_le ValidSt (fun s => pot s s1 s2) impl hValid (hStep s1 s2)
      oa (initSt secb) (hInitV secb)
  have hV_run : ∀ x ∈ support runSim, ValidSt x.2.2 := by
    intro x hx; unfold runSim at hx; supp_norm
    exact (hSim 0 0 _).1 (_, _) ‹_›
  have hPair : ∀ s1 s2 : Nat,
      (𝒟[runSim >>= fun (_, _, st) => pure (pairColl st s1 s2)] {true}).toReal ≤
      if s2 < s1 then pFixed else 0 := fun s1 s2 => by
    by_cases hlt : s2 < s1
    · simp only [hlt, ↓reduceIte]
      have h_enn : 𝒟[runSim >>= fun (_, _, st) => pure (pairColl st s1 s2)] {true} ≤
          ENNReal.ofReal pFixed := by
        rw [evalDist_bind_true_eq_probExpect]; simp only [runSim, probExpect_bind, probExpect_pure]
        refine probExpect_const_le_of_support _ _ _ fun secb _ =>
          ((probExpect_mono_of_support _ _ _ fun x _ => hPairLe x.2 s1 s2).trans
            (hSim s1 s2 secb).2).trans (hInitPot secb s1 s2)
      simpa [ENNReal.toReal_ofReal hpNonneg] using
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h_enn
    · have h0 : 𝒟[runSim >>= fun (_, _, st) => pure (pairColl st s1 s2)] {true} ≤ 0 := by
        rw [evalDist_bind_true_eq_probExpect]
        exact probExpect_const_le_of_support _ _ 0 fun x _ => by simp [hPairZero x.2.2 s1 s2 hlt]
      rw [le_antisymm h0 zero_le]; simp [hlt]
  calc (𝒟[runSim >>= fun (_, _, st) => pure (hasColl st)] {true}).toReal
      ≤ (𝒟[runSim >>= fun (_, _, st) =>
          pure ((List.range N).any (fun s1 => (List.range N).any (fun s2 => pairColl st s1 s2)))]
          {true}).toReal :=
        toReal_bind_bool_mono_of_support runSim _ _ (fun x hx hd => hImp x.2.2 (hV_run x hx) hd)
    _ ≤ ∑ s1 ∈ Finset.range N, (𝒟[runSim >>= fun (_, _, st) =>
          pure ((List.range N).any (fun s2 => pairColl st s1 s2))] {true}).toReal :=
        toReal_any_range_le_sum runSim N (fun s1 x => (List.range N).any (fun s2 => pairColl x.2.2 s1 s2))
    _ ≤ ∑ s1 ∈ Finset.range N, ∑ s2 ∈ Finset.range N,
          (𝒟[runSim >>= fun (_, _, st) => pure (pairColl st s1 s2)] {true}).toReal :=
        Finset.sum_le_sum fun s1 _ => toReal_any_range_le_sum runSim N (fun s2 x => pairColl x.2.2 s1 s2)
    _ ≤ ∑ s1 ∈ Finset.range N, ∑ s2 ∈ Finset.range N, if s2 < s1 then pFixed else 0 :=
        Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum fun s2 _ => hPair s1 s2
    _ = ((N * (N - 1) : ℕ) : ℝ) * pFixed / 2 := sum_lt_range_const N pFixed

theorem kemCollProb_simulateQ_le {ι : Type} {QSpec : OracleSpec ι}
    {St α : Type} (S : Setup) (getBundles : St → List ((Nat × Nat) × SpkBundleEntry))
    (initSt : Bool → St) (hInit : ∀ secb, getBundles (initSt secb) = [])
    (impl : QueryImpl QSpec (StateT St ProbComp))
    (hValid : ∀ (q : ι) (st : St), ValidSpkBundlesKem S (getBundles st) →
      ∀ x ∈ support ((impl q).run st), ValidSpkBundlesKem S (getBundles x.2))
    (hStep : ∀ (b1 b2 : Nat) (q : ι) (st : St), ValidSpkBundlesKem S (getBundles st) →
      probExpect ((impl q).run st) (fun x => kemPairPotential S (getBundles x.2) b1 b2) ≤
        kemPairPotential S (getBundles st) b1 b2)
    (oa : OracleComp (unifSpec + QSpec) α) :
    let fullImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    let runSim : ProbComp (Bool × α × St) := do
      let secb ← $ᵗ Bool
      let (b', finalSt) ← (simulateQ fullImpl oa).run (initSt secb)
      return (secb, b', finalSt)
    (𝒟[runSim >>= fun (_, _, finalSt) =>
      pure (hasDuplicateBytes (allHonestKemPks (getBundles finalSt)))] {true}).toReal ≤
      ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 256 := by
  intro fullImpl runSim
  refine (collProb_double_range_le S.N_spk_tot Pfixed_pk_kem pfixed_pk_kem_nonneg
    (fun s => ValidSpkBundlesKem S (getBundles s))
    (fun s => hasDuplicateBytes (allHonestKemPks (getBundles s)))
    (fun s b1 b2 => hasKemBundlePairCollAt S (getBundles s) b1 b2)
    (fun s b1 b2 => kemPairPotential S (getBundles s) b1 b2)
    impl initSt (fun secb => hInit secb ▸ validSpkBundlesKem_nil S) hValid hStep
    (fun st hV hd => hasDuplicateBytes_allHonestKemPks_imp_any_double_range S (getBundles st) hV hd)
    (fun _ _ _ h => by simp [hasKemBundlePairCollAt, h])
    (fun st b1 b2 => evalDist_hasKemBundlePairCollAt_le_potential S (getBundles st) b1 b2)
    (fun secb b1 b2 => hInit secb ▸ kemPairPotential_nil_le S b1 b2) oa).trans_eq ?_
  unfold Pfixed_pk_kem; rw [pow_succ 2 255]; ring

/-! ## EC collision supermartingale -/

@[expose] def ecPrinSlotIdx (u : Nat) : Nat := u

@[expose] def ecSpkSlotIdx (S : Setup) (p : Nat × Nat) : Nat :=
  S.N_id + spkSlotFlatIdx S p

@[expose] def ecOpkSlotIdx (S : Setup) (p : Nat × Nat × Nat) : Nat :=
  S.N_id + S.N_spk_tot + opkSlotFlatIdx S p

@[expose] def IsSendSessionId (S : Setup) : SessionId S → Prop
  | .sendOPK _ _     => True
  | .sendNoOPK _ _   => True
  | .recvOPK _ _ _   => False
  | .recvNoOPK _ _ _ => False

@[expose] def sessSlotFlatIdx (S : Setup) : SessionId S → Nat
  | .sendOPK u i     => u.val * S.N_send_opk + i.val
  | .sendNoOPK u i   => S.N_id * S.N_send_opk + (u.val * S.N_send_no_opk + i.val)
  | .recvOPK _ _ _   => 0
  | .recvNoOPK _ _ _ => 0

@[expose] def ecSessSlotIdx (S : Setup) (sid : SessionId S) : Nat :=
  S.N_id + S.N_spk_tot + S.N_opk_tot + sessSlotFlatIdx S sid

theorem ecSpkSlotIdx_inj (S : Setup) {k1 k2 : Nat × Nat}
    (h1 : k1.2 < S.N_recv) (h2 : k2.2 < S.N_recv)
    (heq : ecSpkSlotIdx S k1 = ecSpkSlotIdx S k2) : k1 = k2 :=
  spkSlotFlatIdx_inj S h1 h2 (Nat.add_left_cancel heq)

theorem opkSlotFlatIdx_lt (S : Setup) {u j o : Nat}
    (hu : u < S.N_id) (hj : j < S.N_recv) (ho : o < S.N_opk) :
    opkSlotFlatIdx S (u, j, o) < S.N_opk_tot :=
  pair_flat_lt (spkSlotFlatIdx_lt S hu hj) ho

theorem opkSlotFlatIdx_inj (S : Setup) {k1 k2 : Nat × Nat × Nat}
    (hj1 : k1.2.1 < S.N_recv) (ho1 : k1.2.2 < S.N_opk)
    (hj2 : k2.2.1 < S.N_recv) (ho2 : k2.2.2 < S.N_opk)
    (heq : opkSlotFlatIdx S k1 = opkSlotFlatIdx S k2) : k1 = k2 := by
  rcases k1 with ⟨u1, j1, o1⟩; rcases k2 with ⟨u2, j2, o2⟩
  rcases pair_flat_inj ho1 ho2 heq with ⟨huj, ho⟩
  rcases pair_flat_inj hj1 hj2 huj with ⟨hu, hj⟩
  exact Prod.ext hu (Prod.ext hj ho)

theorem ecOpkSlotIdx_inj (S : Setup) {k1 k2 : Nat × Nat × Nat}
    (hj1 : k1.2.1 < S.N_recv) (ho1 : k1.2.2 < S.N_opk)
    (hj2 : k2.2.1 < S.N_recv) (ho2 : k2.2.2 < S.N_opk)
    (heq : ecOpkSlotIdx S k1 = ecOpkSlotIdx S k2) : k1 = k2 :=
  opkSlotFlatIdx_inj S hj1 ho1 hj2 ho2 (Nat.add_left_cancel heq)

theorem sessSlotFlatIdx_lt (S : Setup) (sid : SessionId S) (h : IsSendSessionId S sid) :
    sessSlotFlatIdx S sid < S.N_send_tot := by
  cases sid with
  | sendOPK u i =>
    have := pair_flat_lt u.isLt i.isLt
    dsimp only [sessSlotFlatIdx, Setup.N_send_tot, Setup.N_send_opk_tot]; bound_solve
  | sendNoOPK u i =>
    have := pair_flat_lt u.isLt i.isLt
    dsimp only [sessSlotFlatIdx, Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]; bound_solve
  | recvOPK _ _ _ | recvNoOPK _ _ _ => exact False.elim h

theorem sessSlotFlatIdx_inj (S : Setup) {s1 s2 : SessionId S}
    (h1 : IsSendSessionId S s1) (h2 : IsSendSessionId S s2)
    (heq : sessSlotFlatIdx S s1 = sessSlotFlatIdx S s2) : s1 = s2 := by
  cases s1 with
  | sendOPK u1 i1 =>
    cases s2 with
    | sendOPK u2 i2 =>
      rcases pair_flat_inj i1.isLt i2.isLt heq with ⟨hu, hi⟩; rw [Fin.ext hu, Fin.ext hi]
    | sendNoOPK u2 i2 =>
      exfalso; have := pair_flat_lt u1.isLt i1.isLt; dsimp [sessSlotFlatIdx] at heq; bound_solve
    | recvOPK _ _ _ | recvNoOPK _ _ _ => exact False.elim h2
  | sendNoOPK u1 i1 =>
    cases s2 with
    | sendOPK u2 i2 =>
      exfalso; have := pair_flat_lt u2.isLt i2.isLt; dsimp [sessSlotFlatIdx] at heq; bound_solve
    | sendNoOPK u2 i2 =>
      rcases pair_flat_inj i1.isLt i2.isLt (Nat.add_left_cancel heq) with ⟨hu, hi⟩
      rw [Fin.ext hu, Fin.ext hi]
    | recvOPK _ _ _ | recvNoOPK _ _ _ => exact False.elim h2
  | recvOPK _ _ _ | recvNoOPK _ _ _ => exact False.elim h1

theorem ecSessSlotIdx_inj (S : Setup) {s1 s2 : SessionId S}
    (h1 : IsSendSessionId S s1) (h2 : IsSendSessionId S s2)
    (heq : ecSessSlotIdx S s1 = ecSessSlotIdx S s2) : s1 = s2 :=
  sessSlotFlatIdx_inj S h1 h2 (Nat.add_left_cancel heq)

@[expose] def hasTaggedPairCollAt (tagged : List (Nat × Bytes)) (s1 s2 : Nat) : Bool :=
  decide (s2 < s1) &&
  match tagged.find? (fun p => p.1 == s1), tagged.find? (fun p => p.1 == s2) with
  | some (_, pk1), some (_, pk2) => pk1 == pk2
  | _, _                         => false

theorem find?_fst_eq_some (tagged : List (Nat × Bytes)) (h : (tagged.map Prod.fst).Nodup) :
    ∀ p ∈ tagged, tagged.find? (fun x => x.1 == p.1) = some p :=
  find?_slot_eq_some Prod.fst tagged h

@[expose] def ValidTaggedPks (N : Nat) (tagged : List (Nat × Bytes)) : Prop :=
  (∀ p ∈ tagged, p.1 < N) ∧ (tagged.map Prod.fst).Nodup

theorem hasDuplicateBytes_map_snd_imp_any_double_range (N : Nat)
    (tagged : List (Nat × Bytes)) (hV : ValidTaggedPks N tagged)
    (hdup : hasDuplicateBytes (tagged.map Prod.snd) = true) :
    ((List.range N).any (fun s1 => (List.range N).any (fun s2 =>
        hasTaggedPairCollAt tagged s1 s2))) = true := by
  obtain ⟨p1, hp1, p2, hp2, hne, hpk⟩ := exists_distinct_of_hasDuplicateBytes_map Prod.fst Prod.snd tagged hV.2 hdup
  have hf1 := find?_fst_eq_some tagged hV.2 p1 hp1
  have hf2 := find?_fst_eq_some tagged hV.2 p2 hp2
  simp only [List.any_eq_true, List.mem_range]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨_, hV.1 p2 hp2, _, hV.1 p1 hp1, by simp [hasTaggedPairCollAt, hlt, hf1, hf2, hpk]⟩
  · exact ⟨_, hV.1 p1 hp1, _, hV.1 p2 hp2, by simp [hasTaggedPairCollAt, hgt, hf1, hf2, hpk]⟩

/-- Lower-triangle (`s2 < s1`) supermartingale potential for X25519 public-key collisions, charging
    `Pfixed_pk_ec` while either slot is unfilled. -/
@[expose] noncomputable def ecPairPotential (P : Primitives) (tagged : List (Nat × Bytes)) (s1 s2 : Nat) :
    ℝ≥0∞ :=
  if s2 < s1 then
    match tagged.find? (fun p => p.1 == s1), tagged.find? (fun p => p.1 == s2) with
    | some (_, pk1), some (_, pk2) => 𝒟[(pure (P.pow8 pk1 == P.pow8 pk2) : ProbComp Bool)] {true}
    | _, _ => ENNReal.ofReal Pfixed_pk_ec
  else
    0

theorem evalDist_hasTaggedPairCollAt_le_potential (P : Primitives)
    (tagged : List (Nat × Bytes)) (s1 s2 : Nat) :
    𝒟[(pure (hasTaggedPairCollAt tagged s1 s2) : ProbComp Bool)] {true} ≤
      ecPairPotential P tagged s1 s2 := by
  unfold hasTaggedPairCollAt ecPairPotential
  by_cases hlt : s2 < s1
  · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
    cases tagged.find? (fun p => p.1 == s1) with
    | none => simp
    | some p1 =>
      cases tagged.find? (fun p => p.1 == s2) with
      | none => simp
      | some p2 =>
        dsimp only
        by_cases heq : (p1.2 == p2.2) = true
        · simp [heq, show (P.pow8 p1.2 == P.pow8 p2.2) = true by
            rw [beq_iff_eq] at heq ⊢; exact congrArg P.pow8 heq]
        · simp [heq]
  · simp [hlt]

theorem ecPairPotential_nil_le (P : Primitives) (s1 s2 : Nat) :
    ecPairPotential P [] s1 s2 ≤ ENNReal.ofReal Pfixed_pk_ec := by
  unfold ecPairPotential; split_ifs <;> simp

theorem find?_fst_none_of_not_mem (tagged : List (Nat × Bytes)) (s : Nat)
    (h : s ∉ tagged.map Prod.fst) :
    tagged.find? (fun p => p.1 == s) = none := by
  rw [List.find?_eq_none]; intro p hp hbeq
  exact h ((beq_iff_eq.mp hbeq) ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem find?_insert_fresh :
    ∀ (L1 L2 : List (Nat × Bytes)) (sNew : Nat) (pkNew : Bytes) (s : Nat),
      sNew ∉ (L1 ++ L2).map Prod.fst →
      (L1 ++ (sNew, pkNew) :: L2).find? (fun p => p.1 == s) =
        if sNew == s then some (sNew, pkNew) else (L1 ++ L2).find? (fun p => p.1 == s)
  | [], L2, sNew, pkNew, s, _ => by cases h : (sNew == s) <;> simp [h]
  | (s0, pk0) :: tl, L2, sNew, pkNew, s, hFresh => by
    simp only [List.cons_append, List.map_cons, List.mem_cons, not_or] at hFresh
    simp only [List.cons_append, List.find?]
    by_cases hs0 : (s0 == s) = true
    · have hsNew : (sNew == s) = false := beq_eq_false_iff_ne.mpr fun h => hFresh.1 (h.trans (beq_iff_eq.mp hs0).symm)
      simp [hs0, hsNew]
    · simp [hs0, find?_insert_fresh tl L2 sNew pkNew s hFresh.2]

theorem probExpect_sampleScalar32_ec_coll_le (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (targetPk : Bytes) :
    probExpect sampleScalar32
      (fun sk => 𝒟[(pure (P.pow8 (P.x25519Base sk) == P.pow8 targetPk) : ProbComp Bool)] {true}) ≤
      ENNReal.ofReal Pfixed_pk_ec := by
  rw [← evalDist_bind_true_eq_probExpect, ← ENNReal.ofReal_toReal (measure_ne_top _ {true})]
  exact ENNReal.ofReal_le_ofReal (hP.ec_coll_bound_real targetPk)

private theorem probExpect_taggedPair_insert_fresh_le {c : ℝ≥0∞} (eqFn : Bytes → Bytes → Bool)
    (hComm : ∀ a b, eqFn a b = eqFn b a) (fNew : Bytes → Bytes)
    (hBound : ∀ target, probExpect sampleScalar32
      (fun sk => 𝒟[(pure (eqFn (fNew sk) target) : ProbComp Bool)] {true}) ≤ c)
    (L1 L2 : List (Nat × Bytes)) (sNew s1 s2 : Nat)
    (hFresh : sNew ∉ (L1 ++ L2).map Prod.fst) (cond : Prop) [Decidable cond] (hNe : cond → s1 ≠ s2) :
    let pot (L : List (Nat × Bytes)) : ℝ≥0∞ :=
      if cond then
        match L.find? (fun p => p.1 == s1), L.find? (fun p => p.1 == s2) with
        | some (_, pk1), some (_, pk2) => 𝒟[(pure (eqFn pk1 pk2) : ProbComp Bool)] {true}
        | _, _ => c
      else 0
    probExpect sampleScalar32 (fun sk => pot (L1 ++ (sNew, fNew sk) :: L2)) ≤ pot (L1 ++ L2) := by
  intro pot
  have hnone := find?_fst_none_of_not_mem (L1 ++ L2) sNew hFresh
  dsimp only [pot]
  by_cases hc : cond
  · have hne := hNe hc
    simp only [hc, ↓reduceIte]
    simp_rw [find?_insert_fresh L1 L2 sNew _ s1 hFresh, find?_insert_fresh L1 L2 sNew _ s2 hFresh]
    by_cases hs1 : (sNew == s1) = true
    · have heq1 : sNew = s1 := by cond_solve
      have hs2 : (sNew == s2) = false := by cond_solve
      simp only [hs1, hs2, heq1 ▸ hnone, ↓reduceIte, Bool.false_eq_true]
      cases (L1 ++ L2).find? (fun p => p.1 == s2) with
      | none => simp [probExpect_const]
      | some p2 => exact hBound p2.2
    · simp only [Bool.not_eq_true] at hs1
      by_cases hs2 : (sNew == s2) = true
      · have heq2 : sNew = s2 := by cond_solve
        simp only [hs1, hs2, heq2 ▸ hnone, ↓reduceIte, Bool.false_eq_true]
        cases (L1 ++ L2).find? (fun p => p.1 == s1) with
        | none => simp [probExpect_const]
        | some p1 => simp_rw [hComm p1.2]; exact hBound p1.2
      · simp only [Bool.not_eq_true] at hs2
        simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte, probExpect_const, le_rfl]
  · simp [hc, probExpect_const]

theorem probExpect_ecPairPotential_insert_fresh_le (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (L1 L2 : List (Nat × Bytes)) (sNew : Nat) (s1 s2 : Nat)
    (hFresh : sNew ∉ (L1 ++ L2).map Prod.fst) :
    probExpect sampleScalar32
      (fun sk => ecPairPotential P (L1 ++ (sNew, P.pow8 (P.x25519Base sk)) :: L2) s1 s2) ≤
      ecPairPotential P (L1 ++ L2) s1 s2 :=
  probExpect_taggedPair_insert_fresh_le (fun a b => P.pow8 a == P.pow8 b)
    (fun _ _ => Bool.beq_comm) (fun sk => P.pow8 (P.x25519Base sk))
    (fun target => by
      simp only [hP.pow8_idemp]; exact probExpect_sampleScalar32_ec_coll_le P hP target)
    L1 L2 sNew s1 s2 hFresh (s2 < s1) (fun h => by bound_solve)

theorem simulateQ_valid_and_ecPairPotential_le
    {ι : Type} {QSpec : OracleSpec ι} {St α : Type}
    (P : Primitives) (ValidSt : St → Prop) (getTagged : St → List (Nat × Bytes))
    (impl : QueryImpl QSpec (StateT St ProbComp))
    (hValid : ∀ (q : ι) (st : St), ValidSt st →
      ∀ x ∈ support ((impl q).run st), ValidSt x.2)
    (s1 s2 : Nat)
    (hStep : ∀ (q : ι) (st : St), ValidSt st →
      probExpect ((impl q).run st) (fun x => ecPairPotential P (getTagged x.2) s1 s2) ≤
        ecPairPotential P (getTagged st) s1 s2)
    (oa : OracleComp (unifSpec + QSpec) α) (st : St)
    (hV : ValidSt st) :
    (∀ x ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St
      ProbComp) + impl) oa).run st),
      ValidSt x.2) ∧
    probExpect ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
      impl) oa).run st)
      (fun x => ecPairPotential P (getTagged x.2) s1 s2) ≤
      ecPairPotential P (getTagged st) s1 s2 :=
  simulateQ_valid_and_potential_le ValidSt (fun s => ecPairPotential P (getTagged s) s1 s2)
    impl hValid hStep oa st hV

theorem ecCollProb_le_of_step
    {ι : Type} {QSpec : OracleSpec ι} {St α : Type}
    (N : Nat) (P : Primitives) (ValidSt : St → Prop) (getTagged : St → List (Nat × Bytes))
    (hasColl : St → Bool)
    (impl : QueryImpl QSpec (StateT St ProbComp))
    (initSt : Bool → St)
    (hInitV : ∀ secb, ValidSt (initSt secb))
    (hInitE : ∀ secb, getTagged (initSt secb) = [])
    (hValidTagged : ∀ st, ValidSt st → ValidTaggedPks N (getTagged st))
    (hCollEq : ∀ st, ValidSt st → hasColl st = hasDuplicateBytes ((getTagged st).map Prod.snd))
    (hValid : ∀ (q : ι) (st : St), ValidSt st →
      ∀ x ∈ support ((impl q).run st), ValidSt x.2)
    (hStep : ∀ (q : ι) (st : St) (s1 s2 : Nat), ValidSt st →
      probExpect ((impl q).run st) (fun x => ecPairPotential P (getTagged x.2) s1 s2) ≤
        ecPairPotential P (getTagged st) s1 s2)
    (oa : OracleComp (unifSpec + QSpec) α) :
    let fullImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    let runSim : ProbComp (Bool × α × St) := do
      let secb ← $ᵗ Bool
      let (b', finalSt) ← (simulateQ fullImpl oa).run (initSt secb)
      return (secb, b', finalSt)
    (𝒟[runSim >>= fun (_, _, finalSt) => pure (hasColl finalSt)] {true}).toReal ≤
      ((N * (N - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 := by
  intro fullImpl runSim
  refine (collProb_double_range_le N Pfixed_pk_ec pfixed_pk_ec_nonneg ValidSt hasColl
    (fun s s1 s2 => hasTaggedPairCollAt (getTagged s) s1 s2)
    (fun s s1 s2 => ecPairPotential P (getTagged s) s1 s2)
    impl initSt hInitV hValid (fun s1 s2 q st hV => hStep q st s1 s2 hV)
    (fun st hV hd => hasDuplicateBytes_map_snd_imp_any_double_range N (getTagged st)
      (hValidTagged st hV) (hCollEq st hV ▸ hd))
    (fun _ _ _ h => by simp [hasTaggedPairCollAt, h])
    (fun st s1 s2 => evalDist_hasTaggedPairCollAt_le_potential P (getTagged st) s1 s2)
    (fun secb s1 s2 => hInitE secb ▸ ecPairPotential_nil_le P s1 s2) oa).trans_eq ?_
  unfold Pfixed_pk_ec; ring

/-! ## Slot-list invariants -/

@[expose] def ValidPrincipals (S : Setup) (principals : List (Nat × PrincipalEntry)) : Prop :=
  (∀ e ∈ principals, e.1 < S.N_id) ∧ (principals.map Prod.fst).Nodup

@[expose] def ValidSpkBundles (S : Setup) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) : Prop :=
  (∀ e ∈ spkBundles, e.1.1 < S.N_id ∧ e.1.2 < S.N_recv) ∧
  (spkBundles.map (fun e => ecSpkSlotIdx S e.1)).Nodup

@[expose] def ValidOpkEntries (S : Setup) (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) : Prop :=
  (∀ e ∈ opkEntries, e.1.1 < S.N_id ∧ e.1.2.1 < S.N_recv ∧ e.1.2.2 < S.N_opk) ∧
  (opkEntries.map (fun e => ecOpkSlotIdx S e.1)).Nodup

@[expose] def ValidSessionIds (S : Setup) (sids : List (SessionId S)) : Prop :=
  (∀ s ∈ sids, IsSendSessionId S s) ∧ (sids.map (ecSessSlotIdx S)).Nodup

@[expose] def ValidEcLists (S : Setup)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (sids : List (SessionId S)) : Prop :=
  ValidPrincipals S principals ∧ ValidSpkBundles S spkBundles ∧
  ValidOpkEntries S opkEntries ∧ ValidSessionIds S sids

theorem validEcLists_nil (S : Setup) : ValidEcLists S [] [] [] [] :=
  ⟨⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩,
   ⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩,
   ⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩,
   ⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩⟩

@[expose] def ecTaggedFromLists (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (sessPks : List (SessionId S × Bytes)) : List (Nat × Bytes) :=
  (principals.map (fun (u, e) => (ecPrinSlotIdx u, P.pow8 e.ikAPk))) ++
  (spkBundles.map (fun (k, b) => (ecSpkSlotIdx S k, P.pow8 b.spkPk))) ++
  (opkEntries.map (fun (k, o) => (ecOpkSlotIdx S k, P.pow8 o.opkPk))) ++
  (sessPks.map (fun (sid, pk) => (ecSessSlotIdx S sid, P.pow8 pk)))

theorem nodup_append_of_lt_le {L1 L2 : List Nat} {M : Nat}
    (h1 : L1.Nodup) (h2 : L2.Nodup)
    (hlt : ∀ x ∈ L1, x < M) (hle : ∀ y ∈ L2, M ≤ y) :
    (L1 ++ L2).Nodup :=
  h1.append h2 fun x hx1 hx2 => by have := hlt x hx1; have := hle x hx2; bound_solve

theorem map_fst_ecTaggedFromLists (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (sessPks : List (SessionId S × Bytes)) :
    (ecTaggedFromLists S P principals spkBundles opkEntries sessPks).map Prod.fst =
      (principals.map Prod.fst) ++
      (spkBundles.map (fun e => ecSpkSlotIdx S e.1)) ++
      (opkEntries.map (fun e => ecOpkSlotIdx S e.1)) ++
      ((sessPks.map Prod.fst).map (ecSessSlotIdx S)) := by
  unfold ecTaggedFromLists ecPrinSlotIdx
  simp [List.map_append, List.map_map, Function.comp_def]

private theorem ecTagged_band_bounds (S : Setup)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (sessPks : List (SessionId S × Bytes)) :
    (ValidPrincipals S principals → ∀ x ∈ principals.map Prod.fst, x < S.N_id) ∧
    (∀ x ∈ spkBundles.map (fun e => ecSpkSlotIdx S e.1), S.N_id ≤ x) ∧
    (ValidSpkBundles S spkBundles → ∀ x ∈ spkBundles.map (fun e => ecSpkSlotIdx S e.1), x < S.N_id + S.N_spk_tot) ∧
    (∀ x ∈ opkEntries.map (fun e => ecOpkSlotIdx S e.1), S.N_id + S.N_spk_tot ≤ x) ∧
    (ValidOpkEntries S opkEntries → ∀ x ∈ opkEntries.map (fun e => ecOpkSlotIdx S e.1), x < S.N_id + S.N_spk_tot + S.N_opk_tot) ∧
    (∀ x ∈ (sessPks.map Prod.fst).map (ecSessSlotIdx S), S.N_id + S.N_spk_tot + S.N_opk_tot ≤ x) := by
  refine ⟨fun hV x hx => ?_, fun x hx => ?_, fun hV x hx => ?_, fun x hx => ?_, fun hV x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact hV.1 e he
  · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; unfold ecSpkSlotIdx; bound_solve
  · rcases List.mem_map.mp hx with ⟨⟨⟨_, _⟩, _⟩, he, rfl⟩
    have := spkSlotFlatIdx_lt S (hV.1 _ he).1 (hV.1 _ he).2; unfold ecSpkSlotIdx; bound_solve
  · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; unfold ecOpkSlotIdx; bound_solve
  · rcases List.mem_map.mp hx with ⟨⟨⟨_, _, _⟩, _⟩, he, rfl⟩
    have := opkSlotFlatIdx_lt S (hV.1 _ he).1 (hV.1 _ he).2.1 (hV.1 _ he).2.2; unfold ecOpkSlotIdx; bound_solve
  · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; unfold ecSessSlotIdx; bound_solve

theorem validTaggedPks_ecTaggedFromLists (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (sessPks : List (SessionId S × Bytes))
    (hV : ValidEcLists S principals spkBundles opkEntries (sessPks.map Prod.fst)) :
    ValidTaggedPks S.N_dh (ecTaggedFromLists S P principals spkBundles opkEntries sessPks) := by
  rcases hV with ⟨hP_v, hS_v, hO_v, hSess_v⟩
  have hb := ecTagged_band_bounds S principals spkBundles opkEntries sessPks
  have h4_lt : ∀ x ∈ (sessPks.map Prod.fst).map (ecSessSlotIdx S), x < S.N_dh := fun x hx => by
    rcases List.mem_map.mp hx with ⟨sid, hsid, rfl⟩
    have := sessSlotFlatIdx_lt S sid (hSess_v.1 sid hsid); unfold ecSessSlotIdx Setup.N_dh; bound_solve
  have h12_lt : ∀ x ∈ (principals.map Prod.fst) ++ (spkBundles.map (fun e => ecSpkSlotIdx S e.1)),
      x < S.N_id + S.N_spk_tot := fun x hx =>
    (List.mem_append.mp hx).elim (fun h => by have := hb.1 hP_v x h; bound_solve) (hb.2.2.1 hS_v x)
  have h123_lt : ∀ x ∈ ((principals.map Prod.fst) ++ (spkBundles.map (fun e => ecSpkSlotIdx S e.1))) ++
        (opkEntries.map (fun e => ecOpkSlotIdx S e.1)), x < S.N_id + S.N_spk_tot + S.N_opk_tot := fun x hx =>
    (List.mem_append.mp hx).elim (fun h => by have := h12_lt x h; bound_solve) (hb.2.2.2.2.1 hO_v x)
  have h1234 := nodup_append_of_lt_le
    (nodup_append_of_lt_le (nodup_append_of_lt_le hP_v.2 hS_v.2 (hb.1 hP_v) hb.2.1) hO_v.2 h12_lt hb.2.2.2.1)
    hSess_v.2 h123_lt hb.2.2.2.2.2
  refine ⟨fun p hp => ?_, map_fst_ecTaggedFromLists S P _ _ _ _ ▸ h1234⟩
  have hmem := List.mem_map_of_mem (f := Prod.fst) hp
  rw [map_fst_ecTaggedFromLists] at hmem
  exact (List.mem_append.mp hmem).elim
    (fun h => by have := h123_lt p.1 h; unfold Setup.N_dh; bound_solve) (h4_lt p.1)

private theorem valid_slot_cons {α : Type} [BEq α] [LawfulBEq α] {P : α → Prop} {slot : α → Nat}
    {a : α} {L : List α} (ha : P a) (hV : (∀ x ∈ L, P x) ∧ (L.map slot).Nodup)
    (hFresh : L.any (fun x => x == a) = false) (hInj : ∀ x, P x → slot x = slot a → x = a) :
    ((∀ x ∈ a :: L, P x) ∧ ((a :: L).map slot).Nodup) ∧ slot a ∉ L.map slot := by
  have hnot : slot a ∉ L.map slot := fun hmem => by
    rcases List.mem_map.mp hmem with ⟨x, hx, hEq⟩
    have hany : L.any (fun y => y == a) = true :=
      List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr (hInj x (hV.1 x hx) hEq)⟩
    rw [hFresh] at hany; cases hany
  exact ⟨⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hV.1 x),
    List.nodup_cons.mpr ⟨hnot, hV.2⟩⟩, hnot⟩

private theorem valid_kv_slot_cons {K V : Type} [BEq K] [LawfulBEq K] {Pr : K → Prop} {slot : K → Nat}
    {k : K} {v : V} {L : List (K × V)} (hk : Pr k)
    (hV : (∀ e ∈ L, Pr e.1) ∧ (L.map (fun e => slot e.1)).Nodup)
    (hFresh : L.any (fun (k', _) => k' == k) = false) (hInj : ∀ k', Pr k' → slot k' = slot k → k' = k) :
    ((∀ e ∈ (k, v) :: L, Pr e.1) ∧ (((k, v) :: L).map (fun e => slot e.1)).Nodup) ∧
    slot k ∉ L.map (fun e => slot e.1) := by
  have hnot : slot k ∉ L.map (fun e => slot e.1) := fun hmem => by
    rcases List.mem_map.mp hmem with ⟨⟨k', b⟩, he, hEq⟩
    have hany : L.any (fun (k'', _) => k'' == k) = true :=
      List.any_eq_true.mpr ⟨(k', b), he, beq_iff_eq.mpr (hInj k' (hV.1 (k', b) he) hEq)⟩
    rw [hFresh] at hany; cases hany
  exact ⟨⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hk) (hV.1 e),
    List.nodup_cons.mpr ⟨hnot, hV.2⟩⟩, hnot⟩

theorem validPrincipals_cons (S : Setup) (u : Fin S.N_id) (entry : PrincipalEntry)
    (principals : List (Nat × PrincipalEntry)) (hV : ValidPrincipals S principals)
    (hFresh : principals.any (fun (idx, _) => idx == u.val) = false) :
    ValidPrincipals S ((u.val, entry) :: principals) ∧ u.val ∉ principals.map Prod.fst :=
  valid_kv_slot_cons (Pr := (· < S.N_id)) (slot := id) u.isLt hV hFresh fun _ _ h => h

theorem validSpkBundles_cons (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv)
    (bEntry : SpkBundleEntry) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (hV : ValidSpkBundles S spkBundles)
    (hFresh : spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false) :
    ValidSpkBundles S (((u.val, j.val), bEntry) :: spkBundles) ∧
    ecSpkSlotIdx S (u.val, j.val) ∉ spkBundles.map (fun e => ecSpkSlotIdx S e.1) :=
  valid_kv_slot_cons (Pr := fun k : Nat × Nat => k.1 < S.N_id ∧ k.2 < S.N_recv)
    (slot := ecSpkSlotIdx S) ⟨u.isLt, j.isLt⟩ hV hFresh fun _ h hEq => ecSpkSlotIdx_inj S h.2 j.isLt hEq

theorem validOpkEntries_cons (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (oEntry : OpkEntry) (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (hV : ValidOpkEntries S opkEntries)
    (hFresh : opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false) :
    ValidOpkEntries S (((u.val, j.val, o.val), oEntry) :: opkEntries) ∧
    ecOpkSlotIdx S (u.val, j.val, o.val) ∉ opkEntries.map (fun e => ecOpkSlotIdx S e.1) :=
  valid_kv_slot_cons (Pr := fun k : Nat × Nat × Nat => k.1 < S.N_id ∧ k.2.1 < S.N_recv ∧ k.2.2 < S.N_opk)
    (slot := ecOpkSlotIdx S) ⟨u.isLt, j.isLt, o.isLt⟩ hV hFresh fun _ h hEq =>
      ecOpkSlotIdx_inj S h.2.1 h.2.2 j.isLt o.isLt hEq

theorem validSessionIds_cons (S : Setup) (sid : SessionId S) (sids : List (SessionId S))
    (hSend : IsSendSessionId S sid) (hV : ValidSessionIds S sids)
    (hFresh : sids.any (fun s => s == sid) = false) :
    ValidSessionIds S (sid :: sids) ∧ ecSessSlotIdx S sid ∉ sids.map (ecSessSlotIdx S) :=
  valid_slot_cons hSend hV hFresh fun _ h hEq => ecSessSlotIdx_inj S h hSend hEq

private theorem not_mem_of_lt_bound {L : List Nat} {x M : Nat}
    (hx : x < M) (hL : ∀ y ∈ L, M ≤ y) : x ∉ L := fun h => by have := hL x h; bound_solve

private theorem not_mem_of_ge_bound {L : List Nat} {x M : Nat}
    (hx : M ≤ x) (hL : ∀ y ∈ L, y < M) : x ∉ L := fun h => by have := hL x h; bound_solve

theorem probExpect_ecTaggedFromLists_cons_prin_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (u : Fin S.N_id)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (sessPks : List (SessionId S × Bytes))
    (hNotIn : u.val ∉ principals.map Prod.fst) (mkEntry : Bytes → PrincipalEntry)
    (hik : ∀ sk, (mkEntry sk).ikAPk = P.x25519Base sk) (s1 s2 : Nat) :
    probExpect sampleScalar32 (fun sk =>
      ecPairPotential P (ecTaggedFromLists S P ((u.val, mkEntry sk) :: principals) spkBundles opkEntries sessPks) s1 s2) ≤
      ecPairPotential P (ecTaggedFromLists S P principals spkBundles opkEntries sessPks) s1 s2 := by
  have hb := ecTagged_band_bounds S principals spkBundles opkEntries sessPks
  have hu := u.isLt
  have hFresh : ecPrinSlotIdx u.val ∉ (ecTaggedFromLists S P principals spkBundles opkEntries sessPks).map Prod.fst := by
    rw [map_fst_ecTaggedFromLists]; simp only [List.mem_append, not_or, ecPrinSlotIdx]
    exact ⟨⟨⟨hNotIn, not_mem_of_lt_bound hu hb.2.1⟩,
      not_mem_of_lt_bound (by bound_solve) hb.2.2.2.1⟩, not_mem_of_lt_bound (by bound_solve) hb.2.2.2.2.2⟩
  have heq : ∀ sk, ecTaggedFromLists S P ((u.val, mkEntry sk) :: principals) spkBundles opkEntries sessPks =
      [] ++ (ecPrinSlotIdx u.val, P.pow8 (P.x25519Base sk)) ::
        ecTaggedFromLists S P principals spkBundles opkEntries sessPks := fun sk => by simp [ecTaggedFromLists, hik sk]
  simp_rw [heq]; exact probExpect_ecPairPotential_insert_fresh_le P hP [] _ (ecPrinSlotIdx u.val) s1 s2 hFresh

theorem probExpect_ecTaggedFromLists_cons_spk_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (u : Fin S.N_id) (j : Fin S.N_recv)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (sessPks : List (SessionId S × Bytes))
    (hVP : ValidPrincipals S principals)
    (hNotIn : ecSpkSlotIdx S (u.val, j.val) ∉ spkBundles.map (fun e => ecSpkSlotIdx S e.1))
    (mkEntry : Bytes → SpkBundleEntry) (hspk : ∀ sk, (mkEntry sk).spkPk = P.x25519Base sk) (s1 s2 : Nat) :
    probExpect sampleScalar32 (fun sk =>
      ecPairPotential P (ecTaggedFromLists S P principals (((u.val, j.val), mkEntry sk) :: spkBundles) opkEntries sessPks) s1 s2) ≤
      ecPairPotential P (ecTaggedFromLists S P principals spkBundles opkEntries sessPks) s1 s2 := by
  let L1 := principals.map (fun (u, e) => (ecPrinSlotIdx u, P.pow8 e.ikAPk))
  let L2 := (spkBundles.map (fun (k, b) => (ecSpkSlotIdx S k, P.pow8 b.spkPk))) ++
    (opkEntries.map (fun (k, o) => (ecOpkSlotIdx S k, P.pow8 o.opkPk))) ++
    (sessPks.map (fun (sid, pk) => (ecSessSlotIdx S sid, P.pow8 pk)))
  have hL : L1 ++ L2 = ecTaggedFromLists S P principals spkBundles opkEntries sessPks := by
    simp [L1, L2, ecTaggedFromLists, List.append_assoc]
  have hb := ecTagged_band_bounds S principals spkBundles opkEntries sessPks
  have hsp := spkSlotFlatIdx_lt S u.isLt j.isLt
  have hFresh : ecSpkSlotIdx S (u.val, j.val) ∉ (L1 ++ L2).map Prod.fst := by
    rw [hL, map_fst_ecTaggedFromLists]; simp only [List.mem_append, not_or]
    exact ⟨⟨⟨not_mem_of_ge_bound (by unfold ecSpkSlotIdx; bound_solve) (hb.1 hVP), hNotIn⟩,
      not_mem_of_lt_bound (by unfold ecSpkSlotIdx; bound_solve) hb.2.2.2.1⟩,
      not_mem_of_lt_bound (by unfold ecSpkSlotIdx; bound_solve) hb.2.2.2.2.2⟩
  have heq : ∀ sk, ecTaggedFromLists S P principals (((u.val, j.val), mkEntry sk) :: spkBundles) opkEntries sessPks =
      L1 ++ (ecSpkSlotIdx S (u.val, j.val), P.pow8 (P.x25519Base sk)) :: L2 :=
    fun sk => by simp [L1, L2, ecTaggedFromLists, hspk sk, List.append_assoc]
  simp_rw [heq, ← hL]; exact probExpect_ecPairPotential_insert_fresh_le P hP L1 L2 _ s1 s2 hFresh

theorem probExpect_ecTaggedFromLists_cons_opk_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (sessPks : List (SessionId S × Bytes))
    (hVP : ValidPrincipals S principals) (hVS : ValidSpkBundles S spkBundles)
    (hNotIn : ecOpkSlotIdx S (u.val, j.val, o.val) ∉ opkEntries.map (fun e => ecOpkSlotIdx S e.1))
    (mkEntry : Bytes → OpkEntry) (hopk : ∀ sk, (mkEntry sk).opkPk = P.x25519Base sk) (s1 s2 : Nat) :
    probExpect sampleScalar32 (fun sk =>
      ecPairPotential P (ecTaggedFromLists S P principals spkBundles (((u.val, j.val, o.val), mkEntry sk) :: opkEntries) sessPks) s1 s2) ≤
      ecPairPotential P (ecTaggedFromLists S P principals spkBundles opkEntries sessPks) s1 s2 := by
  let L1 := (principals.map (fun (u, e) => (ecPrinSlotIdx u, P.pow8 e.ikAPk))) ++
    (spkBundles.map (fun (k, b) => (ecSpkSlotIdx S k, P.pow8 b.spkPk)))
  let L2 := (opkEntries.map (fun (k, o) => (ecOpkSlotIdx S k, P.pow8 o.opkPk))) ++
    (sessPks.map (fun (sid, pk) => (ecSessSlotIdx S sid, P.pow8 pk)))
  have hL : L1 ++ L2 = ecTaggedFromLists S P principals spkBundles opkEntries sessPks := by
    simp [L1, L2, ecTaggedFromLists, List.append_assoc]
  have hb := ecTagged_band_bounds S principals spkBundles opkEntries sessPks
  have hop := opkSlotFlatIdx_lt S u.isLt j.isLt o.isLt
  have hFresh : ecOpkSlotIdx S (u.val, j.val, o.val) ∉ (L1 ++ L2).map Prod.fst := by
    rw [hL, map_fst_ecTaggedFromLists]; simp only [List.mem_append, not_or]
    exact ⟨⟨⟨not_mem_of_ge_bound (by unfold ecOpkSlotIdx; bound_solve) (hb.1 hVP),
      not_mem_of_ge_bound (by unfold ecOpkSlotIdx; bound_solve) (hb.2.2.1 hVS)⟩, hNotIn⟩,
      not_mem_of_lt_bound (by unfold ecOpkSlotIdx; bound_solve) hb.2.2.2.2.2⟩
  have heq : ∀ sk, ecTaggedFromLists S P principals spkBundles (((u.val, j.val, o.val), mkEntry sk) :: opkEntries) sessPks =
      L1 ++ (ecOpkSlotIdx S (u.val, j.val, o.val), P.pow8 (P.x25519Base sk)) :: L2 :=
    fun sk => by simp [L1, L2, ecTaggedFromLists, hopk sk, List.append_assoc]
  simp_rw [heq, ← hL]; exact probExpect_ecPairPotential_insert_fresh_le P hP L1 L2 _ s1 s2 hFresh

theorem probExpect_ecTaggedFromLists_cons_sess_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sid : SessionId S)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (sessPks : List (SessionId S × Bytes))
    (hVP : ValidPrincipals S principals) (hVS : ValidSpkBundles S spkBundles) (hVO : ValidOpkEntries S opkEntries)
    (hNotIn : ecSessSlotIdx S sid ∉ (sessPks.map Prod.fst).map (ecSessSlotIdx S)) (s1 s2 : Nat) :
    probExpect sampleScalar32 (fun sk =>
      ecPairPotential P (ecTaggedFromLists S P principals spkBundles opkEntries ((sid, P.x25519Base sk) :: sessPks)) s1 s2) ≤
      ecPairPotential P (ecTaggedFromLists S P principals spkBundles opkEntries sessPks) s1 s2 := by
  have hb := ecTagged_band_bounds S principals spkBundles opkEntries sessPks
  refine probExpect_ecPairPotential_insert_fresh_le P hP
    ((principals.map (fun (u, e) => (ecPrinSlotIdx u, P.pow8 e.ikAPk))) ++
     (spkBundles.map (fun (k, b) => (ecSpkSlotIdx S k, P.pow8 b.spkPk))) ++
     (opkEntries.map (fun (k, o) => (ecOpkSlotIdx S k, P.pow8 o.opkPk))))
    (sessPks.map (fun (sid, pk) => (ecSessSlotIdx S sid, P.pow8 pk)))
    (ecSessSlotIdx S sid) s1 s2 ?_
  change ecSessSlotIdx S sid ∉ (ecTaggedFromLists S P principals spkBundles opkEntries sessPks).map Prod.fst
  rw [map_fst_ecTaggedFromLists]; simp only [List.mem_append, not_or]
  exact ⟨⟨⟨not_mem_of_ge_bound (by unfold ecSessSlotIdx; bound_solve) (hb.1 hVP),
    not_mem_of_ge_bound (by unfold ecSessSlotIdx; bound_solve) (hb.2.2.1 hVS)⟩,
    not_mem_of_ge_bound (by unfold ecSessSlotIdx; bound_solve) (hb.2.2.2.2.1 hVO)⟩, hNotIn⟩

private theorem valid_map_flag_preserve {K V : Type} {pk : V → Bytes} {slot : K → Nat}
    {Pr : K → Prop} (upd : K × V → K × V) (L : List (K × V))
    (hfst : ∀ p, (upd p).1 = p.1) (hpk : ∀ p, pk (upd p).2 = pk p.2)
    (hV : (∀ e ∈ L, Pr e.1) ∧ (L.map (fun e => slot e.1)).Nodup) :
    ((∀ e ∈ L.map upd, Pr e.1) ∧ ((L.map upd).map (fun e => slot e.1)).Nodup) ∧
    (L.map upd).map (fun (k, v) => (slot k, pk v)) = L.map (fun (k, v) => (slot k, pk v)) := by
  have hS : (L.map upd).map (fun e => slot e.1) = L.map (fun e => slot e.1) := by
    rw [List.map_map]; exact List.map_congr_left fun p _ => by simp only [Function.comp_def, hfst p]
  refine ⟨⟨fun x hx => ?_, hS ▸ hV.2⟩, ?_⟩
  · rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; rw [hfst p]; exact hV.1 p hp
  · rw [List.map_map]; exact List.map_congr_left fun p _ => by
      simp only [Function.comp_def, hfst p, hpk p]

theorem validPrincipals_map_corrupted (S : Setup) (P : Primitives) (uIdx : Nat)
    (principals : List (Nat × PrincipalEntry)) (hV : ValidPrincipals S principals) :
    ValidPrincipals S (principals.map (fun (idx, e) =>
      if idx == uIdx then (idx, { e with corrupted := true }) else (idx, e))) ∧
    (principals.map (fun (idx, e) =>
      if idx == uIdx then (idx, { e with corrupted := true }) else (idx, e))).map
        (fun (u, e) => (ecPrinSlotIdx u, P.pow8 e.ikAPk)) =
      principals.map (fun (u, e) => (ecPrinSlotIdx u, P.pow8 e.ikAPk)) :=
  valid_map_flag_preserve (pk := fun e => P.pow8 e.ikAPk) (slot := ecPrinSlotIdx)
    (Pr := (· < S.N_id)) _ principals
    (fun ⟨_, _⟩ => by dsimp; cond_solve!) (fun ⟨_, _⟩ => by dsimp; cond_solve!) hV

theorem validOpkEntries_map_consumed (S : Setup) (P : Primitives) (key : Nat × Nat × Nat)
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (hV : ValidOpkEntries S opkEntries) :
    ValidOpkEntries S (opkEntries.map (fun (idx, e) =>
      if idx == key then (idx, { e with consumed := true }) else (idx, e))) ∧
    (opkEntries.map (fun (idx, e) =>
      if idx == key then (idx, { e with consumed := true }) else (idx, e))).map
        (fun (k, o) => (ecOpkSlotIdx S k, P.pow8 o.opkPk)) =
      opkEntries.map (fun (k, o) => (ecOpkSlotIdx S k, P.pow8 o.opkPk)) :=
  valid_map_flag_preserve (pk := fun o => P.pow8 o.opkPk) (slot := ecOpkSlotIdx S)
    (Pr := fun k => k.1 < S.N_id ∧ k.2.1 < S.N_recv ∧ k.2.2 < S.N_opk) _ opkEntries
    (fun ⟨_, _⟩ => by dsimp; cond_solve!) (fun ⟨_, _⟩ => by dsimp; cond_solve!) hV

theorem validSpkBundles_map_revealed (S : Setup) (P : Primitives) (key : Nat × Nat)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (hV : ValidSpkBundles S spkBundles) :
    ValidSpkBundles S (spkBundles.map (fun (idx, e) =>
      if idx == key then (idx, { e with revealed := true }) else (idx, e))) ∧
    (spkBundles.map (fun (idx, e) =>
      if idx == key then (idx, { e with revealed := true }) else (idx, e))).map
        (fun (k, b) => (ecSpkSlotIdx S k, P.pow8 b.spkPk)) =
      spkBundles.map (fun (k, b) => (ecSpkSlotIdx S k, P.pow8 b.spkPk)) :=
  valid_map_flag_preserve (pk := fun b => P.pow8 b.spkPk) (slot := ecSpkSlotIdx S)
    (Pr := fun k => k.1 < S.N_id ∧ k.2 < S.N_recv) _ spkBundles
    (fun ⟨_, _⟩ => by dsimp; cond_solve!) (fun ⟨_, _⟩ => by dsimp; cond_solve!) hV

/-! ## `KeyInd` EC collision step -/

@[expose] def sessPksKeyInd (S : Setup) (st : KeyIndState S) : List (SessionId S × Bytes) :=
  st.sessions.map (fun s => (s.sid, s.hdr.ekAPk))

@[expose] def ecTaggedKeyInd (S : Setup) (P : Primitives) (st : KeyIndState S) : List (Nat × Bytes) :=
  ecTaggedFromLists S P st.principals st.spkBundles st.opkEntries (sessPksKeyInd S st)

@[expose] def ValidKeyIndEc (S : Setup) (st : KeyIndState S) : Prop :=
  ValidEcLists S st.principals st.spkBundles st.opkEntries ((sessPksKeyInd S st).map Prod.fst)

theorem runKeyIndInitiate_ec_step (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (hSend : IsSendSessionId S sid) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) (s1 s2 : Nat) (hV : ValidKeyIndEc S st) :
    (∀ x ∈ support ((runKeyIndInitiate useRo S P sid u bundle).run st), ValidKeyIndEc S x.2) ∧
    probExpect ((runKeyIndInitiate useRo S P sid u bundle).run st)
      (fun x => ecPairPotential P (ecTaggedKeyInd S P x.2) s1 s2) ≤
      ecPairPotential P (ecTaggedKeyInd S P st) s1 s2 := by
  rcases hV with ⟨hVP, hVS, hVO, hVSess⟩
  have hV0 : ValidKeyIndEc S st := ⟨hVP, hVS, hVO, hVSess⟩
  unfold runKeyIndInitiate; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hFresh : st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hFresh' : ((sessPksKeyInd S st).map Prod.fst).any (fun s => s == sid) = false := by
      simpa [sessPksKeyInd, List.any_map, Function.comp_def] using hFresh
    have hCons := validSessionIds_cons S sid ((sessPksKeyInd S st).map Prod.fst) hSend hVSess hFresh'
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [StateT.run_pure, probExpect_pure, hV0]
    | some p =>
      rcases p with ⟨_, uEntry⟩; dsimp only
      cases !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind]
        cases hSig : !(P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hPost : ∀ (ekASk : Bytes) (se : KeyIndInitiatorEntry S) (rc : List (Bytes × DRKey)),
              se.sid = sid → se.hdr.ekAPk = P.x25519Base ekASk →
              ValidKeyIndEc S { st with sessions := se :: st.sessions, roCache := rc } ∧
              ecTaggedKeyInd S P { st with sessions := se :: st.sessions, roCache := rc } =
                ecTaggedFromLists S P st.principals st.spkBundles st.opkEntries
                  ((sid, P.x25519Base ekASk) :: sessPksKeyInd S st) := fun ekASk se rc hSid hEk =>
            ⟨⟨hVP, hVS, hVO, by simpa [sessPksKeyInd, hSid] using hCons.1⟩,
             by simp [ecTaggedKeyInd, sessPksKeyInd, hSid, hEk]⟩
          refine ⟨fun x hx => ?_, ?_⟩
          · simp only [MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨ekASk, _, kemCoins, _, hx⟩
            cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
            | none => rw [hEnc] at hx; supp_solve
            | some val =>
              rcases val with ⟨ss, kemCt⟩; rw [hEnc] at hx; dsimp only at hx
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                MonadAttach.mem_support_bind, bind_assoc, pure_bind] at hx
              rcases hx with ⟨⟨_, _⟩, _, hx⟩
              split at hx <;> (supp_norm; cases hHon : findHonestPrincipal P st.principals bundle.ikB <;>
                (simp only [hHon] at *; supp_norm; refine (hPost ekASk _ _ ?_ ?_).1 <;> rfl))
          · simp only [probExpect_bind]
            rw [probExpect_swap sampleScalar32 sampleCoins32]
            apply probExpect_const_le_of_support; intro kemCoins _
            cases P.kemEncaps bundle.pqspkB kemCoins with
            | none => simp [StateT.run_pure, probExpect_pure]
            | some val =>
              rcases val with ⟨ss, kemCt⟩; dsimp only
              refine le_trans (probExpect_mono_of_support sampleScalar32 _
                (fun ekASk => ecPairPotential P (ecTaggedFromLists S P st.principals st.spkBundles
                  st.opkEntries ((sid, P.x25519Base ekASk) :: sessPksKeyInd S st)) s1 s2)
                fun ekASk _ => probExpect_const_le_of_support _ _ _ fun x hx => by
                  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                    MonadAttach.mem_support_bind, bind_assoc, pure_bind] at hx
                  rcases hx with ⟨⟨_, _⟩, _, hx⟩
                  split at hx <;> (supp_norm; cases hHon : findHonestPrincipal P st.principals bundle.ikB <;>
                    (simp only [hHon] at *; supp_norm
                     refine le_of_eq (congrArg (ecPairPotential P · s1 s2) (hPost ekASk _ _ ?_ ?_).2) <;> rfl)))
                (probExpect_ecTaggedFromLists_cons_sess_le S P hP sid st.principals st.spkBundles
                  st.opkEntries (sessPksKeyInd S st) hVP hVS hVO hCons.2 s1 s2)
        · simp only [↓reduceIte, StateT.run_pure, probExpect_bind, probExpect_pure]
          exact ⟨fun x hx => by supp_solve, by simp⟩
      · simp [StateT.run_pure, probExpect_pure, hV0]
  · simp [StateT.run_pure, probExpect_pure, hV0]

local macro "prove_pres_ec" : tactic =>
  `(tactic| repeat (first
    | with_reducible apply PreservesAt.pure
    | with_reducible apply PreservesAt.get_bind
    | (with_reducible apply PreservesAt.liftM_bind; intro _)
    | ((with_reducible apply PreservesAt.recordKeyIndResp_pure); intro _; rfl)
    | ((with_reducible apply PreservesAt.set_bind); rfl)
    | (split; try dsimp only)))

theorem pqxdhKeyIndImpl_ec_step (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (q : KeyIndQuery S) (st : KeyIndState S) (s1 s2 : Nat) (hV : ValidKeyIndEc S st) :
    (∀ x ∈ support ((pqxdhKeyIndImpl useRo S P q).run st), ValidKeyIndEc S x.2) ∧
    probExpect ((pqxdhKeyIndImpl useRo S P q).run st)
      (fun x => ecPairPotential P (ecTaggedKeyInd S P x.2) s1 s2) ≤
      ecPairPotential P (ecTaggedKeyInd S P st) s1 s2 := by
  let projT := fun s : KeyIndState S => (s.principals, s.spkBundles, s.opkEntries, sessPksKeyInd S s)
  have h_from_projT : ∀ m : StateT (KeyIndState S) ProbComp KeyIndResponse,
      PreservesAt projT st m →
      (∀ x ∈ support (m.run st), ValidKeyIndEc S x.2) ∧
      probExpect (m.run st) (fun x => ecPairPotential P (ecTaggedKeyInd S P x.2) s1 s2) ≤
        ecPairPotential P (ecTaggedKeyInd S P st) s1 s2 := fun m hp => by
    have h1 : ∀ x ∈ support (m.run st), ValidKeyIndEc S x.2 ∧ ecTaggedKeyInd S P x.2 = ecTaggedKeyInd S P st :=
      fun x hx => by
        have h := hp x hx
        have hp1 : x.2.principals = st.principals := congrArg Prod.fst h
        have hp2 : x.2.spkBundles = st.spkBundles := congrArg (Prod.fst ∘ Prod.snd) h
        have hp3 : x.2.opkEntries = st.opkEntries := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h
        have hp4 : sessPksKeyInd S x.2 = sessPksKeyInd S st := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h
        exact ⟨⟨hp1 ▸ hV.1, hp2 ▸ hV.2.1, hp3 ▸ hV.2.2.1, hp4 ▸ hV.2.2.2⟩,
          by unfold ecTaggedKeyInd; rw [hp1, hp2, hp3, hp4]⟩
    exact ⟨fun x hx => (h1 x hx).1, probExpect_const_le_of_support _ _ _ fun x hx => by rw [(h1 x hx).2]⟩
  rcases hV with ⟨hVP, hVS, hVO, hVSess⟩
  have hV0 : ValidKeyIndEc S st := ⟨hVP, hVS, hVO, hVSess⟩
  cases q with
  | initPrin u =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine ⟨fun x hx => by supp_norm; exact ⟨(validPrincipals_cons S u _ st.principals hVP hFresh).1, hVS, hVO, hVSess⟩, ?_⟩
      simp only [probExpect_bind, probExpect_pure]
      rw [probExpect_swap sampleScalar32 sampleScalar32]
      refine probExpect_const_le_of_support _ _ _ fun secIKAsign _ =>
        probExpect_ecTaggedFromLists_cons_prin_le S P hP u st.principals st.spkBundles st.opkEntries
          (sessPksKeyInd S st)
          (validPrincipals_cons S u { secIKA0 := [], ikAPk := [], secIKAsign := [], ikSignPk := [], corrupted := false }
            st.principals hVP hFresh).2
          (fun sk => {
            secIKA0 := sk, ikAPk := P.x25519Base sk,
            secIKAsign := secIKAsign, ikSignPk := P.sigPkGen secIKAsign, corrupted := false })
          (fun _ => rfl) s1 s2
    · simp [StateT.run_pure, probExpect_pure, hV0]
  | corruptIK u =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [StateT.run_pure, probExpect_pure, hV0]
    | some p =>
      rcases p with ⟨_, _⟩; dsimp only
      have h_corr := validPrincipals_map_corrupted S P u.val st.principals hVP
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, probExpect_pure]
      exact ⟨fun x hx => by supp_norm; exact ⟨h_corr.1, hVS, hVO, hVSess⟩,
        by unfold ecTaggedKeyInd ecTaggedFromLists; dsimp only [sessPksKeyInd]; rw [h_corr.2]⟩
  | genSPK u j =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [StateT.run_pure, probExpect_pure, hV0]
      | some p =>
        rcases p with ⟨_, uEntry⟩; dsimp only
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
        refine ⟨fun x hx => by supp_norm; exact ⟨hVP, (validSpkBundles_cons S u j _ st.spkBundles hVS hFresh).1, hVO, hVSess⟩, ?_⟩
        simp only [probExpect_bind, probExpect_pure]
        rw [probExpect_swap sampleScalar32 sampleRandom64]
        refine probExpect_const_le_of_support _ _ _ fun rSpk _ => ?_
        rw [probExpect_swap sampleScalar32 (sampleKemKeyGen P)]
        refine probExpect_const_le_of_support _ _ _ fun ⟨pqspkPk, pqspkSk⟩ _ => ?_
        rw [probExpect_swap sampleScalar32 sampleRandom64]
        refine probExpect_const_le_of_support _ _ _ fun rPq _ =>
          probExpect_ecTaggedFromLists_cons_spk_le S P hP u j st.principals st.spkBundles
            st.opkEntries (sessPksKeyInd S st) hVP
            (validSpkBundles_cons S u j { spkSk := [], spkPk := [], spkSig := [], pqspkSk := [], pqspkPk := [], pqspkSig := [] }
              st.spkBundles hVS hFresh).2
            (fun spkSk => {
              spkSk := spkSk, spkPk := P.x25519Base spkSk,
              spkSig := P.sigSign uEntry.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk,
              pqspkSk := pqspkSk, pqspkPk := pqspkPk,
              pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq })
            (fun _ => rfl) s1 s2
    · simp [StateT.run_pure, probExpect_pure, hV0]
  | genOPK u j o =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine ⟨fun x hx => by supp_norm; exact ⟨hVP, hVS, (validOpkEntries_cons S u j o _ st.opkEntries hVO hFresh).1, hVSess⟩, ?_⟩
      simp only [probExpect_bind, probExpect_pure]
      exact probExpect_ecTaggedFromLists_cons_opk_le S P hP u j o st.principals st.spkBundles
        st.opkEntries (sessPksKeyInd S st) hVP hVS
        (validOpkEntries_cons S u j o { opkSk := [], opkPk := [], consumed := false } st.opkEntries hVO hFresh).2
        (fun opkSk => { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false })
        (fun _ => rfl) s1 s2
    · simp [StateT.run_pure, probExpect_pure, hV0]
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · exact runKeyIndInitiate_ec_step useRo S P hP (.sendOPK u i) trivial u bundle st s1 s2 hV0
    · simp [StateT.run_pure, probExpect_pure, hV0]
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · exact runKeyIndInitiate_ec_step useRo S P hP (.sendNoOPK u i) trivial u bundle st s1 s2 hV0
    · simp [StateT.run_pure, probExpect_pure, hV0]
  | acceptOPK k j o hdr =>
    have hp : PreservesAt (fun s : KeyIndState S =>
        (s.principals, s.spkBundles, s.opkEntries.map (fun (idx, o) => (ecOpkSlotIdx S idx, P.pow8 o.opkPk)),
         s.opkEntries.map Prod.fst, s.sessions)) st (pqxdhKeyIndImpl useRo S P (.acceptOPK k j o hdr)) := by
      unfold pqxdhKeyIndImpl; dsimp only
      repeat (first
        | with_reducible apply PreservesAt.pure
        | with_reducible apply PreservesAt.get_bind
        | (with_reducible apply PreservesAt.liftM_bind; intro _)
        | ((with_reducible apply PreservesAt.recordKeyIndResp_pure); intro _; rfl)
        | ((with_reducible apply PreservesAt.set_bind);
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by
              dsimp only; rw [List.map_map]
              exact List.map_congr_left fun ⟨_, _⟩ _ => by simp only [Function.comp_def]; cond_solve!)
              (Prod.ext (by
                dsimp only; rw [List.map_map]
                exact List.map_congr_left fun ⟨_, _⟩ _ => by simp only [Function.comp_def]; cond_solve!) rfl))))
        | (split; try dsimp only))
    have h_supp : ∀ x ∈ support ((pqxdhKeyIndImpl useRo S P (.acceptOPK k j o hdr)).run st),
        ValidKeyIndEc S x.2 ∧ ecTaggedKeyInd S P x.2 = ecTaggedKeyInd S P st := fun x hx => by
      have h := hp x hx
      have hp1 : x.2.principals = st.principals := congrArg Prod.fst h
      have hp2 : x.2.spkBundles = st.spkBundles := congrArg (Prod.fst ∘ Prod.snd) h
      have hp3 : x.2.opkEntries.map (fun (idx, o) => (ecOpkSlotIdx S idx, P.pow8 o.opkPk)) =
          st.opkEntries.map (fun (idx, o) => (ecOpkSlotIdx S idx, P.pow8 o.opkPk)) := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h
      have hp4 : x.2.opkEntries.map Prod.fst = st.opkEntries.map Prod.fst := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
      have hp5 : sessPksKeyInd S x.2 = sessPksKeyInd S st :=
        congrArg (List.map fun s : KeyIndInitiatorEntry S => (s.sid, s.hdr.ekAPk))
          (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h)
      refine ⟨⟨hp1 ▸ hVP, hp2 ▸ hVS, ⟨fun e he => ?_, ?_⟩, hp5 ▸ hVSess⟩,
        by unfold ecTaggedKeyInd ecTaggedFromLists; rw [hp1, hp2, hp3, hp5]⟩
      · rcases List.mem_map.mp (hp4 ▸ List.mem_map_of_mem he) with ⟨e', he', heq⟩; exact heq ▸ hVO.1 e' he'
      · exact (show x.2.opkEntries.map (fun e => ecOpkSlotIdx S e.1) = st.opkEntries.map (fun e => ecOpkSlotIdx S e.1) by
          simpa [List.map_map, Function.comp_def] using congrArg (List.map (ecOpkSlotIdx S)) hp4) ▸ hVO.2
    exact ⟨fun x hx => (h_supp x hx).1,
      probExpect_const_le_of_support _ _ _ fun x hx => by rw [(h_supp x hx).2]⟩
  | testSession sid | revealSessionKey sid =>
    apply h_from_projT; unfold pqxdhKeyIndImpl; dsimp only
    repeat (first
      | with_reducible apply PreservesAt.pure
      | with_reducible apply PreservesAt.get_bind
      | ((with_reducible apply PreservesAt.set_bind); rfl)
      | ((with_reducible apply PreservesAt.set_bind);
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by
            dsimp only [projT, sessPksKeyInd]; rw [List.map_map]
            exact List.map_congr_left fun e _ => by simp only [Function.comp_def]; cond_solve!))))
      | (split; try dsimp only))
  | acceptNoOPK _ _ _ _ | roQuery _ | revealDhSecrets =>
    apply h_from_projT; unfold pqxdhKeyIndImpl; dsimp only; prove_pres_ec
  | registerKey _ =>
    apply h_from_projT; unfold pqxdhKeyIndImpl registerAdvKey; dsimp only; prove_pres_ec
  | revealSpkSk u j =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => simp [StateT.run_pure, probExpect_pure, hV0]
    | some bp =>
      rcases bp with ⟨_, _⟩; dsimp only
      have h_rev := validSpkBundles_map_revealed S P (u.val, j.val) st.spkBundles hVS
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, probExpect_pure]
      exact ⟨fun x hx => by supp_norm; exact ⟨hVP, h_rev.1, hVO, hVSess⟩,
        by unfold ecTaggedKeyInd ecTaggedFromLists; dsimp only [sessPksKeyInd]; rw [h_rev.2]⟩

/-! ## Upper-triangle initiator `dh2` collision potential -/

@[expose] def hasUpperTaggedPairCollAt (tagged : List (Nat × Bytes)) (s1 s2 : Nat) : Bool :=
  decide (s1 < s2) &&
  match tagged.find? (fun p => p.1 == s1), tagged.find? (fun p => p.1 == s2) with
  | some (_, v1), some (_, v2) => v1 == v2
  | _, _                       => false

theorem hasDuplicateBytes_map_snd_imp_any_upper_double_range (N : Nat)
    (tagged : List (Nat × Bytes)) (hV : ValidTaggedPks N tagged)
    (hdup : hasDuplicateBytes (tagged.map Prod.snd) = true) :
    ((List.range N).any (fun s1 => (List.range N).any (fun s2 =>
        hasUpperTaggedPairCollAt tagged s1 s2))) = true := by
  obtain ⟨p1, hp1, p2, hp2, hne, hpk⟩ := exists_distinct_of_hasDuplicateBytes_map Prod.fst Prod.snd tagged hV.2 hdup
  have hf1 := find?_fst_eq_some tagged hV.2 p1 hp1
  have hf2 := find?_fst_eq_some tagged hV.2 p2 hp2
  simp only [List.any_eq_true, List.mem_range]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨_, hV.1 p1 hp1, _, hV.1 p2 hp2, by simp [hasUpperTaggedPairCollAt, hlt, hf1, hf2, hpk]⟩
  · exact ⟨_, hV.1 p2 hp2, _, hV.1 p1 hp1, by simp [hasUpperTaggedPairCollAt, hgt, hf1, hf2, hpk]⟩

/-- Upper-triangle (`s1 < s2`) supermartingale potential for initiator `dh2` collisions. -/
@[expose] noncomputable def dh2UpperPairPotential (tagged : List (Nat × Bytes)) (s1 s2 : Nat) : ℝ≥0∞ :=
  if s1 < s2 then
    match tagged.find? (fun p => p.1 == s1), tagged.find? (fun p => p.1 == s2) with
    | some (_, dh1), some (_, dh2) => 𝒟[(pure (dh1 == dh2) : ProbComp Bool)] {true}
    | _, _ => ENNReal.ofReal Pfixed_pk_ec
  else
    0

theorem evalDist_hasUpperTaggedPairCollAt_le_potential (tagged : List (Nat × Bytes)) (s1 s2 : Nat) :
    𝒟[(pure (hasUpperTaggedPairCollAt tagged s1 s2) : ProbComp Bool)] {true} ≤
      dh2UpperPairPotential tagged s1 s2 := by
  unfold hasUpperTaggedPairCollAt dh2UpperPairPotential
  by_cases hlt : s1 < s2
  · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
    cases tagged.find? (fun p => p.1 == s1) <;> try simp
    cases tagged.find? (fun p => p.1 == s2) <;> simp
  · simp [hlt]

theorem dh2UpperPairPotential_nil_le (s1 s2 : Nat) :
    dh2UpperPairPotential [] s1 s2 ≤ ENNReal.ofReal Pfixed_pk_ec := by
  unfold dh2UpperPairPotential; split_ifs <;> simp

theorem length_of_mem_support_sampleScalar32_coll {x : Bytes} (hx : x ∈ support sampleScalar32) :
    x.length = 32 := by
  unfold sampleScalar32 sampleBytes32 at hx
  simp only [support_map, Set.mem_image] at hx
  rcases hx with ⟨_, _, rfl⟩
  simp [word256ToBytes]

theorem probExpect_sampleScalar32_dh2_coll_le (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (ikB skB dhOther : Bytes) (hSkB : skB.length = 32)
    (hPowB : P.pow8 (P.x25519Base skB) = P.pow8 ikB) :
    probExpect sampleScalar32
      (fun ekASk => 𝒟[(pure (P.x25519 ekASk ikB == dhOther) : ProbComp Bool)] {true}) ≤
      ENNReal.ofReal Pfixed_pk_ec := by
  by_cases hEx : ∃ ek0 ∈ support sampleScalar32, P.x25519 ek0 ikB = dhOther
  · rcases hEx with ⟨ek0, _, hDh0⟩
    refine le_trans (probExpect_mono_of_support sampleScalar32 _
      (fun ekASk => 𝒟[(pure (P.pow8 (P.x25519Base ekASk) == P.pow8 (P.x25519Base ek0)) :
          ProbComp Bool)] {true}) fun ekASk _ => ?_)
      (probExpect_sampleScalar32_ec_coll_le P hP (P.x25519Base ek0))
    by_cases hEq : (P.x25519 ekASk ikB == dhOther) = true
    · have hIkBLen : ikB.length = 32 := hP.pow8_base_len ikB skB hPowB.symm
      have hSkEq : P.x25519 skB (P.x25519Base ekASk) = P.x25519 skB (P.x25519Base ek0) := by
        rw [hP.x25519_comm skB ekASk,
          hP.x25519_pow8_congr ekASk _ ikB (hP.x25519Base_len skB) hIkBLen hPowB,
          (beq_iff_eq.mp hEq).trans hDh0.symm,
          ← hP.x25519_pow8_congr ek0 _ ikB (hP.x25519Base_len skB) hIkBLen hPowB,
          ← hP.x25519_comm skB ek0]
      have hInj := hP.x25519_inj_pow8 skB _ _ hSkB (hP.x25519Base_len ekASk) (hP.x25519Base_len ek0) hSkEq
      simp [hEq, beq_iff_eq.mpr hInj]
    · simp [Bool.eq_false_iff.mpr hEq]
  · refine (probExpect_const_le_of_support sampleScalar32 _ 0 fun ekASk hek => ?_).trans zero_le
    simp [beq_eq_false_iff_ne.mpr fun hEq => hEx ⟨ekASk, hek, hEq⟩]

theorem probExpect_dh2UpperPairPotential_cons_fresh_le (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (dh2Tagged : List (Nat × Bytes)) (sNew : Nat) (ikB skB : Bytes)
    (hSkB : skB.length = 32) (hPowB : P.pow8 (P.x25519Base skB) = P.pow8 ikB)
    (s1 s2 : Nat) (hFresh : sNew ∉ dh2Tagged.map Prod.fst) :
    probExpect sampleScalar32
      (fun ekASk => dh2UpperPairPotential ((sNew, P.x25519 ekASk ikB) :: dh2Tagged) s1 s2) ≤
      dh2UpperPairPotential dh2Tagged s1 s2 :=
  probExpect_taggedPair_insert_fresh_le (· == ·) (fun _ _ => Bool.beq_comm)
    (fun ekASk => P.x25519 ekASk ikB)
    (fun target => probExpect_sampleScalar32_dh2_coll_le P hP ikB skB target hSkB hPowB)
    [] dh2Tagged sNew s1 s2 (by simpa using hFresh) (s1 < s2) (fun h => by bound_solve)

@[expose] def sessDh2sKeyInd (S : Setup) (P : Primitives) (st : KeyIndState S) : List (SessionId S × Bytes) :=
  st.sessions.map (fun s => (s.sid, P.x25519 s.ekASk s.peerIkPk))

@[expose] def dh2TaggedKeyInd (S : Setup) (P : Primitives) (st : KeyIndState S) : List (Nat × Bytes) :=
  (sessDh2sKeyInd S P st).map (fun (sid, dh2) => (ecSessSlotIdx S sid, dh2))

theorem map_fst_dh2TaggedKeyInd (S : Setup) (P : Primitives) (st : KeyIndState S) :
    (dh2TaggedKeyInd S P st).map Prod.fst =
      ((sessPksKeyInd S st).map Prod.fst).map (ecSessSlotIdx S) := by
  unfold dh2TaggedKeyInd sessDh2sKeyInd sessPksKeyInd
  simp [List.map_map, Function.comp_def]

end SignalPqxdh.Security
