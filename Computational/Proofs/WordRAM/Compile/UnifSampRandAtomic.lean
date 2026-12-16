/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.UnifSampRand  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import VCVio.OracleComp.Constructions.SampleableType.Measure  -- proof-setup: allow-public-import
public import VCVio.EvalDist.EvalDistEq  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.MainSecurity.BitCodecProofs

/-! # Macro-free uniform samplers: distribution and atomic instantiation (`UnifSampRandAtomic`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros wordsFor wordBits)
open _root_.ReductionDsl (Sig Ops Iface unifSamplers SigCodec atomicSig AtomicBaseUnif atomicBaseSamplers)
open DslWordCodecProofs (wordBits_length)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Interface (AnsPred wireSpec)
open MacroWord.Ser (sEnc)
open ExtAssembleC (SampCode SampCodeOK SampW SampL SampR)
open UnifSamp (atomicBitLen atomicBitLen_le wordCap)
open UnifSampRand (drawDigits UnifBaseRand unifSampR
  unifSamplersR unifSampCodeR unifSampCodeR_ok unifSampCodeR_W unifSampCodeR_L unifSampCodeR_R)

/-- Mixed-radix value of digits `ds` under caps `cs` (LSB first). -/
@[expose] def valR : List Nat → List Nat → Nat
  | c :: cs, d :: ds => d + (c + 1) * valR cs ds
  | _, _ => 0

/-- Product of radices `c + 1`. -/
@[expose] def prodR : List Nat → Nat
  | [] => 1
  | c :: cs => (c + 1) * prodR cs

private theorem prodR_pos : ∀ cs : List Nat, 0 < prodR cs
  | [] => Nat.one_pos
  | c :: cs => Nat.mul_pos (Nat.succ_pos c) (prodR_pos cs)

instance prodR_neZero (cs : List Nat) : NeZero (prodR cs) := ⟨Nat.pos_iff_ne_zero.mp (prodR_pos cs)⟩

private theorem pair_unif (a P : Nat) [NeZero a] [NeZero P] :
    (do let u ← ($ᵗ (Fin a) : ProbComp (Fin a)); let x ← ($ᵗ (Fin P) : ProbComp (Fin P));
        pure (u.val + a * x.val)) =ᵈ (Fin.val <$> ($ᵗ (Fin (a * P)) : ProbComp (Fin (a * P)))) := by
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  let e : Fin a × Fin P → Fin (a * P) := fun z => ⟨z.1.val + a * z.2.val, by
    have := z.1.isLt; have h2 := z.2.isLt
    calc z.1.val + a * z.2.val < a + a * z.2.val := by omega
      _ = a * (z.2.val + 1) := by ring
      _ ≤ a * P := Nat.mul_le_mul_left _ h2⟩
  have hbij : Function.Bijective e := ⟨fun z z' h => by
      have hv : z.1.val + a * z.2.val = z'.1.val + a * z'.2.val := congrArg Fin.val h
      have h1 := z.1.isLt; have h1' := z'.1.isLt
      have hm : z.1.val = z'.1.val := by
        have := congrArg (· % a) hv
        rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at this
      have hd : z.2.val = z'.2.val := by
        have := congrArg (· / a) hv
        rw [Nat.add_mul_div_left _ _ ha, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h1'] at this
        omega
      exact Prod.ext (Fin.ext hm) (Fin.ext hd),
    fun t => ⟨(⟨t.val % a, Nat.mod_lt _ ha⟩, ⟨t.val / a,
        (Nat.div_lt_iff_lt_mul ha).2 (lt_of_lt_of_eq t.isLt (Nat.mul_comm a P))⟩),
      Fin.ext (Nat.mod_add_div t.val a)⟩⟩
  refine EvalDistEq.trans ?_ (EvalDistEq.map_congr Fin.val
    (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij))
  rw [SampleableType.uniformSample_prod_eq_bind]; simp only [map_bind, map_pure, e]; exact EvalDistEq.refl _

private theorem drawDigits_val : ∀ cs : List Nat,
    (valR cs <$> drawDigits cs) =ᵈ (Fin.val <$> ($ᵗ (Fin (prodR cs)) : ProbComp (Fin (prodR cs))))
  | [] => by
      classical
      simp only [drawDigits, map_pure, valR]; refine (EvalDistEq.of_forall_prEvent_eq fun p => ?_).symm
      rw [prEvent_map, prEvent_pure]; have h0 : ∀ x : Fin 1, x.val = 0 := fun x => by omega
      split_ifs with hp
      · exact (SampleableType.prEvent_uniformSample_eq_one_iff _).2 fun x => by rw [h0 x]; exact hp
      · exact (SampleableType.prEvent_uniformSample_eq_zero_iff _).2 fun x => by rw [h0 x]; exact hp
  | c :: cs => by
      have hL : (valR (c :: cs) <$> drawDigits (c :: cs)) =
          (do let u ← ($[0..c] : ProbComp (Fin (c + 1))); let V ← valR cs <$> drawDigits cs; pure (u.val + (c + 1) * V)) := by
        simp only [drawDigits, map_bind, map_pure, valR, bind_map_left]
      have hu : ($[0..c] : ProbComp (Fin (c + 1))) =ᵈ ($ᵗ (Fin (c + 1)) : ProbComp (Fin (c + 1))) :=
        evalDistEq_iff_evalDist_eq.mpr (by rw [ProbComp.evalDist_uniformFin, SampleableType.evalDist_uniformSample])
      rw [hL]
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_left (drawDigits_val cs) _) ?_
      refine EvalDistEq.trans (EvalDistEq.bind_left hu _) ?_
      simp only [bind_map_left]; exact pair_unif (c + 1) (prodR cs)

/-- If `prodR cs = 2 ^ n * M`, the low `n` bits of `valR cs <$> drawDigits cs` are a uniform `BitVec n`. -/
theorem ofNat_drawDigits_uniform (cs : List Nat) (n M : Nat) [NeZero M] (hP : prodR cs = 2 ^ n * M)
    {inst : SampleableType (BitVec n)} :
    ((fun ds => BitVec.ofNat n (valR cs ds)) <$> drawDigits cs) =ᵈ (@uniformSample (BitVec n) inst) := by
  rw [show ((fun ds => BitVec.ofNat n (valR cs ds)) <$> drawDigits cs) =
      (BitVec.ofNat n) <$> (valR cs <$> drawDigits cs) by rw [Functor.map_map]]
  refine EvalDistEq.trans (EvalDistEq.map_congr _ (drawDigits_val cs)) ?_
  rw [Functor.map_map]
  suffices ∀ (P : Nat) [NeZero P], P = 2 ^ n * M →
      ((fun x : Fin P => BitVec.ofNat n x.val) <$> ($ᵗ (Fin P) : ProbComp (Fin P))) =ᵈ
        (@uniformSample (BitVec n) inst) from
    @this (prodR cs) ⟨Nat.pos_iff_ne_zero.mp (prodR_pos cs)⟩ hP
  rintro _ _ rfl; have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  let h : Fin (2 ^ n * M) → BitVec n × Fin M := fun x =>
    (BitVec.ofNat n x.val, ⟨x.val / 2 ^ n, (Nat.div_lt_iff_lt_mul hpos).2 (lt_of_lt_of_eq x.isLt (Nat.mul_comm _ _))⟩)
  have hbij : Function.Bijective h := ⟨fun x x' hx => Fin.ext (by
      have h1 : x.val % 2 ^ n = x'.val % 2 ^ n := by simpa [h, BitVec.toNat_ofNat] using congrArg (fun q => q.1.toNat) hx
      have h2 : x.val / 2 ^ n = x'.val / 2 ^ n := by simpa [h] using congrArg (fun q => q.2.val) hx
      rw [← Nat.mod_add_div x.val (2 ^ n), ← Nat.mod_add_div x'.val (2 ^ n), h1, h2]),
    fun ⟨y, z⟩ => ⟨⟨y.toNat + 2 ^ n * z.val, by
        have := y.isLt; have hz := z.isLt
        calc y.toNat + 2 ^ n * z.val < 2 ^ n + 2 ^ n * z.val := by omega
          _ = 2 ^ n * (z.val + 1) := by ring
          _ ≤ 2 ^ n * M := Nat.mul_le_mul_left _ hz⟩,
      Prod.ext (BitVec.eq_of_toNat_eq (by simp only [h, BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]))
        (Fin.ext (by simp only [h]; rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt y.isLt, Nat.zero_add]))⟩⟩
  rw [show ((fun x : Fin (2 ^ n * M) => BitVec.ofNat n x.val) <$> ($ᵗ (Fin (2 ^ n * M)) : ProbComp (Fin (2 ^ n * M)))) =
      Prod.fst <$> (h <$> ($ᵗ (Fin (2 ^ n * M)) : ProbComp (Fin (2 ^ n * M)))) by rw [Functor.map_map]]
  refine EvalDistEq.trans (EvalDistEq.map_congr Prod.fst (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij))
    (EvalDistEq.of_forall_prEvent_eq fun _ => by rw [prEvent_map, SampleableType.prEvent_uniformSample_fst])

/-- Caps of `k` full `w`-bit words. -/
@[expose] def fullCaps (w k : Nat) : List Nat := List.replicate k (2 ^ w - 1)

private theorem prodR_fullCaps (w : Nat) : ∀ k, prodR (fullCaps w k) = 2 ^ (w * k)
  | 0 => rfl
  | k + 1 => by
      rw [fullCaps, List.replicate_succ, prodR, ← fullCaps, prodR_fullCaps w k,
        Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

private theorem flatMap_wordBits (w : Nat) : ∀ ds : List Nat, (∀ d ∈ ds, d < 2 ^ w) →
    ds.flatMap (wordBits w) = wordBits (w * ds.length) (valR (fullCaps w ds.length) ds)
  | [], _ => by simp [wordBits]
  | d :: ds, h => by
      rw [List.flatMap_cons, flatMap_wordBits w ds (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      have hd := h d List.mem_cons_self
      simp only [List.length_cons, fullCaps, List.replicate_succ, valR, Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [← fullCaps]; generalize valR (fullCaps w ds.length) ds = V
      have key : ∀ j, (d + 2 ^ w * V).testBit j = if j < w then d.testBit j else V.testBit (j - w) := fun j => by
        rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add _ hd j
      apply List.ext_getElem
      · simp only [List.length_append, wordBits_length, Nat.mul_succ]; omega
      · intro i _ _; rw [List.getElem_append]; simp only [wordBits, List.getElem_ofFn, List.length_ofFn, key]; split <;> rfl

private theorem le_mul_wordsFor {w : Nat} (hw : 0 < w) (n : Nat) : n ≤ w * wordsFor w n := by
  simp only [wordsFor, Nat.pos_iff_ne_zero.mp hw, ite_false]
  have := Nat.div_add_mod (n + w - 1) w; have := Nat.mod_lt (n + w - 1) hw; omega

private theorem encode_ofNat_fullCaps {w : Nat} (hw : 0 < w) (n : Nat) (ds : List Nat)
    (hds : List.Forall₂ (· ≤ ·) ds (fullCaps w (wordsFor w n))) :
    BitCodec.encode (BitVec.ofNat n (valR (fullCaps w (wordsFor w n)) ds)) =
      (ds.flatMap (wordBits w)).take n := by
  have hlen : ds.length = wordsFor w n := by simpa [fullCaps] using hds.length_eq
  have hlt : ∀ d ∈ ds, d < 2 ^ w := by
    let rec aux : ∀ {xs ys : List Nat}, List.Forall₂ (· ≤ ·) xs ys → (∀ c ∈ ys, c = 2 ^ w - 1) → ∀ d ∈ xs, d < 2 ^ w
      | _, _, .nil, _ => fun _ h => absurd h List.not_mem_nil
      | _, _, .cons (b := c) hdc hrest, hc => fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · have := hc c List.mem_cons_self; have := Nat.one_le_two_pow (n := w); omega
          · exact aux hrest (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) x hx
    exact aux hds (fun _ hc => List.eq_of_mem_replicate hc)
  rw [flatMap_wordBits w ds hlt, hlen]
  have htake : (wordBits (w * wordsFor w n) (valR (fullCaps w (wordsFor w n)) ds)).take n =
      wordBits n (valR (fullCaps w (wordsFor w n)) ds) :=
    List.ext_getElem (by simp [wordBits_length, le_mul_wordsFor hw n]) (fun _ _ _ => by simp [wordBits])
  rw [htake]; simp only [BitCodec.encode, wordBits]; congr 1; funext i; rw [BitVec.getLsbD_ofNat]; simp [i.isLt]

private theorem fullCaps_uniform {w : Nat} (hw : 0 < w) (n : Nat) {inst : SampleableType (BitVec n)} :
    ((fun ds => BitVec.ofNat n (valR (fullCaps w (wordsFor w n)) ds)) <$>
      drawDigits (fullCaps w (wordsFor w n))) =ᵈ (@uniformSample (BitVec n) inst) := by
  have hle := le_mul_wordsFor hw n
  have : NeZero (2 ^ (w * wordsFor w n - n)) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)⟩
  exact ofNat_drawDigits_uniform _ n (2 ^ (w * wordsFor w n - n))
    (by rw [prodR_fullCaps, ← Nat.pow_add, Nat.add_sub_cancel' hle])

/-- If every base decoder is uniform, `unifSampR cost R` equals `unifSamplers f cost` in distribution. -/
theorem unifSampR_deq {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} (cost : Bs → Nat)
    [∀ b, SampleableType (S.den (f b))] {w : Nat} (R : UnifBaseRand f w)
    (hR : ∀ b, (R.dec b <$> drawDigits (R.caps b)) =ᵈ ($ᵗ (S.den (f b)))) :
    ∀ s x, unifSampR cost R s =ᵈ (unifSamplers (S := S) f cost).samp s x
  | .bool, _ | .index _, _ => EvalDistEq.refl _
  | .base b, _ => hR b

section Atomic

private theorem wordsFor_le {w n k : Nat} (hw : 0 < w) (h : n ≤ w * k) : wordsFor w n ≤ k := by
  unfold wordsFor; rw [ite_eq_right_iff.2 (by omega)]
  have : (k + 1) * w = w * k + w := by rw [Nat.succ_mul, Nat.mul_comm]
  have := (Nat.div_lt_iff_lt_mul hw).2 (by omega : n + w - 1 < (k + 1) * w); omega

variable {ℓ : Nat} {Pt : Type} [BitCodec Pt]

@[expose] def atomicCaps (w : Nat) (b : AtomicBaseUnif) : List Nat := fullCaps w (wordsFor w (atomicBitLen b))

@[expose] def atomicDec (ℓ : Nat) (Pt : Type) (w : Nat) :
    (b : AtomicBaseUnif) → List Nat → (atomicSig ℓ Pt).den b.sort
  | .bv128, ds => BitVec.ofNat 128 (valR (atomicCaps w .bv128) ds)
  | .bv256, ds => BitVec.ofNat 256 (valR (atomicCaps w .bv256) ds)
  | .bv512, ds => BitVec.ofNat 512 (valR (atomicCaps w .bv512) ds)

@[expose] def atomicBaseRand (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) (hw : 0 < w) :
    UnifBaseRand (S := atomicSig ℓ Pt) AtomicBaseUnif.sort w where
  bitLen := atomicBitLen
  len_eq b y := by cases b <;> exact encode_bitVec_length y
  len_le := atomicBitLen_le
  caps := atomicCaps w
  caps_len b := by simp [atomicCaps, fullCaps]
  caps_fit _ _ hc := by rw [List.eq_of_mem_replicate hc]; exact Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  dec := atomicDec ℓ Pt w
  enc_dec b ds hds := by cases b <;> exact encode_ofNat_fullCaps hw _ ds hds

theorem atomicBaseRand_uniform (w : Nat) (hw : 0 < w) (b : AtomicBaseUnif) :
    ((atomicBaseRand ℓ Pt w hw).dec b <$> drawDigits ((atomicBaseRand ℓ Pt w hw).caps b)) =ᵈ
      ($ᵗ ((atomicSig ℓ Pt).den b.sort)) := by cases b <;> exact fullCaps_uniform hw _

theorem atomicSampR_deq (w : Nat) (hw : 0 < w) :
    ∀ s x, unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) s =ᵈ
      (atomicBaseSamplers ℓ Pt).samp s x := unifSampR_deq _ _ (atomicBaseRand_uniform w hw)

variable {ι : Type} {T : OracleSpec ι}

@[expose] def atomicSampCodeR {I : Iface (atomicSig ℓ Pt) T} (w : Nat) (hw : 0 < w)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampCode I := unifSampCodeR (atomicBaseRand ℓ Pt w hw) hI

theorem atomicCaps_length_le {w k : Nat} (hw : 0 < w) (h : 512 ≤ w * k) (b : AtomicBaseUnif) :
    (atomicCaps w b).length ≤ k := by
  simp only [atomicCaps, fullCaps, List.length_replicate]
  exact wordsFor_le hw (le_trans (atomicBitLen_le b) h)

theorem atomicCaps_budget64 {w : Nat} (hw : 64 ≤ w) (b : AtomicBaseUnif) :
    5 + 4 * (atomicCaps w b).length + 4 ≤ 35 * b.cost := by
  cases b <;> simp only [atomicCaps, fullCaps, List.length_replicate, atomicBitLen, AtomicBaseUnif.cost]
  · have := wordsFor_le (w := w) (n := 128) (k := 2) (by omega) (by omega); omega
  · have := wordsFor_le (w := w) (n := 256) (k := 4) (by omega) (by omega); omega
  · have := wordsFor_le (w := w) (n := 512) (k := 8) (by omega) (by omega); omega

theorem atomicSampCodeR_ok35' {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {qc : BitCodec (Σ g : I.Tag, (I.dom g).denote)}
    {ac : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)}
    {w : Nat} {M : RAMMacros} (A : AnsPred I) (hw : 64 ≤ w)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    @SampCodeOK _ O _ _ I qc ac w M sEnc A 35 (atomicSampCodeR w (by omega) hI) :=
  letI := qc; letI := ac; unifSampCodeR_ok _ A (by omega) (by omega) (atomicCaps_budget64 hw) hI

theorem atomicSampCodeR_W {I : Iface (atomicSig ℓ Pt) T} {N w : Nat} (hw : 0 < w)
    (hN1 : 1 ≤ N) (hcap : wordCap w ≤ N) (hn : 512 ≤ N)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampW N (atomicSampCodeR w hw hI) :=
  unifSampCodeR_W _ hN1 hcap (fun b => le_trans (atomicBitLen_le b) hn) hI

theorem atomicSampCodeR_L {I : Iface (atomicSig ℓ Pt) T} {C w : Nat} (hw : 35 ≤ w) (hC : 75 ≤ C)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampL C (atomicSampCodeR w (by omega) hI) :=
  unifSampCodeR_L _ (by omega) (fun b => by
    show 4 * (atomicCaps w b).length + 15 ≤ C
    have := atomicCaps_length_le (w := w) (k := 15) (by omega) (by omega) b; omega) hI

theorem atomicSampCodeR_R {I : Iface (atomicSig ℓ Pt) T} {C w : Nat} (hw : 0 < w) (hC : 3 ≤ C)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampR C (atomicSampCodeR w hw hI) := unifSampCodeR_R _ hC hI

end Atomic

end Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
